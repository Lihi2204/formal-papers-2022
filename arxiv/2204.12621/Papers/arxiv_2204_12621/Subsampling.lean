module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.SubsamplingOperators

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Infinite-Vector Subsampling via Iterated Kadison–Singer Partition

Formalization of Section 4 of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v2`,
`main.tex` L823--1110): block operators and top-left `m × m` submatrices on
$\ell^2(\mathbb{I})$ ($\mathbb{I} = \{k \in \mathbb{N} : k < M\}$) and $\ell^2(\mathbb{N}_0)$,
reduction to finite dimension (`subsec:dimension`), identity padding (`main.tex` L918--956),
iterated Kadison--Singer partition (`lemma_subsample`, L998--1010), repaired subsampling
(`prop:subsampling`, L846--869) with explicit condition $400 m < n$, and a constructive
counterexample at $n = 1, m = 1$ showing necessity of $400 m < n$.

## Main declarations

* `headEmbed`, `headProj`, `tailEmbed`, `tailProj`: orthogonal head (`k < m`) and tail (`m ≤ k`)
  embeddings and projections on $\ell^2(\mathbb{I})$.
* `blockDiagIdOp`, `submatrixLt`, `eq_blockDiagIdOp_of_isSelfAdjoint_of_apply_lt`,
  `lpNatEquivTop`, `blockDiagIdOpNat`, `submatrixLtNat`: block operator
  $\mathrm{diag}(I_m, \Lambda)$, top-left `m × m` submatrix $A_{<m}$, and $\ell^2(\mathbb{N}_0)$
  specializations.
* `lemma_subsample`, `finiteDimSubspaceReduction`, `identityPadding`: core Section 4 steps.
* `prop_subsampling_idx`, `prop_subsampling_idx_of_block`, `prop_subsampling`: repaired
  subsampling propositions with $400 m < n$.
* `not_prop_subsampling_without_fourHundred_mul_lt`: counterexample to unguarded
  `prop:subsampling`.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder
  Matrix.Norms.L2Operator NNReal


/-! ### 3. Reduction to Finite Dimension (`subsec:dimension`) -/

section DimensionReduction

private noncomputable def splitLeftCLM (m r : ℕ) :
    EuclideanSpace ℂ (Fin m ⊕ Fin r) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x ∘ Sum.inl), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } 1 fun x ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def splitRightCLM (m r : ℕ) :
    EuclideanSpace ℂ (Fin m ⊕ Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x ∘ Sum.inr), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } 1 fun x ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def joinLeftCLM (m r : ℕ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin r) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (Sum.elim u 0),
      map_add' := fun _ _ ↦ by ext (i | j) <;> simp,
      map_smul' := fun _ _ ↦ by ext (i | j) <;> simp } 1 fun u ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]

private noncomputable def joinRightCLM (m r : ℕ) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin r) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 (Sum.elim 0 w),
      map_add' := fun _ _ ↦ by ext (i | j) <;> simp,
      map_smul' := fun _ _ ↦ by ext (i | j) <;> simp } 1 fun w ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]

@[simp] private lemma splitLeftCLM_apply (m r : ℕ) (x : EuclideanSpace ℂ (Fin m ⊕ Fin r))
    (i : Fin m) : splitLeftCLM m r x i = x (Sum.inl i) := rfl
@[simp] private lemma splitRightCLM_apply (m r : ℕ) (x : EuclideanSpace ℂ (Fin m ⊕ Fin r))
    (j : Fin r) : splitRightCLM m r x j = x (Sum.inr j) := rfl
@[simp] private lemma joinLeftCLM_apply_inl (m r : ℕ) (u : EuclideanSpace ℂ (Fin m))
    (i : Fin m) : joinLeftCLM m r u (Sum.inl i) = u i := rfl
@[simp] private lemma joinLeftCLM_apply_inr (m r : ℕ) (u : EuclideanSpace ℂ (Fin m))
    (j : Fin r) : joinLeftCLM m r u (Sum.inr j) = 0 := rfl
@[simp] private lemma joinRightCLM_apply_inl (m r : ℕ) (w : EuclideanSpace ℂ (Fin r))
    (i : Fin m) : joinRightCLM m r w (Sum.inl i) = 0 := rfl
@[simp] private lemma joinRightCLM_apply_inr (m r : ℕ) (w : EuclideanSpace ℂ (Fin r))
    (j : Fin r) : joinRightCLM m r w (Sum.inr j) = w j := rfl

private lemma splitLeftCLM_adjoint (m r : ℕ) : (splitLeftCLM m r).adjoint = joinLeftCLM m r := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x u
  simp [PiLp.inner_apply, Fintype.sum_sum_type]

private lemma splitRightCLM_adjoint (m r : ℕ) : (splitRightCLM m r).adjoint = joinRightCLM m r := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x w
  simp [PiLp.inner_apply, Fintype.sum_sum_type]

private lemma toEuclideanCLM_symm_fromBlocks {m r : ℕ}
    (T₁ : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (T₂ : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) :
    (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin r) (𝕜 := ℂ)).symm
        ((joinLeftCLM m r).comp (T₁.comp (splitLeftCLM m r)) +
          (joinRightCLM m r).comp (T₂.comp (splitRightCLM m r))) =
      Matrix.fromBlocks
        ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm T₁) 0 0
        ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm T₂) := by
  refine toEuclideanCLM_inj ?_
  rw [StarAlgEquiv.apply_symm_apply]
  ext x (i | j)
  · simp only [add_apply, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      add_zero, PiLp.add_apply, joinLeftCLM_apply_inl, joinRightCLM_apply_inl]
    simpa [splitLeftCLM_apply] using Matrix.toEuclideanCLM_apply_apply
      ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm T₁) (splitLeftCLM m r x) i
  · simp only [add_apply, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      zero_add, PiLp.add_apply, joinLeftCLM_apply_inr, joinRightCLM_apply_inr]
    simpa [splitRightCLM_apply] using Matrix.toEuclideanCLM_apply_apply
      ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm T₂) (splitRightCLM m r x) j

private lemma norm_toEuclideanCLM_symm_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} {T : EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d}
    (h : A = (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm T) {ε : ℝ} (hT : ‖T‖ ≤ ε) :
    ‖A‖ ≤ ε := by
  rw [h, ← Matrix.l2_opNorm_toEuclideanCLM
    (A := (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm T),
    StarAlgEquiv.apply_symm_apply]
  exact hT

/-- **Finite-dimensional subspace reduction (`main.tex`, ,
L878--915).** Given vectors $y_0, \dots, y_{n-1} \in \ell^2(\mathbb{I})$ and a self-adjoint
tail operator $\Lambda$ with $\|\Lambda\| \le 1$, there exist $r \le n$, an isometric embedding
$U \colon \mathbb{C}^{m + r} \to \ell^2(\mathbb{I})$, vectors $z_i = U^* y_i$ with $U z_i = y_i$
matching the first $m$ coordinates of $y_i$, and a Hermitian $r \times r$ matrix $E'$ with
$\|E'\| \le 1$ representing $U^* \mathrm{diag}(I_m, \Lambda) U = \mathrm{diag}(I_m, E')$. -/
theorem finiteDimSubspaceReduction {m n : ℕ} {M : ℕ∞} (hmM : (m : ℕ∞) ≤ M)
    (y : Fin n → lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2)
    (Λ : lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2)
    (hΛsa : IsSelfAdjoint Λ) (hΛnorm : ‖Λ‖ ≤ 1) :
    ∃ (r : ℕ) (U : EuclideanSpace ℂ (Fin m ⊕ Fin r) →L[ℂ]
        lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2)
      (z : Fin n → EuclideanSpace ℂ (Fin m ⊕ Fin r))
      (E' : Matrix (Fin r) (Fin r) ℂ),
      r ≤ n ∧
      U.adjoint.comp U = ContinuousLinearMap.id ℂ _ ∧
      ‖U‖ ≤ 1 ∧
      ‖U.adjoint‖ ≤ 1 ∧
      (∀ i : Fin n, U (z i) = y i ∧ z i = U.adjoint (y i)) ∧
      (∀ (i : Fin n) (k : Fin m),
        z i (Sum.inl k) = y i ⟨k.1, lt_of_lt_of_le (Nat.cast_lt.mpr k.2) hmM⟩) ∧
      (∀ i : Fin n, ‖z i‖ = ‖y i‖) ∧
      E'.IsHermitian ∧
      ‖E'‖ ≤ 1 ∧
      ((Matrix.toEuclideanCLM (n := Fin m ⊕ Fin r) (𝕜 := ℂ)).symm
          (U.adjoint.comp ((blockDiagIdOp m M hmM Λ).comp U)) =
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E') ∧
      (∀ {ε : ℝ},
        ‖(n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) -
            blockDiagIdOp m M hmM Λ‖ ≤ ε →
        ‖(n : ℂ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i) (star (z i)) -
            Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E'‖ ≤ ε) := by
  classical
  let W : Submodule ℂ (LpTail m M) :=
    Submodule.span ℂ (Set.range fun i : Fin n ↦ tailProj m M (y i))
  have hW_fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let r : ℕ := Module.finrank ℂ W
  have hr : r ≤ n := by
    simpa [r, W, Set.finrank] using finrank_range_le_card (fun i : Fin n ↦ tailProj m M (y i))
  let b : OrthonormalBasis (Fin r) ℂ W := stdOrthonormalBasis ℂ W
  let U₀ : EuclideanSpace ℂ (Fin r) →L[ℂ] LpTail m M :=
    (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap
  have hU₀_norm : ∀ w : EuclideanSpace ℂ (Fin r), ‖U₀ w‖ = ‖w‖ := fun w ↦ by
    change ‖W.subtypeₗᵢ (b.repr.symm w)‖ = ‖w‖; rw [W.subtypeₗᵢ.norm_map, b.repr.symm.norm_map]
  have hU₀_adj_self : U₀.adjoint.comp U₀ = ContinuousLinearMap.id ℂ _ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U₀).mp hU₀_norm
  let U : EuclideanSpace ℂ (Fin m ⊕ Fin r) →L[ℂ] LpIdx M :=
    (headEmbed m M hmM).comp (splitLeftCLM m r) +
      (tailEmbed m M).comp (U₀.comp (splitRightCLM m r))
  have hU_norm : ∀ x : EuclideanSpace ℂ (Fin m ⊕ Fin r), ‖U x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (headEmbed m M hmM (splitLeftCLM m r x)) (tailEmbed m M (U₀ (splitRightCLM m r x)))
      (inner_headEmbed_tailEmbed m M hmM _ _)
    have hUx : U x = headEmbed m M hmM (splitLeftCLM m r x) +
        tailEmbed m M (U₀ (splitRightCLM m r x)) := rfl
    rw [← hUx, norm_headEmbed, norm_tailEmbed, hU₀_norm] at hpyth
    have hsp : ‖splitLeftCLM m r x‖ ^ 2 + ‖splitRightCLM m r x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    rw [← hsp]; simpa [sq] using hpyth
  have hU_adj_self : U.adjoint.comp U = ContinuousLinearMap.id ℂ _ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).mp hU_norm
  have hU_le : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, hU_norm]
  have hU_adj_le : ‖U.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hU_adj_eq : U.adjoint =
      (joinLeftCLM m r).comp (headProj m M hmM) +
        (joinRightCLM m r).comp (U₀.adjoint.comp (tailProj m M)) := by
    rw [show U = (headEmbed m M hmM).comp (splitLeftCLM m r) +
        (tailEmbed m M).comp (U₀.comp (splitRightCLM m r)) from rfl]
    simp only [map_add, ContinuousLinearMap.adjoint_comp, adjoint_headEmbed,
      splitLeftCLM_adjoint, adjoint_tailEmbed, splitRightCLM_adjoint,
      ContinuousLinearMap.comp_assoc]
  let z : Fin n → EuclideanSpace ℂ (Fin m ⊕ Fin r) := fun i ↦ U.adjoint (y i)
  have hz_lift : ∀ i : Fin n, U (z i) = y i := fun i ↦ by
    have hmem : tailProj m M (y i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
    let wᵢ : EuclideanSpace ℂ (Fin r) := b.repr ⟨tailProj m M (y i), hmem⟩
    have hwᵢ : U₀ wᵢ = tailProj m M (y i) := by
      change ((b.repr.symm (b.repr ⟨tailProj m M (y i), hmem⟩) : W) : LpTail m M) = _; simp
    have htail_adj : U₀.adjoint (tailProj m M (y i)) = wᵢ := by
      rw [← hwᵢ, ← ContinuousLinearMap.comp_apply, hU₀_adj_self, ContinuousLinearMap.id_apply]
    have hzi_left : splitLeftCLM m r (z i) = headProj m M hmM (y i) := by
      ext k; simp [z, hU_adj_eq]
    have hzi_right : splitRightCLM m r (z i) = wᵢ := by
      ext j; simp [z, hU_adj_eq, htail_adj]
    calc U (z i)
        = headEmbed m M hmM (splitLeftCLM m r (z i)) +
            tailEmbed m M (U₀ (splitRightCLM m r (z i))) := rfl
      _ = headEmbed m M hmM (headProj m M hmM (y i)) +
            tailEmbed m M (tailProj m M (y i)) := by rw [hzi_left, hzi_right, hwᵢ]
      _ = y i := by
          simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
            DFunLike.congr_fun
              (headEmbed_comp_headProj_add_tailEmbed_comp_tailProj m M hmM) (y i)
  let E'op : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
    U₀.adjoint.comp (Λ.comp U₀)
  let E' : Matrix (Fin r) (Fin r) ℂ := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).symm E'op
  have hE'op_sa : IsSelfAdjoint E'op := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [E'op, ContinuousLinearMap.adjoint_comp, hΛsa.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hE'_herm : E'.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hE'op_sa
    have hE'_entry (a b : Fin r) :
        E' a b = ⟪EuclideanSpace.single a (1 : ℂ), E'op (EuclideanSpace.single b 1)⟫_ℂ := by
      have h1 : Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) E' (EuclideanSpace.single b 1) a =
          E' a b := by
        rw [Matrix.toEuclideanCLM_apply_apply]; simp [EuclideanSpace.single, PiLp.single_apply]
      have h2 : Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) E' = E'op :=
        StarAlgEquiv.apply_symm_apply _ E'op
      rw [h2] at h1
      rw [← h1, PiLp.inner_apply]
      simp [EuclideanSpace.single, PiLp.single_apply]
    simp only [Matrix.conjTranspose_apply, hE'_entry]
    rw [← starRingEnd_apply, inner_conj_symm]
    exact hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hE'_norm : ‖E'‖ ≤ 1 := by
    have hU₀_le : ‖U₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      rw [one_mul, hU₀_norm]
    have hU₀_adj_le : ‖U₀.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    rw [← Matrix.l2_opNorm_toEuclideanCLM (A := E'),
      StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)) E'op]
    simpa only [mul_one] using opNorm_comp_three_le U₀.adjoint Λ U₀ hU₀_adj_le hΛnorm hU₀_le
  have hE_block : U.adjoint.comp ((blockDiagIdOp m M hmM Λ).comp U) =
      (joinLeftCLM m r).comp ((ContinuousLinearMap.id ℂ _).comp (splitLeftCLM m r)) +
        (joinRightCLM m r).comp (E'op.comp (splitRightCLM m r)) := by
    have hleft_split : (headProj m M hmM).comp U = splitLeftCLM m r := by
      ext x k; simp [U, k.2]
    have hright_split : (tailProj m M).comp U = U₀.comp (splitRightCLM m r) := by
      ext x j; simp [U, j.2.1]
    have h1 : U.adjoint.comp ((headEmbed m M hmM).comp ((headProj m M hmM).comp U)) =
        (joinLeftCLM m r).comp ((ContinuousLinearMap.id ℂ _).comp (splitLeftCLM m r)) := by
      rw [hleft_split]
      have hU_he : U.adjoint.comp (headEmbed m M hmM) = joinLeftCLM m r := by
        have hadj := congrArg ContinuousLinearMap.adjoint hleft_split
        simpa [ContinuousLinearMap.adjoint_comp, adjoint_headProj, splitLeftCLM_adjoint]
          using hadj
      rw [← ContinuousLinearMap.comp_assoc, hU_he]; ext x (i | j) <;> simp
    have h2 : U.adjoint.comp ((tailEmbed m M).comp (Λ.comp ((tailProj m M).comp U))) =
        (joinRightCLM m r).comp (E'op.comp (splitRightCLM m r)) := by
      rw [hright_split]
      have hU_te : U.adjoint.comp (tailEmbed m M) = (joinRightCLM m r).comp U₀.adjoint := by
        have hadj := congrArg ContinuousLinearMap.adjoint hright_split
        simpa [ContinuousLinearMap.adjoint_comp, adjoint_tailProj, splitRightCLM_adjoint,
          ContinuousLinearMap.comp_assoc] using hadj
      rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hU_te]
      simp [E'op, ContinuousLinearMap.comp_assoc]
    rw [blockDiagIdOp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, h1, h2]
  have hE_mat :
      (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin r) (𝕜 := ℂ)).symm
          (U.adjoint.comp ((blockDiagIdOp m M hmM Λ).comp U)) =
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E' := by
    rw [hE_block, toEuclideanCLM_symm_fromBlocks]
    have hid : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))) = 1 := by
      have h : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) 1 =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) := by ext x i; simp
      rw [← h, StarAlgEquiv.symm_apply_apply]
    rw [hid]
  refine ⟨r, U, z, E', hr, hU_adj_self, hU_le, hU_adj_le,
    fun i ↦ ⟨hz_lift i, rfl⟩, ?_, fun i ↦ ?_, hE'_herm, hE'_norm, hE_mat, ?_⟩
  · intro i k; simp [z, hU_adj_eq]
  · rw [← hz_lift i, hU_norm (z i)]
  · intro ε hclose
    let Δ : LpIdx M →L[ℂ] LpIdx M :=
      (n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) -
        blockDiagIdOp m M hmM Λ
    have hconj :
        U.adjoint.comp (Δ.comp U) =
          (n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (z i) (z i) -
            U.adjoint.comp ((blockDiagIdOp m M hmM Λ).comp U) := by
      have hrank : ∀ i : Fin n,
          U.adjoint.comp ((InnerProductSpace.rankOne ℂ (y i) (y i)).comp U) =
            InnerProductSpace.rankOne ℂ (z i) (z i) := fun i ↦ by
        ext1 w
        simp [z, InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
      simp only [Δ, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        sum_comp_clm, comp_sum_clm]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hrank i
    have hmat_eq :
        (n : ℂ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i) (star (z i)) -
            Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E' =
          (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin r) (𝕜 := ℂ)).symm
            (U.adjoint.comp (Δ.comp U)) := by
      rw [hconj, map_sub, hE_mat, map_smul, map_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← toEuclideanCLM_vecMulVec, StarAlgEquiv.symm_apply_apply]
    have hΔ : ‖Δ‖ ≤ ε := hclose
    have hε0 : 0 ≤ ε := (norm_nonneg Δ).trans hΔ
    have h1 : ‖Δ.comp U‖ ≤ ε :=
      (ContinuousLinearMap.opNorm_comp_le Δ U).trans
        ((mul_le_mul hΔ hU_le (norm_nonneg _) hε0).trans_eq (mul_one ε))
    have h2 : ‖U.adjoint.comp (Δ.comp U)‖ ≤ ε :=
      (ContinuousLinearMap.opNorm_comp_le U.adjoint (Δ.comp U)).trans
        ((mul_le_mul hU_adj_le h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul ε))
    exact norm_toEuclideanCLM_symm_le hmat_eq h2

end DimensionReduction

/-! ### 4. Identity Padding (`main.tex` L918--956) -/

section IdentityPadding

private lemma real_smul_toEuclideanCLM {d : Type*} [Fintype d] [DecidableEq d]
    (c : ℝ) (A : Matrix d d ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (c • A) = c • Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
  rw [real_smul_eq_coe_smul_clm, ← map_smul]; congr 1

private lemma abs_re_inner_toEuclideanCLM_le {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix d d ℂ) {C : ℝ} (hB : ‖B‖ ≤ C) (w : EuclideanSpace ℂ d) :
    |RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) B w, w⟫_ℂ| ≤ C * ‖w‖ ^ 2 := by
  have h1 : |RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) B w, w⟫_ℂ| ≤
      ‖⟪Matrix.toEuclideanCLM (𝕜 := ℂ) B w, w⟫_ℂ‖ := by simpa using Complex.abs_re_le_norm _
  have h2 : ‖⟪Matrix.toEuclideanCLM (𝕜 := ℂ) B w, w⟫_ℂ‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B w‖ * ‖w‖ := norm_inner_le_norm _ _
  have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B w‖ ≤ ‖B‖ * ‖w‖ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm w
  have h4 : ‖B‖ * ‖w‖ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  nlinarith [norm_nonneg w]

private lemma posSemidef_of_herm_re_inner {d : Type*} [Fintype d] [DecidableEq d]
    {B : Matrix d d ℂ} (hBh : B.IsHermitian)
    (hB : ∀ w : EuclideanSpace ℂ d, 0 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) B w, w⟫_ℂ) :
    B.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) B : EuclideanSpace ℂ d →ₗ[ℂ] _).IsPositive
  rw [ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.isPositive_iff_complex]
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) B) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, Matrix.adjoint_toEuclideanCLM, hBh.eq]
  exact fun w ↦
    ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa).coe_re_inner_apply_self w, hB w⟩

private lemma posSemidef_one_sub_of_herm_norm_le_one {r : ℕ} {E' : Matrix (Fin r) (Fin r) ℂ}
    (hEh : E'.IsHermitian) (hEn : ‖E'‖ ≤ 1) : (1 - E').PosSemidef := by
  refine posSemidef_of_herm_re_inner (Matrix.isHermitian_one.sub hEh) fun w ↦ ?_
  have hle := (abs_le.mp (abs_re_inner_toEuclideanCLM_le E' hEn w)).2
  rw [map_sub, map_one, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith

private lemma smul_one_le_and_le_smul_one_of_norm_sub_one_le {d : Type*} [Fintype d]
    [DecidableEq d] {A : Matrix d d ℂ} (hAh : A.IsHermitian) (hAn : ‖A - 1‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) • (1 : Matrix d d ℂ) ≤ A ∧ A ≤ (3 / 2 : ℝ) • (1 : Matrix d d ℂ) := by
  have hherm : ∀ c : ℝ, (c • (1 : Matrix d d ℂ)).IsHermitian := fun c ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.isHermitian_one.eq]; simp
  have hquad : ∀ (c : ℝ) (w : EuclideanSpace ℂ d),
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (c • (1 : Matrix d d ℂ)) w, w⟫_ℂ =
        c * ‖w‖ ^ 2 := fun c w ↦ by
    rw [real_smul_toEuclideanCLM, map_one, real_smul_eq_coe_smul_clm, smul_apply,
      one_apply_eq_self, inner_smul_left, Complex.conj_ofReal, ← Complex.real_smul,
      RCLike.smul_re, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h1quad : ∀ w : EuclideanSpace ℂ d,
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) w, w⟫_ℂ = ‖w‖ ^ 2 := fun w ↦ by
    simpa using hquad 1 w
  constructor
  · rw [Matrix.le_iff]
    refine posSemidef_of_herm_re_inner (hAh.sub (hherm (1 / 2))) fun w ↦ ?_
    have hbw := (abs_le.mp (abs_re_inner_toEuclideanCLM_le (A - 1) hAn w)).1
    rw [map_sub, sub_apply, inner_sub_left, map_sub, h1quad] at hbw
    rw [map_sub, sub_apply, inner_sub_left, map_sub, hquad]; linarith
  · rw [Matrix.le_iff]
    refine posSemidef_of_herm_re_inner ((hherm (3 / 2)).sub hAh) fun w ↦ ?_
    have hbw := (abs_le.mp (abs_re_inner_toEuclideanCLM_le (A - 1) hAn w)).2
    rw [map_sub, sub_apply, inner_sub_left, map_sub, h1quad] at hbw
    rw [map_sub, sub_apply, inner_sub_left, map_sub, hquad]; linarith

/-- **Identity padding (`main.tex` L918--956).** Given $z_0, \dots, z_{n-1} \in \mathbb{C}^{m+r}$
with $\|z_i\|_2^2 \le 2m$ and $\|(1/n)\sum z_i z_i^* - \mathrm{diag}(I_m, E')\|_{2\to 2} \le
1/2$ for Hermitian $E'$ with $\|E'\| \le 1$, appending finitely many padding vectors supported
strictly on the $r$-block yields $n + k_{\mathrm{pad}}$ vectors of squared norm $\le 2m$ whose
frame matrix satisfies $(n/2) I_{m+r} \le \sum_j z_j z_j^* \le (3n/2) I_{m+r}$. -/
theorem identityPadding {m n r : ℕ} (hm1 : 1 ≤ m) (hn : 0 < n)
    (z : Fin n → EuclideanSpace ℂ (Fin m ⊕ Fin r)) (hz : ∀ i : Fin n, ‖z i‖ ^ 2 ≤ 2 * (m : ℝ))
    (E' : Matrix (Fin r) (Fin r) ℂ) (hEh : E'.IsHermitian) (hEn : ‖E'‖ ≤ 1)
    (hclose : ‖(n : ℂ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i) (star (z i)) -
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E'‖ ≤ 1 / 2) :
    ∃ (k_pad : ℕ) (z_pad : Fin (n + k_pad) → EuclideanSpace ℂ (Fin m ⊕ Fin r)),
      (∀ i : Fin n, z_pad (finSumFinEquiv (Sum.inl i)) = z i) ∧
      (∀ (l : Fin k_pad) (k : Fin m), z_pad (finSumFinEquiv (Sum.inr l)) (Sum.inl k) = 0) ∧
      (∀ j : Fin (n + k_pad), ‖z_pad j‖ ^ 2 ≤ 2 * (m : ℝ)) ∧
      (((n : ℝ) / 2) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) ≤
        ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j))) ∧
      (∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j)) ≤
        (3 * (n : ℝ) / 2) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)) := by
  classical
  obtain ⟨s, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (posSemidef_one_sub_of_herm_norm_le_one hEh hEn)
  let t : Fin s → EuclideanSpace ℂ (Fin m ⊕ Fin r) := fun j ↦ WithLp.toLp 2 (Sum.elim 0 (u j))
  have ht_sum : ∑ j : Fin s, Matrix.vecMulVec (t j) (star (t j)) =
      1 - Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E' := by
    have hdiff : (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) -
        Matrix.fromBlocks 1 0 0 E' = Matrix.fromBlocks 0 0 0 (1 - E') := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [hdiff]; ext (i | i) (j | j) <;> simp [t, Matrix.sum_apply, Matrix.vecMulVec_apply, hu]
  let nj : Fin s → ℕ := fun j ↦
    if t j = 0 then 0 else Nat.ceil ((n : ℝ) / (2 * (m : ℝ)) * ‖t j‖ ^ 2)
  let padVec : Fin s → EuclideanSpace ℂ (Fin m ⊕ Fin r) := fun j ↦
    (Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ) • t j
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnj_pos : ∀ j : Fin s, t j ≠ 0 → 0 < nj j := fun j htj ↦ by
    dsimp [nj]; split_ifs with h
    · exact absurd h htj
    · rw [Nat.ceil_pos]; positivity [norm_pos_iff.mpr htj]
  have hpad_norm : ∀ j : Fin s, ‖padVec j‖ ^ 2 ≤ 2 * (m : ℝ) := fun j ↦ by
    by_cases htj : t j = 0
    · simp [padVec, htj]
    · have hnj_gt : (0 : ℝ) < nj j := by exact_mod_cast hnj_pos j htj
      have hceil : (n : ℝ) / (2 * (m : ℝ)) * ‖t j‖ ^ 2 ≤ (nj j : ℝ) := by
        simpa [nj, htj] using Nat.le_ceil ((n : ℝ) / (2 * (m : ℝ)) * ‖t j‖ ^ 2)
      have hnorm : ‖padVec j‖ = Real.sqrt ((n : ℝ) / (nj j : ℝ)) * ‖t j‖ := by
        simp [padVec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [hnorm, mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hnj_gt.le), div_mul_eq_mul_div,
        div_le_iff₀ hnj_gt]
      have h2 := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ 2 * (m : ℝ))
      have heq : (n : ℝ) / (2 * (m : ℝ)) * ‖t j‖ ^ 2 * (2 * (m : ℝ)) = (n : ℝ) * ‖t j‖ ^ 2 := by
        field_simp
      linarith
  have hpad_sum :
      (n : ℂ)⁻¹ • ∑ j : Fin s, (nj j : ℂ) •
          Matrix.vecMulVec (padVec j) (star (padVec j)) =
        ∑ j : Fin s, Matrix.vecMulVec (t j) (star (t j)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases htj : t j = 0
    · simp [padVec, nj, htj]
    · have hnj_gt : (0 : ℝ) < nj j := by exact_mod_cast hnj_pos j htj
      have hvec : Matrix.vecMulVec (padVec j) (star (padVec j)) =
          ((n : ℂ) / (nj j : ℂ)) • Matrix.vecMulVec (t j) (star (t j)) := by
        ext a b
        have hsq : (Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ) *
            star (Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ) = ((n : ℂ) / (nj j : ℂ)) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (div_nonneg hn_pos.le hnj_gt.le)]
          push_cast; rfl
        simp only [padVec, Matrix.vecMulVec_apply, Matrix.smul_apply, PiLp.smul_apply,
          Pi.star_apply, smul_eq_mul, star_mul']
        calc (Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ) * (t j).ofLp a *
              (star (Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ) * star ((t j).ofLp b))
            = ((Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ) *
                star (Real.sqrt ((n : ℝ) / (nj j : ℝ)) : ℂ)) *
              ((t j).ofLp a * star ((t j).ofLp b)) := by ring
          _ = ((n : ℂ) / (nj j : ℂ)) * ((t j).ofLp a * star ((t j).ofLp b)) := by rw [hsq]
      rw [hvec, smul_smul, smul_smul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hnj_ne : (nj j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hnj_pos j htj).ne'
      have hcancel : (n : ℂ)⁻¹ * (nj j : ℂ) * ((n : ℂ) / (nj j : ℂ)) = 1 := by
        field_simp [hn_ne, hnj_ne]
      rw [hcancel, one_smul]
  let PadIdx := Σ j : Fin s, Fin (nj j)
  let k_pad : ℕ := Fintype.card PadIdx
  let e_pad : PadIdx ≃ Fin k_pad := Fintype.equivFin PadIdx
  let tailVecs : Fin k_pad → EuclideanSpace ℂ (Fin m ⊕ Fin r) := fun l ↦ padVec (e_pad.symm l).1
  let z_pad : Fin (n + k_pad) → EuclideanSpace ℂ (Fin m ⊕ Fin r) :=
    Sum.elim z tailVecs ∘ finSumFinEquiv.symm
  refine ⟨k_pad, z_pad, fun i ↦ by simp [z_pad], fun l k ↦ by simp [z_pad, tailVecs, padVec, t],
    fun j ↦ ?_, ?_⟩
  · cases hj : finSumFinEquiv.symm j with
    | inl i => simpa [z_pad, hj] using hz i
    | inr l => simpa [z_pad, hj, tailVecs] using hpad_norm (e_pad.symm l).1
  · let A : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ :=
      (n : ℂ)⁻¹ • ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j))
    have hsum_split :
        ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j)) =
          (∑ i : Fin n, Matrix.vecMulVec (z i) (star (z i))) +
            ∑ j : Fin s, (nj j : ℂ) • Matrix.vecMulVec (padVec j) (star (padVec j)) := by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [z_pad]
      · have h2 :
            ∑ l : Fin k_pad,
                Matrix.vecMulVec (z_pad (finSumFinEquiv (Sum.inr l)))
                  (star (z_pad (finSumFinEquiv (Sum.inr l)))) =
              ∑ p : PadIdx, Matrix.vecMulVec (padVec p.1) (star (padVec p.1)) := by
          rw [← Equiv.sum_comp e_pad]
          exact Finset.sum_congr rfl fun p _ ↦ by simp [z_pad, tailVecs]
        rw [h2, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have hA_sub_one : A - 1 =
        (n : ℂ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i) (star (z i)) -
          Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E' := by
      have hA_eq : A = (n : ℂ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i) (star (z i)) +
          (1 - Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 E') := by
        dsimp [A]; rw [hsum_split, smul_add, hpad_sum, ht_sum]
      rw [hA_eq]; abel
    have hA_herm : A.IsHermitian := by
      ext a b
      simp [A, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
    have hlo_A := smul_one_le_and_le_smul_one_of_norm_sub_one_le hA_herm (hA_sub_one ▸ hclose)
    have hsum_eq : ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j)) =
        (n : ℝ) • A := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp [A]
      rw [show (n : ℝ) • ((n : ℂ)⁻¹ •
          ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j))) =
        (n : ℂ) • ((n : ℂ)⁻¹ •
          ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j))) by
          ext a b; simp [Complex.real_smul], smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
    rw [hsum_eq]
    constructor
    · rw [show ((n : ℝ) / 2) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) =
          (n : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)) by
          rw [smul_smul]; ring_nf, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hlo_A.1).smul hn_pos.le
    · rw [show (3 * (n : ℝ) / 2) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) =
          (n : ℝ) • ((3 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)) by
          rw [smul_smul]; ring_nf, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hlo_A.2).smul hn_pos.le

end IdentityPadding

/-! ### 5. Repaired Subsampling Propositions (`prop:subsampling`) -/

section SubsamplingProposition

private lemma le_of_smul_one_le_smul_one_matrix {d : Type*} [DecidableEq d] [Nonempty d]
    {a b : ℝ} (hab : a • (1 : Matrix d d ℂ) ≤ b • (1 : Matrix d d ℂ)) : a ≤ b := by
  have hpsd := Matrix.le_iff.mp hab
  rw [← sub_smul] at hpsd
  have hdiag := hpsd.diag_nonneg (i := Classical.arbitrary d)
  have hre : 0 ≤ RCLike.re (((b - a : ℝ) • (1 : Matrix d d ℂ))
      (Classical.arbitrary d) (Classical.arbitrary d)) := (Complex.nonneg_iff.mp hdiag).1
  change 0 ≤ RCLike.re ((b - a : ℝ) • ((1 : Matrix d d ℂ)
      (Classical.arbitrary d) (Classical.arbitrary d))) at hre
  rw [Matrix.one_apply_eq, RCLike.smul_re, RCLike.one_re, mul_one] at hre
  linarith

private lemma sum_rankOne_le_real_smul_id_of_isometry {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ →L[ℂ] H₂) (hU : ‖U‖ ≤ 1) (z : ι → H₁) (y : ι → H₂) (hyz : ∀ i, U (z i) = y i)
    (s : Finset ι) {C : ℝ} (hC : 0 ≤ C)
    (hle : (∑ i ∈ s, InnerProductSpace.rankOne ℂ (z i) (z i)) ≤
      C • ContinuousLinearMap.id ℂ H₁) :
    (∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
      C • ContinuousLinearMap.id ℂ H₂ := by
  have hrank : ∀ i ∈ s,
      U.comp ((InnerProductSpace.rankOne ℂ (z i) (z i)).comp U.adjoint) =
        InnerProductSpace.rankOne ℂ (y i) (y i) := fun i _ ↦ by
    ext w; simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_right, hyz i]
  have hsum_eq :
      ∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i) =
        U.comp ((∑ i ∈ s, InnerProductSpace.rankOne ℂ (z i) (z i)).comp U.adjoint) := by
    rw [sum_comp_clm, comp_sum_clm]
    exact Finset.sum_congr rfl fun i hi ↦ (hrank i hi).symm
  let D := C • ContinuousLinearMap.id ℂ H₁ - ∑ i ∈ s, InnerProductSpace.rankOne ℂ (z i) (z i)
  have hdiff_pos : D.IsPositive := ContinuousLinearMap.le_def.mp hle
  have hconj_pos : (U.comp (D.comp U.adjoint)).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun w ↦ ?_⟩
    · change ⟪U (D (U.adjoint u)), v⟫_ℂ = ⟪u, U (D (U.adjoint v))⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right (A := U),
        ← ContinuousLinearMap.adjoint_inner_left (A := U)]
      exact hdiff_pos.isSymmetric _ _
    · change 0 ≤ ⟪U (D (U.adjoint w)), w⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right (A := U)]
      exact hdiff_pos.inner_nonneg_left (U.adjoint w)
  have hUU_le : U.comp U.adjoint ≤ ContinuousLinearMap.id ℂ H₂ := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro w
    have hsym : (ContinuousLinearMap.id ℂ H₂ - U.comp U.adjoint).IsSymmetric := by
      rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, IsSelfAdjoint,
        ContinuousLinearMap.star_eq_adjoint, map_sub, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    refine ⟨hsym.coe_re_inner_apply_self w, ?_⟩
    have hUadj : ‖U.adjoint w‖ ≤ ‖w‖ := by
      have h1 := U.adjoint.le_opNorm w
      rw [ContinuousLinearMap.adjoint.norm_map] at h1
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg w) hU)
    have hnorm : ‖U.adjoint w‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hUadj 2
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
      map_sub, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      ← ContinuousLinearMap.adjoint_inner_right U (U.adjoint w) w,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    linarith
  have hle_UU : ∑ i ∈ s, InnerProductSpace.rankOne ℂ (y i) (y i) ≤ C • (U.comp U.adjoint) := by
    rw [ContinuousLinearMap.le_def, hsum_eq]
    have hcomp_eq : C • (U.comp U.adjoint) -
        U.comp ((∑ i ∈ s, InnerProductSpace.rankOne ℂ (z i) (z i)).comp U.adjoint) =
        U.comp (D.comp U.adjoint) := by
      ext w; simp [D, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ← Complex.coe_smul]
    rwa [hcomp_eq]
  exact hle_UU.trans (real_smul_le_real_smul_clm hC hUU_le)

/-- **Repaired infinite-vector subsampling (`main.tex`, , L846--869)
on $\ell^2(\mathbb{I})$ for general index bound $M : \mathbb{N} \cup \{\infty\}$.** Under
$1 \le m \le M$, the repaired sample-size condition $400 m < n$, $\|y_i\|_2^2 \le 2m$, and
$\|(1/n)\sum_{i<n} y_i y_i^* - \mathrm{diag}(I_m, \Lambda)\|_{2\to 2} \le 1/2$ with
self-adjoint $\Lambda$ ($\|\Lambda\| \le 1$), there exists $J \subseteq \{0, \dots, n-1\}$ with
$|J| \le 43200 m$, $(\sum_{i \in J} y_i y_i^*)_{<m} \ge 50 m I_m$, and
$\sum_{i \in J} y_i y_i^* \le 21600 m I$. -/
theorem prop_subsampling_idx {M : ℕ∞} {m n : ℕ} (hm1 : 1 ≤ m) (hmM : (m : ℕ∞) ≤ M)
    (hmn : 400 * m < n)
    (y : Fin n → lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2)
    (hy : ∀ i : Fin n, ‖y i‖ ^ 2 ≤ 2 * (m : ℝ))
    (Λ : lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ ℂ) 2)
    (hΛsa : IsSelfAdjoint Λ) (hΛnorm : ‖Λ‖ ≤ 1)
    (hclose : ‖(n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) -
        blockDiagIdOp m M hmM Λ‖ ≤ 1 / 2) :
    ∃ J : Finset (Fin n),
      J.card ≤ 43200 * m ∧
      (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
        submatrixLt m M hmM (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ∧
      (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
        (21600 * (m : ℝ)) •
          ContinuousLinearMap.id ℂ (lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2) ∧
      ‖∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)‖ ≤ 21600 * (m : ℝ) := by
  classical
  have hn_pos : 0 < n := by omega
  obtain ⟨r, U, z, E', _, _, hU_le, _, hz_lift, hz_head, hz_norm, hE'_herm, hE'_norm,
      _, hE_close⟩ := finiteDimSubspaceReduction hmM y Λ hΛsa hΛnorm
  have hz_bd : ∀ i : Fin n, ‖z i‖ ^ 2 ≤ 2 * (m : ℝ) := fun i ↦ by rw [hz_norm i]; exact hy i
  obtain ⟨k_pad, z_pad, hpad_inl, hpad_inr, hpad_bd, hpad_low, hpad_up⟩ :=
    identityPadding hm1 hn_pos z hz_bd E' hE'_herm hE'_norm (hE_close hclose)
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hδ : (0 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast Nat.mul_pos (by norm_num) hm1
  have hδα : 100 * (2 * (m : ℝ)) < (n : ℝ) / 2 := by
    have hmn' : ((400 * m : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    push_cast at hmn'; linarith
  obtain ⟨t, Js, hpw, hunion, hJs⟩ :=
    lemma_subsample z_pad ((n : ℝ) / 2) (3 * (n : ℝ) / 2) (2 * (m : ℝ))
      hδ hδα hpad_low hpad_up hpad_bd
  have hconst_low : 25 * (2 * (m : ℝ)) = 50 * (m : ℝ) := by ring
  have hconst_up : 3600 * ((3 * (n : ℝ) / 2) / ((n : ℝ) / 2)) * (2 * (m : ℝ)) =
      21600 * (m : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    field_simp [hn_ne]; norm_num
  have hJs' : ∀ s : Fin t,
      (50 * (m : ℝ)) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) ≤
          ∑ j ∈ Js s, Matrix.vecMulVec (z_pad j) (star (z_pad j)) ∧
        ∑ j ∈ Js s, Matrix.vecMulVec (z_pad j) (star (z_pad j)) ≤
          (21600 * (m : ℝ)) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) := fun s ↦ by
    simpa only [hconst_low, hconst_up] using hJs s
  have ht_pos : 0 < t := by
    by_contra ht0
    have htz : t = 0 := Nat.eq_zero_of_not_pos ht0
    subst htz
    have h0 : (Finset.univ : Finset (Fin (n + k_pad))) = ∅ := by rw [← hunion]; simp
    have hmem : (finSumFinEquiv (Sum.inl ⟨0, hn_pos⟩) : Fin (n + k_pad)) ∈
        (Finset.univ : Finset (Fin (n + k_pad))) := Finset.mem_univ _
    rw [h0] at hmem; exact Finset.notMem_empty _ hmem
  let J_of : Fin t → Finset (Fin n) := fun s ↦
    Finset.univ.filter (fun i : Fin n ↦ finSumFinEquiv (Sum.inl i) ∈ Js s)
  have hJ_pw : Pairwise (Function.onFun Disjoint J_of) := by
    intro a b hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i hia hib
    simp only [J_of, Finset.mem_filter, Finset.mem_univ, true_and] at hia hib
    exact Finset.disjoint_left.mp (hpw hab) hia hib
  have hJ_union : Finset.univ.biUnion J_of = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true, J_of]
    have hi : finSumFinEquiv (Sum.inl i) ∈ Finset.univ.biUnion Js := by
      rw [hunion]; exact Finset.mem_univ _
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hi
  have hcard_sum : ∑ s : Fin t, (J_of s).card = n := by
    have h1 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin t))) (t := J_of)
      fun a _ b _ hab ↦ hJ_pw hab
    rw [hJ_union, Finset.card_univ, Fintype.card_fin] at h1; exact h1.symm
  have hJ_le_t : n ≤ t * (43200 * m) := by
    have hsum_mat : ((n : ℝ) / 2) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) ≤
        ((t : ℝ) * (21600 * (m : ℝ))) •
          (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) := by
      have heq_sum : ∑ j : Fin (n + k_pad), Matrix.vecMulVec (z_pad j) (star (z_pad j)) =
          ∑ s : Fin t, ∑ j ∈ Js s, Matrix.vecMulVec (z_pad j) (star (z_pad j)) := by
        conv_lhs => rw [← hunion, Finset.sum_biUnion (fun a _ b _ hab ↦ hpw hab)]
      have hup_sum : ∑ s : Fin t, ∑ j ∈ Js s, Matrix.vecMulVec (z_pad j) (star (z_pad j)) ≤
          ∑ _s : Fin t, (21600 * (m : ℝ)) •
            (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) :=
        Finset.sum_le_sum fun s _ ↦ (hJs' s).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul] at hup_sum
      exact hpad_low.trans (heq_sum ▸ hup_sum)
    have hle_real := le_of_smul_one_le_smul_one_matrix hsum_mat
    have hnat : ((n : ℕ) : ℝ) ≤ ((t * (43200 * m) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hnat
  have hex_s₀ : ∃ s₀ : Fin t, (J_of s₀).card ≤ 43200 * m := by
    by_contra hnone; push Not at hnone
    have hgt : ∑ _s : Fin t, (43200 * m + 1) ≤ ∑ s : Fin t, (J_of s).card :=
      Finset.sum_le_sum fun s _ ↦ hnone s
    rw [hcard_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt
    nlinarith
  obtain ⟨s₀, hs₀⟩ := hex_s₀
  let J : Finset (Fin n) := J_of s₀
  let L_J : Finset (Fin (n + k_pad)) := J.image (fun i ↦ finSumFinEquiv (Sum.inl i))
  have hL_sub : L_J ⊆ Js s₀ := by
    intro j hj; rw [Finset.mem_image] at hj; obtain ⟨i, hi, rfl⟩ := hj
    exact (Finset.mem_filter.mp hi).2
  have hlow_head :
      (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
        submatrixLt m M hmM (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) := by
    have hsub_rhs :
        (∑ j ∈ Js s₀, Matrix.vecMulVec (z_pad j) (star (z_pad j))).submatrix Sum.inl Sum.inl =
          submatrixLt m M hmM (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) := by
      rw [← Finset.sum_sdiff hL_sub]
      have hsdiff_zero :
          (∑ j ∈ Js s₀ \ L_J, Matrix.vecMulVec (z_pad j) (star (z_pad j))).submatrix
              Sum.inl Sum.inl = 0 := by
        ext a b; simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_not : j ∉ L_J := (Finset.mem_sdiff.mp hj).2
        cases hjj : finSumFinEquiv.symm j with
        | inl i =>
          exfalso
          have hj_eq : finSumFinEquiv (Sum.inl i) = j :=
            ((Equiv.symm_apply_eq finSumFinEquiv).mp hjj).symm
          have hi_in : finSumFinEquiv (Sum.inl i) ∈ Js s₀ := hj_eq ▸ (Finset.mem_sdiff.mp hj).1
          exact hj_not (hj_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_in⟩))
        | inr l =>
          have hj_eq : finSumFinEquiv (Sum.inr l) = j :=
            ((Equiv.symm_apply_eq finSumFinEquiv).mp hjj).symm
          rw [← hj_eq, Matrix.vecMulVec_apply, hpad_inr l a]; simp
      have hL_eq :
          (∑ j ∈ L_J, Matrix.vecMulVec (z_pad j) (star (z_pad j))).submatrix Sum.inl Sum.inl =
            submatrixLt m M hmM (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)),
          submatrixLt_sum]
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.sum_apply, submatrixLt_rankOne]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change z_pad (finSumFinEquiv (Sum.inl i)) (Sum.inl a) *
            star (z_pad (finSumFinEquiv (Sum.inl i)) (Sum.inl b)) =
          headProj m M hmM (y i) a * star (headProj m M hmM (y i) b)
        rw [hpad_inl i, hz_head i a, hz_head i b]; rfl
      ext a b
      have h0 := congr_fun (congr_fun hsdiff_zero a) b
      have h1 := congr_fun (congr_fun hL_eq a) b
      simp at h0 h1; simp [Matrix.submatrix_apply, h0, h1]
    have hsub_mat : ((50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ)) ≤
        (∑ j ∈ Js s₀, Matrix.vecMulVec (z_pad j) (star (z_pad j))).submatrix Sum.inl Sum.inl := by
      rw [Matrix.le_iff]
      have h1 : (((∑ j ∈ Js s₀, Matrix.vecMulVec (z_pad j) (star (z_pad j))) -
          (50 * (m : ℝ)) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)).submatrix
            Sum.inl Sum.inl).PosSemidef :=
        (Matrix.le_iff.mp (hJs' s₀).1).submatrix Sum.inl
      have h2 : (((∑ j ∈ Js s₀, Matrix.vecMulVec (z_pad j) (star (z_pad j))) -
          (50 * (m : ℝ)) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)).submatrix
            Sum.inl Sum.inl) =
          (∑ j ∈ Js s₀, Matrix.vecMulVec (z_pad j) (star (z_pad j))).submatrix Sum.inl Sum.inl -
            (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rwa [h2] at h1
    rwa [hsub_rhs] at hsub_mat
  have hup_z :
      (∑ i ∈ J, InnerProductSpace.rankOne ℂ (z i) (z i)) ≤
        (21600 * (m : ℝ)) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin r)) := by
    have hL_le :
        ∑ j ∈ L_J, Matrix.vecMulVec (z_pad j) (star (z_pad j)) ≤
          ∑ j ∈ Js s₀, Matrix.vecMulVec (z_pad j) (star (z_pad j)) := by
      rw [← Finset.sum_sdiff hL_sub, Matrix.le_iff, add_sub_cancel_right]
      refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
      have h0 : (0 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) ≤
          Matrix.vecMulVec (z_pad j) (star (z_pad j)) := by
        rw [← toEuclideanCLM_le_iff, map_zero, toEuclideanCLM_vecMulVec]
        exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (InnerProductSpace.isPositive_rankOne_self (z_pad j))
      simpa using Matrix.le_iff.mp h0
    have hmat_z :
        ∑ i ∈ J, Matrix.vecMulVec (z i) (star (z i)) ≤
          (21600 * (m : ℝ)) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) := by
      have hL_img : ∑ j ∈ L_J, Matrix.vecMulVec (z_pad j) (star (z_pad j)) =
          ∑ i ∈ J, Matrix.vecMulVec (z i) (star (z i)) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h))]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hpad_inl i]
      exact hL_img ▸ hL_le.trans (hJs' s₀).2
    have hclm_z := toEuclideanCLM_le_iff.mpr hmat_z
    rw [map_sum, real_smul_toEuclideanCLM, map_one] at hclm_z
    change _ ≤ (21600 * (m : ℝ)) • ContinuousLinearMap.id ℂ _ at hclm_z
    simpa only [toEuclideanCLM_vecMulVec] using hclm_z
  have hup_y :
      (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
        (21600 * (m : ℝ)) •
          ContinuousLinearMap.id ℂ (lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2) :=
    sum_rankOne_le_real_smul_id_of_isometry U hU_le z y (fun i ↦ (hz_lift i).1) J
      (by positivity) hup_z
  have hnorm_y : ‖∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)‖ ≤ 21600 * (m : ℝ) := by
    have hpos : 0 ≤ ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i) :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_sum J fun i _ ↦
          InnerProductSpace.isPositive_rankOne_self (y i))
    exact norm_le_of_nonneg_of_le_smul_id (by positivity) hpos hup_y
  exact ⟨J, hs₀, hlow_head, hup_y, hnorm_y⟩

/-- Block-operator convenience form of `prop_subsampling_idx` for any self-adjoint contraction
`E` fixing all coordinates `< m`. -/
theorem prop_subsampling_idx_of_block {M : ℕ∞} {m n : ℕ} (hm1 : 1 ≤ m) (hmM : (m : ℕ∞) ≤ M)
    (hmn : 400 * m < n)
    (y : Fin n → lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2)
    (hy : ∀ i : Fin n, ‖y i‖ ^ 2 ≤ 2 * (m : ℝ))
    (E : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2)
    (hEsa : IsSelfAdjoint E) (hEnorm : ‖E‖ ≤ 1)
    (hElt : ∀ u : lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2,
      ∀ k : {k : ℕ // (k : ℕ∞) < M}, k.1 < m → E u k = u k)
    (hclose : ‖(n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) - E‖ ≤ 1 / 2) :
    ∃ J : Finset (Fin n),
      J.card ≤ 43200 * m ∧
      (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
        submatrixLt m M hmM (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ∧
      (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
        (21600 * (m : ℝ)) •
          ContinuousLinearMap.id ℂ (lp (fun _ : {k : ℕ // (k : ℕ∞) < M} ↦ ℂ) 2) ∧
      ‖∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)‖ ≤ 21600 * (m : ℝ) := by
  let Λ := (tailProj m M).comp (E.comp (tailEmbed m M))
  have hE_eq : E = blockDiagIdOp m M hmM Λ :=
    eq_blockDiagIdOp_of_isSelfAdjoint_of_apply_lt hmM hEsa hElt
  have hΛsa : IsSelfAdjoint Λ := (isSelfAdjoint_blockDiagIdOp m M hmM).mp (hE_eq ▸ hEsa)
  have hΛnorm : ‖Λ‖ ≤ 1 := by
    have hte : ‖tailEmbed m M‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul, norm_tailEmbed]
    simpa only [mul_one] using opNorm_comp_three_le (tailProj m M) E (tailEmbed m M)
      (norm_tailProj_le m M) hEnorm hte
  exact prop_subsampling_idx hm1 hmM hmn y hy Λ hΛsa hΛnorm (hE_eq ▸ hclose)

private lemma lpNatEquivTop_conj_sum {ι : Type*} (s : Finset ι) (f : ι → LpNat →L[ℂ] LpNat) :
    lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((∑ i ∈ s, f i).comp lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      ∑ i ∈ s, lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((f i).comp lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext1 w; simp [sum_apply]

private lemma submatrixLtNat_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → LpNat →L[ℂ] LpNat) :
    submatrixLtNat m (∑ i ∈ s, f i) = ∑ i ∈ s, submatrixLtNat m (f i) := by
  rw [submatrixLtNat_def, lpNatEquivTop_conj_sum, submatrixLt_sum]
  rfl

private lemma matrix_real_smul_le {d : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix d d ℂ} (h : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

private lemma matrix_le_congr {d : Type*} {A₁ A₂ B₁ B₂ : Matrix d d ℂ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (h : A₂ ≤ B₂) : A₁ ≤ B₁ :=
  hA ▸ hB ▸ h

private lemma clm_inv_smul_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (hm : 0 < (m : ℝ)) {A : E →L[ℂ] E} {C : ℝ}
    (hA : A ≤ (C * (m : ℝ)) • ContinuousLinearMap.id ℂ E) :
    (m : ℂ)⁻¹ • A ≤ C • ContinuousLinearMap.id ℂ E := by
  have hscaled := real_smul_le_real_smul_clm (inv_nonneg.mpr hm.le) hA
  rw [real_smul_eq_coe_smul_clm (m : ℝ)⁻¹] at hscaled
  have hcoe : Complex.ofReal (m : ℝ)⁻¹ = (m : ℂ)⁻¹ := by simp
  rw [hcoe] at hscaled
  refine hscaled.trans_eq ?_
  ext1 w
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  congr 1
  field_simp [hm.ne']

/-- **Repaired infinite-vector subsampling on $\ell^2(\mathbb{N}_0)$ (`main.tex`,
, L846--869).** Under the repaired hypotheses `1 ≤ m` and
`400 * m < n`, there exist universal constants $c_1 \le 43200$, $c_2 \ge 50$, and
$c_3 \le 21600$ and a subset $J \subseteq \{0, \dots, n-1\}$ with $|J| \le c_1 m$,
$(m^{-1} \sum_{i \in J} y_i y_i^*)_{< m} \ge c_2 I_m$, and
$m^{-1} \sum_{i \in J} y_i y_i^* \le c_3 I$. -/
theorem prop_subsampling :
    ∃ c₁ c₂ c₃ : ℝ, c₁ ≤ 43200 ∧ 50 ≤ c₂ ∧ c₃ ≤ 21600 ∧
      ∀ (n m : ℕ), 1 ≤ m → 400 * m < n →
        ∀ (y : Fin n → lp (fun _ : ℕ ↦ ℂ) 2)
          (Λ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ i : Fin n, ‖y i‖ ^ 2 ≤ 2 * (m : ℝ)) →
          IsSelfAdjoint Λ →
          ‖Λ‖ ≤ 1 →
          ‖(n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) -
              blockDiagIdOpNat m Λ‖ ≤ 1 / 2 →
          ∃ J : Finset (Fin n),
            (J.card : ℝ) ≤ c₁ * (m : ℝ) ∧
            c₂ • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
              submatrixLtNat m
                ((m : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ∧
            (m : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i) ≤
              c₃ • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine ⟨43200, 50, 21600, le_rfl, le_rfl, le_rfl, ?_⟩
  intro n m hm1 hmn y Λ hy hΛsa hΛnorm hclose
  let yTop : Fin n → LpIdx ⊤ := fun i ↦ lpNatEquivTop (y i)
  have hyTop : ∀ i : Fin n, ‖yTop i‖ ^ 2 ≤ 2 * (m : ℝ) := fun i ↦ by
    simpa [yTop, lpNatEquivTop.norm_map] using hy i
  have hΦₜ : ‖(lpNatEquivTail m).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hΨₜ : ‖(lpNatEquivTail m).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  let Λ' : LpTail m ⊤ →L[ℂ] LpTail m ⊤ :=
    (lpNatEquivTail m).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Λ.comp (lpNatEquivTail m).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hΛ'sa : IsSelfAdjoint Λ' := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    have hadj_tail :
        ((lpNatEquivTail m).toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
          (lpNatEquivTail m).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
      (lpNatEquivTail m).adjoint_eq_symm
    have hadj_symm :
        ((lpNatEquivTail m).symm.toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
          (lpNatEquivTail m).toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [← hadj_tail, ContinuousLinearMap.adjoint_adjoint]
    simp only [Λ', ContinuousLinearMap.adjoint_comp, hadj_tail, hadj_symm, hΛsa.adjoint_eq,
      ContinuousLinearMap.comp_assoc]
  have hΛ'norm : ‖Λ'‖ ≤ 1 := by
    simpa only [mul_one] using opNorm_comp_three_le _ Λ _ hΦₜ hΛnorm hΨₜ
  have hΦ_norm : ‖lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hΨ_norm : ‖lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hΦ_rank : ∀ u : LpNat,
      lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((InnerProductSpace.rankOne ℂ u u).comp
          lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        InnerProductSpace.rankOne ℂ (lpNatEquivTop u) (lpNatEquivTop u) := fun u ↦ by
    have hinner (x : LpIdx ⊤) :
        ⟪u, lpNatEquivTop.symm x⟫_ℂ = ⟪lpNatEquivTop u, x⟫_ℂ := by
      simpa using (lpNatEquivTop.inner_map_map u (lpNatEquivTop.symm x)).symm
    ext1 w
    change lpNatEquivTop (InnerProductSpace.rankOne ℂ u u (lpNatEquivTop.symm w)) =
      InnerProductSpace.rankOne ℂ (lpNatEquivTop u) (lpNatEquivTop u) w
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, hinner w]
  have hblock_conj :
      lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((blockDiagIdOpNat m Λ).comp
          lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        blockDiagIdOp m ⊤ le_top Λ' := by
    ext w k; simp [blockDiagIdOpNat_def, Λ']
  have hcloseTop :
      ‖(n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (yTop i) (yTop i) -
          blockDiagIdOp m ⊤ le_top Λ'‖ ≤ 1 / 2 := by
    let Δ : LpNat →L[ℂ] LpNat :=
      (n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) -
        blockDiagIdOpNat m Λ
    have heq :
        (n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (yTop i) (yTop i) -
            blockDiagIdOp m ⊤ le_top Λ' =
          lpNatEquivTop.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (Δ.comp lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      dsimp only [Δ]
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        lpNatEquivTop_conj_sum, hblock_conj]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (hΦ_rank (y i)).symm
    rw [heq]
    have hΔ : ‖Δ‖ ≤ 1 / 2 := hclose
    have h1 : ‖Δ.comp lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 / 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hΔ hΨ_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hΦ_norm h1 (norm_nonneg _) zero_le_one).trans_eq (by ring))
  obtain ⟨J, hJ_card, hJ_low, hJ_up, _⟩ :=
    prop_subsampling_idx hm1 le_top hmn yTop hyTop Λ' hΛ'sa hΛ'norm hcloseTop
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  refine ⟨J, by exact_mod_cast hJ_card, ?_, ?_⟩
  · have h1 :
        submatrixLtNat m ((m : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) =
          (m : ℝ)⁻¹ • submatrixLtNat m (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) := by
      rw [submatrixLtNat_smul]
      ext a b; rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; rfl
    have h2 :
        submatrixLtNat m (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) =
          submatrixLt m ⊤ le_top (∑ i ∈ J, InnerProductSpace.rankOne ℂ (yTop i) (yTop i)) := by
      rw [submatrixLtNat_sum, submatrixLt_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [submatrixLtNat_def, hΦ_rank (y i)]
    have hgoal_eq :
        submatrixLtNat m ((m : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) =
          (m : ℝ)⁻¹ • submatrixLt m ⊤ le_top
            (∑ i ∈ J, InnerProductSpace.rankOne ℂ (yTop i) (yTop i)) :=
      h1.trans (congrArg ((m : ℝ)⁻¹ • ·) h2)
    have hc50 : (50 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
        (m : ℝ)⁻¹ • ((50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
      rw [smul_smul]; congr 1; field_simp [hm_ne]
    exact matrix_le_congr hc50 hgoal_eq (matrix_real_smul_le (inv_nonneg.mpr hm_pos.le) hJ_low)
  · have hsum_y_le :
        (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ≤
          (21600 * (m : ℝ)) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      sum_rankOne_le_real_smul_id_of_isometry
        lpNatEquivTop.symm.toContinuousLinearEquiv.toContinuousLinearMap hΨ_norm yTop y
        (fun i ↦ lpNatEquivTop.symm_apply_apply (y i)) J (by positivity) hJ_up
    exact clm_inv_smul_sum_le hm_pos hsum_y_le

end SubsamplingProposition

/-! ### 6. Counterexample to Unguarded Literal `prop:subsampling` (`main.tex` L846--869) -/

section Counterexample

/-- **Counterexample to unguarded literal `prop:subsampling` (`main.tex` L846--869).** Without
an initial-sample lower bound such as `400 * m < n`, taking $n = 1$, $m = 1$, $y_0 = e_0$, and
$\Lambda = 0$ satisfies every literal hypothesis of  with zero
approximation discrepancy, yet $(1^{-1} \sum_{i \in J} y_i y_i^*)_{< 1} \le 1 < 50 \le c_2$
for every subset $J \subseteq \{0\}$. -/
theorem not_prop_subsampling_without_fourHundred_mul_lt :
    ¬ (∃ c₁ c₂ c₃ : ℝ, c₁ ≤ 43200 ∧ 50 ≤ c₂ ∧ c₃ ≤ 21600 ∧
      ∀ (n m : ℕ), 1 ≤ m → 1 ≤ n →
        ∀ (y : Fin n → lp (fun _ : ℕ ↦ ℂ) 2)
          (Λ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ i : Fin n, ‖y i‖ ^ 2 ≤ 2 * (m : ℝ)) →
          IsSelfAdjoint Λ →
          ‖Λ‖ ≤ 1 →
          ‖(n : ℂ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i) -
              blockDiagIdOpNat m Λ‖ ≤ 1 / 2 →
          ∃ J : Finset (Fin n),
            (J.card : ℝ) ≤ c₁ * (m : ℝ) ∧
            c₂ • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
              submatrixLtNat m
                ((m : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) ∧
            (m : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i) ≤
              c₃ • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rintro ⟨c₁, c₂, c₃, _, hc₂, _, hprop⟩
  let e₀ : LpNat := lp.single 2 0 (1 : ℂ)
  let y : Fin 1 → LpNat := fun _ ↦ e₀
  have hy : ∀ i : Fin 1, ‖y i‖ ^ 2 ≤ 2 * ((1 : ℕ) : ℝ) := fun i ↦ by
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [show y i = e₀ from rfl, he₀]; norm_num
  have hclose : ‖((1 : ℕ) : ℂ)⁻¹ • ∑ i : Fin 1, InnerProductSpace.rankOne ℂ (y i) (y i) -
      blockDiagIdOpNat 1 (0 : LpNat →L[ℂ] LpNat)‖ ≤ 1 / 2 := by
    have heq : ((1 : ℕ) : ℂ)⁻¹ • ∑ i : Fin 1, InnerProductSpace.rankOne ℂ (y i) (y i) -
        blockDiagIdOpNat 1 (0 : LpNat →L[ℂ] LpNat) = 0 := by
      ext u k
      simp only [sub_apply, Fin.sum_univ_one, zero_apply, lp.coeFn_zero, Pi.zero_apply,
        Nat.cast_one, inv_one, one_smul, lp.coeFn_sub, Pi.sub_apply,
        InnerProductSpace.rankOne_apply, y, e₀, lp.inner_single_left, RCLike.inner_apply, map_one,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
      rcases k with _ | k
      · rw [blockDiagIdOpNat_apply_of_lt 1 0 u Nat.zero_lt_one]; simp
      · rw [blockDiagIdOpNat_apply_of_le 1 0 u (Nat.succ_le_succ (Nat.zero_le k))]; simp
    rw [heq, norm_zero]; norm_num
  obtain ⟨J, _, hlow, _⟩ := hprop 1 1 le_rfl le_rfl y 0 hy
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp)
    (by norm_num) hclose
  have hpsd := Matrix.le_iff.mp hlow
  have hdiag := hpsd.diag_nonneg (i := (0 : Fin 1))
  have hre : 0 ≤ RCLike.re ((submatrixLtNat 1
      (((1 : ℕ) : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) -
      c₂ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0) := (Complex.nonneg_iff.mp hdiag).1
  have hentry : submatrixLtNat 1
      (((1 : ℕ) : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) 0 0 =
      (J.card : ℂ) := by
    rw [submatrixLtNat_smul, Matrix.smul_apply, Nat.cast_one, inv_one, one_smul,
      submatrixLtNat_apply]
    have hconst : (∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) =
        ∑ _i ∈ J, InnerProductSpace.rankOne ℂ e₀ e₀ := rfl
    rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [e₀, InnerProductSpace.rankOne_apply]
  have hval : RCLike.re (submatrixLtNat 1
      (((1 : ℕ) : ℂ)⁻¹ • ∑ i ∈ J, InnerProductSpace.rankOne ℂ (y i) (y i)) 0 0) ≤ 1 := by
    rw [hentry]; change (J.card : ℂ).re ≤ 1
    have hcard : J.card ≤ 1 := by simpa using Finset.card_le_univ J
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  have hc₂_sub : RCLike.re ((c₂ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0) = c₂ := by
    simp [Complex.real_smul]
  rw [Matrix.sub_apply, map_sub, hc₂_sub] at hre
  linarith

end Counterexample

end Papers.arxiv_2204_12621

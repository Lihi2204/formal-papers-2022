module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farazmand, Arvind K. Saibaba,
   "Tensor-based flow reconstruction from optimally located sensor measurements",
   arXiv:2208.09875 (v2), https://arxiv.org/abs/2208.09875, DOI:
   https://doi.org/10.1017/jfm.2023.269. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Tensor Preliminaries, Operator Norms, and Snapshot HOSVD Tail Bounds

Foundational tensor operations (`modeProd_modeProd_same_eq`, `modeProd_modeProd_comm_eq`),
weighted-to-Euclidean norm bridges (`qNorm_one_eq_norm_toLp`, `spectralNorm_eq_l2OpNorm`),
Kronecker spectral norm multiplicativity, and spatial-mode HOSVD tail bounds for
`arXiv:2208.09875v2` (Section 2.1, Section 2.3, and Appendix A).
-/

public section

namespace Papers.arxiv_2208_09875

open Matrix
open scoped Kronecker

/-! ### 1. Section 2.1 tensor operations, multirank, and unfolding identities -/

section TensorOps

/-- The multirank `(rank G_{(0)}, …, rank G_{(d-1)})` of an order-`d` tensor `G`. -/
noncomputable def multirank {d : ℕ} {N : Fin d → ℕ}
    (G : ((k : Fin d) → Fin (N k)) → ℝ) : Fin d → ℕ :=
  fun n ↦ (Matrix.modeUnfold n G).rank

/-- Definitional unfolding of `multirank`. -/
theorem multirank_def {d : ℕ} {N : Fin d → ℕ}
    (G : ((k : Fin d) → Fin (N k)) → ℝ) :
    multirank G = fun n ↦ (Matrix.modeUnfold n G).rank := by rfl

/-- Entrywise evaluation of `multirank`. -/
@[simp] theorem multirank_apply {d : ℕ} {N : Fin d → ℕ}
    (G : ((k : Fin d) → Fin (N k)) → ℝ) (n : Fin d) :
    multirank G n = (Matrix.modeUnfold n G).rank := by rfl

/-- Same-mode unfolding of a single mode-`k` product: `(G ×_k M)_{(k)} = M G_{(k)}` up to row
reindexing along `Function.update_self`. -/
theorem modeUnfold_modeProd_same {d : ℕ} {N : Fin d → ℕ} (k : Fin d) {R : ℕ}
    (M : Matrix (Fin R) (Fin (N k)) ℝ) (G : ((j : Fin d) → Fin (N j)) → ℝ) :
    (Matrix.modeUnfold k (Matrix.modeProd k M G)).submatrix
        (Fin.cast (Function.update_self k R N).symm)
        (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 R N).symm (rest j)) =
      M * Matrix.modeUnfold k G := by
  ext i rest
  rw [Matrix.submatrix_apply, Matrix.modeUnfold_apply, Matrix.modeProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [↓reduceDIte, Fin.cast_cast, Fin.cast_refl, id_eq, Matrix.modeUnfold_apply]
  congr 1
  refine congrArg G (funext fun j ↦ ?_)
  by_cases hj : j = k
  · subst hj; simp
  · simp [Matrix.updateModeIndex_ne hj, hj]

/-- Same-mode composition of `Matrix.modeProd`: `(G ×_k A) ×_k B = G ×_k (B * A)`. -/
theorem modeProd_modeProd_same_eq {d : ℕ} {N : Fin d → ℕ} (k : Fin d) {R₁ R₂ : ℕ}
    (A : Matrix (Fin R₁) (Fin (N k)) ℝ) (B : Matrix (Fin R₂) (Fin R₁) ℝ)
    (G : ((j : Fin d) → Fin (N j)) → ℝ) :
    Matrix.castDimTensor (Function.update_idem R₁ R₂ N)
        (Matrix.modeProd k (B.submatrix id (Fin.cast (Function.update_self k R₁ N)))
          (Matrix.modeProd k A G)) =
      Matrix.modeProd k (B * A) G :=
  Matrix.modeProd_modeProd_same k A B G

/-- Distinct-mode commutativity of `Matrix.modeProd` for `k₁ ≠ k₂`. -/
theorem modeProd_modeProd_comm_eq {d : ℕ} {N : Fin d → ℕ} {k₁ k₂ : Fin d} (hk : k₁ ≠ k₂)
    {R₁ R₂ : ℕ} (A : Matrix (Fin R₁) (Fin (N k₁)) ℝ)
    (B : Matrix (Fin R₂) (Fin (N k₂)) ℝ) (G : ((j : Fin d) → Fin (N j)) → ℝ) :
    Matrix.castDimTensor (Function.update_comm hk R₁ R₂ N)
        (Matrix.modeProd k₂ (B.submatrix id (Fin.cast (Function.update_of_ne hk.symm R₁ N)))
          (Matrix.modeProd k₁ A G)) =
      Matrix.modeProd k₁ (A.submatrix id (Fin.cast (Function.update_of_ne hk R₂ N)))
        (Matrix.modeProd k₂ B G) :=
  Matrix.modeProd_modeProd_comm hk A B G

end TensorOps

/-! ### 2. Weighted `I` norm bridges and Kronecker spectral norm multiplicativity -/

section NormBridges

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_of_forall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℝ n, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

/-- On unweighted Euclidean space (`Q = 1`), `Matrix.qNorm 1 x` equals `‖WithLp.toLp 2 x‖`. -/
theorem qNorm_one_eq_norm_toLp {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) :
    Matrix.qNorm (1 : Matrix n n ℝ) x = ‖WithLp.toLp 2 x‖ := by
  rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one]

/-- On unweighted Euclidean spaces (`Q₁ = 1`, `Q₂ = 1`), `Matrix.qOpNormFromTo 1 1 B` coincides
with the `Matrix.Norms.L2Operator` norm `‖B‖`. -/
theorem qOpNormFromTo_one_eq_l2_opNorm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) :
    Matrix.qOpNormFromTo (1 : Matrix n n ℝ) (1 : Matrix m m ℝ) B = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNormFromTo_le_of_forall_le (norm_nonneg B) fun x ↦ ?_
    rw [qNorm_one_eq_norm_toLp, qNorm_one_eq_norm_toLp]
    exact norm_toEuclideanLin_le_l2_opNorm B (WithLp.toLp 2 x)
  · refine l2_opNorm_le_of_forall B (Matrix.qOpNormFromTo_nonneg _ _ B) fun y ↦ ?_
    have h := Matrix.qNorm_mulVec_le_qOpNormFromTo (Matrix.PosDef.one (n := n) (R := ℝ))
      (Matrix.PosDef.one (n := m) (R := ℝ)).posSemidef B y.ofLp
    rwa [qNorm_one_eq_norm_toLp, qNorm_one_eq_norm_toLp] at h

/-- On unweighted Euclidean space (`Q = 1`), `Matrix.qOpNorm 1 A` equals the `L2Operator` norm
`‖A‖`. -/
theorem qOpNorm_one_eq_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Matrix.qOpNorm (1 : Matrix n n ℝ) A = ‖A‖ := by
  rw [Matrix.qOpNorm_def]
  exact qOpNormFromTo_one_eq_l2_opNorm A

/-- Equivalence between `Matrix.spectralNorm A` and `‖A‖` in `Matrix.Norms.L2Operator`. -/
theorem spectralNorm_eq_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.spectralNorm A = ‖A‖ :=
  Matrix.spectralNorm_eq_l2OpNorm A

/-- **Kronecker spectral norm multiplicativity over arbitrary finite mode families**:
`‖modeKronOp A‖ = ∏ k : Fin d, ‖A k‖`. -/
theorem l2_opNorm_modeKronOp :
    ∀ {d : ℕ} {Ω Θ : Fin d → Type*} [∀ k, Fintype (Ω k)] [∀ k, Fintype (Θ k)]
      [∀ k, DecidableEq (Θ k)] (A : (k : Fin d) → Matrix (Ω k) (Θ k) ℝ),
      ‖Matrix.modeKronOp A‖ = ∏ k : Fin d, ‖A k‖
  | 0, Ω, Θ, _, _, _, A => by
    let eΩ : Unit ≃ ((k : Fin 0) → Ω k) :=
      ⟨fun _ k ↦ Fin.elim0 k, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
    let eΘ : Unit ≃ ((k : Fin 0) → Θ k) :=
      ⟨fun _ k ↦ Fin.elim0 k, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
    have hsub : (Matrix.modeKronOp A).submatrix eΩ eΘ = (1 : Matrix Unit Unit ℝ) := by
      ext i j; simp [Matrix.modeKronOp_apply]
    have h1 : ‖(1 : Matrix Unit Unit ℝ)‖ = 1 := by simp
    rw [← Matrix.l2_opNorm_submatrix_equiv (Matrix.modeKronOp A) eΩ eΘ, hsub, h1]
    simp
  | d + 1, Ω, Θ, _, _, _, A => by
    let eΩ : Ω 0 × ((j : Fin d) → Ω j.succ) ≃ ((k : Fin (d + 1)) → Ω k) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl) }
    let eΘ : Θ 0 × ((j : Fin d) → Θ j.succ) ≃ ((k : Fin (d + 1)) → Θ k) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl) }
    let A_tail : (j : Fin d) → Matrix (Ω j.succ) (Θ j.succ) ℝ := fun j ↦ A j.succ
    have hsub : (Matrix.modeKronOp A).submatrix eΩ eΘ = A 0 ⊗ₖ Matrix.modeKronOp A_tail := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.modeKronOp_apply, Matrix.kroneckerMap_apply,
        Matrix.modeKronOp_apply, Fin.prod_univ_succ]
      rfl
    rw [← Matrix.l2_opNorm_submatrix_equiv (Matrix.modeKronOp A) eΩ eΘ, hsub,
      Matrix.l2_opNorm_kronecker, l2_opNorm_modeKronOp A_tail, Fin.prod_univ_succ]

/-- If every factor matrix `A k` is nonzero, then `Matrix.modeKronOp A` is nonzero. -/
theorem modeKronOp_ne_zero {d : ℕ} {Ω Θ : Fin d → Type*}
    (A : (k : Fin d) → Matrix (Ω k) (Θ k) ℝ) (hA : ∀ k : Fin d, A k ≠ 0) :
    Matrix.modeKronOp A ≠ 0 := by
  classical
  have hex : ∀ k : Fin d, ∃ p : Ω k × Θ k, A k p.1 p.2 ≠ 0 := fun k ↦ by
    by_contra hall
    push Not at hall
    apply hA k
    ext i j
    exact hall (i, j)
  let i : (k : Fin d) → Ω k := fun k ↦ (hex k).choose.1
  let j : (k : Fin d) → Θ k := fun k ↦ (hex k).choose.2
  intro h0
  have hentry := congrFun (congrFun h0 i) j
  rw [Matrix.modeKronOp_apply, Matrix.zero_apply, Finset.prod_eq_zero_iff] at hentry
  rcases hentry with ⟨k, _, hk⟩
  exact (hex k).choose_spec hk

/-- If every mode admits a nonzero vector and at least one factor `P k₀` has a nontrivial kernel
vector, then `Matrix.modeKronOp P ≠ 1`. -/
theorem modeKronOp_ne_one_of_exists_ker {d : ℕ} {N : Fin d → ℕ}
    {P : (k : Fin d) → Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hk₀ : ∃ k₀ : Fin d, ∃ v : Fin (N k₀) → ℝ, v ≠ 0 ∧ P k₀ *ᵥ v = 0)
    (hother : ∀ k : Fin d, ∃ u : Fin (N k) → ℝ, u ≠ 0) :
    Matrix.modeKronOp P ≠ 1 := by
  classical
  rcases hk₀ with ⟨k₀, v, hv0, hPv⟩
  let u : (k : Fin d) → Fin (N k) → ℝ := fun k ↦
    if h : k = k₀ then h ▸ v else (hother k).choose
  have hu_ne : ∀ k : Fin d, u k ≠ 0 := fun k ↦ by
    by_cases h : k = k₀
    · subst h; simpa [u] using hv0
    · simpa [u, h] using (hother k).choose_spec
  let x : ((k : Fin d) → Fin (N k)) → ℝ := Matrix.outerProd u
  have hx0 : x ≠ 0 := by
    have hpt : ∀ k : Fin d, ∃ i : Fin (N k), u k i ≠ 0 := fun k ↦ by
      by_contra hall; push Not at hall
      exact hu_ne k (funext hall)
    let idx : (k : Fin d) → Fin (N k) := fun k ↦ (hpt k).choose
    intro hx
    have h0 := congrFun hx idx
    simp only [x, Matrix.outerProd_apply, Pi.zero_apply, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨k, _, hk⟩
    exact (hpt k).choose_spec hk
  have hPx : Matrix.modeKronOp P *ᵥ x = 0 := by
    rw [Matrix.modeKronOp_mulVec, Matrix.multilinearContract_outerProd]
    ext θ
    simp only [Matrix.outerProd_apply, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    have hux : u k₀ = v := by simp [u]
    rw [hux, hPv, Pi.zero_apply]
  intro h1
  rw [h1, Matrix.one_mulVec] at hPx
  exact hx0 hPx

end NormBridges

/-! ### 3. Order-`(d + 1)` snapshot tensors, spatial contractions, and HOSVD tail bounds -/

section SnapshotTensor

/-- Dimension profile `(N₀, …, N_{d-1}, T)` of an order-`(d+1)` snapshot tensor. -/
@[expose] def snapDims {d : ℕ} (N : Fin d → ℕ) (T : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc (α := fun _ ↦ ℕ) N T

/-- Definitional unfolding of `snapDims`. -/
theorem snapDims_def {d : ℕ} (N : Fin d → ℕ) (T : ℕ) :
    snapDims N T = Fin.snoc (α := fun _ ↦ ℕ) N T := by rfl

/-- On spatial mode `n.castSucc`, `snapDims N T n.castSucc = N n`. -/
@[simp] theorem snapDims_castSucc {d : ℕ} (N : Fin d → ℕ) (T : ℕ) (n : Fin d) :
    snapDims N T n.castSucc = N n :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) T N n

/-- On the time mode `Fin.last d`, `snapDims N T (Fin.last d) = T`. -/
@[simp] theorem snapDims_last {d : ℕ} (N : Fin d → ℕ) (T : ℕ) :
    snapDims N T (Fin.last d) = T :=
  Fin.snoc_last (α := fun _ ↦ ℕ) T N

/-- Multi-index concatenation `(x, t) ↦ (x₀, …, x_{d-1}, t)` into
`(k : Fin (d+1)) → Fin (snapDims N T k)`. -/
def snocIndex {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (x : (k : Fin d) → Fin (N k)) (t : Fin T) (k : Fin (d + 1)) : Fin (snapDims N T k) :=
  Fin.lastCases (Fin.cast (snapDims_last N T).symm t)
    (fun n ↦ Fin.cast (snapDims_castSucc N T n).symm (x n)) k

/-- Definitional expansion of `snocIndex`. -/
theorem snocIndex_def {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (x : (k : Fin d) → Fin (N k)) (t : Fin T) (k : Fin (d + 1)) :
    snocIndex x t k = Fin.lastCases (Fin.cast (snapDims_last N T).symm t)
      (fun n ↦ Fin.cast (snapDims_castSucc N T n).symm (x n)) k := by rfl

/-- Evaluation of `snocIndex` on a spatial mode `n.castSucc`. -/
@[simp] theorem snocIndex_castSucc {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (x : (k : Fin d) → Fin (N k)) (t : Fin T) (n : Fin d) :
    snocIndex x t n.castSucc = Fin.cast (snapDims_castSucc N T n).symm (x n) := by
  simp [snocIndex]

/-- Evaluation of `snocIndex` on the time mode `Fin.last d`. -/
@[simp] theorem snocIndex_last {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (x : (k : Fin d) → Fin (N k)) (t : Fin T) :
    snocIndex x t (Fin.last d) = Fin.cast (snapDims_last N T).symm t := by
  simp [snocIndex]

/-- Equivalence between `((k : Fin d) → Fin (N k)) × Fin T` and the order-`(d+1)` index type. -/
def snapIndexEquiv {d : ℕ} (N : Fin d → ℕ) (T : ℕ) :
    (((k : Fin d) → Fin (N k)) × Fin T) ≃ ((k : Fin (d + 1)) → Fin (snapDims N T k)) where
  toFun p := snocIndex p.1 p.2
  invFun θ :=
    (fun n ↦ Fin.cast (snapDims_castSucc N T n) (θ n.castSucc),
      Fin.cast (snapDims_last N T) (θ (Fin.last d)))
  left_inv p := by ext n <;> simp
  right_inv θ := by
    ext k
    refine Fin.lastCases ?_ (fun n ↦ ?_) k <;> simp

/-- Coordinate evaluation of `snapIndexEquiv`. -/
@[simp] theorem snapIndexEquiv_apply {d : ℕ} (N : Fin d → ℕ) (T : ℕ)
    (p : ((k : Fin d) → Fin (N k)) × Fin T) :
    snapIndexEquiv N T p = snocIndex p.1 p.2 := by rfl

/-- Matricization of an order-`(d+1)` snapshot tensor `G` with spatial multi-indices as rows and
time snapshots `Fin T` as columns (the transpose `G_{(d+1)}^T`). -/
def snapshotMatrix {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    Matrix ((k : Fin d) → Fin (N k)) (Fin T) ℝ :=
  Matrix.of fun x t ↦ G (snocIndex x t)

/-- Definitional unfolding of `snapshotMatrix`. -/
theorem snapshotMatrix_def {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    snapshotMatrix G = Matrix.of fun x t ↦ G (snocIndex x t) := by rfl

/-- Entrywise evaluation of `snapshotMatrix`. -/
@[simp] theorem snapshotMatrix_apply {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    (x : (k : Fin d) → Fin (N k)) (t : Fin T) :
    snapshotMatrix G x t = G (snocIndex x t) := by rfl

/-- `snapshotMatrix` is linear with respect to tensor subtraction. -/
theorem snapshotMatrix_sub {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G₁ G₂ : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    snapshotMatrix (G₁ - G₂) = snapshotMatrix G₁ - snapshotMatrix G₂ := by
  ext x t; simp

/-- `snapshotMatrix` equals `(Matrix.modeUnfold (Fin.last d) G)ᵀ` up to canonical domain
equivalences. -/
theorem snapshotMatrix_eq_transpose_modeUnfold_last {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    let eRow : ((j : {j : Fin (d + 1) // j ≠ Fin.last d}) → Fin (snapDims N T j)) ≃
        ((k : Fin d) → Fin (N k)) :=
      { toFun := fun rest n ↦
          Fin.cast (snapDims_castSucc N T n) (rest ⟨n.castSucc, Fin.castSucc_ne_last n⟩)
        invFun := fun x j ↦
          Fin.cast (by
            have h := (snapDims_castSucc N T (j.1.castPred j.2)).symm
            rwa [Fin.castSucc_castPred j.1 j.2] at h) (x (j.1.castPred j.2))
        left_inv := fun rest ↦ by
          ext j
          have hj : (⟨(j.1.castPred j.2).castSucc,
              Fin.castSucc_ne_last (j.1.castPred j.2)⟩ :
              {j : Fin (d + 1) // j ≠ Fin.last d}) = j :=
            Subtype.ext (Fin.castSucc_castPred j.1 j.2)
          simp only [Fin.val_cast]
          exact (fun {a b : {j : Fin (d + 1) // j ≠ Fin.last d}} (hab : a = b) ↦ by
            subst hab; rfl) hj
        right_inv := fun x ↦ by
          ext n
          rfl }
    snapshotMatrix G =
      ((Matrix.modeUnfold (Fin.last d) G)ᵀ).submatrix eRow.symm
        (Fin.cast (snapDims_last N T).symm) := by
  intro eRow
  ext x t
  simp only [snapshotMatrix_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.modeUnfold_apply]
  refine congrArg G (funext fun k ↦ ?_)
  refine Fin.lastCases ?_ (fun n ↦ ?_) k
  · simp
  · have hne : n.castSucc ≠ Fin.last d := Fin.castSucc_ne_last n
    simp only [snocIndex_castSucc, hne, ↓reduceDIte]
    refine Fin.ext rfl

/-- Lifting spatial endomorphisms `P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ` to all
`d + 1` modes by setting the time mode `Fin.last d` to the identity matrix `1`. -/
def liftSpatialEndo {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (k : Fin (d + 1)) : Matrix (Fin (snapDims N T k)) (Fin (snapDims N T k)) ℝ :=
  Fin.lastCases (1 : Matrix (Fin (snapDims N T (Fin.last d)))
      (Fin (snapDims N T (Fin.last d))) ℝ)
    (fun n ↦ (P n).submatrix (Fin.cast (snapDims_castSucc N T n))
      (Fin.cast (snapDims_castSucc N T n))) k

/-- Definitional expansion of `liftSpatialEndo`. -/
theorem liftSpatialEndo_def {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ) (k : Fin (d + 1)) :
    liftSpatialEndo (T := T) P k =
      Fin.lastCases (1 : Matrix (Fin (snapDims N T (Fin.last d)))
        (Fin (snapDims N T (Fin.last d))) ℝ)
      (fun n ↦ (P n).submatrix (Fin.cast (snapDims_castSucc N T n))
        (Fin.cast (snapDims_castSucc N T n))) k := by rfl

/-- Evaluation of `liftSpatialEndo` on the spatial mode `n.castSucc`. -/
@[simp] theorem liftSpatialEndo_castSucc {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ) (n : Fin d) :
    liftSpatialEndo (T := T) P n.castSucc =
      (P n).submatrix (Fin.cast (snapDims_castSucc N T n))
        (Fin.cast (snapDims_castSucc N T n)) := by
  simp [liftSpatialEndo]

/-- Evaluation of `liftSpatialEndo` on the time mode `Fin.last d`. -/
@[simp] theorem liftSpatialEndo_last {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ) :
    liftSpatialEndo (T := T) P (Fin.last d) = 1 := by
  simp [liftSpatialEndo]

/-- Spatial contraction commutes with `snapshotMatrix`:
`(G ×_{n=1}^d P_n)_{(d+1)}^T = (⨂_{n=1}^d P_n) G_{(d+1)}^T`. -/
theorem snapshotMatrix_multilinearContract_liftSpatialEndo {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    snapshotMatrix (Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) =
      Matrix.modeKronOp P * snapshotMatrix G := by
  ext x t
  rw [snapshotMatrix_apply, Matrix.multilinearContract_apply, Matrix.mul_apply]
  rw [← Fintype.sum_equiv (snapIndexEquiv N T)
    (fun p : ((n : Fin d) → Fin (N n)) × Fin T ↦
      (∏ k : Fin (d + 1),
        liftSpatialEndo (T := T) P k (snocIndex x t k) (snocIndex p.1 p.2 k)) *
        G (snocIndex p.1 p.2))
    (fun θ ↦ (∏ k : Fin (d + 1), liftSpatialEndo (T := T) P k (snocIndex x t k) (θ k)) * G θ)
    (fun p ↦ by simp)]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun y _ ↦ ?_).symm
  rw [Finset.sum_eq_single t]
  · simp only [Matrix.modeKronOp_apply, snapshotMatrix_apply, Fin.prod_univ_castSucc,
      liftSpatialEndo_castSucc, liftSpatialEndo_last, snocIndex_castSucc, snocIndex_last,
      Matrix.submatrix_apply, Matrix.one_apply_eq, mul_one]
    congr 1
  · intro s _ hs
    have hs' : Fin.cast (snapDims_last N T).symm t ≠ Fin.cast (snapDims_last N T).symm s := by
      intro h; exact hs (Fin.ext (by simpa using congrArg Fin.val h)).symm
    have hprod : (∏ k : Fin (d + 1),
        liftSpatialEndo (T := T) P k (snocIndex x t k) (snocIndex y s k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) (by simp [Matrix.one_apply_ne hs'])
    rw [hprod, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ t))

open scoped Matrix.Norms.Frobenius InnerProductSpace in
private lemma frobenius_norm_sq_eq_sum_sq' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
/-- Matrix Frobenius norm of `snapshotMatrix G` equals tensor `Matrix.frobeniusNorm G`. -/
theorem frobenius_norm_snapshotMatrix {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    ‖snapshotMatrix G‖ = Matrix.frobeniusNorm G := by
  have hsq : ‖snapshotMatrix G‖ ^ 2 = Matrix.frobeniusNorm G ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq', Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
      ← Fintype.sum_prod_type (f := fun p : ((k : Fin d) → Fin (N k)) × Fin T ↦
        snapshotMatrix G p.1 p.2 ^ 2)]
    refine Fintype.sum_equiv (snapIndexEquiv N T) _ _ fun p ↦ ?_
    simp only [snapIndexEquiv_apply, snapshotMatrix_apply, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobeniusNorm_nonneg G)).mp hsq

open scoped Matrix.Norms.Frobenius in
/-- Equivalent Frobenius residual identity between order-`(d+1)` tensor contraction and the
kroneckerized snapshot matrix:
`‖G - G ×_{n=1}^d P_n‖_F = ‖(I - ⨂_{n=1}^d P_n) G_{(d+1)}^T‖_F`. -/
theorem frobeniusNorm_sub_spatialContract_eq {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (P : (n : Fin d) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) :
    Matrix.frobeniusNorm (G - Matrix.multilinearContract (liftSpatialEndo (T := T) P) G) =
      ‖(1 - Matrix.modeKronOp P) * snapshotMatrix G‖ := by
  rw [← frobenius_norm_snapshotMatrix, snapshotMatrix_sub,
    snapshotMatrix_multilinearContract_liftSpatialEndo, Matrix.sub_mul, Matrix.one_mul]

/-- Spatial mode-`n` unfolding of an order-`(d+1)` tensor `G`, with rows literally indexed by
`Fin (N n)` (reindexed from `Matrix.modeUnfold n.castSucc G`). -/
def spatialModeUnfold {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) (n : Fin d) :
    Matrix (Fin (N n)) ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j)) ℝ :=
  (Matrix.modeUnfold n.castSucc G).submatrix (Fin.cast (snapDims_castSucc N T n).symm) id

/-- Definitional unfolding of `spatialModeUnfold`. -/
theorem spatialModeUnfold_def {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) (n : Fin d) :
    spatialModeUnfold G n =
      (Matrix.modeUnfold n.castSucc G).submatrix (Fin.cast (snapDims_castSucc N T n).symm) id := by
  rfl

/-- Singular values of `spatialModeUnfold G n` coincide with those of
`Matrix.modeUnfold n.castSucc G`. -/
@[simp] theorem spatialModeUnfold_singularValue {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) (n : Fin d) (k : ℕ) :
    (spatialModeUnfold G n).singularValue k = (Matrix.modeUnfold n.castSucc G).singularValue k := by
  let e₁ : Fin (N n) ≃ Fin (snapDims N T n.castSucc) :=
    ⟨Fin.cast (snapDims_castSucc N T n).symm, Fin.cast (snapDims_castSucc N T n),
      fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  let e₂ : ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j)) ≃
      ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j)) := Equiv.refl _
  rw [Matrix.singularValue_def, Matrix.singularValue_def, spatialModeUnfold_def]
  rw [show (Matrix.modeUnfold n.castSucc G).submatrix (Fin.cast (snapDims_castSucc N T n).symm) id =
      (Matrix.modeUnfold n.castSucc G).submatrix e₁ e₂ from rfl]
  exact congrArg (fun f ↦ f k)
    (Matrix.singularValues_toEuclideanLin_submatrix_equiv (Matrix.modeUnfold n.castSucc G) e₁ e₂)

open scoped Matrix.Norms.Frobenius in
/-- Frobenius projection residual of a top-`r` left singular basis on `spatialModeUnfold G n`
equals the squared singular-value tail `∑_{j ≥ r} σ_j(G_{(n)})^2`. -/
theorem isTopLeftSingularBasis_spatialModeUnfold_residual {d : ℕ} {N : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ) {r : ℕ} (n : Fin d)
    {Φ : Matrix (Fin (N n)) (Fin r) ℝ}
    (hΦ : (spatialModeUnfold G n).IsTopLeftSingularBasis r Φ) :
    ‖(1 - Φ * Φᵀ) * spatialModeUnfold G n‖ ^ 2 =
      ∑ j ∈ Finset.Ico r (N n), (spatialModeUnfold G n).singularValue j ^ 2 := by
  rw [hΦ.frobenius_norm_one_sub_mul_transpose_mul_sq]
  have hmin : min (Fintype.card (Fin (N n)))
      (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j))) ≤ N n :=
    (min_le_left _ _).trans_eq (Fintype.card_fin (N n))
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right hmin) fun j hj hnot ↦ ?_
  have hj_ge : min (Fintype.card (Fin (N n)))
      (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j))) ≤ j :=
    not_lt.mp fun hlt ↦ hnot (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)
  rw [Matrix.singularValue_eq_zero_of_min_card_le (spatialModeUnfold G n) hj_ge,
    zero_pow two_ne_zero]

private lemma modeUnfold_sub' {d : ℕ} {M : Fin d → ℕ} (k : Fin d)
    (X Y : ((j : Fin d) → Fin (M j)) → ℝ) :
    Matrix.modeUnfold k (X - Y) = Matrix.modeUnfold k X - Matrix.modeUnfold k Y := by
  ext i rest; simp [Matrix.modeUnfold_apply]

private lemma modeUnfold_modeEndo_same' {d : ℕ} {M : Fin d → ℕ} (k : Fin d)
    (P : Matrix (Fin (M k)) (Fin (M k)) ℝ) (X : ((j : Fin d) → Fin (M j)) → ℝ) :
    Matrix.modeUnfold k (Matrix.modeEndo k P X) = P * Matrix.modeUnfold k X := by
  rw [Matrix.modeEndo_def, Matrix.modeUnfold_multilinearContract, Matrix.singleModeEndo_same]
  have hrest : (fun j : {j : Fin d // j ≠ k} ↦
        Matrix.singleModeEndo (Θ := fun a ↦ Fin (M a)) k P j.1) =
      fun _ ↦ 1 := funext fun j ↦ Matrix.singleModeEndo_ne (Θ := fun a ↦ Fin (M a)) k P j.2
  rw [hrest, Matrix.modeKronOp_one, Matrix.transpose_one, Matrix.mul_one]

private lemma frobenius_norm_modeUnfold_sq' {d : ℕ} {M : Fin d → ℕ} (k : Fin d)
    (X : ((j : Fin d) → Fin (M j)) → ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖Matrix.modeUnfold k X‖ ^ 2) =
      Matrix.frobeniusNorm X ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_sum_sq', Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    ← Fintype.sum_prod_type (f := fun p ↦ (Matrix.modeUnfold k X p.1 p.2) ^ 2)]
  let e := Equiv.piSplitAt k (fun j ↦ Fin (M j))
  refine (Fintype.sum_equiv e _ _ fun θ ↦ ?_).symm
  have hθ : (fun j ↦ if h : j = k then h ▸ (e θ).1 else (e θ).2 ⟨j, h⟩) = θ := funext fun j ↦ by
    by_cases hj : j = k <;> [ (subst hj; simp [e]); simp [e, hj] ]
  simp only [Matrix.modeUnfold_apply, hθ, sq]

private lemma spectralNorm_le_one_of_symm_idem {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hsymm : Pᵀ = P) (hidem : P * P = P) : Matrix.spectralNorm P ≤ 1 := by
  have hsq : Matrix.spectralNorm P ^ 2 = Matrix.spectralNorm P := by
    rw [← Matrix.spectralNorm_transpose_mul_self, hsymm, hidem]
  nlinarith [Matrix.spectralNorm_nonneg P]

private lemma isTopLeftSingularBasis_submatrix_cast {m₀ m₁ n : Type*} [Fintype m₀] [DecidableEq m₀]
    [Fintype m₁] [DecidableEq m₁] [Fintype n] [DecidableEq n] (e : m₀ ≃ m₁)
    {A : Matrix m₁ n ℝ} {r : ℕ} {U : Matrix m₀ (Fin r) ℝ}
    (hU : (A.submatrix e id).IsTopLeftSingularBasis r U) :
    A.IsTopLeftSingularBasis r (U.submatrix e.symm id) := by
  let E : Matrix m₁ m₀ ℝ := Matrix.of fun i j ↦ if i = e j then 1 else 0
  let F : Matrix n n ℝ := 1
  have hE : E.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j
    simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i) (fun x _ hx ↦ by simp [hx])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [e.injective.eq_iff]
  have hF : F.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hEA : E * A.submatrix e id * Fᵀ = A := by
    have hF1 : Fᵀ = 1 := Matrix.transpose_one
    rw [hF1, Matrix.mul_one]
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i) (fun b _ hb ↦ by
      have hne : i ≠ e b := fun h ↦ hb (e.injective (by simpa using h.symm))
      simp [hne]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  have hEU : E * U = U.submatrix e.symm id := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i) (fun b _ hb ↦ by
      have hne : i ≠ e b := fun h ↦ hb (e.injective (by simpa using h.symm))
      simp [hne]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  rw [← hEA, ← hEU]
  exact hU.orthonormal_mul hE hF

/-- **Spatial-mode HOSVD orthogonal-projection tail bound** (Appendix A, Eq. 2.7 /
Vannieuwenhoven et al. 2012 Corollary 5.2): for an order-`(d+1)` snapshot tensor `G` and any
spatial top-`r_n` left singular bases `Φ n` of `spatialModeUnfold G n`,
`‖G - G ×_{n=1}^d Φ_n Φ_n^T‖_F^2 ≤ ∑_{n=1}^d ∑_{k ≥ r_n} σ_k(G_{(n)})^2`. -/
theorem sq_frobeniusNorm_sub_spatialProj_le_sum {d : ℕ} {N r : Fin d → ℕ} {T : ℕ}
    (G : ((k : Fin (d + 1)) → Fin (snapDims N T k)) → ℝ)
    (Φ : (n : Fin d) → Matrix (Fin (N n)) (Fin (r n)) ℝ)
    (hΦ : ∀ n : Fin d, (spatialModeUnfold G n).IsTopLeftSingularBasis (r n) (Φ n)) :
    Matrix.frobeniusNorm
        (G - Matrix.multilinearContract (liftSpatialEndo (T := T) fun n ↦ Φ n * (Φ n)ᵀ) G) ^ 2 ≤
      ∑ n : Fin d, ∑ k ∈ Finset.Ico (r n) (N n), (spatialModeUnfold G n).singularValue k ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let rFull : Fin (d + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) r T
  have hr_last : rFull (Fin.last d) = T := Fin.snoc_last (α := fun _ ↦ ℕ) T r
  have hr_cast : ∀ n : Fin d, rFull n.castSucc = r n := fun n ↦
    Fin.snoc_castSucc (α := fun _ ↦ ℕ) T r n
  let Ufull : (k : Fin (d + 1)) → Matrix (Fin (snapDims N T k)) (Fin (rFull k)) ℝ :=
    Fin.lastCases
      ((1 : Matrix (Fin (snapDims N T (Fin.last d))) (Fin (snapDims N T (Fin.last d))) ℝ).submatrix
        id (Fin.cast (hr_last.trans (snapDims_last N T).symm)))
      (fun n ↦ (Φ n).submatrix (Fin.cast (snapDims_castSucc N T n))
        (Fin.cast (hr_cast n)))
  have hUfull_orth : ∀ k : Fin (d + 1), (Ufull k).IsOrthonormalCols := fun k ↦ by
    refine Fin.lastCases ?_ (fun n ↦ ?_) k
    · rw [Matrix.isOrthonormalCols_iff]; ext i j
      simp only [Ufull, Fin.lastCases_last, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (Fin.cast (hr_last.trans (snapDims_last N T).symm) i)
        (fun x _ hx ↦ by simp [hx])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [Fin.ext_iff]
    · rw [Matrix.isOrthonormalCols_iff]; ext i j
      have horth : (Φ n)ᵀ * Φ n = 1 := Matrix.isOrthonormalCols_iff.mp (hΦ n).1
      have hent := congrFun (congrFun horth (Fin.cast (hr_cast n) i))
        (Fin.cast (hr_cast n) j)
      simp only [Ufull, Fin.lastCases_castSucc, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, Matrix.one_apply, Fin.cast_inj] at hent ⊢
      refine (Fintype.sum_equiv (Fin.castOrderIso (snapDims_castSucc N T n)).toEquiv
        (fun x ↦ Φ n (Fin.cast (snapDims_castSucc N T n) x) (Fin.cast (hr_cast n) i) *
          Φ n (Fin.cast (snapDims_castSucc N T n) x) (Fin.cast (hr_cast n) j))
        (fun y ↦ Φ n y (Fin.cast (hr_cast n) i) * Φ n y (Fin.cast (hr_cast n) j))
        fun _ ↦ rfl).trans hent
  have hproj_eq :
      (fun k : Fin (d + 1) ↦ Ufull k * (Ufull k)ᵀ) =
        liftSpatialEndo (T := T) fun n ↦ Φ n * (Φ n)ᵀ := by
    funext k
    refine Fin.lastCases ?_ (fun n ↦ ?_) k
    · ext i j
      simp only [Ufull, Fin.lastCases_last, liftSpatialEndo_last, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (Fin.cast (hr_last.trans (snapDims_last N T).symm).symm i)
        (fun x _ hx ↦ by
          have hne : i ≠ Fin.cast (hr_last.trans (snapDims_last N T).symm) x := by
            intro h; apply hx; ext; simpa using congrArg Fin.val h.symm
          simp [hne])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [Fin.ext_iff, eq_comm]
    · ext i j
      simp only [Ufull, Fin.lastCases_castSucc, liftSpatialEndo_castSucc, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv (Fin.castOrderIso (hr_cast n)).toEquiv
        (fun x ↦ Φ n (Fin.cast (snapDims_castSucc N T n) i) (Fin.cast (hr_cast n) x) *
          Φ n (Fin.cast (snapDims_castSucc N T n) j) (Fin.cast (hr_cast n) x))
        (fun y ↦ Φ n (Fin.cast (snapDims_castSucc N T n) i) y *
          Φ n (Fin.cast (snapDims_castSucc N T n) j) y)
        fun _ ↦ rfl
  rw [← hproj_eq, Matrix.sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hUfull_orth G,
    Fin.sum_univ_castSucc]
  have hlast : Matrix.frobeniusNorm
      (Matrix.multilinearContract (Matrix.prefixProjMatrix Ufull (Fin.last d).1) G -
        Matrix.modeEndo (Fin.last d) (Ufull (Fin.last d) * (Ufull (Fin.last d))ᵀ)
          (Matrix.multilinearContract (Matrix.prefixProjMatrix Ufull (Fin.last d).1) G)) ^ 2 =
      0 := by
    have hu1 : Ufull (Fin.last d) * (Ufull (Fin.last d))ᵀ = 1 := by
      have := congrFun hproj_eq (Fin.last d); simpa using this
    rw [hu1, Matrix.modeEndo_one, sub_self, Matrix.frobeniusNorm_zero, zero_pow two_ne_zero]
  rw [hlast, add_zero]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  set Y := Matrix.multilinearContract (Matrix.prefixProjMatrix Ufull n.castSucc.1) G
  rw [← frobenius_norm_modeUnfold_sq' n.castSucc
    (Y - Matrix.modeEndo n.castSucc (Ufull n.castSucc * (Ufull n.castSucc)ᵀ) Y)]
  have hunf_diff : Matrix.modeUnfold n.castSucc
        (Y - Matrix.modeEndo n.castSucc (Ufull n.castSucc * (Ufull n.castSucc)ᵀ) Y) =
      (1 - Ufull n.castSucc * (Ufull n.castSucc)ᵀ) * Matrix.modeUnfold n.castSucc Y := by
    rw [modeUnfold_sub', modeUnfold_modeEndo_same', Matrix.sub_mul, Matrix.one_mul]
  set K := Matrix.modeKronOp
    (fun j : {j : Fin (d + 1) // j ≠ n.castSucc} ↦ Matrix.prefixProjMatrix Ufull n.castSucc.1 j.1)
  have hunf_Y : Matrix.modeUnfold n.castSucc Y = Matrix.modeUnfold n.castSucc G * Kᵀ := by
    dsimp only [Y, K]
    rw [Matrix.modeUnfold_multilinearContract, Matrix.prefixProjMatrix_of_le Ufull le_rfl,
      Matrix.one_mul]
  have hK_symm : Kᵀ = K := by
    dsimp only [K]; rw [Matrix.modeKronOp_transpose]
    refine congrArg Matrix.modeKronOp (funext fun j ↦ ?_)
    by_cases hj : j.1.1 < n.castSucc.1
    · rw [Matrix.prefixProjMatrix_of_lt Ufull hj, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [Matrix.prefixProjMatrix_of_le Ufull (not_lt.mp hj), Matrix.transpose_one]
  have hK_idem : K * K = K := by
    dsimp only [K]; rw [Matrix.modeKronOp_mul]
    refine congrArg Matrix.modeKronOp (funext fun j ↦ ?_)
    by_cases hj : j.1.1 < n.castSucc.1
    · rw [Matrix.prefixProjMatrix_of_lt Ufull hj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Ufull j.1)ᵀ (Ufull j.1) (Ufull j.1)ᵀ,
        Matrix.isOrthonormalCols_iff.mp (hUfull_orth j.1), Matrix.one_mul]
    · rw [Matrix.prefixProjMatrix_of_le Ufull (not_lt.mp hj), Matrix.mul_one]
  have hK_norm : Matrix.spectralNorm Kᵀ ≤ 1 :=
    hK_symm ▸ spectralNorm_le_one_of_symm_idem hK_symm hK_idem
  have hle_norm : ‖Matrix.modeUnfold n.castSucc
        (Y - Matrix.modeEndo n.castSucc (Ufull n.castSucc * (Ufull n.castSucc)ᵀ) Y)‖ ≤
      ‖(1 - Ufull n.castSucc * (Ufull n.castSucc)ᵀ) * Matrix.modeUnfold n.castSucc G‖ := by
    rw [hunf_diff, hunf_Y, ← Matrix.mul_assoc]
    exact (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hK_norm (norm_nonneg _)).trans_eq (mul_one _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hle_norm 2).trans_eq ?_
  let e : Fin (N n) ≃ Fin (snapDims N T n.castSucc) :=
    ⟨Fin.cast (snapDims_castSucc N T n).symm, Fin.cast (snapDims_castSucc N T n),
      fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  have htop : (Matrix.modeUnfold n.castSucc G).IsTopLeftSingularBasis (r n)
      ((Φ n).submatrix e.symm id) :=
    isTopLeftSingularBasis_submatrix_cast e (hΦ n)
  have hUfull_eq : Ufull n.castSucc = ((Φ n).submatrix e.symm id).submatrix id
      (Fin.cast (hr_cast n)) := by
    ext i j; simp only [Ufull, Fin.lastCases_castSucc]; rfl
  have hres_sub :
      (1 - Ufull n.castSucc * (Ufull n.castSucc)ᵀ) * Matrix.modeUnfold n.castSucc G =
        (1 - ((Φ n).submatrix e.symm id) * ((Φ n).submatrix e.symm id)ᵀ) *
          Matrix.modeUnfold n.castSucc G := by
    congr 2; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    refine Fintype.sum_equiv
      ⟨Fin.cast (hr_cast n), Fin.cast (hr_cast n).symm,
        fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
      _ _ fun x ↦ ?_
    simp only [Ufull, Fin.lastCases_castSucc]; rfl
  rw [hres_sub, htop.frobenius_norm_one_sub_mul_transpose_mul_sq]
  have hmin : min (Fintype.card (Fin (snapDims N T n.castSucc)))
      (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j))) ≤
      N n := (min_le_left _ _).trans_eq (by simp [snapDims_castSucc])
  refine (Finset.sum_subset (Finset.Ico_subset_Ico_right hmin) fun j hj hnot ↦ ?_).trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  · have hj_ge : min (Fintype.card (Fin (snapDims N T n.castSucc)))
        (Fintype.card ((j : {j : Fin (d + 1) // j ≠ n.castSucc}) → Fin (snapDims N T j))) ≤
        j := not_lt.mp fun hlt ↦ hnot (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)
    rw [Matrix.singularValue_eq_zero_of_min_card_le (Matrix.modeUnfold n.castSucc G) hj_ge,
      zero_pow two_ne_zero]
  · rw [spatialModeUnfold_singularValue]

end SnapshotTensor

end Papers.arxiv_2208_09875

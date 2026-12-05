module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Papers.arxiv_2211_12487.TensorBasis

/-!
# Left-Orthogonal Accumulation Tensor-Train Representations and Batch Operations

Multi-mode batch tensor operations and left-orthogonal accumulation tensor-train representations
(`AccumTT`) under standard Lean axioms, bridged directly to canonical `PaperLib` carriers
(`TensorTrain.TTDecomposition` and `Matrix.frobeniusNorm`).

## Main declarations

* `Papers.arxiv_2211_12487.batchDim`, `Papers.arxiv_2211_12487.SpatialIdx`,
  `Papers.arxiv_2211_12487.BatchTensor`, `Papers.arxiv_2211_12487.batchIdxEquiv`,
  `Papers.arxiv_2211_12487.batchToTensor`, `Papers.arxiv_2211_12487.batchFrobNorm`,
  `Papers.arxiv_2211_12487.concatBatch`: batch tensor indexing, canonical `(d + 1)`-mode tensor
  embedding, Frobenius norm, and concatenation along the growing `(d + 1)`-th mode.
* `Papers.arxiv_2211_12487.AccumTT`,
  `Papers.arxiv_2211_12487.AccumTT.toTTDecomposition`,
  `Papers.arxiv_2211_12487.AccumTT.evalBatch`,
  `Papers.arxiv_2211_12487.AccumTT.toTTDecomposition_eval_eq_evalBatch`,
  `Papers.arxiv_2211_12487.AccumTT.toTTDecomposition_frobeniusNorm_sub`,
  `Papers.arxiv_2211_12487.AccumTT.extractCols`,
  `Papers.arxiv_2211_12487.AccumTT.extractObs`,
  `Papers.arxiv_2211_12487.AccumTT.fullSpatialBasis`,
  `Papers.arxiv_2211_12487.AccumTT.isOrthonormalCols_fullSpatialBasis`: left-orthogonal
  `(d + 1)`-mode accumulation tensor trains and exact evaluation and Frobenius-norm bridges to
  `TensorTrain.TTDecomposition`.
* `Papers.arxiv_2211_12487.AccumTT.projectLatent`,
  `Papers.arxiv_2211_12487.AccumTT.projectApprox`,
  `Papers.arxiv_2211_12487.AccumTT.pythagoras_projectApprox`,
  `Papers.arxiv_2211_12487.AccumTT.appendProjected`,
  `Papers.arxiv_2211_12487.AccumTT.appendProjected_extractOld`,
  `Papers.arxiv_2211_12487.AccumTT.appendProjected_extractNew`: sequential orthogonal projection
  onto the first `d` left-orthogonal cores and core-skipping latent updates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 2.1 (Eqs. (2), (7), and (8) via `TensorTrain.TTDecomposition.eval_add`)
* Section 3.1 (Eq. (21))
* Section 3.2 (Eqs. (22) and (37))
* Section 3.3 (Eq. (47))
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace
open Matrix TensorTrain

/-! ### 1. Multi-mode batch tensor indexing, Frobenius norm, and concatenation -/

section BatchOps

/-- Mode dimension profile `Fin (d + 1) → ℕ` appending an accumulation or batch length `m` as the
`(d + 1)`-th mode to spatial mode dimensions `n : Fin d → ℕ`. -/
@[expose] def batchDim {d : ℕ} (n : Fin d → ℕ) (m : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc n m

/-- Definitional formula for `batchDim`. -/
theorem batchDim_def {d : ℕ} (n : Fin d → ℕ) (m : ℕ) :
    batchDim n m = Fin.snoc n m := by rfl

@[simp, grind =]
theorem batchDim_castSucc {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (p : Fin d) :
    batchDim n m p.castSucc = n p :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) m n p

@[simp, grind =]
theorem batchDim_last {d : ℕ} (n : Fin d → ℕ) (m : ℕ) :
    batchDim n m (Fin.last d) = m :=
  Fin.snoc_last (α := fun _ ↦ ℕ) m n

/-- A spatial multi-index `i : (p : Fin d) → Fin (n p)` indexing one `d`-way observation. -/
abbrev SpatialIdx {d : ℕ} (n : Fin d → ℕ) : Type :=
  (p : Fin d) → Fin (n p)

/-- A batch of `m` observations of spatial shape `n`, modeled as `SpatialIdx n → Fin m → ℝ`. -/
abbrev BatchTensor {d : ℕ} (n : Fin d → ℕ) (m : ℕ) : Type :=
  SpatialIdx n → Fin m → ℝ

/-- Equivalence between `(p : Fin (d + 1)) → Fin (batchDim n m p)` and `SpatialIdx n × Fin m`. -/
def batchIdxEquiv {d : ℕ} (n : Fin d → ℕ) (m : ℕ) :
    ((p : Fin (d + 1)) → Fin (batchDim n m p)) ≃ SpatialIdx n × Fin m where
  toFun I :=
    (fun p ↦ Fin.cast (batchDim_castSucc n m p) (I p.castSucc),
      Fin.cast (batchDim_last n m) (I (Fin.last d)))
  invFun p q :=
    Fin.lastCases
      (Fin.cast (batchDim_last n m).symm p.2)
      (fun r ↦ Fin.cast (batchDim_castSucc n m r).symm (p.1 r))
      q
  left_inv I := by
    funext q
    refine Fin.lastCases ?_ (fun r ↦ ?_) q
    · apply Fin.ext; simp
    · apply Fin.ext; simp
  right_inv p := by
    rcases p with ⟨i, j⟩
    refine Prod.ext (funext fun r ↦ ?_) ?_
    · apply Fin.ext; simp
    · apply Fin.ext; simp

@[simp, grind =]
theorem batchIdxEquiv_fst {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (I : (p : Fin (d + 1)) → Fin (batchDim n m p)) (p : Fin d) :
    (batchIdxEquiv n m I).1 p = Fin.cast (batchDim_castSucc n m p) (I p.castSucc) := by rfl

@[simp, grind =]
theorem batchIdxEquiv_snd {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (I : (p : Fin (d + 1)) → Fin (batchDim n m p)) :
    (batchIdxEquiv n m I).2 = Fin.cast (batchDim_last n m) (I (Fin.last d)) := by rfl

/-- Canonical `(d + 1)`-mode array representation `((p : Fin (d + 1)) → Fin (batchDim n m p)) → ℝ`
of a batch tensor `Y : BatchTensor n m`. -/
def batchToTensor {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    ((p : Fin (d + 1)) → Fin (batchDim n m p)) → ℝ :=
  fun I ↦ Y (batchIdxEquiv n m I).1 (batchIdxEquiv n m I).2

/-- Definitional formula for `batchToTensor`. -/
theorem batchToTensor_def {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    batchToTensor Y = fun I ↦ Y (batchIdxEquiv n m I).1 (batchIdxEquiv n m I).2 := by rfl

@[simp, grind =]
theorem batchToTensor_apply {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m)
    (I : (p : Fin (d + 1)) → Fin (batchDim n m p)) :
    batchToTensor Y I = Y (batchIdxEquiv n m I).1 (batchIdxEquiv n m I).2 := by rfl

@[simp, grind =]
theorem batchToTensor_sub {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (X Y : BatchTensor n m) :
    batchToTensor (X - Y) = batchToTensor X - batchToTensor Y := by rfl

/-- Frobenius norm of a batch tensor `Y : BatchTensor n m`. -/
noncomputable def batchFrobNorm {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) : ℝ :=
  ‖Matrix.of Y‖

/-- Definitional formula for `batchFrobNorm`. -/
theorem batchFrobNorm_def {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    batchFrobNorm Y = ‖Matrix.of Y‖ := by rfl

@[simp, grind =]
theorem batchFrobNorm_zero {d : ℕ} {n : Fin d → ℕ} {m : ℕ} :
    batchFrobNorm (0 : BatchTensor n m) = 0 := by
  rw [batchFrobNorm_def]
  exact norm_zero

theorem batchFrobNorm_nonneg {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    0 ≤ batchFrobNorm Y :=
  norm_nonneg _

theorem batchFrobNorm_pos_of_ne_zero {d : ℕ} {n : Fin d → ℕ} {m : ℕ} {Y : BatchTensor n m}
    (hY : Y ≠ 0) : 0 < batchFrobNorm Y := by
  have hne : Matrix.of Y ≠ 0 := fun h ↦ hY (by funext i j; exact congrFun (congrFun h i) j)
  rw [batchFrobNorm_def]
  exact norm_pos_iff.mpr hne

theorem batchFrobNorm_sq {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    batchFrobNorm Y ^ 2 = ∑ i : SpatialIdx n, ∑ j : Fin m, (Y i j) ^ 2 := by
  rw [batchFrobNorm_def, frobenius_norm_sq_eq_sum_sq]
  rfl

/-- Squared Frobenius norm of `Y` equals the sum over observations `j : Fin m` of the squared
`Matrix.frobeniusNorm` of the `j`-th `d`-mode slice. -/
theorem batchFrobNorm_sq_eq_sum_obs {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    batchFrobNorm Y ^ 2 = ∑ j : Fin m, Matrix.frobeniusNorm (fun i ↦ Y i j) ^ 2 := by
  rw [batchFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq_frobeniusNorm_eq_sum_sq]

/-- `batchFrobNorm Y` coincides with the canonical `(d + 1)`-mode `Matrix.frobeniusNorm` of
`batchToTensor Y`. -/
theorem batchFrobNorm_eq_frobeniusNorm {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    batchFrobNorm Y = Matrix.frobeniusNorm (batchToTensor Y) := by
  refine (sq_eq_sq₀ (batchFrobNorm_nonneg Y) (Matrix.frobeniusNorm_nonneg _)).mp ?_
  rw [batchFrobNorm_sq, sq_frobeniusNorm_eq_sum_sq, ← Fintype.sum_prod_type']
  exact ((batchIdxEquiv n m).sum_comp fun p : SpatialIdx n × Fin m ↦ (Y p.1 p.2) ^ 2).symm

/-- Concatenation of two batch tensors `X : BatchTensor n m₁` and `Y : BatchTensor n m₂` along the
`(d + 1)`-th accumulation mode to form `BatchTensor n (m₁ + m₂)`. -/
def concatBatch {d : ℕ} {n : Fin d → ℕ} {m₁ m₂ : ℕ}
    (X : BatchTensor n m₁) (Y : BatchTensor n m₂) : BatchTensor n (m₁ + m₂) :=
  fun i j ↦ appendCols (Matrix.of X) (Matrix.of Y) i j

/-- Definitional formula for `concatBatch`. -/
theorem concatBatch_def {d : ℕ} {n : Fin d → ℕ} {m₁ m₂ : ℕ}
    (X : BatchTensor n m₁) (Y : BatchTensor n m₂) :
    concatBatch X Y = fun i j ↦ appendCols (Matrix.of X) (Matrix.of Y) i j := by rfl

@[simp, grind =]
theorem concatBatch_castAdd {d : ℕ} {n : Fin d → ℕ} {m₁ m₂ : ℕ}
    (X : BatchTensor n m₁) (Y : BatchTensor n m₂) (i : SpatialIdx n) (j : Fin m₁) :
    concatBatch X Y i (Fin.castAdd m₂ j) = X i j := by
  change appendCols (Matrix.of X) (Matrix.of Y) i (Fin.castAdd m₂ j) = X i j
  rw [appendCols_apply_castAdd]; rfl

@[simp, grind =]
theorem concatBatch_natAdd {d : ℕ} {n : Fin d → ℕ} {m₁ m₂ : ℕ}
    (X : BatchTensor n m₁) (Y : BatchTensor n m₂) (i : SpatialIdx n) (j : Fin m₂) :
    concatBatch X Y i (Fin.natAdd m₁ j) = Y i j := by
  change appendCols (Matrix.of X) (Matrix.of Y) i (Fin.natAdd m₁ j) = Y i j
  rw [appendCols_apply_natAdd]; rfl

/-- Squared Frobenius norm splits additively across `concatBatch`. -/
theorem batchFrobNorm_sq_concatBatch {d : ℕ} {n : Fin d → ℕ} {m₁ m₂ : ℕ}
    (X : BatchTensor n m₁) (Y : BatchTensor n m₂) :
    batchFrobNorm (concatBatch X Y) ^ 2 = batchFrobNorm X ^ 2 + batchFrobNorm Y ^ 2 := by
  rw [batchFrobNorm_sq, batchFrobNorm_sq, batchFrobNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_add]
  simp only [concatBatch_castAdd, concatBatch_natAdd]

/-- Subtraction distributes entrywise across `concatBatch`. -/
theorem concatBatch_sub {d : ℕ} {n : Fin d → ℕ} {m₁ m₂ : ℕ}
    (X₁ X₂ : BatchTensor n m₁) (Y₁ Y₂ : BatchTensor n m₂) :
    concatBatch X₁ Y₁ - concatBatch X₂ Y₂ = concatBatch (X₁ - X₂) (Y₁ - Y₂) := by
  funext i j
  refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) j

end BatchOps

/-! ### 2. Left-orthogonal accumulation tensor-train representation (`AccumTT`) -/

section AccumTTSection

/-- A left-orthogonal `(d + 1)`-mode tensor-train decomposition of an accumulation tensor
$\hat{\mathcal{X}} \in \mathbb{R}^{n_1 \times \dots \times n_d \times N}$, storing bond ranks
`r_0 = 1, r_1, …, r_d`, left-unfolded orthonormal spatial cores `U_i` for `i < d`, and the final
`(d + 1)`-th latent coefficient core `lastCore ∈ ℝ^{r_d × numObs}`. -/
structure AccumTT (d : ℕ) (n : Fin d → ℕ) where
  /-- Number of accumulated observations along the `(d + 1)`-th mode. -/
  numObs : ℕ
  /-- Bond ranks `r_0, r_1, …, r_d` for the first `d` cores (with `r_0 = 1`). -/
  rank : Fin (d + 1) → ℕ
  /-- Left boundary rank condition `r_0 = 1`. -/
  rank_zero : rank 0 = 1
  /-- Left-unfolded orthonormal spatial cores `U_p ∈ ℝ^{(r_p n_p) × r_{p+1}}` for `p : Fin d`. -/
  coreU : (p : Fin d) → Matrix (Fin (rank p.castSucc) × Fin (n p)) (Fin (rank p.succ)) ℝ
  /-- Left-orthogonality invariant `(U_p)ᵀ * U_p = 1` for every spatial core `p : Fin d`. -/
  coreU_orth : ∀ p : Fin d, (coreU p).IsOrthonormalCols
  /-- Final `(d + 1)`-th TT-core `U_{d+1} ∈ ℝ^{r_d × numObs}` storing latent coordinates. -/
  lastCore : Matrix (Fin (rank (Fin.last d))) (Fin numObs) ℝ

namespace AccumTT

variable {d : ℕ} {n : Fin d → ℕ}

/-- Full `(d + 2)`-entry TT-rank profile `(r_0, …, r_d, 1)` of `A : AccumTT d n`. -/
@[expose] def fullRank (A : AccumTT d n) : Fin (d + 2) → ℕ :=
  Fin.snoc A.rank 1

@[simp, grind =]
theorem fullRank_castSucc (A : AccumTT d n) (k : Fin (d + 1)) :
    A.fullRank k.castSucc = A.rank k :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 A.rank k

@[simp, grind =]
theorem fullRank_last (A : AccumTT d n) : A.fullRank (Fin.last (d + 1)) = 1 :=
  Fin.snoc_last (α := fun _ ↦ ℕ) 1 A.rank

@[simp, grind =]
theorem fullRank_zero (A : AccumTT d n) : A.fullRank 0 = 1 := by
  change A.fullRank (0 : Fin (d + 1)).castSucc = 1
  rw [fullRank_castSucc, A.rank_zero]

/-- Nonzero left boundary rank instance `NeZero (A.rank 0)`. -/
instance instNeZeroRankZero (A : AccumTT d n) : NeZero (A.rank 0) :=
  ⟨by rw [A.rank_zero]; exact one_ne_zero⟩

/-- Nonzero left boundary rank instance `NeZero (A.fullRank 0)`. -/
instance instNeZeroFullRankZero (A : AccumTT d n) : NeZero (A.fullRank 0) :=
  ⟨by rw [A.fullRank_zero]; exact one_ne_zero⟩

/-- Nonzero right boundary rank instance `NeZero (A.fullRank (Fin.last (d + 1)))`. -/
instance instNeZeroFullRankLast (A : AccumTT d n) : NeZero (A.fullRank (Fin.last (d + 1))) :=
  ⟨by rw [A.fullRank_last]; exact one_ne_zero⟩

/-- Spatial slice matrix `G_p[s] ∈ ℝ^{r_p × r_{p+1}}` of core `p : Fin d` at mode index
`s : Fin (n p)`. -/
def spatialSlice (A : AccumTT d n) (p : Fin d) (s : Fin (n p)) :
    Matrix (Fin (A.rank p.castSucc)) (Fin (A.rank p.succ)) ℝ :=
  Matrix.of fun α β ↦ A.coreU p (α, s) β

/-- Definitional formula for `AccumTT.spatialSlice`. -/
theorem spatialSlice_def (A : AccumTT d n) (p : Fin d) (s : Fin (n p)) :
    A.spatialSlice p s = Matrix.of fun α β ↦ A.coreU p (α, s) β := by rfl

@[simp, grind =]
theorem spatialSlice_apply (A : AccumTT d n) (p : Fin d) (s : Fin (n p))
    (α : Fin (A.rank p.castSucc)) (β : Fin (A.rank p.succ)) :
    A.spatialSlice p s α β = A.coreU p (α, s) β := by rfl

/-- Left-prefix spatial contraction vector `G_0[i_0] * … * G_{k-1}[i_{k-1}]` for `k ≤ d`. -/
def spatialPrefixVec (A : AccumTT d n) :
    (k : ℕ) → (hk : k ≤ d) → SpatialIdx n → Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ
  | 0, _, _ => fun _ ↦ 1
  | k + 1, hk, i => fun β ↦
      ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        A.spatialPrefixVec k (Nat.le_of_succ_le hk) i α *
        A.coreU ⟨k, hk⟩ (α, i ⟨k, hk⟩) β

@[simp, grind =]
theorem spatialPrefixVec_zero (A : AccumTT d n) (h₀ : 0 ≤ d) (i : SpatialIdx n)
    (β : Fin (A.rank ⟨0, Nat.lt_succ_of_le h₀⟩)) :
    A.spatialPrefixVec 0 h₀ i β = 1 := by rfl

@[simp, grind =]
theorem spatialPrefixVec_succ (A : AccumTT d n) (k : ℕ) (hk : k + 1 ≤ d) (i : SpatialIdx n)
    (β : Fin (A.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    A.spatialPrefixVec (k + 1) hk i β =
      ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        A.spatialPrefixVec k (Nat.le_of_succ_le hk) i α *
        A.coreU ⟨k, hk⟩ (α, i ⟨k, hk⟩) β := by rfl

/-- Spatial basis matrix `Φ_k ∈ ℝ^{(∏_{q < k} n_q) × r_k}` obtained by contracting the first `k`
spatial cores of `A`. -/
def prefixBasisMat (A : AccumTT d n) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (TTPrefixIdx n k hk) (Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | k + 1, hk =>
      Matrix.of fun I β ↦
        ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          A.prefixBasisMat k (Nat.le_of_succ_le hk)
            (fun q : Fin k ↦ I (Fin.castLE (Nat.le_succ k) q)) α *
          A.coreU ⟨k, hk⟩ (α, I (Fin.last k)) β

@[simp, grind =]
theorem prefixBasisMat_zero (A : AccumTT d n) (h₀ : 0 ≤ d) :
    A.prefixBasisMat 0 h₀ = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem prefixBasisMat_succ_apply (A : AccumTT d n) (k : ℕ) (hk : k + 1 ≤ d)
    (I : TTPrefixIdx n (k + 1) hk) (β : Fin (A.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    A.prefixBasisMat (k + 1) hk I β =
      ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        A.prefixBasisMat k (Nat.le_of_succ_le hk)
          (fun q : Fin k ↦ I (Fin.castLE (Nat.le_succ k) q)) α *
        A.coreU ⟨k, hk⟩ (α, I (Fin.last k)) β := by rfl

/-- Bijection splitting `TTPrefixIdx n (k + 1) hk` into `TTPrefixIdx n k _ × Fin (n ⟨k, hk⟩)`. -/
def prefixStepEquiv (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) :
    TTPrefixIdx n (k + 1) hk ≃ TTPrefixIdx n k (Nat.le_of_succ_le hk) × Fin (n ⟨k, hk⟩) where
  toFun I :=
    (fun q : Fin k ↦ Fin.cast (by congr 1) (I (Fin.castLE (Nat.le_succ k) q)),
      Fin.cast (by congr 1) (I (Fin.last k)))
  invFun p q :=
    if hq : q.1 < k then
      Fin.cast (by congr 1) (p.1 ⟨q.1, hq⟩)
    else
      Fin.cast (by congr 1; ext; dsimp; omega) p.2
  left_inv I := by
    funext q
    by_cases hq : q.1 < k
    · simp only [hq, ↓reduceDIte]
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_cast]
      have hidx : Fin.castLE (Nat.le_succ k) ⟨q.1, hq⟩ = q := Fin.ext rfl
      rw [hidx]
    · simp only [hq, ↓reduceDIte]
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_cast]
      have hidx : Fin.last k = q := Fin.ext (by dsimp; omega)
      rw [hidx]
  right_inv p := by
    rcases p with ⟨I, x⟩
    refine Prod.ext (funext fun q ↦ ?_) ?_
    · apply Fin.ext
      simp [q.isLt]
    · apply Fin.ext
      simp

@[simp, grind =]
theorem prefixStepEquiv_symm_castLE (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d)
    (I : TTPrefixIdx n k (Nat.le_of_succ_le hk)) (x : Fin (n ⟨k, hk⟩)) (q : Fin k) :
    (prefixStepEquiv n k hk).symm (I, x) (Fin.castLE (Nat.le_succ k) q) = I q := by
  apply Fin.ext
  simp [prefixStepEquiv, q.isLt]

@[simp, grind =]
theorem prefixStepEquiv_symm_last (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d)
    (I : TTPrefixIdx n k (Nat.le_of_succ_le hk)) (x : Fin (n ⟨k, hk⟩)) :
    (prefixStepEquiv n k hk).symm (I, x) (Fin.last k) = x := by
  apply Fin.ext
  simp [prefixStepEquiv]

@[simp, grind =]
theorem prefixStepEquiv_symm_val_lt (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d)
    (I : TTPrefixIdx n k (Nat.le_of_succ_le hk)) (x : Fin (n ⟨k, hk⟩))
    {q : Fin (k + 1)} (hq : q.1 < k) :
    (((prefixStepEquiv n k hk).symm (I, x) q : Fin _) : ℕ) = (I ⟨q.1, hq⟩).1 := by
  simp [prefixStepEquiv, hq]

@[simp, grind =]
theorem prefixStepEquiv_symm_val_not_lt (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d)
    (I : TTPrefixIdx n k (Nat.le_of_succ_le hk)) (x : Fin (n ⟨k, hk⟩))
    {q : Fin (k + 1)} (hq : ¬ q.1 < k) :
    (((prefixStepEquiv n k hk).symm (I, x) q : Fin _) : ℕ) = x.1 := by
  simp [prefixStepEquiv, hq]

/-- Every spatial prefix basis matrix `A.prefixBasisMat k hk` has orthonormal columns. -/
theorem isOrthonormalCols_prefixBasisMat (A : AccumTT d n) (k : ℕ) (hk : k ≤ d) :
    (A.prefixBasisMat k hk).IsOrthonormalCols := by
  induction k with
  | zero =>
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hr0 : A.rank ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := A.rank_zero
    have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    subst hab
    rw [prefixBasisMat_zero, Matrix.mul_apply, Matrix.one_apply_eq]
    have huniv : (Finset.univ : Finset (TTPrefixIdx n 0 hk)) = {fun q ↦ Fin.elim0 q} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext q; exact Fin.elim0 q
    rw [huniv, Finset.sum_singleton, Matrix.transpose_apply, Matrix.of_apply, one_mul]
  | succ k ih =>
    let Ustep : Matrix
        (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin (n ⟨k, hk⟩))
        (Fin (A.rank ⟨k + 1, Nat.lt_succ_of_le hk⟩)) ℝ :=
      A.coreU ⟨k, hk⟩
    have hstep : (A.prefixBasisMat (k + 1) hk).submatrix (prefixStepEquiv n k hk).symm id =
        (A.prefixBasisMat k (Nat.le_of_succ_le hk) ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hk⟩)) (Fin (n ⟨k, hk⟩)) ℝ)) * Ustep := by
      ext ⟨I, x⟩ β
      rw [Matrix.submatrix_apply, id_eq, prefixBasisMat_succ_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · have hI : (fun q : Fin k ↦
            (prefixStepEquiv n k hk).symm (I, x) (Fin.castLE (Nat.le_succ k) q)) = I := by
          funext q; apply Fin.ext; simp [prefixStepEquiv, q.isLt]
        have hx : (prefixStepEquiv n k hk).symm (I, x) (Fin.last k) = x := by
          apply Fin.ext
          simp [prefixStepEquiv]
        rw [hI, hx, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      · intro y _ hy
        rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hy), mul_zero, zero_mul]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have hUorth : Ustep.IsOrthonormalCols := A.coreU_orth ⟨k, hk⟩
    have hKorth : ((A.prefixBasisMat k (Nat.le_of_succ_le hk) ⊗ₖ
        (1 : Matrix (Fin (n ⟨k, hk⟩)) (Fin (n ⟨k, hk⟩)) ℝ)) * Ustep).IsOrthonormalCols :=
      ((ih (Nat.le_of_succ_le hk)).kronecker Matrix.isOrthonormalCols_one).mul hUorth
    rw [← hstep] at hKorth
    have hback := hKorth.submatrix_left (prefixStepEquiv n k hk)
    simpa [Matrix.submatrix_submatrix] using hback

/-- `spatialPrefixVec` coincides entrywise with `prefixBasisMat`. -/
theorem spatialPrefixVec_eq_prefixBasisMat (A : AccumTT d n) (k : ℕ) (hk : k ≤ d)
    (i : SpatialIdx n) (β : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) :
    A.spatialPrefixVec k hk i β =
      A.prefixBasisMat k hk (fun q : Fin k ↦ i (Fin.castLE hk q)) β := by
  induction k with
  | zero =>
    rw [spatialPrefixVec_zero, prefixBasisMat_zero, Matrix.of_apply]
  | succ k ih =>
    rw [spatialPrefixVec_succ, prefixBasisMat_succ_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) α]
    rfl

/-- Full spatial basis matrix `Φ_d ∈ ℝ^{(∏_{p < d} n_p) × r_d}` contracting all `d` spatial
cores. -/
def fullSpatialBasis (A : AccumTT d n) : Matrix (SpatialIdx n) (Fin (A.rank (Fin.last d))) ℝ :=
  Matrix.of fun i β ↦ A.spatialPrefixVec d le_rfl i β

/-- Definitional formula for `AccumTT.fullSpatialBasis`. -/
theorem fullSpatialBasis_def (A : AccumTT d n) :
    A.fullSpatialBasis = Matrix.of fun i β ↦ A.spatialPrefixVec d le_rfl i β := by rfl

@[simp, grind =]
theorem fullSpatialBasis_apply (A : AccumTT d n) (i : SpatialIdx n)
    (β : Fin (A.rank (Fin.last d))) :
    A.fullSpatialBasis i β = A.spatialPrefixVec d le_rfl i β := by rfl

/-- The full spatial basis matrix `A.fullSpatialBasis` has orthonormal columns. -/
theorem isOrthonormalCols_fullSpatialBasis (A : AccumTT d n) :
    A.fullSpatialBasis.IsOrthonormalCols := by
  have heq : A.fullSpatialBasis =
      (A.prefixBasisMat d le_rfl).submatrix (fun i q ↦ i q) id := by
    ext i β
    rw [fullSpatialBasis_apply, Matrix.submatrix_apply, id_eq,
      spatialPrefixVec_eq_prefixBasisMat A d le_rfl i β]
    rfl
  rw [heq]
  exact (A.isOrthonormalCols_prefixBasisMat d le_rfl).submatrix_left (Equiv.refl _)

/-- Embedding `A : AccumTT d n` as a canonical `(d + 1)`-mode `TensorTrain.TTDecomposition`. -/
def toTTDecomposition (A : AccumTT d n) :
    TTDecomposition (d + 1) (batchDim n A.numObs) A.fullRank ℝ where
  cores p :=
    Fin.lastCases
      (fun α s _ ↦
        A.lastCore
          (Fin.cast (fullRank_castSucc A (Fin.last d)) α)
          (Fin.cast (batchDim_last n A.numObs) s))
      (fun q α s β ↦
        A.coreU q
          (Fin.cast (fullRank_castSucc A q.castSucc) α,
            Fin.cast (batchDim_castSucc n A.numObs q) s)
          (Fin.cast (fullRank_castSucc A q.succ) β))
      p

/-- Evaluating the accumulation tensor represented by `A : AccumTT d n` as a
`BatchTensor n A.numObs`, obtained by contracting `A.fullSpatialBasis` with `A.lastCore`. -/
def evalBatch (A : AccumTT d n) : BatchTensor n A.numObs :=
  fun i j ↦ (A.fullSpatialBasis * A.lastCore) i j

/-- Definitional formula for `AccumTT.evalBatch`. -/
theorem evalBatch_def (A : AccumTT d n) :
    A.evalBatch = fun i j ↦ (A.fullSpatialBasis * A.lastCore) i j := by rfl

@[simp, grind =]
theorem evalBatch_apply (A : AccumTT d n) (i : SpatialIdx n) (j : Fin A.numObs) :
    A.evalBatch i j =
      ∑ α : Fin (A.rank (Fin.last d)), A.fullSpatialBasis i α * A.lastCore α j := by
  change (A.fullSpatialBasis * A.lastCore) i j = _
  rw [Matrix.mul_apply]

/-- `A.toTTDecomposition.eval` coincides entrywise with `batchToTensor A.evalBatch`. -/
theorem toTTDecomposition_eval_eq_evalBatch (A : AccumTT d n)
    (I : (p : Fin (d + 1)) → Fin (batchDim n A.numObs p)) :
    A.toTTDecomposition.eval I =
      A.evalBatch (batchIdxEquiv n A.numObs I).1 (batchIdxEquiv n A.numObs I).2 := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d)
      (β : Fin (A.fullRank ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩)),
      A.toTTDecomposition.prefixMat k (Nat.le_succ_of_le hk) I
        ⟨0, NeZero.pos (A.fullRank 0)⟩ β =
        A.spatialPrefixVec k hk (batchIdxEquiv n A.numObs I).1
          (Fin.cast (by
            change A.fullRank (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (d + 1)).castSucc = _
            exact fullRank_castSucc A ⟨k, Nat.lt_succ_of_le hk⟩) β) := by
    intro k hk
    induction k with
    | zero =>
      intro β
      rw [TTDecomposition.prefixMat_zero, spatialPrefixVec_zero]
      have h0 : A.fullRank ⟨0, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩ = 1 := A.fullRank_zero
      have hβ : β = ⟨0, NeZero.pos (A.fullRank 0)⟩ := Fin.ext (by have := β.isLt; omega)
      rw [hβ, Matrix.one_apply_eq]
    | succ k ih =>
      intro β
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, spatialPrefixVec_succ]
      let e : Fin (A.fullRank ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_of_succ_le hk))⟩) ≃
          Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) :=
        finCongr (by
          change A.fullRank
            (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (d + 1)).castSucc = _
          exact fullRank_castSucc A _)
      refine Fintype.sum_equiv e _ _ fun α ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) α]
      congr 1
      rw [TTDecomposition.slice_apply]
      change A.toTTDecomposition.cores (⟨k, hk⟩ : Fin d).castSucc α
          (I (⟨k, hk⟩ : Fin d).castSucc) β = _
      simp only [toTTDecomposition, Fin.lastCases_castSucc]
      rfl
  rw [TTDecomposition.eval_eq_last_core, evalBatch_apply]
  let e : Fin (A.fullRank ⟨d, Nat.lt_succ_of_le (Nat.le_succ d)⟩) ≃ Fin (A.rank (Fin.last d)) :=
    finCongr (by
      change A.fullRank (Fin.last d).castSucc = A.rank (Fin.last d)
      exact fullRank_castSucc A (Fin.last d))
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  rw [hpref d le_rfl α, fullSpatialBasis_apply]
  congr 1
  simp only [toTTDecomposition, Fin.lastCases_last, batchIdxEquiv_snd]
  rfl

/-- Canonical `(d + 1)`-mode `Matrix.frobeniusNorm` distance to `A.toTTDecomposition.eval` equals
`batchFrobNorm (X - A.evalBatch)`. -/
theorem toTTDecomposition_frobeniusNorm_sub (A : AccumTT d n) (X : BatchTensor n A.numObs) :
    Matrix.frobeniusNorm (batchToTensor X - A.toTTDecomposition.eval) =
      batchFrobNorm (X - A.evalBatch) := by
  have heq : A.toTTDecomposition.eval = batchToTensor A.evalBatch :=
    funext (A.toTTDecomposition_eval_eq_evalBatch)
  rw [heq, ← batchToTensor_sub, batchFrobNorm_eq_frobeniusNorm]

/-- Extracting a sub-batch of `m` observations indexed by `cols : Fin m → Fin A.numObs` from
`A : AccumTT d n`. -/
def extractCols (A : AccumTT d n) {m : ℕ} (cols : Fin m → Fin A.numObs) : BatchTensor n m :=
  fun i j ↦ A.evalBatch i (cols j)

/-- Definitional formula for `AccumTT.extractCols`. -/
theorem extractCols_def (A : AccumTT d n) {m : ℕ} (cols : Fin m → Fin A.numObs) :
    A.extractCols cols = fun i j ↦ A.evalBatch i (cols j) := by rfl

@[simp, grind =]
theorem extractCols_apply (A : AccumTT d n) {m : ℕ} (cols : Fin m → Fin A.numObs)
    (i : SpatialIdx n) (j : Fin m) :
    A.extractCols cols i j = A.evalBatch i (cols j) := by rfl

/-- Evaluating a single observation `j : Fin A.numObs` extracted from `A`. -/
def extractObs (A : AccumTT d n) (j : Fin A.numObs) : SpatialIdx n → ℝ :=
  fun i ↦ A.evalBatch i j

/-- Definitional formula for `AccumTT.extractObs`. -/
theorem extractObs_def (A : AccumTT d n) (j : Fin A.numObs) :
    A.extractObs j = fun i ↦ A.evalBatch i j := by rfl

@[simp, grind =]
theorem extractObs_apply (A : AccumTT d n) (j : Fin A.numObs) (i : SpatialIdx n) :
    A.extractObs j i = A.evalBatch i j := by rfl

/-- Matrix form of `extractCols`:
`Matrix.of (A.extractCols cols) = A.fullSpatialBasis * A.lastCore.submatrix id cols`. -/
theorem matrix_extractCols (A : AccumTT d n) {m : ℕ} (cols : Fin m → Fin A.numObs) :
    Matrix.of (A.extractCols cols) = A.fullSpatialBasis * A.lastCore.submatrix id cols := by
  ext i j
  simp [extractCols_def, evalBatch_apply, Matrix.mul_apply]

/-- Sequential orthogonal projection `projectLatent A Y ∈ ℝ^{r_d × m}` of a batch tensor
`Y : BatchTensor n m` onto the first `d` left-orthogonal cores of `A`. -/
def projectLatent (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    Matrix (Fin (A.rank (Fin.last d))) (Fin m) ℝ :=
  A.fullSpatialBasisᵀ * Matrix.of Y

/-- Definitional formula for `AccumTT.projectLatent`. -/
theorem projectLatent_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    A.projectLatent Y = A.fullSpatialBasisᵀ * Matrix.of Y := by rfl

@[simp, grind =]
theorem projectLatent_apply (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (α : Fin (A.rank (Fin.last d))) (j : Fin m) :
    A.projectLatent Y α j = ∑ i : SpatialIdx n, A.fullSpatialBasis i α * Y i j := by
  rw [projectLatent_def, Matrix.mul_apply]
  rfl

/-- Reconstructed approximation of a batch tensor `Y` using the existing first `d` spatial cores of
`A`. -/
def projectApprox (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) : BatchTensor n m :=
  fun i j ↦ (A.fullSpatialBasis * A.projectLatent Y) i j

/-- Definitional formula for `AccumTT.projectApprox`. -/
theorem projectApprox_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    A.projectApprox Y = fun i j ↦ (A.fullSpatialBasis * A.projectLatent Y) i j := by rfl

@[simp, grind =]
theorem projectApprox_apply (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (i : SpatialIdx n) (j : Fin m) :
    A.projectApprox Y i j =
      ∑ α : Fin (A.rank (Fin.last d)), A.fullSpatialBasis i α * A.projectLatent Y α j := by
  change (A.fullSpatialBasis * A.projectLatent Y) i j = _
  rw [Matrix.mul_apply]

/-- Matrix form of `projectApprox`: `Matrix.of (A.projectApprox Y) = Φ_d * (Φ_dᵀ * Y)`. -/
theorem matrix_projectApprox (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    Matrix.of (A.projectApprox Y) = A.fullSpatialBasis * A.projectLatent Y := by rfl

/-- Orthogonal projection Pythagorean identity for `projectApprox`: for any latent matrix
`C ∈ ℝ^{r_d × m}`,
`‖Y - Φ_d * C‖_F^2 = ‖Y - projectApprox A Y‖_F^2 + ‖projectLatent A Y - C‖_F^2`. -/
theorem pythagoras_projectApprox (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (C : Matrix (Fin (A.rank (Fin.last d))) (Fin m) ℝ) :
    ‖Matrix.of Y - A.fullSpatialBasis * C‖ ^ 2 =
      batchFrobNorm (Y - A.projectApprox Y) ^ 2 + ‖A.projectLatent Y - C‖ ^ 2 := by
  have hY : Matrix.of Y = A.fullSpatialBasis * A.projectLatent Y +
      orthResidual A.fullSpatialBasis (Matrix.of Y) :=
    (orthResidual_add_proj A.fullSpatialBasis (Matrix.of Y)).symm
  have horth := transpose_mul_orthResidual A.isOrthonormalCols_fullSpatialBasis (Matrix.of Y)
  have hpyth := pythagoras_orthCols_sub A.isOrthonormalCols_fullSpatialBasis hY horth (B_hat := C)
  have hres : orthResidual A.fullSpatialBasis (Matrix.of Y) =
      Matrix.of (Y - A.projectApprox Y) := by
    rw [orthResidual_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rfl
  rw [hpyth, hres, batchFrobNorm_def]

/-- Appending `A.projectLatent Y` horizontally to `A.lastCore` without modifying the first `d`
spatial cores, producing an updated `AccumTT d n` with `A.numObs + m` observations. -/
@[expose] def appendProjected (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) : AccumTT d n where
  numObs := A.numObs + m
  rank := A.rank
  rank_zero := A.rank_zero
  coreU := A.coreU
  coreU_orth := A.coreU_orth
  lastCore := appendCols A.lastCore (A.projectLatent Y)

private lemma fullSpatialBasis_appendProjected (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    (A.appendProjected Y).fullSpatialBasis = A.fullSpatialBasis := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (i : SpatialIdx n)
      (β : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)),
      (A.appendProjected Y).spatialPrefixVec k hk i β = A.spatialPrefixVec k hk i β := by
    intro k hk i
    induction k with
    | zero => intro β; rfl
    | succ k ih =>
      intro β
      change ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          (A.appendProjected Y).spatialPrefixVec k (Nat.le_of_succ_le hk) i α *
          A.coreU ⟨k, hk⟩ (α, i ⟨k, hk⟩) β =
        ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          A.spatialPrefixVec k (Nat.le_of_succ_le hk) i α *
          A.coreU ⟨k, hk⟩ (α, i ⟨k, hk⟩) β
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) α]
  ext i β
  exact hpref d le_rfl i β

/-- Prior observations are unchanged under `appendProjected`. -/
theorem appendProjected_extractOld (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    (A.appendProjected Y).extractCols (Fin.castAdd m) = A.evalBatch := by
  funext i j
  change ∑ α : Fin (A.rank (Fin.last d)),
      (A.appendProjected Y).fullSpatialBasis i α *
      appendCols A.lastCore (A.projectLatent Y) α (Fin.castAdd m j) =
    ∑ α : Fin (A.rank (Fin.last d)), A.fullSpatialBasis i α * A.lastCore α j
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fullSpatialBasis_appendProjected, appendCols_apply_castAdd]

/-- Newly appended observations under `appendProjected` equal `A.projectApprox Y`. -/
theorem appendProjected_extractNew (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    (A.appendProjected Y).extractCols (Fin.natAdd A.numObs) = A.projectApprox Y := by
  funext i j
  change ∑ α : Fin (A.rank (Fin.last d)),
      (A.appendProjected Y).fullSpatialBasis i α *
      appendCols A.lastCore (A.projectLatent Y) α (Fin.natAdd A.numObs j) =
    ∑ α : Fin (A.rank (Fin.last d)), A.fullSpatialBasis i α * A.projectLatent Y α j
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fullSpatialBasis_appendProjected, appendCols_apply_natAdd]

end AccumTT

end AccumTTSection

end Papers.arxiv_2211_12487

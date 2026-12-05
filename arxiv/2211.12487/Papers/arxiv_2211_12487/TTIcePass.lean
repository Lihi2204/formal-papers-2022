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

public import Papers.arxiv_2211_12487.AccumTT
public import Papers.arxiv_2211_12487.ResidualSVD

/-!
# Sequential Left-to-Right Core-Expansion Sweep for TT-ICE

Arbitrary-dimension inductive sweep (`TtIceSweep`, `ttIcePassBase`, `ttIcePassStep`, `ttIcePass`)
processing the first `d` spatial modes of a streamed batch tensor `Y : BatchTensor n m` against a
left-orthogonal accumulation `A : AccumTT d n` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12487.BatchSuffixIdx`, `Papers.arxiv_2211_12487.ttSuffixStepEquiv`,
  `Papers.arxiv_2211_12487.reshapeStep`, `Papers.arxiv_2211_12487.ttSuffixZeroEquiv`,
  `Papers.arxiv_2211_12487.initBatchMat`, `Papers.arxiv_2211_12487.partialPrefixVec`:
  mode-by-mode suffix reshaping and prefix contractions with Frobenius isometry identities.
* `Papers.arxiv_2211_12487.TtIceSweep`, `Papers.arxiv_2211_12487.ttIcePassBase`,
  `Papers.arxiv_2211_12487.ttIcePassStep`, `Papers.arxiv_2211_12487.ttIcePass`:
  inductive left-to-right core-expansion sweep maintaining left-orthogonality, upper-block-
  triangular core extension, and the recursive Pythagorean Frobenius error bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 3.1 (Algorithm 1 `\label{alg:TT-ICE}`, `\eqref{eq:first_resid}`, `\eqref{eq:svdfirst}`,
  `\eqref{eq:coreexpansion}`, `\eqref{eq:ukpad}`, `\eqref{eq:project_further}`,
  `\eqref{eq:ithresidual}`)
* Section 3.2 (inductive step of Theorem 3.1, `\eqref{eq:residualfirstdimension}`–
  `\eqref{eq:residuallastdimension}`)

## Formalization Notes

See `README.md#formalization-notes`. Note also the typographical index slip in prose equation
`\eqref{eq:ithresidual}` (`R_i^k, U_i` written for `R_{i+1}^k, U_{i+1}`, whereas Algorithm 1 Line
12 writes `R_{i+1}^k = (I - U_{i+1}^{k,pad} (U_{i+1}^{k,pad})^T) Y_{i+1}`).
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace
open Matrix TensorTrain

/-- Suffix multi-index for the trailing `d - k` spatial modes together with the batch index
`Fin m`. -/
abbrev BatchSuffixIdx {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (k : ℕ) : Type :=
  TTSuffixIdx n k × Fin m

private lemma fin_dep_val_eq {α : Type*} {m : α → ℕ} {a b : α} (f : (x : α) → Fin (m x))
    (h : a = b) : (f a : ℕ) = f b := by subst h; rfl

/-- Step-splitting equivalence unpacking `TTSuffixIdx n k` (`k < d`) into the active mode
`Fin (n ⟨k, hk⟩)` and the remaining suffix `TTSuffixIdx n (k + 1)`. -/
def ttSuffixStepEquiv {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k < d) :
    TTSuffixIdx n k ≃ Fin (n ⟨k, hk⟩) × TTSuffixIdx n (k + 1) where
  toFun J :=
    (Fin.cast (congrArg n (Fin.ext (Nat.add_zero k))) (J ⟨0, by omega⟩),
      fun q ↦ Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (J ⟨q.1 + 1, by omega⟩))
  invFun p q :=
    if hq : q.1 = 0 then
      Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) p.1
    else
      Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (p.2 ⟨q.1 - 1, by omega⟩)
  left_inv J := by
    funext q
    by_cases hq : q.1 = 0
    · simp only [hq, ↓reduceDIte]
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_cast]
      exact fin_dep_val_eq J (Fin.ext hq.symm)
    · simp only [hq, ↓reduceDIte]
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_cast]
      exact fin_dep_val_eq J (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨x, J⟩
    refine Prod.ext ?_ (funext fun q ↦ ?_)
    · apply Fin.ext; simp
    · apply Fin.ext
      have hne : q.1 + 1 ≠ 0 := Nat.succ_ne_zero q.1
      simp only [hne, ↓reduceDIte, Fin.val_cast]
      exact fin_dep_val_eq J (Fin.ext (Nat.add_sub_cancel q.1 1))

@[simp, grind =]
theorem ttSuffixStepEquiv_symm_val_zero {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k < d)
    (x : Fin (n ⟨k, hk⟩)) (J : TTSuffixIdx n (k + 1)) (h0 : 0 < d - k) :
    (((ttSuffixStepEquiv n k hk).symm (x, J) ⟨0, h0⟩ : Fin _) : ℕ) = x.1 := by
  simp [ttSuffixStepEquiv]

@[simp, grind =]
theorem ttSuffixStepEquiv_symm_val_succ {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k < d)
    (x : Fin (n ⟨k, hk⟩)) (J : TTSuffixIdx n (k + 1)) (q : Fin (d - (k + 1))) :
    (((ttSuffixStepEquiv n k hk).symm (x, J) ⟨q.1 + 1, by omega⟩ : Fin _) : ℕ) = (J q).1 := by
  simp [ttSuffixStepEquiv]

/-- Reshaping operator moving the active mode `Fin (n ⟨k, hk⟩)` from the column suffix index of
`B : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ` (`k < d`) into the row index
`Fin r × Fin (n ⟨k, hk⟩)`. -/
def reshapeStep {d : ℕ} {n : Fin d → ℕ} {m r : ℕ} (k : ℕ) (hk : k < d)
    (B : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ) :
    Matrix (Fin r × Fin (n ⟨k, hk⟩)) (BatchSuffixIdx n m (k + 1)) ℝ :=
  Matrix.of fun ⟨α, x⟩ ⟨J, col⟩ ↦ B α ((ttSuffixStepEquiv n k hk).symm (x, J), col)

/-- Definitional formula for `reshapeStep`. -/
theorem reshapeStep_def {d : ℕ} {n : Fin d → ℕ} {m r : ℕ} (k : ℕ) (hk : k < d)
    (B : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ) :
    reshapeStep k hk B =
      Matrix.of fun ⟨α, x⟩ ⟨J, col⟩ ↦ B α ((ttSuffixStepEquiv n k hk).symm (x, J), col) := by rfl

@[simp, grind =]
theorem reshapeStep_apply {d : ℕ} {n : Fin d → ℕ} {m r : ℕ} (k : ℕ) (hk : k < d)
    (B : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ)
    (α : Fin r) (x : Fin (n ⟨k, hk⟩)) (J : TTSuffixIdx n (k + 1)) (col : Fin m) :
    reshapeStep k hk B (α, x) (J, col) =
      B α ((ttSuffixStepEquiv n k hk).symm (x, J), col) := by rfl

@[simp, grind =]
theorem reshapeStep_sub {d : ℕ} {n : Fin d → ℕ} {m r : ℕ} (k : ℕ) (hk : k < d)
    (B₁ B₂ : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ) :
    reshapeStep k hk (B₁ - B₂) = reshapeStep k hk B₁ - reshapeStep k hk B₂ := by
  ext ⟨α, x⟩ ⟨J, col⟩
  rfl

/-- `reshapeStep` preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_reshapeStep {d : ℕ} {n : Fin d → ℕ} {m r : ℕ} (k : ℕ) (hk : k < d)
    (B : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ) :
    ‖reshapeStep k hk B‖ ^ 2 = ‖B‖ ^ 2 := by
  let e := ttSuffixStepEquiv n k hk
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 :
      ∑ x : Fin (n ⟨k, hk⟩), ∑ p : BatchSuffixIdx n m (k + 1),
          (reshapeStep k hk B (α, x) p) ^ 2 =
        ∑ p : Fin (n ⟨k, hk⟩) × TTSuffixIdx n (k + 1),
          ∑ col : Fin m, (B α (e.symm p, col)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, e.symm.sum_comp (fun J ↦ ∑ col : Fin m, (B α (J, col)) ^ 2),
    ← Fintype.sum_prod_type (fun p : BatchSuffixIdx n m k ↦ (B α p) ^ 2)]

/-- `reshapeStep` is a Frobenius norm isometry. -/
theorem frobenius_norm_reshapeStep {d : ℕ} {n : Fin d → ℕ} {m r : ℕ} (k : ℕ) (hk : k < d)
    (B : Matrix (Fin r) (BatchSuffixIdx n m k) ℝ) :
    ‖reshapeStep k hk B‖ = ‖B‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_reshapeStep k hk B)

/-- Equivalence identifying `TTSuffixIdx n 0` with `SpatialIdx n`. -/
def ttSuffixZeroEquiv {d : ℕ} (n : Fin d → ℕ) : TTSuffixIdx n 0 ≃ SpatialIdx n where
  toFun J p := Fin.cast (by congr 1; ext; simp) (J ⟨p.1, by omega⟩)
  invFun i q := Fin.cast (by congr 1; ext; simp) (i ⟨q.1, by omega⟩)
  left_inv J := by funext q; apply Fin.ext; simp
  right_inv i := by funext p; apply Fin.ext; simp

@[simp, grind =]
theorem ttSuffixZeroEquiv_val {d : ℕ} (n : Fin d → ℕ) (J : TTSuffixIdx n 0) (p : Fin d) :
    ((ttSuffixZeroEquiv n J p : Fin (n p)) : ℕ) = (J ⟨p.1, by omega⟩).1 := by
  simp [ttSuffixZeroEquiv]

@[simp, grind =]
theorem ttSuffixZeroEquiv_symm_val {d : ℕ} (n : Fin d → ℕ) (i : SpatialIdx n) (q : Fin (d - 0)) :
    (((ttSuffixZeroEquiv n).symm i q : Fin _) : ℕ) = (i ⟨q.1, by omega⟩).1 := by
  simp [ttSuffixZeroEquiv]

/-- Initial matrix `Y_0 ∈ ℝ^{1 × (∏ n_p ⋅ m)}` wrapping a batch tensor `Y : BatchTensor n m`
prior to the first core update. -/
def initBatchMat {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    Matrix (Fin 1) (BatchSuffixIdx n m 0) ℝ :=
  Matrix.of fun _ ⟨J, col⟩ ↦ Y (ttSuffixZeroEquiv n J) col

/-- Definitional formula for `initBatchMat`. -/
theorem initBatchMat_def {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    initBatchMat Y = Matrix.of fun _ ⟨J, col⟩ ↦ Y (ttSuffixZeroEquiv n J) col := by rfl

@[simp, grind =]
theorem initBatchMat_apply {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m)
    (α : Fin 1) (J : TTSuffixIdx n 0) (col : Fin m) :
    initBatchMat Y α (J, col) = Y (ttSuffixZeroEquiv n J) col := by rfl

@[simp, grind =]
theorem initBatchMat_sub {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y₁ Y₂ : BatchTensor n m) :
    initBatchMat (Y₁ - Y₂) = initBatchMat Y₁ - initBatchMat Y₂ := by
  ext α ⟨J, col⟩
  rfl

/-- `initBatchMat` preserves the squared Frobenius norm of a batch tensor. -/
theorem frobenius_norm_sq_initBatchMat {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (Y : BatchTensor n m) :
    ‖initBatchMat Y‖ ^ 2 = batchFrobNorm Y ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fintype.sum_prod_type, batchFrobNorm_sq]
  simpa [initBatchMat_apply] using
    (ttSuffixZeroEquiv n).sum_comp fun i : SpatialIdx n ↦ ∑ col : Fin m, (Y i col) ^ 2

/-- Prefix contraction vector of a partial core family `coreU` of length `k ≤ d`. -/
def partialPrefixVec {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k ≤ d)
    (r : Fin (k + 1) → ℕ)
    (coreU : (p : Fin k) →
      Matrix (Fin (r p.castSucc) × Fin (n ⟨p.1, by omega⟩)) (Fin (r p.succ)) ℝ) :
    (j : ℕ) → (hj : j ≤ k) → SpatialIdx n → Fin (r ⟨j, Nat.lt_succ_of_le hj⟩) → ℝ
  | 0, _, _ => fun _ ↦ 1
  | j + 1, hj, i => fun β ↦
      ∑ α : Fin (r ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        partialPrefixVec hk r coreU j (Nat.le_of_succ_le hj) i α *
        coreU ⟨j, hj⟩ (α, i ⟨j, by omega⟩) β

@[simp, grind =]
theorem partialPrefixVec_zero {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k ≤ d)
    (r : Fin (k + 1) → ℕ)
    (coreU : (p : Fin k) →
      Matrix (Fin (r p.castSucc) × Fin (n ⟨p.1, by omega⟩)) (Fin (r p.succ)) ℝ)
    (h₀ : 0 ≤ k) (i : SpatialIdx n) (β : Fin (r ⟨0, Nat.lt_succ_of_le h₀⟩)) :
    partialPrefixVec hk r coreU 0 h₀ i β = 1 := by rfl

@[simp, grind =]
theorem partialPrefixVec_succ {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k ≤ d)
    (r : Fin (k + 1) → ℕ)
    (coreU : (p : Fin k) →
      Matrix (Fin (r p.castSucc) × Fin (n ⟨p.1, by omega⟩)) (Fin (r p.succ)) ℝ)
    (j : ℕ) (hj : j + 1 ≤ k) (i : SpatialIdx n)
    (β : Fin (r ⟨j + 1, Nat.lt_succ_of_le hj⟩)) :
    partialPrefixVec hk r coreU (j + 1) hj i β =
      ∑ α : Fin (r ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        partialPrefixVec hk r coreU j (Nat.le_of_succ_le hj) i α *
        coreU ⟨j, hj⟩ (α, i ⟨j, by omega⟩) β := by rfl

/-- Partial left-to-right TT-ICE core-expansion decomposition up to mode `k ≤ d`, recording the
rank increments, updated left-orthonormal spatial cores, projected suffix matrix `projMat`, and
recursive Pythagorean Frobenius error inequality. -/
structure TtIceSweep {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (k : ℕ) (hk : k ≤ d) where
  /-- Rank increment added at bond `j` (`0 ≤ j ≤ k`), with `addRank 0 = 0`. -/
  addRank : Fin (k + 1) → ℕ
  /-- Zero added rank at the left boundary (`r_0^{k+1} = r_0^k = 1`). -/
  addRank_zero : addRank 0 = 0
  /-- Updated left-unfolded spatial cores `U_p^{k+1}` for `p < k`. -/
  coreU : (p : Fin k) →
    Matrix
      (Fin (A.rank ⟨p.1, by omega⟩ + addRank p.castSucc) × Fin (n ⟨p.1, by omega⟩))
      (Fin (A.rank ⟨p.1 + 1, by omega⟩ + addRank p.succ)) ℝ
  /-- Left-orthogonality of each updated spatial core `U_p^{k+1}` (`p < k`). -/
  coreU_orth : ∀ p : Fin k, (coreU p).IsOrthonormalCols
  /-- Upper-block-triangular core extension: leading columns equal the zero-padded old cores. -/
  coreU_castAdd : ∀ (p : Fin k) (α : Fin (A.rank ⟨p.1, by omega⟩ + addRank p.castSucc))
      (x : Fin (n ⟨p.1, by omega⟩)) (β : Fin (A.rank ⟨p.1 + 1, by omega⟩)),
      coreU p (α, x) (Fin.castAdd (addRank p.succ) β) =
        padCoreRows (rAdd := addRank p.castSucc) (A.coreU ⟨p.1, by omega⟩) (α, x) β
  /-- Projected suffix matrix `B_k ∈ ℝ^{r_k^{k+1} × (∏_{q ≥ k} n_q ⋅ m)}` after mode `k`. -/
  projMat : Matrix (Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩ + addRank (Fin.last k)))
    (BatchSuffixIdx n m k) ℝ
  /-- Recursive squared Frobenius error bound: contracting any candidate matrix `Bhat` at cut `k`
  with the first `k` updated cores incurs error at most
  `∑_{p < k} eps_p^2 + ‖projMat - Bhat‖_F^2`. -/
  step_error_le :
    ∀ (Bhat : Matrix (Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩ + addRank (Fin.last k)))
        (BatchSuffixIdx n m k) ℝ),
      let r : Fin (k + 1) → ℕ := fun j ↦ A.rank ⟨j.1, by omega⟩ + addRank j
      let Yhat : BatchTensor n m := fun i col ↦
        ∑ β : Fin (r (Fin.last k)),
          partialPrefixVec hk r coreU k le_rfl i β *
          Bhat β (fun q : Fin (d - k) ↦ i ⟨k + q.1, by omega⟩, col)
      batchFrobNorm (Y - Yhat) ^ 2 ≤
        (∑ p : Fin k, (eps ⟨p.1, by omega⟩) ^ 2) + ‖projMat - Bhat‖ ^ 2

/-- Initial `k = 0` sweep decomposition prior to processing the first spatial mode. -/
@[expose] def ttIcePassBase {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) :
    TtIceSweep A Y eps 0 (Nat.zero_le d) where
  addRank := fun _ ↦ 0
  addRank_zero := rfl
  coreU := fun p ↦ Fin.elim0 p
  coreU_orth := fun p ↦ Fin.elim0 p
  coreU_castAdd := fun p ↦ Fin.elim0 p
  projMat := (initBatchMat Y).submatrix
    (finCongr (by have h0 : A.rank ⟨0, Nat.zero_lt_succ d⟩ = 1 := A.rank_zero; omega)) id
  step_error_le := by
    intro Bhat r Yhat
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have hr0 : A.rank ⟨0, Nat.zero_lt_succ d⟩ + 0 = 1 := by
      have h0 : A.rank ⟨0, Nat.zero_lt_succ d⟩ = 1 := A.rank_zero; omega
    have hEq : batchFrobNorm (Y - Yhat) ^ 2 =
        ‖(initBatchMat Y).submatrix (finCongr hr0) id - Bhat‖ ^ 2 := by
      have hsub : (initBatchMat Y).submatrix (finCongr hr0) id - Bhat =
          (initBatchMat (Y - Yhat)).submatrix (finCongr hr0) id := by
        ext α ⟨J, col⟩
        have hα0 : α = ⟨0, by omega⟩ := Fin.ext (by have := α.isLt; omega)
        subst hα0
        have hYhat : Yhat (ttSuffixZeroEquiv n J) col = Bhat ⟨0, by omega⟩ (J, col) := by
          change ∑ β : Fin (A.rank ⟨0, Nat.zero_lt_succ d⟩ + 0),
              1 * Bhat β (fun q : Fin (d - 0) ↦ (ttSuffixZeroEquiv n J) ⟨0 + q.1, by omega⟩, col) =
            Bhat ⟨0, by omega⟩ (J, col)
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (A.rank ⟨0, Nat.zero_lt_succ d⟩ + 0))]
          · rw [one_mul]
            congr 1
            apply Prod.ext
            · funext q
              apply Fin.ext
              rw [ttSuffixZeroEquiv_val]
              exact fin_dep_val_eq J (Fin.ext (Nat.zero_add q.1))
            · rfl
          · intro β _ hβ
            exfalso
            apply hβ
            apply Fin.ext
            have := β.isLt
            omega
          · intro h; exact False.elim (h (Finset.mem_univ _))
        change initBatchMat Y (finCongr hr0 ⟨0, by omega⟩) (J, col) - Bhat ⟨0, by omega⟩ (J, col) =
          initBatchMat (Y - Yhat) (finCongr hr0 ⟨0, by omega⟩) (J, col)
        simp [initBatchMat_apply, hYhat]
      rw [hsub]
      change batchFrobNorm (Y - Yhat) ^ 2 =
        ‖(initBatchMat (Y - Yhat)).submatrix (finCongr hr0) (Equiv.refl _)‖ ^ 2
      rw [frobenius_norm_sq_reindexed (finCongr hr0) (Equiv.refl _),
        frobenius_norm_sq_initBatchMat]
    exact hEq.le

@[simp, grind =]
theorem ttIcePassBase_addRank {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (j : Fin 1) :
    (ttIcePassBase A Y eps).addRank j = 0 := rfl

@[simp, grind =]
theorem ttIcePassBase_projMat_apply {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ)
    (α : Fin (A.rank ⟨0, Nat.zero_lt_succ d⟩ + 0)) (J : TTSuffixIdx n 0) (col : Fin m) :
    (ttIcePassBase A Y eps).projMat α (J, col) = Y (ttSuffixZeroEquiv n J) col := by rfl

/-- Inductive single-mode core-expansion step (`k → k + 1`) of TT-ICE. -/
noncomputable def ttIcePassStep {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (k : ℕ) (hk : k < d) (st : TtIceSweep A Y eps k (Nat.le_of_lt hk)) :
    TtIceSweep A Y eps (k + 1) hk :=
  let Yk : Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) ×
        Fin (n ⟨k, hk⟩))
      (BatchSuffixIdx n m (k + 1)) ℝ :=
    reshapeStep k hk st.projMat
  let Upad : Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) ×
        Fin (n ⟨k, hk⟩))
      (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) ℝ :=
    padCoreRows (rAdd := st.addRank (Fin.last k)) (A.coreU ⟨k, hk⟩)
  let Rk := orthResidual Upad Yk
  let svd := residualSVD Rk (heps ⟨k, hk⟩)
  let Unew : Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) ×
        Fin (n ⟨k, hk⟩))
      (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank)) ℝ :=
    appendCols Upad svd.matU
  let Bnew : Matrix (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank))
      (BatchSuffixIdx n m (k + 1)) ℝ :=
    Unewᵀ * Yk
  let addRank' : Fin (k + 2) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) st.addRank svd.rank
  have haddRank'_castSucc (j : Fin (k + 1)) : addRank' j.castSucc = st.addRank j :=
    Fin.snoc_castSucc (α := fun _ ↦ ℕ) svd.rank st.addRank j
  have haddRank'_last : addRank' (Fin.last (k + 1)) = svd.rank :=
    Fin.snoc_last (α := fun _ ↦ ℕ) svd.rank st.addRank
  let coreU' : (p : Fin (k + 1)) →
      Matrix
        (Fin (A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc) × Fin (n ⟨p.1, by omega⟩))
        (Fin (A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ)) ℝ :=
    fun p ↦
      if hp : p.1 < k then
        let q : Fin k := ⟨p.1, hp⟩
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨q.1, by omega⟩ + st.addRank q.castSucc := by
          congr 1
          exact haddRank'_castSucc q.castSucc
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨q.1 + 1, by omega⟩ + st.addRank q.succ := by
          congr 1
          exact haddRank'_castSucc q.succ
        (st.coreU q).submatrix (Equiv.prodCongr (finCongr h1) (Equiv.refl _)) (finCongr h2)
      else
        have hpk : p.1 = k := by omega
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k) := by
          have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
          rw [hpc, haddRank'_castSucc]
          congr 2; exact Fin.ext hpk
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank := by
          have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
          rw [hps, haddRank'_last]
          congr 2; exact Fin.ext (by simp [hpk])
        have hn : n ⟨p.1, by omega⟩ = n ⟨k, hk⟩ := congrArg n (Fin.ext hpk)
        Unew.submatrix (Equiv.prodCongr (finCongr h1) (finCongr hn)) (finCongr h2)
  { addRank := addRank'
    addRank_zero := by
      change addRank' (0 : Fin (k + 1)).castSucc = 0
      rw [haddRank'_castSucc, st.addRank_zero]
    coreU := coreU'
    coreU_orth := by
      have hUpad_orth : Upad.IsOrthonormalCols :=
        isOrthonormalCols_padCoreRows (A.coreU_orth ⟨k, hk⟩)
      have hRk_orth : Upadᵀ * Rk = 0 := transpose_mul_orthResidual hUpad_orth Yk
      have hUnew_orth : Unew.IsOrthonormalCols := (svd.appendCols_orth hUpad_orth hRk_orth).1
      intro p
      dsimp [coreU']
      split_ifs with hp
      · let q : Fin k := ⟨p.1, hp⟩
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨q.1, by omega⟩ + st.addRank q.castSucc := by
          congr 1; exact haddRank'_castSucc q.castSucc
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨q.1 + 1, by omega⟩ + st.addRank q.succ := by
          congr 1; exact haddRank'_castSucc q.succ
        have hbase := st.coreU_orth q
        rw [Matrix.isOrthonormalCols_iff] at hbase ⊢
        ext a b
        have h := congrFun (congrFun hbase (finCongr h2 a)) (finCongr h2 b)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          Matrix.one_apply, Equiv.apply_eq_iff_eq] at h ⊢
        rw [← h]
        exact (Equiv.prodCongr (finCongr h1) (Equiv.refl (Fin (n ⟨p.1, by omega⟩)))).sum_comp
          (fun x ↦ st.coreU q x (finCongr h2 a) * st.coreU q x (finCongr h2 b))
      · have hpk : p.1 = k := by omega
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k) := by
          have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
          rw [hpc, haddRank'_castSucc]; congr 2; exact Fin.ext hpk
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank := by
          have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
          rw [hps, haddRank'_last]; congr 2; exact Fin.ext (by simp [hpk])
        have hn : n ⟨p.1, by omega⟩ = n ⟨k, hk⟩ := congrArg n (Fin.ext hpk)
        rw [Matrix.isOrthonormalCols_iff] at hUnew_orth ⊢
        ext a b
        have h := congrFun (congrFun hUnew_orth (finCongr h2 a)) (finCongr h2 b)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          Matrix.one_apply, Equiv.apply_eq_iff_eq] at h ⊢
        rw [← h]
        exact (Equiv.prodCongr (finCongr h1) (finCongr hn)).sum_comp
          (fun x ↦ Unew x (finCongr h2 a) * Unew x (finCongr h2 b))
    coreU_castAdd := by
      intro p α x β
      dsimp [coreU']
      split_ifs with hp
      · let q : Fin k := ⟨p.1, hp⟩
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨q.1, by omega⟩ + st.addRank q.castSucc := by
          congr 1; exact haddRank'_castSucc q.castSucc
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨q.1 + 1, by omega⟩ + st.addRank q.succ := by
          congr 1; exact haddRank'_castSucc q.succ
        simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
        have hβ : finCongr h2 (Fin.castAdd (addRank' p.succ) β) =
            Fin.castAdd (st.addRank q.succ) β := Fin.ext (by simp)
        rw [hβ, st.coreU_castAdd q]
        by_cases hα : α.1 < A.rank ⟨p.1, by omega⟩
        · have hα' : (finCongr h1 α).1 < A.rank ⟨q.1, by omega⟩ := by simpa using hα
          rw [padCoreRows_apply_lt (hα := hα'), padCoreRows_apply_lt (hα := hα)]; rfl
        · have hαge : A.rank ⟨p.1, by omega⟩ ≤ α.1 := Nat.le_of_not_lt hα
          have hαge' : A.rank ⟨q.1, by omega⟩ ≤ (finCongr h1 α).1 := by simpa using hαge
          rw [padCoreRows_apply_ge (hα := hαge'), padCoreRows_apply_ge (hα := hαge)]
      · have hpk : p.1 = k := by omega
        have h1 : A.rank ⟨p.1, by omega⟩ + addRank' p.castSucc =
            A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k) := by
          have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
          rw [hpc, haddRank'_castSucc]; congr 2; exact Fin.ext hpk
        have h2 : A.rank ⟨p.1 + 1, by omega⟩ + addRank' p.succ =
            A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank := by
          have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
          rw [hps, haddRank'_last]; congr 2; exact Fin.ext (by simp [hpk])
        have hn : n ⟨p.1, by omega⟩ = n ⟨k, hk⟩ := congrArg n (Fin.ext hpk)
        simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply]
        have hrsucc : A.rank ⟨p.1 + 1, by omega⟩ = A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ :=
          congrArg A.rank (Fin.ext (by dsimp; omega))
        have hβ : finCongr h2 (Fin.castAdd (addRank' p.succ) β) =
            Fin.castAdd svd.rank (Fin.cast hrsucc β) := Fin.ext (by simp)
        rw [hβ]
        dsimp [Unew, Upad]
        rw [appendCols_apply_castAdd]
        by_cases hα : α.1 < A.rank ⟨p.1, by omega⟩
        · have hr : A.rank ⟨p.1, by omega⟩ = A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
            congrArg A.rank (Fin.ext hpk)
          have hα' : (finCongr h1 α).1 < A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ := by
            simpa [← hr] using hα
          rw [padCoreRows_apply_lt (hα := hα'), padCoreRows_apply_lt (hα := hα)]
          have hcore_eq : ∀ (q₁ q₂ : Fin d) (_ : q₁ = q₂)
              (a₁ : Fin (A.rank q₁.castSucc)) (a₂ : Fin (A.rank q₂.castSucc)) (_ : a₁.1 = a₂.1)
              (s₁ : Fin (n q₁)) (s₂ : Fin (n q₂)) (_ : s₁.1 = s₂.1)
              (b₁ : Fin (A.rank q₁.succ)) (b₂ : Fin (A.rank q₂.succ)) (_ : b₁.1 = b₂.1),
              A.coreU q₁ (a₁, s₁) b₁ = A.coreU q₂ (a₂, s₂) b₂ := by
            rintro q₁ _ rfl a₁ a₂ ha s₁ s₂ hs b₁ b₂ hb
            rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]
          exact hcore_eq ⟨k, hk⟩ ⟨p.1, by omega⟩ (Fin.ext hpk.symm) _ _ rfl _ _ rfl _ _ rfl
        · have hr : A.rank ⟨p.1, by omega⟩ = A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
            congrArg A.rank (Fin.ext hpk)
          have hαge : A.rank ⟨p.1, by omega⟩ ≤ α.1 := Nat.le_of_not_lt hα
          have hαge' : A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ≤ (finCongr h1 α).1 := by
            simpa [← hr] using hαge
          rw [padCoreRows_apply_ge (hα := hαge'), padCoreRows_apply_ge (hα := hαge)]
    projMat := Bnew.submatrix (finCongr (by rw [haddRank'_last])) id
    step_error_le := by
      have hUpad_orth : Upad.IsOrthonormalCols :=
        isOrthonormalCols_padCoreRows (A.coreU_orth ⟨k, hk⟩)
      have hRk_orth : Upadᵀ * Rk = 0 := transpose_mul_orthResidual hUpad_orth Yk
      have hUnew_orth_pair := svd.appendCols_orth hUpad_orth hRk_orth
      have hUnew_orth : Unew.IsOrthonormalCols := hUnew_orth_pair.1
      have hUnew_E_orth : Unewᵀ * svd.residual = 0 := hUnew_orth_pair.2
      have hYk_decomp : Yk = Unew * Bnew + svd.residual := by
        have h3 : Yk = Unew * appendRows (Upadᵀ * Yk) svd.matV + svd.residual := by
          calc Yk = Upad * (Upadᵀ * Yk) + Rk := (orthResidual_add_proj Upad Yk).symm
            _ = Upad * (Upadᵀ * Yk) + (svd.matU * svd.matV + svd.residual) :=
                  congrArg (Upad * (Upadᵀ * Yk) + ·) svd.decomp
            _ = (Upad * (Upadᵀ * Yk) + svd.matU * svd.matV) + svd.residual :=
                  (add_assoc _ _ _).symm
            _ = Unew * appendRows (Upadᵀ * Yk) svd.matV + svd.residual := by
                  rw [appendCols_mul_appendRows]
        have hB : Bnew = appendRows (Upadᵀ * Yk) svd.matV := by
          calc Bnew = Unewᵀ * (Unew * appendRows (Upadᵀ * Yk) svd.matV + svd.residual) :=
                congrArg (Unewᵀ * ·) h3
            _ = (Unewᵀ * Unew) * appendRows (Upadᵀ * Yk) svd.matV + Unewᵀ * svd.residual := by
                rw [Matrix.mul_add, Matrix.mul_assoc]
            _ = appendRows (Upadᵀ * Yk) svd.matV := by
                rw [Matrix.isOrthonormalCols_iff.mp hUnew_orth, Matrix.one_mul, hUnew_E_orth,
                  add_zero]
        rw [hB]
        exact h3
      intro Bhat r' Yhat
      have hr'_last : A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank =
          A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + addRank' (Fin.last (k + 1)) := by
        rw [haddRank'_last]
      let Bhat0 : Matrix (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank))
          (BatchSuffixIdx n m (k + 1)) ℝ :=
        Bhat.submatrix (finCongr hr'_last) id
      let BhatPrev :
          Matrix (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)))
            (BatchSuffixIdx n m k) ℝ :=
        Matrix.of fun α ⟨J, col⟩ ↦
          (Unew * Bhat0) (α, (ttSuffixStepEquiv n k hk J).1) ((ttSuffixStepEquiv n k hk J).2, col)
      have hreshape_prev : reshapeStep k hk BhatPrev = Unew * Bhat0 := by
        ext ⟨α, x⟩ ⟨J, col⟩
        simp [reshapeStep_apply, BhatPrev]
      have hYhat_eq : Yhat =
          (fun i col ↦
            ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)),
              partialPrefixVec (Nat.le_of_lt hk) (fun j ↦ A.rank ⟨j.1, by omega⟩ + st.addRank j)
                st.coreU k le_rfl i α *
              BhatPrev α (fun q : Fin (d - k) ↦ i ⟨k + q.1, by omega⟩, col)) := by
        have hpref_eq : ∀ (j : ℕ) (hj : j ≤ k) (i : SpatialIdx n)
            (α : Fin (A.rank ⟨j, by omega⟩ + st.addRank ⟨j, Nat.lt_succ_of_le hj⟩)),
            partialPrefixVec hk r' coreU' j (Nat.le_succ_of_le hj) i
                (finCongr (by
                  dsimp [r']
                  congr 1
                  change st.addRank ⟨j, Nat.lt_succ_of_le hj⟩ =
                    addRank' (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)).castSucc
                  exact (haddRank'_castSucc _).symm) α) =
              partialPrefixVec (Nat.le_of_lt hk) (fun q ↦ A.rank ⟨q.1, by omega⟩ + st.addRank q)
                st.coreU j hj i α := by
          intro j hj i
          induction j with
          | zero =>
            intro α
            rw [partialPrefixVec_zero, partialPrefixVec_zero]
          | succ j ihj =>
            intro α
            rw [partialPrefixVec_succ, partialPrefixVec_succ]
            let e : Fin (r' ⟨j, by omega⟩) ≃
                Fin (A.rank ⟨j, by omega⟩ +
                  st.addRank ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩) :=
              finCongr (by
                dsimp [r']
                congr 1
                change addRank'
                    (⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : Fin (k + 1)).castSucc = _
                exact haddRank'_castSucc _)
            refine Fintype.sum_equiv e _ _ fun γ ↦ ?_
            have hγ := ihj (Nat.le_of_succ_le hj) (e γ)
            have heγ : finCongr (by
                  dsimp [r']
                  congr 1
                  change st.addRank ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ =
                    addRank' (⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : Fin (k + 1)).castSucc
                  exact (haddRank'_castSucc _).symm) (e γ) = γ := by
              apply Fin.ext; simp [e]
            rw [heγ] at hγ
            rw [hγ]
            congr 1
            have hcore_j : ∀ (p : Fin (k + 1)) (hp : p.1 < k) (u) (x) (v),
                coreU' p (u, x) v =
                  st.coreU ⟨p.1, hp⟩
                    (finCongr (by
                      congr 1
                      change addRank' (⟨p.1, hp⟩ : Fin k).castSucc.castSucc = _
                      exact haddRank'_castSucc _) u, x)
                    (finCongr (by
                      congr 1
                      change addRank' (⟨p.1, hp⟩ : Fin k).succ.castSucc = _
                      exact haddRank'_castSucc _) v) := fun p hp u x v ↦ by
              dsimp [coreU']
              simp only [hp, ↓reduceDIte]
              rfl
            rw [hcore_j ⟨j, Nat.lt_succ_of_lt hj⟩ hj]
            exact congrArg₂ (st.coreU ⟨j, hj⟩) (Prod.ext (Fin.ext (by simp [e])) rfl)
              (Fin.ext (by simp))
        funext i col
        refine Eq.trans (b := ∑ α : Fin (r' ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩),
            partialPrefixVec hk r' coreU' k (Nat.le_succ k) i α *
            ∑ β : Fin (r' (Fin.last (k + 1))),
              coreU' ⟨k, Nat.lt_succ_self k⟩ (α, i ⟨k, hk⟩) β *
              Bhat β (fun q : Fin (d - (k + 1)) ↦ i ⟨k + 1 + q.1, by omega⟩, col)) ?_ ?_
        · calc Yhat i col
              = ∑ β : Fin (r' (Fin.last (k + 1))),
                  ∑ α : Fin (r' ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩),
                    partialPrefixVec hk r' coreU' k (Nat.le_succ k) i α *
                    coreU' ⟨k, Nat.lt_succ_self k⟩ (α, i ⟨k, hk⟩) β *
                    Bhat β (fun q : Fin (d - (k + 1)) ↦ i ⟨k + 1 + q.1, by omega⟩, col) :=
                Finset.sum_congr rfl fun β _ ↦ Finset.sum_mul _ _ _
            _ = ∑ α : Fin (r' ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩),
                  ∑ β : Fin (r' (Fin.last (k + 1))),
                    partialPrefixVec hk r' coreU' k (Nat.le_succ k) i α *
                    (coreU' ⟨k, Nat.lt_succ_self k⟩ (α, i ⟨k, hk⟩) β *
                    Bhat β (fun q : Fin (d - (k + 1)) ↦ i ⟨k + 1 + q.1, by omega⟩, col)) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ mul_assoc _ _ _
            _ = _ := Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
        let e_k : Fin (r' ⟨k, by omega⟩) ≃
            Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) :=
          finCongr (by
            dsimp [r']
            congr 1
            change addRank' (Fin.last k).castSucc = st.addRank (Fin.last k)
            exact haddRank'_castSucc (Fin.last k))
        refine Fintype.sum_equiv e_k _ _ fun α ↦ ?_
        have hpref_k := hpref_eq k le_rfl i (e_k α)
        have heα : finCongr (by
              dsimp [r']
              congr 1
              change st.addRank (Fin.last k) = addRank' (Fin.last k).castSucc
              exact (haddRank'_castSucc (Fin.last k)).symm) (e_k α) = α := by
          apply Fin.ext; simp [e_k]
        rw [heα] at hpref_k
        rw [hpref_k]
        congr 1
        dsimp [BhatPrev]
        rw [Matrix.mul_apply]
        let e_last : Fin (r' (Fin.last (k + 1))) ≃
            Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩ + svd.rank) :=
          finCongr hr'_last.symm
        refine Fintype.sum_equiv e_last _ _ fun β ↦ ?_
        have hcore_k :
            coreU' ⟨k, Nat.lt_succ_self k⟩ (α, i ⟨k, hk⟩) β =
              Unew
                (e_k α,
                  (ttSuffixStepEquiv n k hk (fun q : Fin (d - k) ↦ i ⟨k + q.1, by omega⟩)).1)
                (e_last β) := by
          have hcore_last : ∀ (p : Fin (k + 1)) (hpk : p.1 = k) (u) (x) (v),
              coreU' p (u, x) v =
                Unew
                  (finCongr (by
                    have hpc : p.castSucc = (Fin.last k).castSucc := Fin.ext (by simp [hpk])
                    rw [hpc, haddRank'_castSucc]; congr 2; exact Fin.ext hpk) u,
                   finCongr (congrArg n (Fin.ext hpk)) x)
                  (finCongr (by
                    have hps : p.succ = Fin.last (k + 1) := Fin.ext (by simp [hpk])
                    rw [hps, haddRank'_last]; congr 2; exact Fin.ext (by simp [hpk])) v) := by
            intro p hpk u x v
            have hnot : ¬ p.1 < k := by omega
            dsimp [coreU']
            simp only [hnot, ↓reduceDIte]
            rfl
          rw [hcore_last ⟨k, Nat.lt_succ_self k⟩ rfl]
          exact congrArg₂ Unew
            (Prod.ext (Fin.ext (by simp [e_k])) (Fin.ext (by simp [ttSuffixStepEquiv])))
            (Fin.ext (by simp [e_last]))
        have hBhat_k :
            Bhat β (fun q : Fin (d - (k + 1)) ↦ i ⟨k + 1 + q.1, by omega⟩, col) =
              Bhat0 (e_last β)
                ((ttSuffixStepEquiv n k hk (fun q : Fin (d - k) ↦ i ⟨k + q.1, by omega⟩)).2,
                  col) := by
          change Bhat β _ = Bhat (finCongr hr'_last (e_last β)) _
          exact congrArg₂ Bhat (Fin.ext (by simp [e_last]))
            (Prod.ext (funext fun q ↦ Fin.ext (by
              dsimp only [id_eq, ttSuffixStepEquiv, Equiv.coe_fn_mk]
              rw [Fin.val_cast]
              exact fin_dep_val_eq i (Fin.ext (by dsimp; omega)))) rfl)
        rw [hcore_k, hBhat_k]
      have hprev :
          batchFrobNorm (Y - Yhat) ^ 2 ≤
            (∑ p : Fin k, (eps ⟨p.1, by omega⟩) ^ 2) + ‖st.projMat - BhatPrev‖ ^ 2 := by
        rw [hYhat_eq]
        exact st.step_error_le BhatPrev
      have hstep_pyth :
          ‖st.projMat - BhatPrev‖ ^ 2 = ‖svd.residual‖ ^ 2 + ‖Bnew - Bhat0‖ ^ 2 := by
        calc ‖st.projMat - BhatPrev‖ ^ 2
            = ‖reshapeStep k hk (st.projMat - BhatPrev)‖ ^ 2 :=
                (frobenius_norm_sq_reshapeStep k hk _).symm
          _ = ‖Yk - Unew * Bhat0‖ ^ 2 := by rw [reshapeStep_sub, hreshape_prev]
          _ = ‖svd.residual‖ ^ 2 + ‖Bnew - Bhat0‖ ^ 2 :=
                pythagoras_orthCols_sub hUnew_orth hYk_decomp hUnew_E_orth
      have hsvd_sq : ‖svd.residual‖ ^ 2 ≤ (eps ⟨k, hk⟩) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) svd.residual_bound 2
      have hBnew_eq : ‖Bnew - Bhat0‖ ^ 2 =
          ‖Bnew.submatrix (finCongr hr'_last.symm) id - Bhat‖ ^ 2 := by
        have hsub : (Bnew.submatrix (finCongr hr'_last.symm) id - Bhat).submatrix
            (finCongr hr'_last) (Equiv.refl _) = Bnew - Bhat0 := by
          ext a b
          simp [Bhat0]
        rw [← hsub, frobenius_norm_sq_reindexed (finCongr hr'_last) (Equiv.refl _)]
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      linarith [hprev, hstep_pyth, hsvd_sq, hBnew_eq] }

@[simp, grind =]
theorem ttIcePassStep_addRank_castSucc {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (k : ℕ) (hk : k < d) (st : TtIceSweep A Y eps k (Nat.le_of_lt hk)) (j : Fin (k + 1)) :
    (ttIcePassStep A Y eps heps k hk st).addRank j.castSucc = st.addRank j :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) _ st.addRank j

@[simp, grind =]
theorem ttIcePassStep_addRank_last {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (k : ℕ) (hk : k < d) (st : TtIceSweep A Y eps k (Nat.le_of_lt hk)) :
    (ttIcePassStep A Y eps heps k hk st).addRank (Fin.last (k + 1)) =
      (residualSVD
        (orthResidual (padCoreRows (rAdd := st.addRank (Fin.last k)) (A.coreU ⟨k, hk⟩))
          (reshapeStep k hk st.projMat))
        (heps ⟨k, hk⟩)).rank :=
  Fin.snoc_last (α := fun _ ↦ ℕ) _ st.addRank

/-- Leading `r_{k+1}^k` rows of `(ttIcePassStep ...).projMat` equal
`(Upad)ᵀ * reshapeStep k hk st.projMat`. -/
theorem ttIcePassStep_projMat_castAdd {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (k : ℕ) (hk : k < d) (st : TtIceSweep A Y eps k (Nat.le_of_lt hk))
    (β : Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩))
    (p : BatchSuffixIdx n m (k + 1)) :
    let Upad : Matrix
        (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ + st.addRank (Fin.last k)) ×
          Fin (n ⟨k, hk⟩))
        (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) ℝ :=
      padCoreRows (rAdd := st.addRank (Fin.last k)) (A.coreU ⟨k, hk⟩)
    (ttIcePassStep A Y eps heps k hk st).projMat
        (Fin.castAdd ((ttIcePassStep A Y eps heps k hk st).addRank (Fin.last (k + 1))) β) p =
      (Upadᵀ * reshapeStep k hk st.projMat) β p := by
  intro Upad
  dsimp [ttIcePassStep]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let rNew : ℕ :=
    (residualSVD (orthResidual Upad (reshapeStep k hk st.projMat)) (heps ⟨k, hk⟩)).rank
  have hcast :
      finCongr (by rw [Fin.snoc_last (α := fun _ ↦ ℕ)])
        (Fin.castAdd ((Fin.snoc (α := fun _ ↦ ℕ) st.addRank rNew) (Fin.last (k + 1))) β) =
      Fin.castAdd rNew β := Fin.ext (by simp)
  rw [hcast, Matrix.transpose_apply, appendCols_apply_castAdd, Matrix.transpose_apply]

/-- Runs the left-to-right TT-ICE core-expansion sweep through the first `k` modes (`k ≤ d`). -/
noncomputable def ttIcePass {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    (k : ℕ) → (hk : k ≤ d) → TtIceSweep A Y eps k hk
  | 0, _ => ttIcePassBase A Y eps
  | k + 1, hk =>
      ttIcePassStep A Y eps heps k hk (ttIcePass A Y eps heps k (Nat.le_of_succ_le hk))

@[simp]
theorem ttIcePass_zero {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) (h₀ : 0 ≤ d) :
    ttIcePass A Y eps heps 0 h₀ = ttIcePassBase A Y eps := by rfl

@[simp]
theorem ttIcePass_succ {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (k : ℕ) (hk : k + 1 ≤ d) :
    ttIcePass A Y eps heps (k + 1) hk =
      ttIcePassStep A Y eps heps k hk (ttIcePass A Y eps heps k (Nat.le_of_succ_le hk)) := by rfl

end Papers.arxiv_2211_12487

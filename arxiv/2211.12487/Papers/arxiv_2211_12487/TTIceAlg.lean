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

public import Papers.arxiv_2211_12487.TTIcePass

/-!
# The TT-ICE Algorithm: Incremental Update, Invariants, and Stream Iteration

Full arbitrary-dimension implementation of Algorithm 1 (`TT-ICE`, `ttIceUpdate`) together with
rank monotonicity, left-orthogonality preservation, upper-block-triangular slice structure, exact
preservation of previously compressed observations, Pythagorean new-batch squared-error bound,
online stream iteration (`ttIceZeroInit`, `ttIceStream`), and the sharp rank-invariance theorem
(`ttIceUpdate_rank_eq_of_proj_error_le`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12487.ttIceUpdate`: Algorithm 1 (`TT-ICE`) updating `A : AccumTT d n` with
  a streamed batch `Y : BatchTensor n m` and per-mode SVD truncation tolerances `eps : Fin d → ℝ`.
* `Papers.arxiv_2211_12487.ttIceUpdate_numObs`,
  `Papers.arxiv_2211_12487.ttIceUpdate_rank_ge`,
  `Papers.arxiv_2211_12487.ttIceUpdate_coreU_orth`,
  `Papers.arxiv_2211_12487.ttIceUpdate_slice_castAdd`,
  `Papers.arxiv_2211_12487.ttIceUpdate_spatialPrefixVec_castAdd`,
  `Papers.arxiv_2211_12487.ttIceUpdate_extractOld`,
  `Papers.arxiv_2211_12487.ttIceUpdate_extractNew_error_sq_le`
* `Papers.arxiv_2211_12487.ttIceUpdate_rank_eq_of_proj_error_le`: sharp rank-invariance criterion
  proving that whenever `batchFrobNorm (Y - A.projectApprox Y) ≤ eps p` for every mode `p : Fin d`,
  `ttIceUpdate` adds zero singular vectors at every mode and leaves all TT-ranks unchanged.
* `Papers.arxiv_2211_12487.ttIceZeroInit`, `Papers.arxiv_2211_12487.ttIceStream`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 3.1 (Algorithm 1 `\label{alg:TT-ICE}`, `\eqref{eq:lastcore}`)
* Section 3.2 (`\eqref{eq:last_core_latent}`, `\eqref{eq:updatedslices}`,
  `\eqref{eq:updateequalitydcores}`, `\eqref{eq:errorsummation}`)
* Section 3.3 (repaired rank-invariance condition for lines 591–592)

## Formalization Notes

See `README.md#formalization-notes` regarding the Section 3.3 skip-update remark (`eps p` bound
on `batchFrobNorm (Y - A.projectApprox Y)`). Note also that Algorithm 1 Line 18 writes
`U_{d+1}^{k+1} ← [U_{d+1}^{k,pad}, Y_{d+1}]`, where the zero-padding `U_{d+1}^{k,pad}` from `r_d^k`
to `r_d^{k+1}` rows is specified explicitly in the prose on line 383.
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius
open Matrix TensorTrain

/-- Projected final-core columns `Y_{d+1} ∈ ℝ^{r_d^{k+1} × m}` produced at the end of the `d`-mode
TT-ICE sweep. -/
noncomputable def ttIceLastNew {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    Matrix (Fin (A.rank (Fin.last d) + (ttIcePass A Y eps heps d le_rfl).addRank (Fin.last d)))
      (Fin m) ℝ :=
  Matrix.of fun α col ↦
    (ttIcePass A Y eps heps d le_rfl).projMat α
      (fun q : Fin (d - d) ↦ Fin.elim0 (Fin.cast (Nat.sub_self d) q), col)

/-- Incremental tensor-train update of a left-orthogonal accumulation `A : AccumTT d n` with a
new batch tensor `Y : BatchTensor n m` and non-negative per-mode SVD truncation tolerances
`eps : Fin d → ℝ`. -/
@[expose] noncomputable def ttIceUpdate {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    AccumTT d n :=
  let st := ttIcePass A Y eps heps d le_rfl
  { numObs := A.numObs + m
    rank := fun j ↦ A.rank j + st.addRank j
    rank_zero := by rw [A.rank_zero, st.addRank_zero]
    coreU := st.coreU
    coreU_orth := st.coreU_orth
    lastCore := appendCols (padMatrixRows (rAdd := st.addRank (Fin.last d)) A.lastCore)
      (ttIceLastNew A Y eps heps) }

/-- The number of accumulated observations increases by `m` under `ttIceUpdate`. -/
@[simp, grind =]
theorem ttIceUpdate_numObs {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    (ttIceUpdate A Y eps heps).numObs = A.numObs + m := rfl

/-- TT-ranks are monotonically non-decreasing under `ttIceUpdate`. -/
theorem ttIceUpdate_rank_ge {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) (j : Fin (d + 1)) :
    A.rank j ≤ (ttIceUpdate A Y eps heps).rank j :=
  Nat.le_add_right _ _

/-- Every spatial core produced by `ttIceUpdate` has orthonormal columns. -/
theorem ttIceUpdate_coreU_orth {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) (p : Fin d) :
    ((ttIceUpdate A Y eps heps).coreU p).IsOrthonormalCols :=
  (ttIceUpdate A Y eps heps).coreU_orth p

/-- Upper-block-triangular slice structure of `ttIceUpdate`: for every spatial core `p : Fin d` and
mode index `s : Fin (n p)`, the leading `A.rank p.succ` columns equal the zero-padded prior core
slice. -/
theorem ttIceUpdate_slice_castAdd {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (p : Fin d) (s : Fin (n p))
    (α : Fin ((ttIceUpdate A Y eps heps).rank p.castSucc)) (β : Fin (A.rank p.succ)) :
    (ttIceUpdate A Y eps heps).spatialSlice p s α
        (Fin.castAdd ((ttIcePass A Y eps heps d le_rfl).addRank p.succ) β) =
      if hα : α.1 < A.rank p.castSucc then
        A.spatialSlice p s ⟨α.1, hα⟩ β
      else 0 := by
  rw [AccumTT.spatialSlice_apply (ttIceUpdate A Y eps heps) p s α
    (Fin.castAdd ((ttIcePass A Y eps heps d le_rfl).addRank p.succ) β)]
  change (ttIcePass A Y eps heps d le_rfl).coreU p (α, s)
      (Fin.castAdd ((ttIcePass A Y eps heps d le_rfl).addRank p.succ) β) = _
  rw [(ttIcePass A Y eps heps d le_rfl).coreU_castAdd p α s β]
  by_cases hα : α.1 < A.rank p.castSucc
  · simp [padCoreRows_apply_lt (hα := hα), hα]
  · simp [padCoreRows_apply_ge (hα := Nat.le_of_not_lt hα), hα]

/-- Prefix cancellation across all `k ≤ d` updated cores: at any prior bond index
`Fin.castAdd _ β`, the updated spatial prefix vector agrees identically with
`A.spatialPrefixVec`. -/
theorem ttIceUpdate_spatialPrefixVec_castAdd {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (k : ℕ) (hk : k ≤ d) (i : SpatialIdx n) (β : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (ttIceUpdate A Y eps heps).spatialPrefixVec k hk i
        (Fin.castAdd ((ttIcePass A Y eps heps d le_rfl).addRank ⟨k, Nat.lt_succ_of_le hk⟩) β) =
      A.spatialPrefixVec k hk i β := by
  induction k with
  | zero =>
    dsimp only [ttIceUpdate]
    rw [AccumTT.spatialPrefixVec_zero, AccumTT.spatialPrefixVec_zero]
  | succ k ih =>
    let st := ttIcePass A Y eps heps d le_rfl
    let p : Fin d := ⟨k, hk⟩
    have hlhs := AccumTT.spatialPrefixVec_succ (ttIceUpdate A Y eps heps) k hk i
      (Fin.castAdd (st.addRank ⟨k + 1, Nat.lt_succ_of_le hk⟩) β)
    have hrhs := AccumTT.spatialPrefixVec_succ A k hk i β
    rw [hlhs, hrhs]
    change ∑ α : Fin (A.rank p.castSucc + st.addRank p.castSucc),
        (ttIceUpdate A Y eps heps).spatialPrefixVec k (Nat.le_of_succ_le hk) i α *
        st.coreU p (α, i p) (Fin.castAdd (st.addRank p.succ) β) =
      ∑ α : Fin (A.rank p.castSucc),
        A.spatialPrefixVec k (Nat.le_of_succ_le hk) i α * A.coreU p (α, i p) β
    rw [Fin.sum_univ_add]
    have htail :
        ∑ α : Fin (st.addRank p.castSucc),
          (ttIceUpdate A Y eps heps).spatialPrefixVec k (Nat.le_of_succ_le hk) i
            (Fin.natAdd (A.rank p.castSucc) α) *
          st.coreU p (Fin.natAdd (A.rank p.castSucc) α, i p)
            (Fin.castAdd (st.addRank p.succ) β) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [st.coreU_castAdd p, padCoreRows_apply_natAdd, mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [st.coreU_castAdd p, padCoreRows_apply_castAdd]
    exact congrArg (· * A.coreU p (α, i p) β) (ih (Nat.le_of_succ_le hk) α)

/-- Updating `A` with a new batch `Y` via `ttIceUpdate` leaves the reconstructed entries of all
previously compressed observations identically unchanged. -/
theorem ttIceUpdate_extractOld {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    (ttIceUpdate A Y eps heps).extractCols (Fin.castAdd m) = A.evalBatch := by
  let st := ttIcePass A Y eps heps d le_rfl
  funext i j
  have hex := AccumTT.extractCols_apply (ttIceUpdate A Y eps heps) (Fin.castAdd m) i j
  have hev := AccumTT.evalBatch_apply (ttIceUpdate A Y eps heps) i (Fin.castAdd m j)
  rw [hex, hev, AccumTT.evalBatch_apply A i j]
  change ∑ α : Fin (A.rank (Fin.last d) + st.addRank (Fin.last d)),
      (ttIceUpdate A Y eps heps).fullSpatialBasis i α *
      (ttIceUpdate A Y eps heps).lastCore α (Fin.castAdd m j) =
    ∑ α : Fin (A.rank (Fin.last d)), A.fullSpatialBasis i α * A.lastCore α j
  rw [Fin.sum_univ_add]
  have htail :
      ∑ α : Fin (st.addRank (Fin.last d)),
        (ttIceUpdate A Y eps heps).fullSpatialBasis i (Fin.natAdd (A.rank (Fin.last d)) α) *
        (ttIceUpdate A Y eps heps).lastCore (Fin.natAdd (A.rank (Fin.last d)) α)
          (Fin.castAdd m j) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    dsimp [ttIceUpdate]
    rw [appendCols_apply_castAdd, padMatrixRows_apply_natAdd, mul_zero]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpref : (ttIceUpdate A Y eps heps).fullSpatialBasis i
      (Fin.castAdd (st.addRank (Fin.last d)) α) = A.fullSpatialBasis i α := by
    trans (ttIceUpdate A Y eps heps).spatialPrefixVec d le_rfl i
        (Fin.castAdd (st.addRank (Fin.last d)) α)
    · exact AccumTT.fullSpatialBasis_apply _ i _
    · exact (ttIceUpdate_spatialPrefixVec_castAdd A Y eps heps d le_rfl i α).trans
        (AccumTT.fullSpatialBasis_apply A i α).symm
  rw [hpref]
  congr 1
  dsimp [ttIceUpdate]
  rw [appendCols_apply_castAdd, padMatrixRows_apply_castAdd]

/-- Squared Frobenius error bound for the newly compressed batch `Y` extracted from the last `m`
columns of `ttIceUpdate A Y eps heps`: `‖Y - Yhat‖_F^2 ≤ ∑_{p : Fin d} (eps p)^2`. -/
theorem ttIceUpdate_extractNew_error_sq_le {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    batchFrobNorm (Y - (ttIceUpdate A Y eps heps).extractCols (Fin.natAdd A.numObs)) ^ 2 ≤
      ∑ p : Fin d, (eps p) ^ 2 := by
  let st := ttIcePass A Y eps heps d le_rfl
  have hbound := st.step_error_le st.projMat
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hbound
  have hpref_eq : ∀ (j : ℕ) (hj : j ≤ d) (i : SpatialIdx n)
      (β : Fin (A.rank ⟨j, Nat.lt_succ_of_le hj⟩ + st.addRank ⟨j, Nat.lt_succ_of_le hj⟩)),
      partialPrefixVec le_rfl (fun q ↦ A.rank q + st.addRank q) st.coreU j hj i β =
        (ttIceUpdate A Y eps heps).spatialPrefixVec j hj i β := by
    intro j hj i
    induction j with
    | zero =>
      intro β
      rw [partialPrefixVec_zero]
      exact (AccumTT.spatialPrefixVec_zero (ttIceUpdate A Y eps heps) hj i β).symm
    | succ j ih =>
      intro β
      rw [partialPrefixVec_succ,
        AccumTT.spatialPrefixVec_succ (ttIceUpdate A Y eps heps) j hj i β]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact congrArg (· * _) (ih (Nat.le_of_succ_le hj) α)
  have hYhat_eq :
      (fun (i : SpatialIdx n) (col : Fin m) ↦
        ∑ β : Fin (A.rank (Fin.last d) + st.addRank (Fin.last d)),
          partialPrefixVec le_rfl (fun q ↦ A.rank q + st.addRank q) st.coreU d le_rfl i β *
          st.projMat β (fun q : Fin (d - d) ↦ i ⟨d + q.1, by omega⟩, col)) =
      (ttIceUpdate A Y eps heps).extractCols (Fin.natAdd A.numObs) := by
    funext i col
    have hex : (ttIceUpdate A Y eps heps).extractCols (Fin.natAdd A.numObs) i col =
        ∑ β : Fin (A.rank (Fin.last d) + st.addRank (Fin.last d)),
          (ttIceUpdate A Y eps heps).fullSpatialBasis i β *
          (ttIceUpdate A Y eps heps).lastCore β (Fin.natAdd A.numObs col) := by
      have h1 := AccumTT.extractCols_apply (ttIceUpdate A Y eps heps) (Fin.natAdd A.numObs) i col
      have h2 := AccumTT.evalBatch_apply (ttIceUpdate A Y eps heps) i (Fin.natAdd A.numObs col)
      exact h1.trans h2
    rw [hex]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hfb : (ttIceUpdate A Y eps heps).fullSpatialBasis i β =
        (ttIceUpdate A Y eps heps).spatialPrefixVec d le_rfl i β :=
      AccumTT.fullSpatialBasis_apply (ttIceUpdate A Y eps heps) i β
    rw [hfb, ← hpref_eq d le_rfl i β]
    congr 1
    dsimp [ttIceUpdate, ttIceLastNew]
    rw [appendCols_apply_natAdd, Matrix.of_apply]
    congr 1
    apply Prod.ext
    · funext q; exact Fin.elim0 (Fin.cast (Nat.sub_self d) q)
    · rfl
  rw [← hYhat_eq]
  exact hbound

/-! ### Sharp rank-invariance theorem when projection error is within per-mode tolerance -/

private lemma fin_dep_val_eq {m : ℕ} {f : Fin m → ℕ} (I : (p : Fin m) → Fin (f p))
    {a b : Fin m} (h : a = b) : (I a).1 = (I b).1 := by
  subst h; rfl

private abbrev coreUMat {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) (k : ℕ) (hk : k < d) :
    Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) × Fin (n ⟨k, hk⟩))
      (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) ℝ :=
  A.coreU ⟨k, hk⟩

private lemma isOrthonormalCols_coreUMat {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n)
    (k : ℕ) (hk : k < d) : (coreUMat A k hk).IsOrthonormalCols :=
  A.coreU_orth ⟨k, hk⟩

private abbrev sliceMat {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) (k : ℕ) (hk : k < d)
    (s : Fin (n ⟨k, hk⟩)) :
    Matrix
      (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩))
      (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) ℝ :=
  A.spatialSlice ⟨k, hk⟩ s

private lemma rank_zero_mk {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) (h₀ : 0 ≤ d) :
    A.rank ⟨0, Nat.lt_succ_of_le h₀⟩ = 1 :=
  A.rank_zero

private def prefixProjMat {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Z : BatchTensor n m) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) (BatchSuffixIdx n m k) ℝ
  | 0, _ => Matrix.of fun _ p ↦ initBatchMat Z 0 p
  | k + 1, hk =>
      (coreUMat A k hk)ᵀ * reshapeStep k hk (prefixProjMat A Z k (Nat.le_of_succ_le hk))

private lemma prefixProjMat_zero_apply {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Z : BatchTensor n m) (h₀ : 0 ≤ d) (α : Fin (A.rank ⟨0, Nat.lt_succ_of_le h₀⟩))
    (J : TTSuffixIdx n 0) (col : Fin m) :
    prefixProjMat A Z 0 h₀ α (J, col) = Z (ttSuffixZeroEquiv n J) col :=
  initBatchMat_apply Z 0 J col

private lemma prefixProjMat_sub {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Z₁ Z₂ : BatchTensor n m) (k : ℕ) (hk : k ≤ d) :
    prefixProjMat A (Z₁ - Z₂) k hk = prefixProjMat A Z₁ k hk - prefixProjMat A Z₂ k hk := by
  induction k with
  | zero =>
    ext α ⟨J, col⟩
    rw [Matrix.sub_apply, prefixProjMat_zero_apply, prefixProjMat_zero_apply,
      prefixProjMat_zero_apply]
    rfl
  | succ k ih =>
    dsimp [prefixProjMat]
    rw [ih (Nat.le_of_succ_le hk), reshapeStep_sub, Matrix.mul_sub]

private lemma frobenius_norm_prefixProjMat_le {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Z : BatchTensor n m) (k : ℕ) (hk : k ≤ d) :
    ‖prefixProjMat A Z k hk‖ ≤ batchFrobNorm Z := by
  induction k with
  | zero =>
    have heq : prefixProjMat A Z 0 hk =
        (initBatchMat Z).submatrix (finCongr (rank_zero_mk A hk)) (Equiv.refl _) := by
      ext α ⟨J, col⟩
      rw [prefixProjMat_zero_apply]
      symm
      have h0 : finCongr (rank_zero_mk A hk) α = 0 :=
        Fin.ext (by have := (finCongr (rank_zero_mk A hk) α).isLt; omega)
      exact (Matrix.submatrix_apply _ _ _ α (J, col)).trans
        (by rw [h0, Equiv.refl_apply, initBatchMat_apply])
    rw [heq]
    have hsq : ‖(initBatchMat Z).submatrix (finCongr (rank_zero_mk A hk)) (Equiv.refl _)‖ ^ 2 =
        batchFrobNorm Z ^ 2 := by
      rw [frobenius_norm_sq_reindexed, frobenius_norm_sq_initBatchMat]
    exact ((sq_eq_sq₀ (norm_nonneg _) (batchFrobNorm_nonneg Z)).mp hsq).le
  | succ k ih =>
    dsimp [prefixProjMat]
    calc ‖(coreUMat A k hk)ᵀ * reshapeStep k hk (prefixProjMat A Z k (Nat.le_of_succ_le hk))‖
        ≤ ‖reshapeStep k hk (prefixProjMat A Z k (Nat.le_of_succ_le hk))‖ :=
          frobenius_norm_transpose_mul_le (isOrthonormalCols_coreUMat A k hk) _
      _ = ‖prefixProjMat A Z k (Nat.le_of_succ_le hk)‖ := frobenius_norm_reshapeStep k hk _
      _ ≤ batchFrobNorm Z := ih (Nat.le_of_succ_le hk)

private lemma prefixProjMat_eq_sum_prefixBasisMat {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n)
    {m : ℕ} (Z : BatchTensor n m) (k : ℕ) (hk : k ≤ d)
    (α : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) (J : TTSuffixIdx n k) (col : Fin m) :
    prefixProjMat A Z k hk α (J, col) =
      ∑ I : TTPrefixIdx n k hk,
        A.prefixBasisMat k hk I α * Z ((Matrix.ttSplitEquiv n k hk).symm (I, J)) col := by
  induction k with
  | zero =>
    rw [prefixProjMat_zero_apply]
    have huniv : (Finset.univ : Finset (TTPrefixIdx n 0 hk)) = {fun q ↦ Fin.elim0 q} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext q; exact Fin.elim0 q
    rw [huniv, Finset.sum_singleton, AccumTT.prefixBasisMat_zero, Matrix.of_apply, one_mul]
    have hidx : ttSuffixZeroEquiv n J =
        (Matrix.ttSplitEquiv n 0 hk).symm (fun q ↦ Fin.elim0 q, J) := by
      funext p
      apply Fin.ext
      rw [ttSuffixZeroEquiv_val]
      have hp : p = ⟨0 + p.1, by omega⟩ := Fin.ext (Nat.zero_add p.1).symm
      rw [fin_dep_val_eq ((Matrix.ttSplitEquiv n 0 hk).symm (fun q ↦ Fin.elim0 q, J)) hp,
        Matrix.ttSplitEquiv_symm_add n 0 hk _ J ⟨p.1, by omega⟩]
    rw [hidx]
  | succ k ih =>
    dsimp [prefixProjMat]
    rw [Matrix.mul_apply]
    have hstep :
        ∑ u : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin (n ⟨k, hk⟩),
          (coreUMat A k hk)ᵀ α u *
            reshapeStep k hk (prefixProjMat A Z k (Nat.le_of_succ_le hk)) u (J, col) =
        ∑ p : TTPrefixIdx n k (Nat.le_of_succ_le hk) × Fin (n ⟨k, hk⟩),
          (∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            A.prefixBasisMat k (Nat.le_of_succ_le hk) p.1 α' * coreUMat A k hk (α', p.2) α) *
          Z ((Matrix.ttSplitEquiv n k (Nat.le_of_succ_le hk)).symm
            (p.1, (ttSuffixStepEquiv n k hk).symm (p.2, J))) col := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Matrix.transpose_apply, reshapeStep_apply, ih (Nat.le_of_succ_le hk),
        Finset.mul_sum, Finset.sum_mul]
      have hswap1 :
          (∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            ∑ x : Fin (n ⟨k, hk⟩),
              ∑ I : TTPrefixIdx n k (Nat.le_of_succ_le hk),
                coreUMat A k hk (α', x) α *
                  (A.prefixBasisMat k (Nat.le_of_succ_le hk) I α' *
                    Z ((Matrix.ttSplitEquiv n k (Nat.le_of_succ_le hk)).symm
                      (I, (ttSuffixStepEquiv n k hk).symm (x, J))) col)) =
          ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            ∑ I : TTPrefixIdx n k (Nat.le_of_succ_le hk),
              ∑ x : Fin (n ⟨k, hk⟩),
                coreUMat A k hk (α', x) α *
                  (A.prefixBasisMat k (Nat.le_of_succ_le hk) I α' *
                    Z ((Matrix.ttSplitEquiv n k (Nat.le_of_succ_le hk)).symm
                      (I, (ttSuffixStepEquiv n k hk).symm (x, J))) col) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      exact hswap1.trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun I _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun α' _ ↦ by ring)))
    rw [hstep]
    refine Fintype.sum_equiv (AccumTT.prefixStepEquiv n k hk).symm _ _ fun p ↦ ?_
    rcases p with ⟨I, x⟩
    have hpre :
        A.prefixBasisMat (k + 1) hk ((AccumTT.prefixStepEquiv n k hk).symm (I, x)) α =
          ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            A.prefixBasisMat k (Nat.le_of_succ_le hk) I α' * coreUMat A k hk (α', x) α := by
      rw [AccumTT.prefixBasisMat_succ_apply]
      have hI : (fun q : Fin k ↦
          (AccumTT.prefixStepEquiv n k hk).symm (I, x) (Fin.castLE (Nat.le_succ k) q)) = I :=
        funext fun q ↦ AccumTT.prefixStepEquiv_symm_castLE n k hk I x q
      rw [hI, AccumTT.prefixStepEquiv_symm_last]
    have hsplit :
        (Matrix.ttSplitEquiv n k (Nat.le_of_succ_le hk)).symm
          (I, (ttSuffixStepEquiv n k hk).symm (x, J)) =
        (Matrix.ttSplitEquiv n (k + 1) hk).symm
          ((AccumTT.prefixStepEquiv n k hk).symm (I, x), J) := by
      apply (Matrix.ttSplitEquiv n (k + 1) hk).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext (funext fun q ↦ ?_) (funext fun r ↦ ?_)
      · apply Fin.ext
        rw [Matrix.ttSplitEquiv_fst]
        by_cases hq : q.1 < k
        · have hq1 : Fin.castLE hk q = Fin.castLE (Nat.le_of_succ_le hk) ⟨q.1, hq⟩ := Fin.ext rfl
          rw [fin_dep_val_eq _ hq1, Matrix.ttSplitEquiv_symm_castLE]
          exact (AccumTT.prefixStepEquiv_symm_val_lt n k hk I x hq).symm
        · have hqk : q.1 = k := by omega
          have hq1 : Fin.castLE hk q = ⟨k + 0, by omega⟩ := Fin.ext hqk
          rw [fin_dep_val_eq _ hq1,
            Matrix.ttSplitEquiv_symm_add n k (Nat.le_of_succ_le hk) I _ ⟨0, by omega⟩,
            ttSuffixStepEquiv_symm_val_zero,
            AccumTT.prefixStepEquiv_symm_val_not_lt n k hk I x hq]
      · apply Fin.ext
        rw [Matrix.ttSplitEquiv_snd]
        have hr1 : (⟨k + 1 + r.1, by omega⟩ : Fin d) = ⟨k + (r.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [fin_dep_val_eq _ hr1,
          Matrix.ttSplitEquiv_symm_add n k (Nat.le_of_succ_le hk) I _ ⟨r.1 + 1, by omega⟩]
        exact ttSuffixStepEquiv_symm_val_succ n k hk x J r
    rw [hpre, hsplit]

private def suffixChain {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) :
    (k : ℕ) → (hk : k ≤ d) → TTSuffixIdx n k →
      Matrix (Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (A.rank (Fin.last d))) ℝ
  | k, hk, J =>
      if hkd : k < d then
        let p := ttSuffixStepEquiv n k hkd J
        sliceMat A k hkd p.1 * suffixChain A (k + 1) hkd p.2
      else
        Matrix.of fun α β ↦
          if α.1 = β.1 then 1 else 0
termination_by k => d - k

private lemma spatialPrefixVec_factor_suffixChain {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n)
    (k : ℕ) (hk : k ≤ d) (I : TTPrefixIdx n k hk) (J : TTSuffixIdx n k)
    (γ : Fin (A.rank (Fin.last d))) :
    A.fullSpatialBasis ((Matrix.ttSplitEquiv n k hk).symm (I, J)) γ =
      ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩),
        A.prefixBasisMat k hk I α * suffixChain A k hk J α γ := by
  suffices h : ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ d) (_ : d - k = rem)
      (I : TTPrefixIdx n k hk) (J : TTSuffixIdx n k) (γ : Fin (A.rank (Fin.last d))),
      A.fullSpatialBasis ((Matrix.ttSplitEquiv n k hk).symm (I, J)) γ =
        ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩),
          A.prefixBasisMat k hk I α * suffixChain A k hk J α γ from
    h (d - k) k hk rfl I J γ
  intro rem
  induction rem with
  | zero =>
    intro k hk hrem I J γ
    have hkd : k = d := by omega
    subst hkd
    unfold suffixChain
    have hnot : ¬ k < k := Nat.lt_irrefl k
    simp only [hnot, ↓reduceDIte, Matrix.of_apply]
    rw [AccumTT.fullSpatialBasis_apply, AccumTT.spatialPrefixVec_eq_prefixBasisMat]
    have hI : (fun q : Fin k ↦
        (Matrix.ttSplitEquiv n k le_rfl).symm (I, J) (Fin.castLE le_rfl q)) = I := by
      funext q
      exact Matrix.ttSplitEquiv_symm_castLE n k le_rfl I J q
    have hlhs : A.prefixBasisMat k le_rfl
        (fun q : Fin k ↦ (Matrix.ttSplitEquiv n k le_rfl).symm (I, J) (Fin.castLE le_rfl q)) γ =
        A.prefixBasisMat k hk I γ := by
      rw [hI]
    refine hlhs.trans ?_
    symm
    refine (Finset.sum_eq_single γ ?_ ?_).trans (by simp)
    · intro α _ hα
      have hne : α.1 ≠ γ.1 := fun hv ↦ hα (Fin.ext hv)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ rem ih =>
    intro k hk hrem I J γ
    have hkd : k < d := by omega
    unfold suffixChain
    simp only [hkd, ↓reduceDIte]
    let p := ttSuffixStepEquiv n k hkd J
    let I' : TTPrefixIdx n (k + 1) hkd := (AccumTT.prefixStepEquiv n k hkd).symm (I, p.1)
    have hsplit : (Matrix.ttSplitEquiv n k hk).symm (I, J) =
        (Matrix.ttSplitEquiv n (k + 1) hkd).symm (I', p.2) := by
      apply (Matrix.ttSplitEquiv n (k + 1) hkd).injective
      rw [Equiv.apply_symm_apply]
      have hpJ : (ttSuffixStepEquiv n k hkd).symm (p.1, p.2) = J :=
        (ttSuffixStepEquiv n k hkd).symm_apply_apply J
      refine Prod.ext (funext fun q ↦ ?_) (funext fun r ↦ ?_)
      · apply Fin.ext
        rw [Matrix.ttSplitEquiv_fst]
        by_cases hq : q.1 < k
        · have hq1 : Fin.castLE hkd q = Fin.castLE hk ⟨q.1, hq⟩ := Fin.ext rfl
          rw [fin_dep_val_eq _ hq1, Matrix.ttSplitEquiv_symm_castLE]
          exact (AccumTT.prefixStepEquiv_symm_val_lt n k hkd I p.1 hq).symm
        · have hqk : q.1 = k := by omega
          have hq1 : Fin.castLE hkd q = ⟨k + 0, by omega⟩ := Fin.ext hqk
          rw [fin_dep_val_eq _ hq1, Matrix.ttSplitEquiv_symm_add n k hk I J ⟨0, by omega⟩, ← hpJ,
            ttSuffixStepEquiv_symm_val_zero]
          exact (AccumTT.prefixStepEquiv_symm_val_not_lt n k hkd I p.1 hq).symm
      · apply Fin.ext
        rw [Matrix.ttSplitEquiv_snd]
        have hr1 : (⟨k + 1 + r.1, by omega⟩ : Fin d) = ⟨k + (r.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [fin_dep_val_eq _ hr1,
          Matrix.ttSplitEquiv_symm_add n k hk I J ⟨r.1 + 1, by omega⟩, ← hpJ]
        exact ttSuffixStepEquiv_symm_val_succ n k hkd p.1 p.2 r
    rw [hsplit, ih (k + 1) hkd (by omega) I' p.2 γ]
    have hpre : ∀ β,
        A.prefixBasisMat (k + 1) hkd I' β =
          ∑ α : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩),
            A.prefixBasisMat k hk I α * coreUMat A k hkd (α, p.1) β := by
      intro β
      rw [AccumTT.prefixBasisMat_succ_apply]
      have hI0 : (fun q : Fin k ↦ I' (Fin.castLE (Nat.le_succ k) q)) = I :=
        funext fun q ↦ AccumTT.prefixStepEquiv_symm_castLE n k hkd I p.1 q
      have hx0 : I' (Fin.last k) = p.1 :=
        AccumTT.prefixStepEquiv_symm_last n k hkd I p.1
      rw [hI0, hx0]
    simp_rw [hpre, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsl : sliceMat A k hkd p.1 α β = coreUMat A k hkd (α, p.1) β :=
      AccumTT.spatialSlice_apply A ⟨k, hkd⟩ p.1 α β
    rw [hsl]
    ring

private lemma orthResidual_reshapeStep_prefixProjMat_projectApprox {d : ℕ} {n : Fin d → ℕ}
    (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) (k : ℕ) (hk : k < d) :
    orthResidual (coreUMat A k hk)
      (reshapeStep k hk (prefixProjMat A (A.projectApprox Y) k (Nat.le_of_lt hk))) = 0 := by
  let hk' : k ≤ d := Nat.le_of_lt hk
  let M : Matrix (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) (BatchSuffixIdx n m (k + 1)) ℝ :=
    Matrix.of fun β ⟨J', col⟩ ↦
      ∑ γ : Fin (A.rank (Fin.last d)),
        suffixChain A (k + 1) hk J' β γ * A.projectLatent Y γ col
  suffices hfactor :
      reshapeStep k hk (prefixProjMat A (A.projectApprox Y) k hk') = coreUMat A k hk * M by
    rw [hfactor]
    exact orthResidual_mul_self (isOrthonormalCols_coreUMat A k hk) M
  ext ⟨α, x⟩ ⟨J', col⟩
  rw [reshapeStep_apply, prefixProjMat_eq_sum_prefixBasisMat]
  let J : TTSuffixIdx n k := (ttSuffixStepEquiv n k hk).symm (x, J')
  have hpJ : ttSuffixStepEquiv n k hk J = (x, J') := (ttSuffixStepEquiv n k hk).apply_symm_apply _
  have hentry : ∀ I : TTPrefixIdx n k hk',
      A.projectApprox Y ((Matrix.ttSplitEquiv n k hk').symm (I, J)) col =
        ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk'⟩),
          A.prefixBasisMat k hk' I α' *
          ((coreUMat A k hk * M) (α', x) (J', col)) := by
    intro I
    rw [AccumTT.projectApprox_apply]
    simp_rw [spatialPrefixVec_factor_suffixChain A k hk' I J]
    have hsc : ∀ α' γ,
        suffixChain A k hk' J α' γ =
          ∑ β : Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩),
            coreUMat A k hk (α', x) β * suffixChain A (k + 1) hk J' β γ := by
      intro α' γ
      conv_lhs => unfold suffixChain
      simp only [hk, ↓reduceDIte, hpJ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hsl : sliceMat A k hk x α' β = coreUMat A k hk (α', x) β :=
        AccumTT.spatialSlice_apply A ⟨k, hk⟩ x α' β
      rw [hsl]
    simp_rw [hsc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun α' _ ↦ ?_)
    rw [Matrix.mul_apply]
    simp_rw [Finset.mul_sum, M, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by ring)
  let c : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk'⟩) → ℝ :=
    fun α' ↦ (coreUMat A k hk * M) (α', x) (J', col)
  have hentry' : ∀ I : TTPrefixIdx n k hk',
      A.projectApprox Y ((Matrix.ttSplitEquiv n k hk').symm (I, J)) col =
        ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk'⟩),
          A.prefixBasisMat k hk' I α' * c α' := hentry
  refine (Finset.sum_congr rfl fun I _ ↦ by
    rw [hentry' I]
    exact Finset.mul_sum Finset.univ (fun α' ↦ A.prefixBasisMat k hk' I α' * c α') _).trans
    (Finset.sum_comm.trans ?_)
  have horth := Matrix.isOrthonormalCols_iff.mp (A.isOrthonormalCols_prefixBasisMat k hk')
  calc ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk'⟩),
          ∑ I : TTPrefixIdx n k hk',
            A.prefixBasisMat k hk' I α * (A.prefixBasisMat k hk' I α' * c α')
      = ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk'⟩),
          ((A.prefixBasisMat k hk')ᵀ * A.prefixBasisMat k hk') α α' * c α' := by
        refine Finset.sum_congr rfl fun α' _ ↦ ?_
        have hmul : ((A.prefixBasisMat k hk')ᵀ * A.prefixBasisMat k hk') α α' =
            ∑ I : TTPrefixIdx n k hk',
              (A.prefixBasisMat k hk')ᵀ α I * A.prefixBasisMat k hk' I α' :=
          Matrix.mul_apply
        rw [hmul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ ↦ by
          change A.prefixBasisMat k hk' I α * (A.prefixBasisMat k hk' I α' * c α') =
            A.prefixBasisMat k hk' I α * A.prefixBasisMat k hk' I α' * c α'
          ring
    _ = ∑ α' : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk'⟩),
          (1 : Matrix _ _ ℝ) α α' * c α' := by rw [horth]
    _ = c α := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro α' _ hne; simp [Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Sharp rank-invariance theorem for `ttIceUpdate`: if the existing spatial basis of `A`
approximates `Y` within every per-mode SVD tolerance
(`batchFrobNorm (Y - A.projectApprox Y) ≤ eps p` for all `p : Fin d`), then `ttIceUpdate` adds zero
singular vectors at every mode and leaves all TT-ranks unchanged
(`(ttIceUpdate A Y eps heps).rank = A.rank`). -/
theorem ttIceUpdate_rank_eq_of_proj_error_le {d : ℕ} {n : Fin d → ℕ} (A : AccumTT d n) {m : ℕ}
    (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p)
    (hproj : ∀ p : Fin d, batchFrobNorm (Y - A.projectApprox Y) ≤ eps p) :
    (ttIceUpdate A Y eps heps).rank = A.rank := by
  have hpass : ∀ (k : ℕ) (hk : k ≤ d),
      (∀ j : Fin (k + 1), (ttIcePass A Y eps heps k hk).addRank j = 0) ∧
      (∀ (α : Fin (A.rank ⟨k, Nat.lt_succ_of_le hk⟩)) (p : BatchSuffixIdx n m k),
        (ttIcePass A Y eps heps k hk).projMat
          (Fin.castAdd ((ttIcePass A Y eps heps k hk).addRank (Fin.last k)) α) p =
          prefixProjMat A Y k hk α p) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun j ↦ ?_, fun α ⟨J, col⟩ ↦ ?_⟩
      · rw [ttIcePass_zero]; rfl
      · rw [ttIcePass_zero]
        exact (ttIcePassBase_projMat_apply A Y eps _ J col).trans
          (prefixProjMat_zero_apply A Y hk α J col).symm
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨hadd_prev, hproj_prev⟩
      let st := ttIcePass A Y eps heps k (Nat.le_of_succ_le hk)
      have hst_last : st.addRank (Fin.last k) = 0 := hadd_prev (Fin.last k)
      let e0 :
          Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ + st.addRank (Fin.last k)) ≃
          Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) :=
        finCongr (by rw [hst_last, Nat.add_zero])
      have hproj_mat : st.projMat =
          (prefixProjMat A Y k (Nat.le_of_succ_le hk)).submatrix e0 id := by
        ext γ p
        have hγ : γ = Fin.castAdd (st.addRank (Fin.last k)) (e0 γ) := Fin.ext (by simp [e0])
        conv_lhs => rw [hγ]
        rw [hproj_prev (e0 γ) p]
        rfl
      let Upad : Matrix
          (Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ + st.addRank (Fin.last k)) ×
            Fin (n ⟨k, hk⟩))
          (Fin (A.rank ⟨k + 1, Nat.succ_lt_succ hk⟩)) ℝ :=
        padCoreRows (rAdd := st.addRank (Fin.last k)) (A.coreU ⟨k, hk⟩)
      have hRk_eq :
          orthResidual Upad (reshapeStep k hk st.projMat) =
          (orthResidual (coreUMat A k hk)
            (reshapeStep k hk (prefixProjMat A Y k (Nat.le_of_succ_le hk)))).submatrix
              (Equiv.prodCongr e0 (Equiv.refl _)) (Equiv.refl _) := by
        ext ⟨γ, x⟩ ⟨J', col⟩
        rw [orthResidual_def, orthResidual_def, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.one_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.submatrix_apply,
          Matrix.sub_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
        have h1 : reshapeStep k hk st.projMat (γ, x) (J', col) =
            reshapeStep k hk (prefixProjMat A Y k (Nat.le_of_succ_le hk)) (e0 γ, x) (J', col) := by
          rw [hproj_mat, reshapeStep_apply, reshapeStep_apply]; rfl
        rw [h1]
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hpad : ∀ (δ : Fin (A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ +
            st.addRank (Fin.last k))) (y : Fin (n ⟨k, hk⟩)),
            Upad (δ, y) β = coreUMat A k hk (e0 δ, y) β := by
          intro δ y
          have hlt : δ.1 < A.rank (⟨k, hk⟩ : Fin d).castSucc := by
            have h1 := δ.isLt
            have hrk : A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ =
                A.rank (⟨k, hk⟩ : Fin d).castSucc := rfl
            omega
          exact padCoreRows_apply_lt (A.coreU ⟨k, hk⟩) hlt y β
        rw [hpad γ x]
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Fintype.sum_equiv (Equiv.prodCongr e0 (Equiv.refl _)) _ _ fun ⟨δ, y⟩ ↦ ?_
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Matrix.transpose_apply]
        rw [hpad δ y]
        exact congrArg (coreUMat A k hk (e0 δ, y) β * ·)
          (by rw [hproj_mat, reshapeStep_apply, reshapeStep_apply]; rfl)
      have hRk_norm :
          ‖orthResidual Upad (reshapeStep k hk st.projMat)‖ ≤ eps ⟨k, hk⟩ := by
        rw [hRk_eq, frobenius_norm_reindexed]
        have hzero := orthResidual_reshapeStep_prefixProjMat_projectApprox A Y k hk
        have hdiff :
            orthResidual (coreUMat A k hk)
              (reshapeStep k hk (prefixProjMat A Y k (Nat.le_of_succ_le hk))) =
            orthResidual (coreUMat A k hk)
              (reshapeStep k hk
                (prefixProjMat A (Y - A.projectApprox Y) k (Nat.le_of_succ_le hk))) := by
          have hsub : prefixProjMat A (Y - A.projectApprox Y) k (Nat.le_of_succ_le hk) =
              prefixProjMat A Y k (Nat.le_of_succ_le hk) -
                prefixProjMat A (A.projectApprox Y) k (Nat.le_of_succ_le hk) :=
            prefixProjMat_sub A Y (A.projectApprox Y) k (Nat.le_of_succ_le hk)
          rw [hsub, reshapeStep_sub, orthResidual_sub, hzero, sub_zero]
        rw [hdiff]
        calc ‖orthResidual (coreUMat A k hk)
                (reshapeStep k hk
                  (prefixProjMat A (Y - A.projectApprox Y) k (Nat.le_of_succ_le hk)))‖
            ≤ ‖reshapeStep k hk
                (prefixProjMat A (Y - A.projectApprox Y) k (Nat.le_of_succ_le hk))‖ :=
              frobenius_norm_orthResidual_le (isOrthonormalCols_coreUMat A k hk) _
          _ = ‖prefixProjMat A (Y - A.projectApprox Y) k (Nat.le_of_succ_le hk)‖ :=
              frobenius_norm_reshapeStep k hk _
          _ ≤ batchFrobNorm (Y - A.projectApprox Y) :=
              frobenius_norm_prefixProjMat_le A (Y - A.projectApprox Y) k (Nat.le_of_succ_le hk)
          _ ≤ eps ⟨k, hk⟩ := hproj ⟨k, hk⟩
      have hsvd0 :
          (residualSVD
            (orthResidual Upad (reshapeStep k hk st.projMat))
            (heps ⟨k, hk⟩)).rank = 0 :=
        residualSVD_rank_eq_zero_of_norm_le _ (heps ⟨k, hk⟩) hRk_norm
      have hadd_next : ∀ j : Fin (k + 2), (ttIcePass A Y eps heps (k + 1) hk).addRank j = 0 := by
        intro j
        rw [ttIcePass_succ]
        refine Fin.lastCases ?_ (fun q ↦ ?_) j
        · rw [ttIcePassStep_addRank_last]
          exact hsvd0
        · rw [ttIcePassStep_addRank_castSucc]
          exact hadd_prev q
      refine ⟨hadd_next, fun β ⟨J', col⟩ ↦ ?_⟩
      rw [ttIcePass_succ, ttIcePassStep_projMat_castAdd]
      dsimp [prefixProjMat]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv (Equiv.prodCongr e0 (Equiv.refl _)) _ _ fun ⟨γ, x⟩ ↦ ?_
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Matrix.transpose_apply]
      have hlt : γ.1 < A.rank (⟨k, hk⟩ : Fin d).castSucc := by
        have h1 := γ.isLt
        have hrk : A.rank ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ =
            A.rank (⟨k, hk⟩ : Fin d).castSucc := rfl
        omega
      rw [padCoreRows_apply_lt (A.coreU ⟨k, hk⟩) hlt x β]
      exact congrArg (coreUMat A k hk (e0 γ, x) β * ·)
        (by rw [hproj_mat, reshapeStep_apply, reshapeStep_apply]; rfl)
  funext j
  dsimp [ttIceUpdate]
  rw [(hpass d le_rfl).1 j, Nat.add_zero]

/-- Empty initial accumulation (`numObs = 0`, `rank 0 = 1`, `rank (j + 1) = 0`) for starting an
online TT-ICE stream from increment `0`. -/
@[expose] def ttIceZeroInit (d : ℕ) (n : Fin d → ℕ) : AccumTT d n where
  numObs := 0
  rank := fun j ↦ if j.1 = 0 then 1 else 0
  rank_zero := rfl
  coreU := fun p ↦ Matrix.of fun _ β ↦ Fin.elim0 (Fin.cast (by simp) β)
  coreU_orth := fun p ↦ by
    rw [Matrix.isOrthonormalCols_iff]
    ext a
    exact Fin.elim0 (Fin.cast (by simp) a)
  lastCore := Matrix.of fun _ col ↦ Fin.elim0 col

/-- Sequential online execution of `ttIceUpdate` over a stream of `K` batches `Y_0, …, Y_{K-1}`
starting from `A₀ : AccumTT d n`. -/
noncomputable def ttIceStream {d : ℕ} {n : Fin d → ℕ}
    (A₀ : AccumTT d n) :
    (K : ℕ) → (m : Fin K → ℕ) → (Y : (t : Fin K) → BatchTensor n (m t)) →
    (eps : Fin K → Fin d → ℝ) → (heps : ∀ t p, 0 ≤ eps t p) → AccumTT d n
  | 0, _, _, _, _ => A₀
  | K + 1, m, Y, eps, heps =>
      ttIceUpdate
        (ttIceStream A₀ K (fun t ↦ m t.castSucc) (fun t ↦ Y t.castSucc)
          (fun t ↦ eps t.castSucc) (fun t p ↦ heps t.castSucc p))
        (Y (Fin.last K)) (eps (Fin.last K)) (heps (Fin.last K))

@[simp]
theorem ttIceStream_zero {d : ℕ} {n : Fin d → ℕ} (A₀ : AccumTT d n)
    (m : Fin 0 → ℕ) (Y : (t : Fin 0) → BatchTensor n (m t))
    (eps : Fin 0 → Fin d → ℝ) (heps : ∀ t p, 0 ≤ eps t p) :
    ttIceStream A₀ 0 m Y eps heps = A₀ := by rfl

@[simp]
theorem ttIceStream_succ {d : ℕ} {n : Fin d → ℕ} (A₀ : AccumTT d n)
    (K : ℕ) (m : Fin (K + 1) → ℕ) (Y : (t : Fin (K + 1)) → BatchTensor n (m t))
    (eps : Fin (K + 1) → Fin d → ℝ) (heps : ∀ t p, 0 ≤ eps t p) :
    ttIceStream A₀ (K + 1) m Y eps heps =
      ttIceUpdate
        (ttIceStream A₀ K (fun t ↦ m t.castSucc) (fun t ↦ Y t.castSucc)
          (fun t ↦ eps t.castSucc) (fun t p ↦ heps t.castSucc p))
        (Y (Fin.last K)) (eps (Fin.last K)) (heps (Fin.last K)) := by rfl

end Papers.arxiv_2211_12487

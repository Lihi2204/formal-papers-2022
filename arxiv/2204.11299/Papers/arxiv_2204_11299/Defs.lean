module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajendra Bhatia, Rajesh Sharma, "Extensions
   of the Schur majorisation inequalities", arXiv:2204.11299v1, https://arxiv.org/abs/2204.11299.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis

/-!
# Foundational Recalls, Schur Basics, and Principal Submatrix Embeddings

Shared definitions, 1-to-1 foundational equation recalls, Schur majorization basics, permutation
invariance, trace-complement identities, and principal submatrix prefix embeddings for the
formalization of Rajendra Bhatia and Rajesh Sharma, "Extensions of the Schur majorisation
inequalities" (`arXiv:2204.11299v1`), proved under standard Lean axioms.

## Main declarations

- Foundational recalls: `eigenvaluesInc_mono`, `offDiagRowSum_eq`, `offDiagSqSum_eq`,
  `bhatiaDavis_matrix_ineq`, `cauchy_interlacing_submatrix`, `bhatiaDavis_scalar_ineq`,
  `gershgorin_maxEigenvalue_le`, `gershgorin_le_minEigenvalue`.
- Basic Schur, permutation similarity, and trace complement:
  `eigenvaluesInc_zero_le_re_diag_and_re_diag_le_last`,
  `schur_majorization_prefix_le_and_trace_eq`, `perm_similarity_invariants`,
  `exists_perm_monotone_re_diag`, `exists_perm_hermitian_monotone_diag_nondiag`,
  `sum_fin_init_add_last`, `re_trace_eq_sum_diag_init_add_last`,
  `maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init`.
- Principal submatrix prefix embeddings: `principalPrefixInsertEmbed`, `principalPrefixIndexSet`,
  `sum_diag_submatrix_principalPrefix`, `sum_eigenvaluesInc_prefix_le_submatrix`.

## Source correspondence

`main.tex`:
-  (eq. `(1.1)`): `eigenvaluesInc_mono`.
-  (eq. `(1.3)`): `eigenvaluesInc_zero_le_re_diag_and_re_diag_le_last`.
-  (eq. `(1.4)`): `schur_majorization_prefix_le_and_trace_eq`.
- – (eqs. `(1.5)`–`(1.6)`): `offDiagRowSum_eq`, `offDiagSqSum_eq`.
- Line 83 (permutation similarity and monotone diagonal ordering): `perm_similarity_invariants`,
  `exists_perm_monotone_re_diag`, `exists_perm_hermitian_monotone_diag_nondiag`.
-  (eq. `(2.1)`): `bhatiaDavis_matrix_ineq`.
-  (eq. `(2.2)`): `cauchy_interlacing_submatrix`.
-  (eq. `(2.3)`): `bhatiaDavis_scalar_ineq`.
-  (eq. `(2.5)`) & dual (line 139): `gershgorin_maxEigenvalue_le`,
  `gershgorin_le_minEigenvalue`.
-  (eq. `(2.7)`): `maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init`.
-/

public section

namespace Papers.arxiv_2204_11299

open Matrix PositiveLinearMap
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Foundational Equation Recalls -/

/-- Eigenvalues of a finite Hermitian matrix arranged in nondecreasing order are monotone. -/
theorem eigenvaluesInc_mono {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Monotone hA.eigenvaluesInc :=
  hA.eigenvaluesInc_mono

/-- Off-diagonal `ℓ¹` row sum identity `r_i(A) = ∑ j ∈ Finset.univ.erase i, ‖A i j‖`. -/
theorem offDiagRowSum_eq {m R : Type*} [Fintype m] [DecidableEq m]
    [SeminormedAddGroup R] (A : Matrix m m R) (i : m) :
    A.offDiagRowSum i = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ :=
  Matrix.offDiagRowSum_def A i

/-- Off-diagonal `ℓ²` row sum identity `q_i(A) = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2`. -/
theorem offDiagSqSum_eq {m R : Type*} [Fintype m] [DecidableEq m]
    [NormedAddGroup R] (A : Matrix m m R) (i : m) :
    A.offDiagSqSum i = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ 2 :=
  Matrix.offDiagSqSum_def A i

/-- Matrix Bhatia–Davis variance inequality for a positive unital `ℝ`-linear map `Φ` on a
Hermitian matrix `A` whose real spectrum lies in `[m, M]`. -/
theorem bhatiaDavis_matrix_ineq {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (Φ : Matrix n n 𝕜 →ₚ[ℝ] Matrix k k 𝕜) (h1 : Φ 1 = 1)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m M : ℝ}
    (hspec : spectrum ℝ A ⊆ Set.Icc m M) :
    Φ (A ^ 2) - (Φ A) ^ 2 ≤ (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ∧
      (M • (1 : Matrix k k 𝕜) - Φ A) * (Φ A - m • (1 : Matrix k k 𝕜)) ≤
        ((M - m) / 2) ^ 2 • (1 : Matrix k k 𝕜) :=
  bhatiaDavis_sq_sub_apply_sq_le_of_spectrum_subset Φ h1 hA hspec

/-- Cauchy interlacing theorem for any principal submatrix of a finite Hermitian matrix. -/
theorem cauchy_interlacing_submatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n) :
    Interlaces (hA.submatrix f) hA :=
  Interlaces.submatrix hA f

/-- Scalar Bhatia–Davis variance inequality for a positive unital `ℝ`-linear functional `φ` on a
nonempty finite Hermitian matrix `A`. -/
theorem bhatiaDavis_scalar_ineq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (φ : Matrix n n 𝕜 →ₚ[ℝ] 𝕜) (h1 : φ 1 = 1) {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re (φ (A ^ 2)) - (RCLike.re (φ A)) ^ 2 ≤
      (hA.maxEigenvalue - RCLike.re (φ A)) * (RCLike.re (φ A) - hA.minEigenvalue) :=
  (bhatiaDavis_re_state φ h1 hA hA.minEigenvalue_smul_one_le hA.le_maxEigenvalue_smul_one).1

/-- Upper signed Hermitian Gershgorin bound on the largest eigenvalue. -/
theorem gershgorin_maxEigenvalue_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.maxEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) + A.offDiagRowSum i) :=
  hA.maxEigenvalue_le_sup'_diag_add_offDiagRowSum

/-- Lower signed Hermitian Gershgorin bound on the smallest eigenvalue. -/
theorem gershgorin_le_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i) - A.offDiagRowSum i) ≤
      hA.minEigenvalue :=
  hA.inf'_diag_sub_offDiagRowSum_le_minEigenvalue

/-! ### Basic Schur, Permutation Similarity, and Trace Complement -/

/-- Endpoint Schur diagonal bounds `λ₀(A) ≤ re (A 0 0)` and `re (A (n-1) (n-1)) ≤ λ_{n-1}(A)`
for any nonempty Hermitian matrix indexed by `Fin n`. -/
theorem eigenvaluesInc_zero_le_re_diag_and_re_diag_le_last {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩ ≤ RCLike.re (A 0 0) ∧
      RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) ≤
        hA.eigenvaluesInc
          ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  have hlo :
      hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩ ≤
        RCLike.re (A 0 0) := by
    have hidx0 : (⟨0, Fintype.card_pos (α := Fin n)⟩ : Fin (Fintype.card (Fin n))) =
        ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩ := Fin.ext rfl
    rw [← hidx0, ← hA.minEigenvalue_def]
    exact hA.minEigenvalue_le_re_diag 0
  have hhi : RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) ≤
      hA.eigenvaluesInc
        ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
    have hidx : (⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin n))) =
        ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
      ext; simp
    rw [← hidx, ← hA.maxEigenvalue_eq_eigenvaluesInc_last]
    exact hA.re_diag_le_maxEigenvalue ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  exact ⟨hlo, hhi⟩

/-- Prefix Schur majorization inequalities for all `r ≤ n` together with the full trace equality
at `r = n`. -/
theorem schur_majorization_prefix_le_and_trace_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    (∀ {r : ℕ} (hr : r ≤ n),
        ∑ j : Fin r, hA.eigenvaluesInc ⟨j.1, by rw [Fintype.card_fin]; omega⟩ ≤
          ∑ j : Fin r, RCLike.re (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩)) ∧
      ∑ j : Fin n, hA.eigenvaluesInc ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩ =
        ∑ j : Fin n, RCLike.re (A j j) := by
  refine ⟨fun {_} hr ↦ hA.sum_eigenvaluesInc_prefix_le_sum_diag hr, ?_⟩
  have htr : RCLike.re A.trace = ∑ j : Fin n, RCLike.re (A j j) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  rw [← htr, ← hA.sum_eigenvaluesInc_eq_re_trace]
  exact (finCongr (Fintype.card_fin n)).symm.sum_comp hA.eigenvaluesInc

/-- Reindexing both row and column indices by a permutation `e : m ≃ m` preserves ascending
eigenvalues and transports diagonal entries, diagonal real parts, `offDiagRowSum`, and
`offDiagSqSum`. -/
theorem perm_similarity_invariants {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (e : m ≃ m) :
    (∀ k, (hA.reindex e).eigenvaluesInc k = hA.eigenvaluesInc k) ∧
      (∀ i, (A.reindex e e) i i = A (e.symm i) (e.symm i)) ∧
      (∀ i, RCLike.re ((A.reindex e e) i i) = RCLike.re (A (e.symm i) (e.symm i))) ∧
      (∀ i, (A.reindex e e).offDiagRowSum i = A.offDiagRowSum (e.symm i)) ∧
      (∀ i, (A.reindex e e).offDiagSqSum i = A.offDiagSqSum (e.symm i)) := by
  refine ⟨fun k ↦ ?_, fun i ↦ rfl, fun i ↦ rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [Fin.cast_eq_self] using hA.eigenvaluesInc_reindex e k
  · exact offDiagRowSum_submatrix_equiv A e.symm i
  · exact offDiagSqSum_submatrix_equiv A e.symm i

/-- Every square matrix on `Fin n` admits a simultaneous row-and-column permutation making the
real parts of its diagonal entries nondecreasing. -/
theorem exists_perm_monotone_re_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ e : Fin n ≃ Fin n, Monotone (fun i ↦ RCLike.re ((A.reindex e e) i i)) :=
  ⟨(Tuple.sort fun i ↦ RCLike.re (A i i)).symm, Tuple.monotone_sort fun i ↦ RCLike.re (A i i)⟩

/-- Every non-diagonal `n × n` Hermitian matrix admits a simultaneous row-and-column permutation
similarity preserving Hermiticity, ascending eigenvalues, and non-diagonality while ordering the
diagonal real parts nondecreasingly. -/
theorem exists_perm_hermitian_monotone_diag_nondiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hnd : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    ∃ e : Fin n ≃ Fin n,
      (A.reindex e e).IsHermitian ∧
      Monotone (fun i ↦ RCLike.re ((A.reindex e e) i i)) ∧
      (∃ i j, i ≠ j ∧ (A.reindex e e) i j ≠ 0) ∧
      (∀ k, (hA.reindex e).eigenvaluesInc k = hA.eigenvaluesInc k) := by
  obtain ⟨e, he⟩ := exists_perm_monotone_re_diag A
  obtain ⟨i, j, hij, hne⟩ := hnd
  refine ⟨e, hA.reindex e, he, ⟨e i, e j, e.injective.ne hij, ?_⟩, fun k ↦ ?_⟩
  · simpa only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply] using hne
  · simpa only [Fin.cast_eq_self] using hA.eigenvaluesInc_reindex e k

/-- Splitting a sum over `Fin n` (with `[NeZero n]`) into its first `n - 1` terms plus the last
term. -/
theorem sum_fin_init_add_last {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∑ i : Fin (n - 1), f ⟨i.1, by have := NeZero.pos n; omega⟩) +
        f ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ =
      ∑ i : Fin n, f i := by
  have hpos : 0 < n := NeZero.pos n
  have hsplit : n - 1 + 1 = n := by omega
  conv_rhs => rw [← (finCongr hsplit).sum_comp f, Fin.sum_univ_castSucc]
  congr 1

/-- Splitting the real part of the trace of an `n × n` matrix into the first `n - 1` diagonal
real parts plus the last diagonal real part. -/
theorem re_trace_eq_sum_diag_init_add_last {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) 𝕜) :
    RCLike.re A.trace =
      (∑ i : Fin (n - 1), RCLike.re (A ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
          ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)) +
        RCLike.re (A ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  rw [← sum_fin_init_add_last (fun i ↦ RCLike.re (A i i))]

/-- Trace identity isolating the largest eigenvalue:
`λ_max(A) = re (tr A) - ∑ i : Fin (n - 1), λ_i↑(A)`. -/
theorem maxEigenvalue_eq_re_trace_sub_sum_eigenvaluesInc_init {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    hA.maxEigenvalue =
      RCLike.re A.trace -
        ∑ i : Fin (n - 1), hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ := by
  have htr : RCLike.re A.trace =
      (∑ i : Fin (n - 1), hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩) +
        hA.maxEigenvalue := by
    rw [← hA.sum_eigenvaluesInc_eq_re_trace]
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [← (finCongr hcard).symm.sum_comp hA.eigenvaluesInc]
    rw [← sum_fin_init_add_last (fun i : Fin n ↦ hA.eigenvaluesInc ((finCongr hcard).symm i)),
      hA.maxEigenvalue_eq_eigenvaluesInc_last]
    congr 1
    exact congrArg hA.eigenvaluesInc (Fin.ext (by simp [Fintype.card_fin]))
  linarith

/-! ### Principal Submatrix Prefix Embeddings -/

/-- Embedding `Fin (r + 1) ↪ Fin n` sending `0, ..., r - 1` to themselves and the last coordinate
`r` to `t`, provided `r ≤ t.1`. -/
@[expose] def principalPrefixInsertEmbed {n r : ℕ} (t : Fin n) (ht : r ≤ t.1) :
    Fin (r + 1) ↪ Fin n where
  toFun i := if hi : i.1 < r then ⟨i.1, lt_of_lt_of_le hi (ht.trans (Nat.le_of_lt t.isLt))⟩ else t
  inj' a b hab := by
    dsimp only at hab
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [ha, ↓reduceDIte, hb] at hab
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
    · simp only [ha, ↓reduceDIte, hb] at hab
      have hval := congrArg (Fin.val : Fin n → ℕ) hab
      dsimp at hval
      omega
    · simp only [ha, ↓reduceDIte, hb] at hab
      have hval := congrArg (Fin.val : Fin n → ℕ) hab
      dsimp at hval
      omega
    · have ha_eq : a.1 = r := by have := a.2; omega
      have hb_eq : b.1 = r := by have := b.2; omega
      exact Fin.ext (ha_eq.trans hb_eq.symm)

theorem principalPrefixInsertEmbed_def {n r : ℕ} (t : Fin n) (ht : r ≤ t.1) (i : Fin (r + 1)) :
    principalPrefixInsertEmbed t ht i =
      if hi : i.1 < r then ⟨i.1, lt_of_lt_of_le hi (ht.trans (Nat.le_of_lt t.isLt))⟩ else t := rfl

@[simp, grind =]
theorem principalPrefixInsertEmbed_castSucc {n r : ℕ} (t : Fin n) (ht : r ≤ t.1) (i : Fin r) :
    principalPrefixInsertEmbed t ht i.castSucc = ⟨i.1, by omega⟩ := by
  simp only [principalPrefixInsertEmbed_def, Fin.val_castSucc, i.isLt, ↓reduceDIte]

@[simp, grind =]
theorem principalPrefixInsertEmbed_last {n r : ℕ} (t : Fin n) (ht : r ≤ t.1) :
    principalPrefixInsertEmbed t ht (Fin.last r) = t := by
  simp [principalPrefixInsertEmbed_def]

/-- The `(r + 1)`-element index subset `{0, ..., r - 1, t}` of `Fin n`, matching the principal
submatrix diagonal entries `{a_{00}, ..., a_{r-1,r-1}, a_{tt}}`. -/
@[expose] def principalPrefixIndexSet {n : ℕ} (r : ℕ) (t : Fin n) : Finset (Fin n) :=
  insert t (Finset.univ.filter fun s : Fin n ↦ s.1 < r)

theorem principalPrefixIndexSet_def {n : ℕ} (r : ℕ) (t : Fin n) :
    principalPrefixIndexSet r t = insert t (Finset.univ.filter fun s : Fin n ↦ s.1 < r) := rfl

@[simp, grind =]
theorem mem_principalPrefixIndexSet {n : ℕ} (r : ℕ) (t s : Fin n) :
    s ∈ principalPrefixIndexSet r t ↔ s = t ∨ s.1 < r := by
  simp [principalPrefixIndexSet_def]

theorem principalPrefixIndexSet_nonempty {n : ℕ} (r : ℕ) (t : Fin n) :
    (principalPrefixIndexSet r t).Nonempty :=
  Finset.insert_nonempty _ _

/-- When `t.1 = r`, `principalPrefixIndexSet r t` coincides with `{s : Fin n | s.1 < r + 1}`. -/
theorem principalPrefixIndexSet_eq_filter_lt_succ {n : ℕ} (r : ℕ) {t : Fin n} (ht : t.1 = r) :
    principalPrefixIndexSet r t = Finset.univ.filter fun s : Fin n ↦ s.1 < r + 1 := by
  ext s
  simp only [mem_principalPrefixIndexSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hs) <;> omega
  · intro hs
    by_cases hs' : s.1 < r
    · exact Or.inr hs'
    · exact Or.inl (Fin.ext (by omega))

@[simp, grind =]
theorem image_principalPrefixInsertEmbed {n r : ℕ} (t : Fin n) (ht : r ≤ t.1) :
    Finset.univ.image (principalPrefixInsertEmbed t ht) = principalPrefixIndexSet r t := by
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_principalPrefixIndexSet]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < r
    · refine Or.inr ?_
      simp only [principalPrefixInsertEmbed_def, hi, ↓reduceDIte]
    · have hi_eq : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
      rw [hi_eq, principalPrefixInsertEmbed_last]
      exact Or.inl rfl
  · rintro (hst | hs)
    · exact ⟨Fin.last r, hst ▸ principalPrefixInsertEmbed_last t ht⟩
    · refine ⟨⟨s.1, by omega⟩, ?_⟩
      simp only [principalPrefixInsertEmbed_def, hs, ↓reduceDIte]

/-- Diagonal real-part sum over the first `r` coordinates of the principal submatrix indexed by
`principalPrefixInsertEmbed t ht`. -/
theorem sum_diag_submatrix_principalPrefix {n r : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (t : Fin n) (ht : r ≤ t.1) :
    ∑ i : Fin (r + 1 - 1), RCLike.re ((A.submatrix (principalPrefixInsertEmbed t ht)
        (principalPrefixInsertEmbed t ht)) ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) =
      ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (⟨i.1, by omega⟩ : Fin (r + 1)) = (Fin.cast rfl i : Fin r).castSucc := Fin.ext rfl
  rw [submatrix_apply, hi, principalPrefixInsertEmbed_castSucc]
  rfl

/-- Cauchy interlacing comparison for the sum of the `r` smallest eigenvalues of `A` against the
`(r + 1) × (r + 1)` principal submatrix indexed by `{0, ..., r - 1, t}`. -/
theorem sum_eigenvaluesInc_prefix_le_submatrix {n r : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (t : Fin n) (ht : r ≤ t.1) :
    ∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin r, (hA.submatrix (principalPrefixInsertEmbed t ht)).eigenvaluesInc
        ⟨i.1, by rw [Fintype.card_fin]; omega⟩ := by
  have hinter := Interlaces.submatrix hA (principalPrefixInsertEmbed t ht)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := hinter.le_eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩
  simpa only [Fin.castLE_mk] using hle

end Papers.arxiv_2204_11299

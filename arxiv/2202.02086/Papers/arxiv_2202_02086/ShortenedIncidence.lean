module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iliya Bouyukliev and Stefka Bouyuklieva, "About Code Equivalence -- a Geometric Approach",
arXiv:2202.02086 (v1), https://arxiv.org/abs/2202.02086. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_02086.SimplexIncidence

/-!
# Shortened Incidence Matrices and Algorithm CESIMPG

Formalizes the core theory of Section 3.2 ("Algorithm for Code Equivalence using a Shortened
Incidence Matrix of Projective Geometry") of Bouyukliev and Bouyuklieva, *"About Code Equivalence
-- a Geometric Approach"* (`arXiv:2202.02086v1`), establishing:

* The shortened simplex matrix $A_G = G_{q,k}^T G$ (correcting $A_k^T G$ in the source, which is
  dimensionally undefined for $k \ge 2$) and its normalization $\mathcal{N}(A_G)$: its rows are
  nonzero codewords of $C$, pairwise nonproportional, and exhaust all nonzero codewords up to
  unit scalar multiples; for projective full-length codes, $\mathcal{N}(A_G)$ matches the support
  submatrix of $\mathcal{N}(A_k)$ up to column bijection.
* Reduction of any full-row-rank generator matrix $G$ to systematic form $[I_k \mid E]$ (and
  column-normalized systematic form).
* **Theorem 3**: if $\mathcal{N}(A_{G_1}) \ncong \mathcal{N}(A_{G_2})$,
  then $C_1$ and $C_2$ are inequivalent (valid for all full-row-rank generator matrices over any
  finite field).
* **Case (1)** ($H_1 = \mathrm{Aut}(\mathcal{N}(A_{G_1})) = \bot$): uniqueness of the column
  permutation $\sigma$, equivalence with the homogeneous linear system for nonzero scalars
  $\lambda_1, \dots, \lambda_n$, and automatic invertibility of $Q(\sigma, \lambda)$.
* **Case (2)** ($H_1$ nontrivial): the subgroup of liftable column permutations, sufficiency of
  lifting generators $\tau_1, \dots, \tau_m$ plus testing a single $\sigma_0$, coset containment
  $\sigma \in \sigma_0 H_1$, and the divisibility $(q - 1)|H_1| \mid |\mathrm{Aut}(C_1)|$.

## Main declarations

* `shortenedSimplexMatrix`, `erratum_simplexGramTranspose_mul_dim_mismatch`,
  `row_shortenedSimplexMatrix_mem`, `row_shortenedSimplexMatrix_ne_zero`,
  `row_shortenedSimplexMatrix_not_proportional`, `exists_unique_smul_row_shortenedSimplexMatrix_eq`,
  `normalizeMatrix_shortenedSimplexMatrix_eq_submatrix`,
  `erratum_shortened_support_cols_card_ne_nonprojective`.
* `IsSystematicMatrix`, `exists_systematic_perm_gl`, `exists_systematic_normalized_of_col_ne_zero`.
* `semilinear_shortenedSimplexMatrix_relation`,
  `matrixIsomorphic_normalize_shortened_of_isSemilinearEquivalent`,
  `theorem_three_not_isSemilinearEquivalent_of_not_matrixIsomorphic`,
  `theorem_three_not_isSeqCodeEquivalent_of_not_matrixIsomorphic`.
* `unique_perm_of_matrixColAutGroup_eq_bot`, `shortenedLeftFactor`,
  `mul_systematic_eq_iff_shortenedLeftFactor`, `isUnit_shortenedLeftFactor_of_eq`,
  `case_one_monomialEquivalent_iff_system`, `case_one_seqCodeEquivalent_zmod_iff_system`.
* `liftableColPerms`, `liftableColPerms_le_matrixColAutGroup`,
  `closure_le_liftableColPerms_of_generators`, `case_two_monomialEquivalent_iff_single_perm`,
  `case_two_seqCodeEquivalent_zmod_iff_single_perm`, `case_two_equiv_perm_mem_coset`,
  `case_two_liftable_coset_solution`, `card_sub_one_mul_card_H1_dvd_card_monomialAut`.

## Source correspondence

* `main.tex` (Section 3.2, lines 354–438):
  * Line 358: `shortenedSimplexMatrix`, `erratum_simplexGramTranspose_mul_dim_mismatch`,
    `row_shortenedSimplexMatrix_mem`, `row_shortenedSimplexMatrix_ne_zero`,
    `row_shortenedSimplexMatrix_not_proportional`,
    `exists_unique_smul_row_shortenedSimplexMatrix_eq`,
    `normalizeMatrix_shortenedSimplexMatrix_eq_submatrix`,
    `erratum_shortened_support_cols_card_ne_nonprojective`, `IsSystematicMatrix`,
    `exists_systematic_perm_gl`, `exists_systematic_normalized_of_col_ne_zero`.
  * Theorem 3 (, lines 360–365):
    `matrixIsomorphic_normalize_shortened_of_isSemilinearEquivalent`,
    `theorem_three_not_isSemilinearEquivalent_of_not_matrixIsomorphic`,
    `theorem_three_not_isSeqCodeEquivalent_of_not_matrixIsomorphic`.
  * Case (1) (lines 371–385): `unique_perm_of_matrixColAutGroup_eq_bot`, `shortenedLeftFactor`,
    `mul_systematic_eq_iff_shortenedLeftFactor`, `isUnit_shortenedLeftFactor_of_eq`,
    `case_one_monomialEquivalent_iff_system`, `case_one_seqCodeEquivalent_zmod_iff_system`.
  * Case (2) (lines 388–398, 434): `liftableColPerms`, `liftableColPerms_le_matrixColAutGroup`,
    `closure_le_liftableColPerms_of_generators`, `case_two_monomialEquivalent_iff_single_perm`,
    `case_two_seqCodeEquivalent_zmod_iff_single_perm`, `case_two_equiv_perm_mem_coset`,
    `case_two_liftable_coset_solution`, `card_sub_one_mul_card_H1_dvd_card_monomialAut`.

## Formalization Notes

* Line 358 writes $A_G = A_k^T G$; since $A_k^T$ is $\theta(k-1,q) \times \theta(k-1,q)$ and $G$
  is $k \times n$ with $\theta(k-1,q) \ne k$ for all $k \ge 2$
  (`erratum_simplexGramTranspose_mul_dim_mismatch`), the intended matrix is $G_{q,k}^T G$. Moreover,
  for non-projective full-length codes $\mathcal{N}(A_G)$ has $n$ columns whereas the nonzero
  entries of $\chi(C, G)$ index strictly fewer than $n$ columns (witnessed for $k = 3, n = 4$ over
  $\mathbb{F}_2$ by `erratum_shortened_support_cols_card_ne_nonprojective`).
-/

public section

namespace Papers.arxiv_2202_02086

open Finset Function Matrix Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

section ShortenedMatrixAndRows

/-- The $\theta(k-1, q) \times n$ shortened simplex matrix $A_G = G_{q,k}^T G$ associated to a
$k \times n$ matrix $G$ over $F$. -/
@[expose] noncomputable def shortenedSimplexMatrix {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F) :
    Matrix (Fin (qarySimplexLength (Fintype.card F) k)) (Fin n) F :=
  (simplexGenMatrix k F)ᵀ * G

theorem shortenedSimplexMatrix_def {k n : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (G : Matrix (Fin k) (Fin n) F) :
    shortenedSimplexMatrix G = (simplexGenMatrix k F)ᵀ * G := rfl

@[simp, grind =] theorem shortenedSimplexMatrix_apply {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F)
    (i : Fin (qarySimplexLength (Fintype.card F) k)) (j : Fin n) :
    shortenedSimplexMatrix G i j = (simplexGenMatrix k F).col i ⬝ᵥ G.col j := by
  rw [shortenedSimplexMatrix_def, Matrix.mul_apply, dotProduct]; rfl

/-- Row $i$ of $A_G = G_{q,k}^T G$ equals $u_i \cdot G$. -/
theorem row_shortenedSimplexMatrix_eq_vecMul {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F)
    (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (shortenedSimplexMatrix G).row i = (simplexGenMatrix k F).col i ᵥ* G := by
  ext j
  simp only [Matrix.row_apply, shortenedSimplexMatrix_apply, Matrix.vecMul_eq_sum, dotProduct,
    Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Erratum note for `main.tex` line 358**: for all $k \ge 2$ and any finite field $F$,
$\theta(k-1, |F|) > k$, so $A_k^T$ has incompatible inner dimension with $G : M_{k \times n}(F)$,
and $A_G$ must be $G_{q,k}^T G$ rather than $A_k^T G$. -/
theorem erratum_simplexGramTranspose_mul_dim_mismatch {k : ℕ} (hk : 2 ≤ k)
    (F : Type*) [Field F] [Fintype F] :
    qarySimplexLength (Fintype.card F) k ≠ k := by
  have hlt : k < qarySimplexLength (Fintype.card F) k := by
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    induction k, hk using Nat.le_induction with
    | base =>
      have h2 : qarySimplexLength (Fintype.card F) 2 = 1 + Fintype.card F := by
        rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_succ]
        simp
      omega
    | succ m hm ih =>
      rw [qarySimplexLength_succ]
      have hpow : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ Fintype.card_pos
      omega
  exact hlt.ne'

private lemma vecMul_injective_of_linearIndependent {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row) :
    Function.Injective (fun a : Fin k → F ↦ a ᵥ* G) := by
  intro a b hab
  have hmat : Matrix.of (fun _ : Fin 1 ↦ a) * G = Matrix.of (fun _ : Fin 1 ↦ b) * G := by
    ext _ j; simpa [Matrix.mul_apply, Matrix.vecMul_eq_sum] using congrFun hab j
  exact congrFun (eq_of_mul_eq_of_linearIndependent hli hmat) 0

/-- Every row of $A_G$ is a codeword in $C$ when $G$ generates $C$. -/
theorem row_shortenedSimplexMatrix_mem {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G)
    (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (shortenedSimplexMatrix G).row i ∈ C := by
  rw [row_shortenedSimplexMatrix_eq_vecMul, ← (LinearCode.isGeneratorMatrix_def C G).mp hG,
    Matrix.mem_generatedBy_iff]
  exact ⟨(simplexGenMatrix k F).col i, rfl⟩

/-- When $G$ has linearly independent rows, every row of $A_G$ is nonzero. -/
theorem row_shortenedSimplexMatrix_ne_zero {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row)
    (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (shortenedSimplexMatrix G).row i ≠ 0 := by
  intro h; rw [row_shortenedSimplexMatrix_eq_vecMul] at h
  exact simplexGenMatrix_col_ne_zero k F i
    (vecMul_injective_of_linearIndependent hli (h.trans (Matrix.zero_vecMul _).symm))

/-- When $G$ has linearly independent rows, distinct rows of $A_G$ are pairwise nonproportional
over $F$. -/
theorem row_shortenedSimplexMatrix_not_proportional {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row)
    {i j : Fin (qarySimplexLength (Fintype.card F) k)} (hij : i ≠ j) (c : F) :
    (shortenedSimplexMatrix G).row i ≠ c • (shortenedSimplexMatrix G).row j := by
  intro h
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_smul] at h; exact row_shortenedSimplexMatrix_ne_zero hli i h
  have hcol : (simplexGenMatrix k F).col i = c • (simplexGenMatrix k F).col j := by
    refine vecMul_injective_of_linearIndependent hli ?_; dsimp only
    rw [← row_shortenedSimplexMatrix_eq_vecMul, h, row_shortenedSimplexMatrix_eq_vecMul]
    ext l; simp [Matrix.vecMul_eq_sum, mul_assoc, Finset.mul_sum]
  have heq := eq_of_isNormalizedVec_of_units_smul (isNormalizedVec_simplexGenMatrix_col k F i)
    (isNormalizedVec_simplexGenMatrix_col k F j) (c := Units.mk0 c hc0) hcol.symm
  have hmk : Projectivization.mk F ((simplexGenMatrix k F).col i)
      (simplexGenMatrix_col_ne_zero k F i) =
      Projectivization.mk F ((simplexGenMatrix k F).col j)
      (simplexGenMatrix_col_ne_zero k F j) := by simp only [heq]
  rw [mk_simplexGenMatrix_col, mk_simplexGenMatrix_col] at hmk
  exact hij ((lexProjEquiv F k).injective hmk)

/-- **Maximality of the rows of $A_G$**: for any full-row-rank generator matrix $G$ of $C$, every
nonzero codeword $w \in C$ is a unique unit scalar multiple of a unique row of $A_G$. -/
theorem exists_unique_smul_row_shortenedSimplexMatrix_eq {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F} (hG : IsFullRankGenerator C G)
    {w : Fin n → F} (hw : w ∈ C) (hw0 : w ≠ 0) :
    ∃! i : Fin (qarySimplexLength (Fintype.card F) k),
      ∃ c : Fˣ, w = (c : F) • (shortenedSimplexMatrix G).row i := by
  rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG.1, Matrix.mem_generatedBy_iff] at hw
  obtain ⟨a, rfl⟩ := hw
  have ha0 : a ≠ 0 := by rintro rfl; simp at hw0
  let i₀ := (lexProjEquiv F k).symm (Projectivization.mk F a ha0)
  have hmk : Projectivization.mk F a ha0 =
      Projectivization.mk F ((simplexGenMatrix k F).col i₀)
        (simplexGenMatrix_col_ne_zero k F i₀) := by
    rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F a ((simplexGenMatrix k F).col i₀) ha0
    (simplexGenMatrix_col_ne_zero k F i₀)).mp hmk
  refine ⟨i₀, ⟨c, ?_⟩, fun j ⟨c', hj⟩ ↦ ?_⟩
  · rw [row_shortenedSimplexMatrix_eq_vecMul, ← hc]
    ext l; simp [Matrix.vecMul_eq_sum, Units.smul_def, mul_assoc, Finset.mul_sum]
  · by_contra hne
    have h1 : (c : F) • (shortenedSimplexMatrix G).row i₀ =
        (c' : F) • (shortenedSimplexMatrix G).row j := by
      rw [← hj, row_shortenedSimplexMatrix_eq_vecMul, ← hc]
      ext l; simp [Matrix.vecMul_eq_sum, Units.smul_def, mul_assoc, Finset.mul_sum]
    have h2 := congrArg (((c : F)⁻¹) • ·) h1
    rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul, smul_smul] at h2
    exact row_shortenedSimplexMatrix_not_proportional hG.2 (fun h : i₀ = j ↦ hne h.symm)
      ((c : F)⁻¹ * (c' : F)) h2

/-- Column $j$ of $\mathcal{N}(A_G)$ equals column `[G.col j]` of $\mathcal{N}(A_k)$ whenever
`G.col j ≠ 0`. -/
theorem normalizeMatrix_shortenedSimplexMatrix_col {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] {G : Matrix (Fin k) (Fin n) F}
    (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (i : Fin (qarySimplexLength (Fintype.card F) k)) (j : Fin n) :
    normalizeMatrix (shortenedSimplexMatrix G) i j =
      normalizeMatrix (simplexGramMatrix k F) i
        ((lexProjEquiv F k).symm (Projectivization.mk F (G.col j) (hcol j))) := by
  let u := (lexProjEquiv F k).symm (Projectivization.mk F (G.col j) (hcol j))
  have hmk : Projectivization.mk F (G.col j) (hcol j) =
      Projectivization.mk F ((simplexGenMatrix k F).col u)
        (simplexGenMatrix_col_ne_zero k F u) := by
    rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F (G.col j) ((simplexGenMatrix k F).col u)
    (hcol j) (simplexGenMatrix_col_ne_zero k F u)).mp hmk
  have hzero : shortenedSimplexMatrix G i j = 0 ↔ simplexGramMatrix k F i u = 0 := by
    rw [shortenedSimplexMatrix_apply, simplexGramMatrix_apply, ← hc, Units.smul_def,
      dotProduct_smul, smul_eq_mul, mul_eq_zero_iff_left c.ne_zero]
  rw [normalizeMatrix_apply, normalizeMatrix_apply, if_congr hzero rfl rfl]

private lemma mem_filter_any {α : Type*} {p : α → Prop} {d : DecidablePred p}
    {s : Finset α} {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p d s a

/-- For a projective full-length generator matrix $G$, $\mathcal{N}(A_G)$ is equal to the
submatrix of $\mathcal{N}(A_k)$ on the support of $\chi(C, G)$ up to column bijection. -/
theorem normalizeMatrix_shortenedSimplexMatrix_eq_submatrix {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] {G : Matrix (Fin k) (Fin n) F}
    (hcol : ∀ j : Fin n, G.col j ≠ 0) (hproj : IsProjectiveMultiset (multisetOfCols G)) :
    ∃ e : Fin n ≃ { u : Fin (qarySimplexLength (Fintype.card F) k) // codeCharVec G u ≠ 0 },
      normalizeMatrix (shortenedSimplexMatrix G) =
        (normalizeMatrix (simplexGramMatrix k F)).submatrix id (fun j ↦ (e j).1) := by
  classical
  let f : Fin n →
      { u : Fin (qarySimplexLength (Fintype.card F) k) // codeCharVec G u ≠ 0 } :=
    fun j ↦
      ⟨(lexProjEquiv F k).symm (Projectivization.mk F (G.col j) (hcol j)), by
        rw [codeCharVec_apply, Nat.cast_ne_zero, multisetOfCols_def, Finset.card_ne_zero]
        refine ⟨j, ?_⟩
        rw [mem_filter_any]
        exact ⟨Finset.mem_univ _, hcol j, (Equiv.apply_symm_apply _ _).symm⟩⟩
  have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hmk := (lexProjEquiv F k).symm.injective (congrArg Subtype.val h)
    exact (isProjectiveMultiset_multisetOfCols_iff hcol).mp hproj j₁ j₂ hmk
  have hfsurj : Function.Surjective f := fun ⟨u, hu⟩ ↦ by
    rw [codeCharVec_apply, Nat.cast_ne_zero, multisetOfCols_def, Finset.card_ne_zero] at hu
    obtain ⟨j, hj⟩ := hu
    rw [mem_filter_any] at hj
    obtain ⟨_, hmk⟩ := hj.2
    refine ⟨j, Subtype.ext ?_⟩
    exact (Equiv.symm_apply_eq _).mpr hmk
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ext fun i j ↦ ?_⟩
  rw [Matrix.submatrix_apply, id_eq]
  exact normalizeMatrix_shortenedSimplexMatrix_col hcol i j

end ShortenedMatrixAndRows

section SystematicForm

/-- A $k \times n$ matrix $G$ is in *systematic form* $[I_k \mid E]$ if $k \le n$ and its first $k$
columns form the $k \times k$ identity matrix. -/
@[expose] def IsSystematicMatrix {k n : ℕ} {F : Type*} [Zero F] [One F]
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∃ hk : k ≤ n, ∀ i j : Fin k, G i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = if i = j then 1 else 0

theorem isSystematicMatrix_def {k n : ℕ} {F : Type*} [Zero F] [One F]
    (G : Matrix (Fin k) (Fin n) F) :
    IsSystematicMatrix G =
      (∃ hk : k ≤ n, ∀ i j : Fin k, G i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = if i = j then 1 else 0) :=
  rfl

@[simp, grind =] theorem isSystematicMatrix_iff {k n : ℕ} {F : Type*} [Zero F] [One F]
    {G : Matrix (Fin k) (Fin n) F} :
    IsSystematicMatrix G ↔
      ∃ hk : k ≤ n, ∀ i j : Fin k, G i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = if i = j then 1 else 0 :=
  Iff.rfl

theorem IsSystematicMatrix.le {k n : ℕ} {F : Type*} [Zero F] [One F]
    {G : Matrix (Fin k) (Fin n) F} (h : IsSystematicMatrix G) : k ≤ n := h.1

theorem IsSystematicMatrix.apply_castLE {k n : ℕ} {F : Type*} [Zero F] [One F]
    {G : Matrix (Fin k) (Fin n) F} (h : IsSystematicMatrix G) (i j : Fin k) :
    G i (Fin.castLE h.le j) = if i = j then 1 else 0 := h.2 i j

/-- **Erratum note for `main.tex` line 358**: for a non-projective systematic full-length code in
$\mathrm{PG}(2, 2)$ ($k = 3, n = 4$), namely $G = [I_3 \mid (1, 0, 0)^T]$ over $\mathbb{F}_2$, the
support of $\chi(C, G)$ has cardinality $3 < 4 = n$, strictly fewer than the columns of
$\mathcal{N}(A_G)$. -/
theorem erratum_shortened_support_cols_card_ne_nonprojective :
    let _ := zmodLinearOrder 2
    let G : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∨ (i = 0 ∧ j = 3) then 1 else 0
    let C : LinearCode (ZMod 2) (Fin 4) := G.generatedBy
    IsFullRankGenerator C G ∧
      IsSystematicMatrix G ∧
      C.IsFullLength ∧
      ¬ C.IsProjective ∧
      Fintype.card { u : Fin (qarySimplexLength (Fintype.card (ZMod 2)) 3) //
        codeCharVec G u ≠ 0 } = 3 ∧
      Fintype.card { u : Fin (qarySimplexLength (Fintype.card (ZMod 2)) 3) //
        codeCharVec G u ≠ 0 } < 4 := by
  let _ := zmodLinearOrder 2
  let G : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∨ (i = 0 ∧ j = 3) then 1 else 0
  let C : LinearCode (ZMod 2) (Fin 4) := G.generatedBy
  have hk : (3 : ℕ) ≤ 4 := by decide
  have hGentry : ∀ i j : Fin 3, G i (Fin.castLE hk j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [G]
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc (Fin.castLE hk i)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply]
      at h0
    have hterm : (∑ r : Fin 3, c r * G r (Fin.castLE hk i)) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hGentry i i]
      · intro r _ hr; simp [hGentry r i, hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact hterm ▸ h0
  have hG : IsFullRankGenerator C G := ⟨G.isGeneratorMatrix_generatedBy, hli⟩
  have hsys : IsSystematicMatrix G := ⟨hk, hGentry⟩
  have hcol : ∀ j : Fin 4, G.col j ≠ 0 := fun j h0 ↦ by
    fin_cases j
    · have h := congrFun h0 0; simp [G] at h
    · have h := congrFun h0 1; simp [G] at h
    · have h := congrFun h0 2; simp [G] at h
    · have h := congrFun h0 0; simp [G] at h
  have hfull : C.IsFullLength := (isFullLength_iff_col_ne_zero hG.1).mpr hcol
  have hcol3 : G.col 3 = G.col 0 := funext fun i ↦ by fin_cases i <;> simp [G]
  have hnonproj : ¬ C.IsProjective := by
    intro hproj
    rw [isProjective_iff_isProjectiveMultiset hfull hG.1,
      isProjectiveMultiset_multisetOfCols_iff hcol] at hproj
    have hmk : Projectivization.mk (ZMod 2) (G.col 0) (hcol 0) =
        Projectivization.mk (ZMod 2) (G.col 3) (hcol 3) := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp [hcol3]⟩
    exact absurd (hproj 0 3 hmk) (by decide)
  classical
  let S := { u : Fin (qarySimplexLength (Fintype.card (ZMod 2)) 3) // codeCharVec G u ≠ 0 }
  let f : Fin 3 → S := fun i ↦
    ⟨(lexProjEquiv (ZMod 2) 3).symm
      (Projectivization.mk (ZMod 2) (G.col (Fin.castLE hk i)) (hcol (Fin.castLE hk i))), by
      rw [codeCharVec_apply, Nat.cast_ne_zero, multisetOfCols_def, Finset.card_ne_zero]
      exact ⟨Fin.castLE hk i, by
        rw [mem_filter_any]
        exact ⟨Finset.mem_univ _, hcol (Fin.castLE hk i), (Equiv.apply_symm_apply _ _).symm⟩⟩⟩
  have hfinj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hmk : Projectivization.mk (ZMod 2) (G.col (Fin.castLE hk i₁))
        (hcol (Fin.castLE hk i₁)) =
        Projectivization.mk (ZMod 2) (G.col (Fin.castLE hk i₂)) (hcol (Fin.castLE hk i₂)) := by
      have hs := congrArg (fun x : S ↦ lexProjEquiv (ZMod 2) 3 x.1) h
      simpa [f] using hs
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hmk
    have hi := congrFun hc i₁
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.col_apply,
      hGentry i₁ i₁, ↓reduceIte, hGentry i₁ i₂] at hi
    by_contra hne
    simp [hne] at hi
  have hfsurj : Function.Surjective f := fun ⟨u, hu⟩ ↦ by
    rw [codeCharVec_apply, Nat.cast_ne_zero, multisetOfCols_def, Finset.card_ne_zero] at hu
    obtain ⟨j, hj⟩ := hu
    rw [mem_filter_any] at hj
    obtain ⟨_, hmk⟩ := hj.2
    have hex : ∃ i : Fin 3, Projectivization.mk (ZMod 2) (G.col (Fin.castLE hk i))
        (hcol (Fin.castLE hk i)) = lexProjEquiv (ZMod 2) 3 u := by
      fin_cases j
      · exact ⟨0, hmk⟩
      · exact ⟨1, hmk⟩
      · exact ⟨2, hmk⟩
      · refine ⟨0, ((Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, ?_⟩).trans hmk⟩
        simp [hcol3]
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Subtype.ext ((Equiv.symm_apply_eq _).mpr hi)⟩
  have hcard : Fintype.card S = 3 := by
    simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)).symm
  have hlt : Fintype.card S < 4 := by rw [hcard]; decide
  exact ⟨hG, hsys, hfull, hnonproj, hcard, hlt⟩

private lemma span_cols_eq_top_of_linearIndependent_rows {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row) :
    Submodule.span F (Set.range G.col) = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : Fin k → F, x ∉ Submodule.span F (Set.range G.col) := by
    by_contra hall; push Not at hall
    exact hne (eq_top_iff.mpr fun y _ ↦ hall y)
  let W := Submodule.span F (Set.range G.col)
  have hq : (Submodule.Quotient.mk x : (Fin k → F) ⧸ W) ≠ 0 :=
    fun h ↦ hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  let b := Module.Free.chooseBasis F ((Fin k → F) ⧸ W)
  obtain ⟨i, hi⟩ : ∃ i, b.repr (Submodule.Quotient.mk x) i ≠ 0 := by
    by_contra h0; push Not at h0
    exact hq (b.repr.injective (Finsupp.ext fun j ↦ by simp [h0 j]))
  let φ : (Fin k → F) →ₗ[F] F := ((Finsupp.lapply i).comp b.repr.toLinearMap).comp W.mkQ
  let a : Fin k → F := fun r ↦ φ (Pi.single r 1)
  have hφ_eq : ∀ v : Fin k → F, φ v = a ⬝ᵥ v := fun v ↦ by
    have hv : v = ∑ r : Fin k, v r • Pi.single (M := fun _ ↦ F) r (1 : F) := by
      ext s; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [a, dotProduct, map_smul, smul_eq_mul, mul_comm]
  have ha0 : a ≠ 0 := by
    intro h0; apply hi
    change φ x = 0; rw [hφ_eq x, h0, zero_dotProduct]
  have hsum : a ᵥ* G = 0 := by
    ext j; change a ⬝ᵥ G.col j = 0; rw [← hφ_eq]
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, rfl⟩), map_zero]
  exact ha0
    (vecMul_injective_of_linearIndependent hli (hsum.trans (Matrix.zero_vecMul _).symm))

/-- Every full-row-rank $k \times n$ matrix $G$ can be brought into systematic form $[I_k \mid E]$
via left multiplication by an invertible $k \times k$ matrix $Q$ and a column permutation
$\sigma$. -/
theorem exists_systematic_perm_gl {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row) :
    ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (σ : Equiv.Perm (Fin n)),
      IsSystematicMatrix (Q.1 * G * σ.permMatrix F) := by
  classical
  have hk : k ≤ n := by
    have hfin := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      G.isGeneratorMatrix_generatedBy hli
    have hle := Submodule.finrank_le (G.generatedBy)
    rw [Module.finrank_fin_fun, ← hfin, Fintype.card_fin] at hle
    exact hle
  have hspan : Submodule.span F (Set.range G.col) = ⊤ :=
    span_cols_eq_top_of_linearIndependent_rows hli
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent F (Set.range G.col)
  have : Finite b := Set.Finite.to_subtype ((Set.finite_range G.col).subset hb_sub)
  have : Fintype b := Fintype.ofFinite b
  let bas : Module.Basis b F (Fin k → F) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_span, hspan])
  have hcard : Fintype.card b = k := by
    have h := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let eB : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hf_ex : ∀ r : Fin k, ∃ j : Fin n, G.col j = (eB r).1 := fun r ↦ hb_sub (eB r).2
  choose f hf using hf_ex
  have hfinj : Function.Injective f := fun r₁ r₂ h ↦ eB.injective (Subtype.ext (by
    rw [← hf r₁, ← hf r₂, h]))
  let S₁ : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  let S₂ : Finset (Fin n) := Finset.univ.image f
  have hS1 : S₁.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  have hS2 : S₂.card = k := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have hcompl_card : Fintype.card { j : Fin n // j ∉ S₁ } =
      Fintype.card { j : Fin n // j ∉ S₂ } := by
    simp only [Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun j : Fin n ↦ j ∉ S₁) = S₁ᶜ := by ext; simp
    have h2 : (Finset.univ.filter fun j : Fin n ↦ j ∉ S₂) = S₂ᶜ := by ext; simp
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hS1, hS2]
  let eC : { j : Fin n // j ∉ S₁ } ≃ { j : Fin n // j ∉ S₂ } :=
    Fintype.equivOfCardEq hcompl_card
  let τFun : Fin n → Fin n := fun j ↦
    if hj : j.1 < k then f ⟨j.1, hj⟩
    else (eC ⟨j, fun hmem ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      exact hj (hr ▸ r.2)⟩).1
  have hτ_inj : Function.Injective τFun := by
    intro j₁ j₂ h
    by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
    · simp only [τFun, h1, ↓reduceDIte, h2] at h
      exact Fin.ext (Fin.mk.inj (hfinj h))
    · simp only [τFun, h1, ↓reduceDIte, h2] at h
      exact absurd (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) (eC _).2
    · simp only [τFun, h1, ↓reduceDIte, h2] at h
      exact absurd (h.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) (eC _).2
    · simp only [τFun, h1, ↓reduceDIte, h2] at h
      exact Fin.ext (congrArg Fin.val (congrArg Subtype.val (eC.injective (Subtype.ext h))))
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)).symm
  have hσ_symm : ∀ r : Fin k, σ.symm (Fin.castLE hk r) = f r := fun r ↦ by
    change τFun (Fin.castLE hk r) = f r; simp [τFun, r.isLt]
  let B : Matrix (Fin k) (Fin k) F := Matrix.of fun i r ↦ G i (f r)
  have hB_li : LinearIndependent F B.col := by
    have hcolB : B.col = fun r ↦ (eB r).1 := funext fun r ↦ (hf r)
    rw [hcolB]
    exact hb_li.comp (fun r ↦ eB r) (fun _ _ h ↦ eB.injective h)
  have hB_inj : Function.Injective B.mulVec := by
    intro x y hxy
    have h0 : B *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hsum : ∑ r : Fin k, (x r - y r) • B.col r = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using congrFun h0 i
    exact funext fun r ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hB_li (x - y) hsum r)
  let Q : Matrix.GeneralLinearGroup (Fin k) F :=
    ((Matrix.mulVec_injective_iff_isUnit (A := B)).mp hB_inj).unit⁻¹
  refine ⟨Q, σ, hk, fun i r ↦ ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hcol_perm : ∀ s : Fin k, (G * σ.permMatrix F) s (Fin.castLE hk r) = G s (f r) := fun s ↦ by
    change ((G * σ.permMatrix F).col (Fin.castLE hk r)) s = G s (f r)
    rw [show (G * σ.permMatrix F).col (Fin.castLE hk r) = G.col (σ.symm (Fin.castLE hk r)) by
      ext a; simp only [Matrix.col_apply, Matrix.mul_apply, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (σ.symm (Fin.castLE hk r))]
      · simp
      · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ absurd ((Equiv.eq_symm_apply _).mpr h) hx
      · intro h; exact absurd (Finset.mem_univ _) h]
    rw [hσ_symm r]; rfl
  have hQB : (Q.1 * B) i r = if i = r then 1 else 0 := by
    have h1 : Q.1 * B = 1 := by
      change ((Matrix.mulVec_injective_iff_isUnit (A := B)).mp hB_inj).unit⁻¹.1 *
        ((Matrix.mulVec_injective_iff_isUnit (A := B)).mp hB_inj).unit.1 = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h1, Matrix.one_apply]
  have hsum_eq : (∑ j : Fin k, Q.1 i j * (G * σ.permMatrix F) j ⟨r.1, lt_of_lt_of_le r.2 hk⟩) =
      (Q.1 * B) i r := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (Q.1 i s * ·) ?_
    exact hcol_perm s
  exact hsum_eq.trans hQB

/-- Every full-row-rank $k \times n$ matrix with nonzero columns is monomially/row-equivalent to a
systematic matrix $[I_k \mid E]$ whose columns are all normalized coordinate vectors. -/
theorem exists_systematic_normalized_of_col_ne_zero {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row)
    (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (σ : Equiv.Perm (Fin n)) (D : Fin n → Fˣ),
      IsSystematicMatrix (Q.1 * G * σ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))) ∧
        ∀ j : Fin n, IsNormalizedVec
          ((Q.1 * G * σ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))).col j) := by
  classical
  obtain ⟨Q, σ, hk, hsys⟩ := exists_systematic_perm_gl hli
  let G' := Q.1 * G * σ.permMatrix F
  have hG'_col : ∀ j : Fin n, G'.col j ≠ 0 := fun j h0 ↦ by
    have hin : ∀ s : Fin k, (G * σ.permMatrix F) s j = G s (σ.symm j) := fun s ↦ by
      simp only [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some.injEq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (σ.symm j)]
      · simp
      · intro x _ hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((Equiv.eq_symm_apply _).mpr h) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcol_perm : G'.col j = Q.1 *ᵥ G.col (σ.symm j) := by
      ext i
      rw [Matrix.col_apply]
      dsimp only [G']
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg (Q.1 i s * ·) (hin s)
    rw [hcol_perm] at h0
    exact hcol (σ.symm j)
      (Matrix.mulVec_injective_of_isUnit Q.isUnit (h0.trans (mulVec_zero _).symm))
  let D : Fin n → Fˣ := fun j ↦
    Units.mk0 (G'.col j (firstNonzeroFin (hG'_col j)))⁻¹
      (inv_ne_zero (apply_firstNonzeroFin_ne_zero (hG'_col j)))
  refine ⟨Q, σ, D, ⟨hk, fun i j ↦ ?_⟩, fun j ↦ ?_⟩
  · have hcol_id : G'.col (Fin.castLE hk j) = Pi.single j (1 : F) :=
      funext fun r ↦ (hsys r j).trans (by simp [Pi.single_apply, eq_comm])
    have hDj : D (Fin.castLE hk j) = 1 := by
      apply Units.ext
      let idx := firstNonzeroFin (hG'_col (Fin.castLE hk j))
      have hne : G'.col (Fin.castLE hk j) idx ≠ 0 := apply_firstNonzeroFin_ne_zero _
      have hidx : idx = j := by
        by_contra hne'
        apply hne; rw [hcol_id, Pi.single_eq_of_ne hne']
      change (G'.col (Fin.castLE hk j) idx)⁻¹ = 1
      rw [hidx, hcol_id, Pi.single_eq_same, inv_one]
    change (G' * Matrix.diagonal (fun s ↦ (D s : F))) i (Fin.castLE hk j) = if i = j then 1 else 0
    rw [Matrix.mul_diagonal, hDj, Units.val_one, mul_one]
    exact hsys i j
  · have hcolD : (G' * Matrix.diagonal (fun s ↦ (D s : F))).col j = normalizeVec (G'.col j) := by
      ext i
      rw [Matrix.col_apply, Matrix.mul_diagonal, normalizeVec_of_ne_zero (hG'_col j)]
      simp [D, mul_comm]
    rw [hcolD]
    exact isNormalizedVec_normalizeVec (hG'_col j)

end SystematicForm

section TheoremThree

private lemma isUnit_transpose_gl' {k : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.GeneralLinearGroup (Fin k) F) : IsUnit A.1ᵀ :=
  isUnit_iff_exists_inv.mpr ⟨(A⁻¹.1)ᵀ, by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]⟩

private lemma invTransposeGL_comp_symm_ne_zero {k : ℕ} {F : Type*} [Field F]
    (Q : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) :
    ρ.symm ∘ ((Q⁻¹.1)ᵀ *ᵥ x) ≠ 0 := fun h ↦ hx (by
  have h1 : (Q⁻¹.1)ᵀ *ᵥ x = 0 := funext fun r ↦ ρ.symm.injective (by simpa using congrFun h r)
  exact Matrix.mulVec_injective_of_isUnit (isUnit_transpose_gl' Q⁻¹)
    (h1.trans (mulVec_zero _).symm))

private lemma col_semilinear_mul {k n : ℕ} {F : Type*} [Field F]
    (G : Matrix (Fin k) (Fin n) F) (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) (ρ : F ≃+* F)
    (j : Fin n) :
    (matrixMapRingEquiv ρ.toRingHom G * σ.permMatrix F *
        Matrix.diagonal (fun s ↦ (lam s : F))).col j =
      (lam j : F) • (ρ ∘ G.col (σ.symm j)) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_one, matrixMapRingEquiv_apply]
  have hsum : (∑ x : Fin n, if σ x = j then ρ.toRingHom (G i x) else 0) =
      ρ.toRingHom (G i (σ.symm j)) := by
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ absurd ((Equiv.eq_symm_apply σ).mpr h) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]; simp [mul_comm]

/-- A matrix equation $Q G_2 = \rho(G_1) P_\sigma D$ induces a row permutation $\tau$ such that
$\mathcal{N}(A_{G_1}).\mathrm{submatrix}\;\tau\;\sigma^{-1} = \mathcal{N}(A_{G_2})$. -/
theorem semilinear_shortenedSimplexMatrix_relation {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    {Q : Matrix.GeneralLinearGroup (Fin k) F} {σ : Equiv.Perm (Fin n)}
    {lam : Fin n → Fˣ} {ρ : F ≃+* F}
    (hQ : Q.1 * G₂ =
      matrixMapRingEquiv ρ.toRingHom G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))) :
    ∃ τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k)),
      (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ σ.symm =
        normalizeMatrix (shortenedSimplexMatrix G₂) := by
  let fRow : Fin (qarySimplexLength (Fintype.card F) k) →
      Fin (qarySimplexLength (Fintype.card F) k) := fun i ↦
    (lexProjEquiv F k).symm (Projectivization.mk F
      (ρ.symm ∘ ((Q⁻¹.1)ᵀ *ᵥ (simplexGenMatrix k F).col i))
      (invTransposeGL_comp_symm_ne_zero Q ρ (simplexGenMatrix_col_ne_zero k F i)))
  have hfRow_inj : Function.Injective fRow := fun i₁ i₂ heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _
      (invTransposeGL_comp_symm_ne_zero Q ρ (simplexGenMatrix_col_ne_zero k F i₁))
      (invTransposeGL_comp_symm_ne_zero Q ρ (simplexGenMatrix_col_ne_zero k F i₂))).mp
      ((lexProjEquiv F k).symm.injective heq)
    have hmul : (Q⁻¹.1)ᵀ *ᵥ (simplexGenMatrix k F).col i₁ =
        ρ c • ((Q⁻¹.1)ᵀ *ᵥ (simplexGenMatrix k F).col i₂) := funext fun r ↦ by
      have hr := congrArg ρ (congrFun hc r)
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul] using hr.symm
    rw [← Matrix.mulVec_smul] at hmul
    have hcol := Matrix.mulVec_injective_of_isUnit (isUnit_transpose_gl' Q⁻¹) hmul
    have heq_col := eq_of_isNormalizedVec_of_units_smul
      (isNormalizedVec_simplexGenMatrix_col k F i₁)
      (isNormalizedVec_simplexGenMatrix_col k F i₂)
      (c := Units.map ρ.toMonoidHom c) hcol.symm
    have hmk' : Projectivization.mk F ((simplexGenMatrix k F).col i₁)
        (simplexGenMatrix_col_ne_zero k F i₁) =
        Projectivization.mk F ((simplexGenMatrix k F).col i₂)
        (simplexGenMatrix_col_ne_zero k F i₂) := by simp only [heq_col]
    rw [mk_simplexGenMatrix_col, mk_simplexGenMatrix_col] at hmk'
    exact (lexProjEquiv F k).injective hmk'
  let τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k)) :=
    Equiv.ofBijective fRow (Finite.injective_iff_bijective.mp hfRow_inj)
  refine ⟨τ, ext fun i j ↦ ?_⟩
  rw [Matrix.submatrix_apply, normalizeMatrix_eq_iff_zero_iff,
    shortenedSimplexMatrix_apply, shortenedSimplexMatrix_apply]
  have hcol_tau : Projectivization.mk F ((simplexGenMatrix k F).col (τ i))
      (simplexGenMatrix_col_ne_zero k F (τ i)) =
      Projectivization.mk F (ρ.symm ∘ ((Q⁻¹.1)ᵀ *ᵥ (simplexGenMatrix k F).col i))
        (invTransposeGL_comp_symm_ne_zero Q ρ (simplexGenMatrix_col_ne_zero k F i)) :=
    (mk_simplexGenMatrix_col k F (τ i)).trans ((lexProjEquiv F k).apply_symm_apply _)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _
    (simplexGenMatrix_col_ne_zero k F (τ i))
    (invTransposeGL_comp_symm_ne_zero Q ρ (simplexGenMatrix_col_ne_zero k F i))).mp hcol_tau
  have hG2_col : G₂.col j =
      Q⁻¹.1 *ᵥ ((lam j : F) • (ρ ∘ G₁.col (σ.symm j))) := by
    have hcolj := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M.col j) hQ
    rw [col_semilinear_mul] at hcolj
    have h1 := congrArg (fun v : Fin k → F ↦ Q⁻¹.1 *ᵥ v) (by
      ext r; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun hcolj r :
      Q.1 *ᵥ G₂.col j = (lam j : F) • (ρ ∘ G₁.col (σ.symm j)))
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at h1
  have hdot2 : (simplexGenMatrix k F).col i ⬝ᵥ G₂.col j =
      (lam j : F) * ρ ((c⁻¹ : Fˣ) * ((simplexGenMatrix k F).col (τ i) ⬝ᵥ G₁.col (σ.symm j))) := by
    rw [hG2_col, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    congr 1
    have hc' : (Q⁻¹.1)ᵀ *ᵥ (simplexGenMatrix k F).col i =
        ρ (c⁻¹ : Fˣ) • (ρ ∘ (simplexGenMatrix k F).col (τ i)) := by
      ext r
      have hr := congrArg (fun x ↦ ρ ((c⁻¹ : Fˣ) * x)) (congrFun hc r)
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Function.comp_apply] at hr
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
        RingEquiv.apply_symm_apply, map_mul] at hr
      simpa [Pi.smul_apply, smul_eq_mul] using hr
    have hdot_map :
        (ρ ∘ (simplexGenMatrix k F).col (τ i)) ⬝ᵥ (ρ ∘ G₁.col (σ.symm j)) =
          ρ ((simplexGenMatrix k F).col (τ i) ⬝ᵥ G₁.col (σ.symm j)) := by
      simp [dotProduct, map_sum, map_mul]
    rw [hc', smul_dotProduct, smul_eq_mul, hdot_map, ← map_mul]
  rw [hdot2, mul_eq_zero_iff_left (lam j).ne_zero, map_eq_zero,
    mul_eq_zero_iff_left (c⁻¹ : Fˣ).ne_zero]

/-- If two codes with full-row-rank generator matrices $G_1$ and $G_2$ are semilinearly equivalent,
then $\mathcal{N}(A_{G_1}) \cong \mathcal{N}(A_{G_2})$. -/
theorem matrixIsomorphic_normalize_shortened_of_isSemilinearEquivalent {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (heq : IsSemilinearEquivalent C₁ C₂) :
    MatrixIsomorphic (normalizeMatrix (shortenedSimplexMatrix G₁))
      (normalizeMatrix (shortenedSimplexMatrix G₂)) := by
  obtain ⟨Q, σ, lam, ρ, hQ⟩ := (isSemilinearEquivalent_iff_exists_matrix_eq hG₁ hG₂).mp heq
  obtain ⟨τ, hτ⟩ := semilinear_shortenedSimplexMatrix_relation hQ
  exact ⟨τ, σ.symm, hτ⟩

/-- **Theorem 3 (, `main.tex` lines 360–365)**: if
$\mathcal{N}(A_{G_1}) \ncong \mathcal{N}(A_{G_2})$, then the codes $C_1$ and $C_2$ are not
semilinearly equivalent. -/
theorem theorem_three_not_isSemilinearEquivalent_of_not_matrixIsomorphic {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (hn : ¬ MatrixIsomorphic (normalizeMatrix (shortenedSimplexMatrix G₁))
      (normalizeMatrix (shortenedSimplexMatrix G₂))) :
    ¬ IsSemilinearEquivalent C₁ C₂ := fun h ↦
  hn (matrixIsomorphic_normalize_shortened_of_isSemilinearEquivalent hG₁ hG₂ h)

/-- **Theorem 3 (sequential equivalence form)**: if
$\mathcal{N}(A_{G_1}) \ncong \mathcal{N}(A_{G_2})$, then $C_1$ and $C_2$ are not sequentially
equivalent. -/
theorem theorem_three_not_isSeqCodeEquivalent_of_not_matrixIsomorphic {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (hn : ¬ MatrixIsomorphic (normalizeMatrix (shortenedSimplexMatrix G₁))
      (normalizeMatrix (shortenedSimplexMatrix G₂))) :
    ¬ IsSeqCodeEquivalent C₁ C₂ := fun h ↦
  theorem_three_not_isSemilinearEquivalent_of_not_matrixIsomorphic hG₁ hG₂ hn
    (isSeqCodeEquivalent_iff_isSemilinearEquivalent.mp h)

end TheoremThree

section CaseOneTrivialAut

/-- When `matrixColAutGroup B₁ = ⊥` and `MatrixIsomorphic B₁ B₂`, there is a unique column
permutation `σ` matching `B₁` to `B₂` (written `B₁.submatrix τ σ.symm = B₂` to align directly
with $G_1 P_\sigma$). -/
theorem unique_perm_of_matrixColAutGroup_eq_bot {m n : ℕ} {α : Type*}
    {B₁ B₂ : Matrix (Fin m) (Fin n) α} (hbot : matrixColAutGroup B₁ = ⊥)
    (hiso : MatrixIsomorphic B₁ B₂) :
    ∃! σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin m), B₁.submatrix τ σ.symm = B₂ := by
  obtain ⟨τ₀, σ₀, h0⟩ := hiso
  refine ⟨σ₀.symm, ⟨τ₀, by simpa using h0⟩, fun σ ⟨τ, hτ⟩ ↦ ?_⟩
  have hmem : σ.symm * σ₀⁻¹ ∈ matrixColAutGroup B₁ := by
    rw [mem_matrixColAutGroup]
    refine ⟨τ * τ₀⁻¹, ext fun i j ↦ ?_⟩
    have hA := congrFun (congrFun hτ (τ₀⁻¹ i)) (σ₀⁻¹ j)
    have hB := congrFun (congrFun h0 (τ₀⁻¹ i)) (σ₀⁻¹ j)
    simp only [Matrix.submatrix_apply] at hA hB
    simpa [Matrix.submatrix_apply] using hA.trans hB.symm
  rw [hbot, Subgroup.mem_bot] at hmem
  have hsymm : σ.symm = σ₀ := mul_inv_eq_one.mp hmem
  exact congrArg Equiv.symm hsymm

/-- Matrix $Q(\sigma, \lambda) = (\lambda_0 g_{i_0}, \ldots, \lambda_{k-1} g_{i_{k-1}})$ where
$i_r = \sigma^{-1}(r)$ (`main.tex` line 379). -/
@[expose] def shortenedLeftFactor {k n : ℕ} {F : Type*} [Mul F]
    (G₁ : Matrix (Fin k) (Fin n) F) (hk : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i r ↦ lam (Fin.castLE hk r) * G₁ i (σ.symm (Fin.castLE hk r))

theorem shortenedLeftFactor_def {k n : ℕ} {F : Type*} [Mul F]
    (G₁ : Matrix (Fin k) (Fin n) F) (hk : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → F) :
    shortenedLeftFactor G₁ hk σ lam =
      Matrix.of fun i r ↦ lam (Fin.castLE hk r) * G₁ i (σ.symm (Fin.castLE hk r)) := rfl

@[simp, grind =] theorem shortenedLeftFactor_apply {k n : ℕ} {F : Type*} [Mul F]
    (G₁ : Matrix (Fin k) (Fin n) F) (hk : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → F) (i r : Fin k) :
    shortenedLeftFactor G₁ hk σ lam i r =
      lam (Fin.castLE hk r) * G₁ i (σ.symm (Fin.castLE hk r)) := rfl

private lemma col_mul_permMatrix_diagonal' {k n : ℕ} {F : Type*} [Field F]
    (G : Matrix (Fin k) (Fin n) F) (σ : Equiv.Perm (Fin n)) (lam : Fin n → F) (j : Fin n) :
    (G * σ.permMatrix F * Matrix.diagonal lam).col j = lam j • G.col (σ.symm j) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_one]
  have hsum : (∑ x : Fin n, if σ x = j then G i x else 0) = G i (σ.symm j) := by
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ absurd ((Equiv.eq_symm_apply σ).mpr h) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- **Block decomposition of $Q G_2 = G_1 P_\sigma D$ for systematic $G_2 = [I_k \mid E]$**:
equality holds if and only if $Q = Q(\sigma, \lambda)$ and the linear system
$Q(\sigma, \lambda) g^{(2)}_j = \lambda_j g^{(1)}_{\sigma^{-1}(j)}$ holds for all $j \ge k$. -/
theorem mul_systematic_eq_iff_shortenedLeftFactor {k n : ℕ} {F : Type*} [Field F]
    {G₁ G₂ : Matrix (Fin k) (Fin n) F} {hk : k ≤ n}
    (hsys : ∀ i r : Fin k, G₂ i (Fin.castLE hk r) = if i = r then 1 else 0)
    (Q : Matrix (Fin k) (Fin k) F) (σ : Equiv.Perm (Fin n)) (lam : Fin n → F) :
    Q * G₂ = G₁ * σ.permMatrix F * Matrix.diagonal lam ↔
      Q = shortenedLeftFactor G₁ hk σ lam ∧
        ∀ j : Fin n, k ≤ j.1 →
          shortenedLeftFactor G₁ hk σ lam *ᵥ G₂.col j = lam j • G₁.col (σ.symm j) := by
  have hcolL : ∀ j : Fin n, (Q * G₂).col j = Q *ᵥ G₂.col j := fun j ↦ by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  have hcolR : ∀ j : Fin n, (G₁ * σ.permMatrix F * Matrix.diagonal lam).col j =
      lam j • G₁.col (σ.symm j) := col_mul_permMatrix_diagonal' G₁ σ lam
  constructor
  · intro h
    have hQ : Q = shortenedLeftFactor G₁ hk σ lam := by
      ext i r
      have hcolr :=
        congrFun (congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M.col (Fin.castLE hk r)) h) i
      rw [hcolL, hcolR] at hcolr
      have hcol2 : G₂.col (Fin.castLE hk r) = Pi.single r 1 :=
        funext fun s ↦ (hsys s r).trans (by simp [Pi.single_apply, eq_comm])
      rw [hcol2, mulVec_single] at hcolr
      simpa [shortenedLeftFactor_apply] using hcolr
    refine ⟨hQ, fun j _ ↦ ?_⟩
    have hcolj := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M.col j) h
    rwa [hcolL, hcolR, hQ] at hcolj
  · rintro ⟨rfl, htail⟩
    ext i j
    have hcolj : (shortenedLeftFactor G₁ hk σ lam * G₂).col j =
        (G₁ * σ.permMatrix F * Matrix.diagonal lam).col j := by
      rw [hcolL, hcolR]
      by_cases hj : j.1 < k
      · let r : Fin k := ⟨j.1, hj⟩
        have hj_eq : j = Fin.castLE hk r := Fin.ext rfl
        rw [hj_eq]
        have hcol2 : G₂.col (Fin.castLE hk r) = Pi.single r 1 :=
          funext fun s ↦ (hsys s r).trans (by simp [Pi.single_apply])
        rw [hcol2, mulVec_single]
        ext s; simp [shortenedLeftFactor_apply]
      · exact htail j (Nat.le_of_not_lt hj)
    exact congrFun hcolj i

/-- **Automatic invertibility of $Q(\sigma, \lambda)$ (`main.tex` line 382)**: if $G_1$ has full row
rank and $\lambda_j \ne 0$ for all $j$, any solution $Q(\sigma, \lambda) G_2 = G_1 P_\sigma D$ makes
$Q(\sigma, \lambda)$ invertible in $M_{k \times k}(F)$. -/
theorem isUnit_shortenedLeftFactor_of_eq {k n : ℕ} {F : Type*} [Field F]
    {G₁ G₂ : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G₁.row)
    {hk : k ≤ n} (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ)
    (heq : shortenedLeftFactor G₁ hk σ (fun j ↦ (lam j : F)) * G₂ =
      G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))) :
    IsUnit (shortenedLeftFactor G₁ hk σ (fun j ↦ (lam j : F))) := by
  let Q := shortenedLeftFactor G₁ hk σ (fun j ↦ (lam j : F))
  let L : (Fin k → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun v ↦ v ᵥ* Q
      map_add' := fun x y ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum] }
  have hQ_vec : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : a ᵥ* Q = 0 := ha
    have h1 : a ᵥ* (Q * G₂) = 0 := by rw [← Matrix.vecMul_vecMul, ha', Matrix.zero_vecMul]
    rw [heq] at h1
    let M := monomialMatrixGL F σ lam
    have h2 : a ᵥ* G₁ = 0 := by
      have hM : (a ᵥ* (G₁ * M.1)) ᵥ* M⁻¹.1 = 0 := by
        dsimp only [M]
        rw [coe_monomialMatrixGL, ← Matrix.mul_assoc G₁, h1, Matrix.zero_vecMul]
      rwa [Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.mul_one] at hM
    exact vecMul_injective_of_linearIndependent hli (h2.trans (Matrix.zero_vecMul _).symm)
  have hQ_surj : Function.Surjective Q.vecMul := by
    have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hQ_vec
    have hrank := L.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank
    have htop : LinearMap.range L = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun])
    intro y; exact (LinearMap.range_eq_top.mp htop) y
  exact (Matrix.vecMul_surjective_iff_isUnit (A := Q)).mp hQ_surj

/-- **Case (1) of Algorithm CESIMPG (`main.tex` lines 371–385)**: when
$H_1 = \mathrm{Aut}(\mathcal{N}(A_{G_1})) = \bot$ and $\sigma$ is the unique column permutation
matching $\mathcal{N}(A_{G_1})$ to $\mathcal{N}(A_{G_2})$, the codes $C_1$ and $C_2$ (with
$G_2$ in systematic form $[I_k \mid E]$) are monomially equivalent if and only if the homogeneous
linear system $Q(\sigma, \lambda) g^{(2)}_j = \lambda_j g^{(1)}_{\sigma^{-1}(j)}$ ($k \le j < n$)
has a solution with all $\lambda_j \ne 0$. -/
theorem case_one_monomialEquivalent_iff_system {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (hsys₂ : IsSystematicMatrix G₂)
    (hbot : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) = ⊥)
    {σ : Equiv.Perm (Fin n)}
    (hσ : ∃ τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k)),
      (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ σ.symm =
        normalizeMatrix (shortenedSimplexMatrix G₂)) :
    IsMonomialEquivalent C₁ C₂ ↔
      ∃ lam : Fin n → Fˣ, ∀ j : Fin n, k ≤ j.1 →
        shortenedLeftFactor G₁ hsys₂.le σ (fun s ↦ (lam s : F)) *ᵥ G₂.col j =
          (lam j : F) • G₁.col (σ.symm j) := by
  have hiso : MatrixIsomorphic (normalizeMatrix (shortenedSimplexMatrix G₁))
      (normalizeMatrix (shortenedSimplexMatrix G₂)) :=
    let ⟨τ, hτ⟩ := hσ; ⟨τ, σ.symm, hτ⟩
  constructor
  · intro heq
    rw [isMonomialEquivalent_iff_exists_matrix_eq hG₁ hG₂] at heq
    obtain ⟨Q, σ', lam, hQ⟩ := heq
    have hQ' : Q.1 * G₂ =
        matrixMapRingEquiv (RingEquiv.refl F).toRingHom G₁ * σ'.permMatrix F *
          Matrix.diagonal (fun j ↦ (lam j : F)) := by
      have hid : matrixMapRingEquiv (RingEquiv.refl F).toRingHom G₁ = G₁ := by ext i j; rfl
      rwa [hid]
    obtain ⟨τ', hτ'⟩ := semilinear_shortenedSimplexMatrix_relation hQ'
    obtain ⟨_, _, huniq⟩ := unique_perm_of_matrixColAutGroup_eq_bot hbot hiso
    have hσeq : σ' = σ := (huniq σ' ⟨τ', hτ'⟩).trans (huniq σ hσ).symm
    rw [hσeq] at hQ
    exact ⟨lam, ((mul_systematic_eq_iff_shortenedLeftFactor hsys₂.2 Q.1 σ
      (fun s ↦ (lam s : F))).mp hQ).2⟩
  · rintro ⟨lam, hsys⟩
    have heq : shortenedLeftFactor G₁ hsys₂.le σ (fun s ↦ (lam s : F)) * G₂ =
        G₁ * σ.permMatrix F * Matrix.diagonal (fun s ↦ (lam s : F)) :=
      (mul_systematic_eq_iff_shortenedLeftFactor hsys₂.2 _ σ (fun s ↦ (lam s : F))).mpr
        ⟨rfl, hsys⟩
    have hunit := isUnit_shortenedLeftFactor_of_eq hG₁.2 σ lam heq
    exact (isMonomialEquivalent_iff_exists_matrix_eq hG₁ hG₂).mpr ⟨hunit.unit, σ, lam, heq⟩

/-- **Case (1) of Algorithm CESIMPG over prime fields (`main.tex` lines 356, 371–385)**: when
$F = \mathbb{F}_p$ is prime and $H_1 = \bot$, $C_1$ and $C_2$ are sequentially equivalent if and
only if the linear system for $\sigma$ has a nonzero solution $\lambda_1, \dots, \lambda_n$. -/
theorem case_one_seqCodeEquivalent_zmod_iff_system {p k n : ℕ} [Fact p.Prime]
    {C₁ C₂ : LinearCode (ZMod p) (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p)}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    [LinearOrder (ZMod p)] (hsys₂ : IsSystematicMatrix G₂)
    (hbot : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) = ⊥)
    {σ : Equiv.Perm (Fin n)}
    (hσ : ∃ τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card (ZMod p)) k)),
      (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ σ.symm =
        normalizeMatrix (shortenedSimplexMatrix G₂)) :
    IsSeqCodeEquivalent C₁ C₂ ↔
      ∃ lam : Fin n → (ZMod p)ˣ, ∀ j : Fin n, k ≤ j.1 →
        shortenedLeftFactor G₁ hsys₂.le σ (fun s ↦ (lam s : ZMod p)) *ᵥ G₂.col j =
          (lam j : ZMod p) • G₁.col (σ.symm j) :=
  isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent.trans
    (case_one_monomialEquivalent_iff_system hG₁ hG₂ hsys₂ (by convert hbot) (by convert hσ))

end CaseOneTrivialAut

section CaseTwoNontrivialAut

private lemma diagonal_mul_permMatrix' {n : ℕ} {F : Type*} [Field F]
    (d : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    Matrix.diagonal d * σ.permMatrix F =
      σ.permMatrix F * Matrix.diagonal (fun j ↦ d (σ.symm j)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : σ i = j
  · subst h; simp
  · simp [h]

/-- Subgroup of column permutations $\tau \in S_n$ that lift to an invertible monomial equation
$Q G = G P_\tau D$ (`main.tex` line 394). -/
@[expose] def liftableColPerms {k n : ℕ} {F : Type*} [Field F]
    (G : Matrix (Fin k) (Fin n) F) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { τ : Equiv.Perm (Fin n) |
    ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
      Q.1 * G = G * τ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F)) }
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨Q₁, D₁, h₁⟩ ⟨Q₂, D₂, h₂⟩
    refine ⟨Q₂ * Q₁, fun j ↦ D₂ (τ₁.symm j) * D₁ j, ?_⟩
    calc (Q₂ * Q₁).1 * G
        = Q₂.1 * (Q₁.1 * G) := by rw [Units.val_mul, Matrix.mul_assoc]
      _ = Q₂.1 * (G * τ₁.permMatrix F * Matrix.diagonal (fun j ↦ (D₁ j : F))) := by rw [h₁]
      _ = (Q₂.1 * G) * τ₁.permMatrix F * Matrix.diagonal (fun j ↦ (D₁ j : F)) := by
            simp only [Matrix.mul_assoc]
      _ = (G * τ₂.permMatrix F * Matrix.diagonal (fun j ↦ (D₂ j : F))) *
            τ₁.permMatrix F * Matrix.diagonal (fun j ↦ (D₁ j : F)) := by rw [h₂]
      _ = G * (τ₂.permMatrix F * (Matrix.diagonal (fun j ↦ (D₂ j : F)) * τ₁.permMatrix F)) *
            Matrix.diagonal (fun j ↦ (D₁ j : F)) := by simp only [Matrix.mul_assoc]
      _ = G * (τ₁ * τ₂).permMatrix F *
            Matrix.diagonal (fun j ↦ ((D₂ (τ₁.symm j) * D₁ j : Fˣ) : F)) := by
            rw [diagonal_mul_permMatrix' (fun j ↦ (D₂ j : F)) τ₁,
              ← Matrix.mul_assoc (τ₂.permMatrix F), ← Matrix.permMatrix_mul]
            simp only [Matrix.mul_assoc]
            rw [Matrix.diagonal_mul_diagonal]
            simp
  inv_mem' := by
    rintro τ ⟨Q, D, h⟩
    refine ⟨Q⁻¹, fun j ↦ (D (τ j))⁻¹, ?_⟩
    let M := monomialMatrixGL F τ D
    have hM : M.1 = τ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F)) := rfl
    have hMinv : M⁻¹.1 =
        τ⁻¹.permMatrix F * Matrix.diagonal (fun j ↦ (((D (τ j))⁻¹ : Fˣ) : F)) := rfl
    have hQM : Q.1 * G = G * M.1 := by rw [hM, ← Matrix.mul_assoc, h]
    have hcalc : Q⁻¹.1 * G = G * M⁻¹.1 := by
      calc Q⁻¹.1 * G
          = Q⁻¹.1 * G * (M.1 * M⁻¹.1) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = Q⁻¹.1 * (G * M.1) * M⁻¹.1 := by simp only [Matrix.mul_assoc]
        _ = Q⁻¹.1 * (Q.1 * G) * M⁻¹.1 := by rw [hQM]
        _ = G * M⁻¹.1 := by
              rw [← Matrix.mul_assoc Q⁻¹.1 Q.1 G, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, Matrix.one_mul]
    rw [hMinv, ← Matrix.mul_assoc] at hcalc
    exact hcalc

theorem liftableColPerms_def {k n : ℕ} {F : Type*} [Field F] (G : Matrix (Fin k) (Fin n) F) :
    (liftableColPerms G : Set (Equiv.Perm (Fin n))) = { τ : Equiv.Perm (Fin n) |
      ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
        Q.1 * G = G * τ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F)) } := rfl

@[simp, grind =] theorem mem_liftableColPerms {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} {τ : Equiv.Perm (Fin n)} :
    τ ∈ liftableColPerms G ↔
      ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
        Q.1 * G = G * τ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F)) := Iff.rfl

/-- Every liftable column permutation of $G$ lies in $\mathrm{Aut}(\mathcal{N}(A_G))$. -/
theorem liftableColPerms_le_matrixColAutGroup {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (G : Matrix (Fin k) (Fin n) F) :
    liftableColPerms G ≤ matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G)) := by
  intro τ hτ
  obtain ⟨Q, D, hQ⟩ := mem_liftableColPerms.mp hτ
  have hQ' : Q.1 * G =
      matrixMapRingEquiv (RingEquiv.refl F).toRingHom G * τ.permMatrix F *
        Matrix.diagonal (fun j ↦ (D j : F)) := by
    have hid : matrixMapRingEquiv (RingEquiv.refl F).toRingHom G = G := by ext i j; rfl
    rwa [hid]
  obtain ⟨ρ₀, hρ₀⟩ := semilinear_shortenedSimplexMatrix_relation hQ'
  exact (matrixColAutGroup _).inv_mem_iff.mp (mem_matrixColAutGroup.mpr ⟨ρ₀, hρ₀⟩)

/-- **Generator-lift step of Case (2)** (`main.tex` lines 392–395): if every generator
$\tau_i \in S$ of $H_1 = \langle S \rangle$ lifts to an equation $Q_i G_1 = G_1 P_{\tau_i} D_i$,
then every permutation in $\langle S \rangle$ lifts. -/
theorem closure_le_liftableColPerms_of_generators {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} {S : Set (Equiv.Perm (Fin n))}
    (hgen : ∀ τ ∈ S, ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
      Q.1 * G = G * τ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))) :
    Subgroup.closure S ≤ liftableColPerms G :=
  (Subgroup.closure_le (liftableColPerms G)).mpr fun τ hτ ↦ mem_liftableColPerms.mpr (hgen τ hτ)

private lemma matrix_eq_of_liftable_mul {k n : ℕ} {F : Type*} [Field F]
    {G₁ G₂ : Matrix (Fin k) (Fin n) F} {Q : Matrix.GeneralLinearGroup (Fin k) F}
    {σ l : Equiv.Perm (Fin n)} {D : Fin n → Fˣ}
    (hl : l ∈ liftableColPerms G₁)
    (hQ : Q.1 * G₂ = G₁ * (σ * l).permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))) :
    ∃ (Q' : Matrix.GeneralLinearGroup (Fin k) F) (D' : Fin n → Fˣ),
      Q'.1 * G₂ = G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (D' j : F)) := by
  obtain ⟨Qₗ, Dₗ, hQₗ⟩ := mem_liftableColPerms.mp hl
  have hGl : G₁ * l.permMatrix F = Qₗ.1 * G₁ * Matrix.diagonal (fun j ↦ ((Dₗ j)⁻¹ : F)) := by
    calc G₁ * l.permMatrix F
        = (G₁ * l.permMatrix F) * (Matrix.diagonal (fun j ↦ (Dₗ j : F)) *
            Matrix.diagonal (fun j ↦ ((Dₗ j)⁻¹ : F))) := by
          have hid : Matrix.diagonal (fun j ↦ (Dₗ j : F)) *
              Matrix.diagonal (fun j ↦ ((Dₗ j)⁻¹ : F)) = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
          rw [hid, Matrix.mul_one]
      _ = (Qₗ.1 * G₁) * Matrix.diagonal (fun j ↦ ((Dₗ j)⁻¹ : F)) := by
          rw [← Matrix.mul_assoc, ← hQₗ]
  refine ⟨Qₗ⁻¹ * Q, fun j ↦ (Dₗ (σ.symm j))⁻¹ * D j, ?_⟩
  have hswap : (σ * l).permMatrix F = l.permMatrix F * σ.permMatrix F := Matrix.permMatrix_mul _ _
  calc (Qₗ⁻¹ * Q).1 * G₂
      = Qₗ⁻¹.1 * (Q.1 * G₂) := by rw [Units.val_mul, Matrix.mul_assoc]
    _ = Qₗ⁻¹.1 * (G₁ * (l.permMatrix F * σ.permMatrix F) *
          Matrix.diagonal (fun j ↦ (D j : F))) := by rw [hQ, hswap]
    _ = Qₗ⁻¹.1 * ((G₁ * l.permMatrix F) * σ.permMatrix F *
          Matrix.diagonal (fun j ↦ (D j : F))) := by simp only [Matrix.mul_assoc]
    _ = Qₗ⁻¹.1 * ((Qₗ.1 * G₁ * Matrix.diagonal (fun j ↦ ((Dₗ j)⁻¹ : F))) * σ.permMatrix F *
          Matrix.diagonal (fun j ↦ (D j : F))) := by rw [hGl]
    _ = (Qₗ⁻¹.1 * Qₗ.1) * G₁ * (Matrix.diagonal (fun j ↦ ((Dₗ j)⁻¹ : F)) * σ.permMatrix F) *
          Matrix.diagonal (fun j ↦ (D j : F)) := by simp only [Matrix.mul_assoc]
    _ = G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (((Dₗ (σ.symm j))⁻¹ * D j : Fˣ) : F)) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
            diagonal_mul_permMatrix']
          simp only [Matrix.mul_assoc]
          rw [Matrix.diagonal_mul_diagonal]
          simp

/-- **Coset invariance (`main.tex` line 434)**: multiplying a candidate permutation $\sigma h$ on
the right by any liftable permutation $l \in \mathrm{liftableColPerms}(G_1)$ preserves the
existence of an invertible solution $(Q, D)$ to $Q G_2 = G_1 P_{\sigma h l} D$. -/
theorem case_two_liftable_coset_solution {k n : ℕ} {F : Type*} [Field F]
    {G₁ G₂ : Matrix (Fin k) (Fin n) F} (σ₀ h l : Equiv.Perm (Fin n))
    (hl : l ∈ liftableColPerms G₁) :
    (∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
      Q.1 * G₂ = G₁ * (σ₀ * (h * l)).permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))) ↔
    (∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
      Q.1 * G₂ = G₁ * (σ₀ * h).permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))) := by
  constructor
  · rintro ⟨Q, D, hQ⟩
    rw [← mul_assoc] at hQ
    exact matrix_eq_of_liftable_mul hl hQ
  · rintro ⟨Q, D, hQ⟩
    have hinv : l⁻¹ ∈ liftableColPerms G₁ := (liftableColPerms G₁).inv_mem hl
    have hQ' : Q.1 * G₂ = G₁ * ((σ₀ * (h * l)) * l⁻¹).permMatrix F *
        Matrix.diagonal (fun j ↦ (D j : F)) := by simpa [mul_assoc] using hQ
    exact matrix_eq_of_liftable_mul hinv hQ'

/-- **Coset containment (`main.tex` lines 395, 434)**: if $\sigma_0$ matches $\mathcal{N}(A_{G_1})$
to $\mathcal{N}(A_{G_2})$ and $Q G_2 = G_1 P_\sigma D$, then $\sigma = \sigma_0 h$ for some
$h \in H_1 = \mathrm{Aut}(\mathcal{N}(A_{G_1}))$. -/
theorem case_two_equiv_perm_mem_coset {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    {τ₀ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))} {σ₀ : Equiv.Perm (Fin n)}
    (hσ₀ : (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ₀ σ₀.symm =
      normalizeMatrix (shortenedSimplexMatrix G₂))
    {Q : Matrix.GeneralLinearGroup (Fin k) F} {σ : Equiv.Perm (Fin n)} {D : Fin n → Fˣ}
    (hQ : Q.1 * G₂ = G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))) :
    ∃ h ∈ matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)), σ = σ₀ * h := by
  have hQ' : Q.1 * G₂ =
      matrixMapRingEquiv (RingEquiv.refl F).toRingHom G₁ * σ.permMatrix F *
        Matrix.diagonal (fun j ↦ (D j : F)) := by
    have hid : matrixMapRingEquiv (RingEquiv.refl F).toRingHom G₁ = G₁ := by ext i j; rfl
    rwa [hid]
  obtain ⟨τ, hτ⟩ := semilinear_shortenedSimplexMatrix_relation hQ'
  have hmem : σ.symm * σ₀ ∈ matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) := by
    rw [mem_matrixColAutGroup]
    refine ⟨τ * τ₀⁻¹, ext fun i j ↦ ?_⟩
    have hA := congrFun (congrFun hτ (τ₀⁻¹ i)) (σ₀ j)
    have hB := congrFun (congrFun hσ₀ (τ₀⁻¹ i)) (σ₀ j)
    simp only [Matrix.submatrix_apply] at hA hB
    simpa [Matrix.submatrix_apply] using hA.trans hB.symm
  refine ⟨σ₀⁻¹ * σ, ?_, by simp⟩
  have hinv : (σ.symm * σ₀)⁻¹ = σ₀⁻¹ * σ := by simp [Equiv.Perm.inv_def]
  exact hinv ▸ (matrixColAutGroup _).inv_mem hmem

/-- **Case (2) single-permutation reduction (`main.tex` lines 392–396)**: when every element of
$H_1 = \mathrm{Aut}(\mathcal{N}(A_{G_1}))$ lifts to $C_1$ (`H₁ ≤ liftableColPerms G₁`) and
$\sigma_0$ matches $\mathcal{N}(A_{G_1})$ to $\mathcal{N}(A_{G_2})$, testing monomial equivalence
reduces to testing the single permutation $\sigma_0$. -/
theorem case_two_monomialEquivalent_iff_single_perm {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (hH : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤
      liftableColPerms G₁)
    {τ₀ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))} {σ₀ : Equiv.Perm (Fin n)}
    (hσ₀ : (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ₀ σ₀.symm =
      normalizeMatrix (shortenedSimplexMatrix G₂)) :
    IsMonomialEquivalent C₁ C₂ ↔
      ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (D : Fin n → Fˣ),
        Q.1 * G₂ = G₁ * σ₀.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F)) := by
  constructor
  · intro heq
    obtain ⟨Q, σ, D, hQ⟩ := (isMonomialEquivalent_iff_exists_matrix_eq hG₁ hG₂).mp heq
    obtain ⟨h, hh, rfl⟩ := case_two_equiv_perm_mem_coset hσ₀ hQ
    exact matrix_eq_of_liftable_mul (hH hh) hQ
  · rintro ⟨Q, D, hQ⟩
    exact (isMonomialEquivalent_iff_exists_matrix_eq hG₁ hG₂).mpr ⟨Q, σ₀, D, hQ⟩

/-- **Case (2) single-permutation linear-system reduction over prime fields** (`main.tex` lines
356, 392–396): with $G_2 = [I_k \mid E]$ systematic and $H_1 \le \mathrm{liftableColPerms}(G_1)$,
$C_1$ and $C_2$ over $\mathbb{F}_p$ are sequentially equivalent if and only if the linear system for
$\sigma_0$ has a nonzero solution $\lambda_1, \dots, \lambda_n$. -/
theorem case_two_seqCodeEquivalent_zmod_iff_single_perm {p k n : ℕ} [Fact p.Prime]
    {C₁ C₂ : LinearCode (ZMod p) (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p)}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    [LinearOrder (ZMod p)] (hsys₂ : IsSystematicMatrix G₂)
    (hH : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤
      liftableColPerms G₁)
    {τ₀ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card (ZMod p)) k))}
    {σ₀ : Equiv.Perm (Fin n)}
    (hσ₀ : (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ₀ σ₀.symm =
      normalizeMatrix (shortenedSimplexMatrix G₂)) :
    IsSeqCodeEquivalent C₁ C₂ ↔
      ∃ lam : Fin n → (ZMod p)ˣ, ∀ j : Fin n, k ≤ j.1 →
        shortenedLeftFactor G₁ hsys₂.le σ₀ (fun s ↦ (lam s : ZMod p)) *ᵥ G₂.col j =
          (lam j : ZMod p) • G₁.col (σ₀.symm j) := by
  rw [isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent,
    case_two_monomialEquivalent_iff_single_perm hG₁ hG₂ (by convert hH) (by convert hσ₀)]
  constructor
  · rintro ⟨Q, lam, hQ⟩
    exact ⟨lam, ((mul_systematic_eq_iff_shortenedLeftFactor hsys₂.2 Q.1 σ₀
      (fun s ↦ (lam s : ZMod p))).mp hQ).2⟩
  · rintro ⟨lam, hsys⟩
    have heq : shortenedLeftFactor G₁ hsys₂.le σ₀ (fun s ↦ (lam s : ZMod p)) * G₂ =
        G₁ * σ₀.permMatrix (ZMod p) * Matrix.diagonal (fun s ↦ (lam s : ZMod p)) :=
      (mul_systematic_eq_iff_shortenedLeftFactor hsys₂.2 _ σ₀ (fun s ↦ (lam s : ZMod p))).mpr
        ⟨rfl, hsys⟩
    exact ⟨(isUnit_shortenedLeftFactor_of_eq hG₁.2 σ₀ lam heq).unit, lam, heq⟩

/-- **Exact divisibility replacing the equality claimed at `main.tex` line 395**: whenever
$n > 0$ and all elements of $H_1 = \mathrm{Aut}(\mathcal{N}(A_{G_1}))$ lift to $C_1$, the product
$(q - 1)|H_1|$ divides $|\mathrm{Aut}_{\mathrm{mon}}(C_1)|$. (As shown in
`ShortenedExamples.lean`, strict divisibility can occur for decomposable codes.) -/
theorem card_sub_one_mul_card_H1_dvd_card_monomialAut {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (hn : 0 < n)
    {C₁ : LinearCode F (Fin n)} {G₁ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁)
    (hH : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤
      liftableColPerms G₁) :
    (Fintype.card F - 1) *
        Nat.card (matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁))) ∣
      Nat.card (TauCeti.monomialAut C₁) := by
  classical
  let B := { M : monomialMatrixSubgroup F n //
    ∃ Q : Matrix.GeneralLinearGroup (Fin k) F, Q.1 * G₁ = G₁ * M.1.1 }
  have hcardB : Nat.card (TauCeti.monomialAut C₁) = Nat.card B :=
    Nat.card_congr (monomialAutEquivMatrixAut hG₁).toEquiv
  let φ : B →* Equiv.Perm (Fin n) :=
    { toFun := fun M ↦ (monomialMatrixSubgroupEquiv F n M.1).1⁻¹
      map_one' := by
        have h1 : (1 : B).1 =
            ⟨monomialMatrixGL F (1 : Equiv.Perm (Fin n)) 1, monomialMatrixGL_mem F 1 1⟩ := by
          apply Subtype.ext; apply Units.ext
          change (1 : Matrix (Fin n) (Fin n) F) = _
          simp
        change (monomialMatrixSubgroupEquiv F n (1 : B).1).1⁻¹ = 1
        rw [h1, monomialMatrixSubgroupEquiv_mk]; simp
      map_mul' := fun M₁ M₂ ↦ by
        let p₁ := monomialMatrixSubgroupEquiv F n M₁.1
        let p₂ := monomialMatrixSubgroupEquiv F n M₂.1
        have hM1 : (M₁.1.1 : Matrix (Fin n) (Fin n) F) =
            p₁.1.permMatrix F * Matrix.diagonal (fun j ↦ (p₁.2 j : F)) := by
          rw [← coe_monomialMatrixSubgroupEquiv_symm_apply F n p₁,
            (monomialMatrixSubgroupEquiv F n).symm_apply_apply]
        have hM2 : (M₂.1.1 : Matrix (Fin n) (Fin n) F) =
            p₂.1.permMatrix F * Matrix.diagonal (fun j ↦ (p₂.2 j : F)) := by
          rw [← coe_monomialMatrixSubgroupEquiv_symm_apply F n p₂,
            (monomialMatrixSubgroupEquiv F n).symm_apply_apply]
        have hmul : (M₁ * M₂).1 = ⟨monomialMatrixGL F (p₂.1 * p₁.1)
            (fun j ↦ p₁.2 (p₂.1.symm j) * p₂.2 j), monomialMatrixGL_mem F _ _⟩ := by
          apply Subtype.ext; apply Units.ext
          change (M₁.1.1 : Matrix (Fin n) (Fin n) F) * (M₂.1.1 : Matrix (Fin n) (Fin n) F) =
            (monomialMatrixGL F (p₂.1 * p₁.1)
              (fun j ↦ p₁.2 (p₂.1.symm j) * p₂.2 j) : Matrix (Fin n) (Fin n) F)
          rw [hM1, hM2, coe_monomialMatrixGL, Matrix.mul_assoc,
            ← Matrix.mul_assoc (Matrix.diagonal _),
            diagonal_mul_permMatrix' (fun j ↦ (p₁.2 j : F)) p₂.1,
            ← Matrix.mul_assoc (p₁.1.permMatrix F), ← Matrix.mul_assoc (p₁.1.permMatrix F),
            ← Matrix.permMatrix_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
          simp
        change (monomialMatrixSubgroupEquiv F n (M₁ * M₂).1).1⁻¹ = _
        rw [hmul, monomialMatrixSubgroupEquiv_mk]
        simp [p₁, p₂] }
  have hcard_prod : Nat.card B = Nat.card φ.ker * Nat.card φ.range := by
    have hidx := Subgroup.card_mul_index φ.ker
    have hq : φ.ker.index = Nat.card φ.range := by
      rw [Subgroup.index]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq] at hidx; exact hidx.symm
  have hdvd_ker : Fintype.card F - 1 ∣ Nat.card φ.ker := by
    let ι : Fˣ →* φ.ker :=
      { toFun := fun c ↦
          ⟨⟨⟨monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c),
              monomialMatrixGL_mem F 1 (fun _ ↦ c)⟩,
            ⟨{ val := Matrix.diagonal (fun _ ↦ (c : F))
               inv := Matrix.diagonal (fun _ ↦ ((c⁻¹ : Fˣ) : F))
               val_inv := by
                 rw [Matrix.diagonal_mul_diagonal]
                 ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
               inv_val := by
                 rw [Matrix.diagonal_mul_diagonal]
                 ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply] }, by
              ext i j
              simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]⟩⟩, by
            rw [MonoidHom.mem_ker]
            change (monomialMatrixSubgroupEquiv F n
              ⟨monomialMatrixGL F 1 (fun _ ↦ c), monomialMatrixGL_mem F 1 (fun _ ↦ c)⟩).1⁻¹ = 1
            rw [monomialMatrixSubgroupEquiv_mk]; simp⟩
        map_one' := by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
          change (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ (1 : Fˣ)) :
            Matrix (Fin n) (Fin n) F) = 1
          simp
        map_mul' := fun c₁ c₂ ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
          change (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c₁ * c₂) :
              Matrix (Fin n) (Fin n) F) =
            (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c₁) :
                Matrix (Fin n) (Fin n) F) *
              (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c₂) :
                Matrix (Fin n) (Fin n) F)
          simp [Matrix.diagonal_mul_diagonal] }
    have hι_inj : Function.Injective ι := fun c₁ c₂ h ↦ by
      let j₀ : Fin n := ⟨0, hn⟩
      have hmat : (ι c₁).1.1.1.1 j₀ j₀ = (ι c₂).1.1.1.1 j₀ j₀ := by rw [h]
      have hc : (c₁ : F) = (c₂ : F) := by simpa [ι, Matrix.diagonal_apply] using hmat
      exact Units.ext hc
    have hle : Nat.card ι.range ∣ Nat.card φ.ker := Subgroup.card_subgroup_dvd_card ι.range
    have hcard_u : Nat.card Fˣ = Fintype.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    have hcard_r : Nat.card Fˣ = Nat.card ι.range :=
      Nat.card_congr (MonoidHom.ofInjective hι_inj).toEquiv
    rwa [← hcard_u, hcard_r]
  have hdvd_range :
      Nat.card (matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁))) ∣
        Nat.card φ.range := by
    refine Subgroup.card_dvd_of_le fun τ hτ ↦ ?_
    have hinv : τ⁻¹ ∈ liftableColPerms G₁ := (liftableColPerms G₁).inv_mem (hH hτ)
    obtain ⟨Q, D, hQ⟩ := mem_liftableColPerms.mp hinv
    refine ⟨⟨⟨monomialMatrixGL F τ⁻¹ D, monomialMatrixGL_mem F τ⁻¹ D⟩, ⟨Q, ?_⟩⟩, ?_⟩
    · rw [coe_monomialMatrixGL, ← Matrix.mul_assoc]; exact hQ
    · change (monomialMatrixSubgroupEquiv F n
        ⟨monomialMatrixGL F τ⁻¹ D, monomialMatrixGL_mem F τ⁻¹ D⟩).1⁻¹ = τ
      rw [monomialMatrixSubgroupEquiv_mk]; simp
  rw [hcardB, hcard_prod]
  exact mul_dvd_mul hdvd_ker hdvd_range

end CaseTwoNontrivialAut

end Papers.arxiv_2202_02086

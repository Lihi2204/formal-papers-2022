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
# Code Equivalence via the Projective Incidence Matrix (Algorithm CEIMPG)

Formalizes the main equivalence characterization and binary-matrix reduction of Section 3.1
("Algorithm for Code Equivalence using the Incidence Matrix of Projective Geometry") of Bouyukliev
and Bouyuklieva, *"About Code Equivalence -- a Geometric Approach"* (`arXiv:2202.02086v1`),
establishing:

* **Theorem 2**: Two projective $[n, k]_q$ codes ($k \ge 3$) are equivalent if and only if their
  characteristic vectors lie in the same orbit under
  $\mathrm{Aut}_k = \mathrm{Aut}(\mathcal{N}(A_k))$, together with a sharpness counterexample for
  $k = 2$ over $\mathbb{F}_7$.
* The semilinear generator-matrix relation $T_\pi \rho(G_1) = G_2 P D$ for projectively equivalent
  point multisets, together with a counterexample on $\mathrm{PG}(2, \mathbb{F}_5)$ showing that
  diagonal column normalization $D$ cannot be omitted.
* The augmented incidence matrices $G_C$ (both binary for projective codes and integer-colored for
  arbitrary full-length codes, Remark 1) and their isomorphism equivalence with code equivalence.
* A non-vacuity witness for Algorithm CEIMPG on $[4, 3]_3$ projective codes in
  $\mathrm{PG}(2, \mathbb{F}_3)$.

## Main declarations

* `theorem_two_projectiveCodes_equivalent_iff_orbit`,
  `theorem_two_projectiveCodes_seqEquivalent_iff_orbit`, `erratum_theorem_two_false_dim_two`.
* `exists_semilinearMatrix_eq_of_projEquiv`, `erratum_projEquiv_matrix_without_diag_false`.
* `augmentedIncidenceBinMatrix`, `augmentedIncidenceMatrix`,
  `matrixIsomorphic_augmentedIncidenceBinMatrix_iff`,
  `matrixIsomorphic_augmentedIncidenceMatrix_iff`, `pgTwoZModThree_ceimpg_witness`.

## Source correspondence

* `main.tex` (Section 3.1, lines 325–353):
  * Theorem 2 (lines 329–331): `theorem_two_projectiveCodes_equivalent_iff_orbit`,
    `theorem_two_projectiveCodes_seqEquivalent_iff_orbit`, `erratum_theorem_two_false_dim_two`.
  * Line 340: `exists_semilinearMatrix_eq_of_projEquiv`,
    `erratum_projEquiv_matrix_without_diag_false`.
  * Lines 345–352 and Remark 1: `augmentedIncidenceBinMatrix`, `augmentedIncidenceMatrix`,
    `matrixIsomorphic_augmentedIncidenceBinMatrix_iff`,
    `matrixIsomorphic_augmentedIncidenceMatrix_iff`, `pgTwoZModThree_ceimpg_witness`.

## Formalization Notes

* Theorem 2 (lines 329–331) omits the projective dimension assumption $k \ge 3$ from Definition 4
  and Theorem 1; for $k = 2$, inequivalent projective $[4, 2]_7$ codes can have characteristic
  vectors in the same $\mathrm{Aut}_2$-orbit (`erratum_theorem_two_false_dim_two`).
* Line 340 writes $T_\pi G_1 = G_2 P$ with $T_\pi \in \mathrm{PGL}(k, q)$ and permutation matrix
  $P$; in general a field automorphism $\rho \in \mathrm{Aut}(\mathbb{F}_q)$ and diagonal column
  normalization matrix $D$ are required (`exists_semilinearMatrix_eq_of_projEquiv`,
  `erratum_projEquiv_matrix_without_diag_false`).
-/

@[expose] public section

namespace Papers.arxiv_2202_02086

open Finset Function Matrix Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

section TheoremTwoAndAlgorithmOne

private lemma charVec_pGammaL_smul {k : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (γ : PGammaL k F) (M : PointMultiset F (Fin k → F)) :
    charVec (γ • M) =
      fun u ↦ charVec M ((pGammaLToSimplexIncidenceAut k F γ).1.symm u) := by
  ext u
  rw [charVec_apply, charVec_apply, pGammaL_smul_pointMultiset_apply,
    pGammaLToSimplexIncidenceAut_symm_apply, Equiv.apply_symm_apply]

/-- **Theorem 2** (`main.tex` lines 329–331, semilinear equivalence): for $3 \le k$, two
projective $[n, k]_q$ codes $C_1$ and $C_2$ with full-row-rank generator matrices $G_1$ and $G_2$
are semilinearly equivalent if and only if their characteristic vectors $\chi(C_1, G_1)$ and
$\chi(C_2, G_2)$ lie in the same orbit under $\mathrm{Aut}_k$. -/
theorem theorem_two_projectiveCodes_equivalent_iff_orbit {k n : ℕ} (hk : 3 ≤ k)
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂) :
    IsSemilinearEquivalent C₁ C₂ ↔
      ∃ σ : simplexIncidenceAut k F,
        (fun u ↦ codeCharVec G₁ (σ.1.symm u)) = codeCharVec G₂ := by
  rw [isSemilinearEquivalent_iff_areProjectivelyEquivalentMultisets hfull₁ hfull₂ hG₁ hG₂,
    areProjectivelyEquivalentMultisets_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨pGammaLToSimplexIncidenceAut k F γ, ?_⟩
    rw [codeCharVec_def, codeCharVec_def, codeCharVecWith_def, codeCharVecWith_def,
      ← charVec_def, ← charVec_def, ← charVec_pGammaL_smul, hγ]
  · rintro ⟨σ, hσ⟩
    obtain ⟨γ, rfl⟩ := pGammaLToSimplexIncidenceAut_surjective hk F σ
    refine ⟨γ, charVec_injective ?_⟩
    rw [charVec_pGammaL_smul]; exact hσ

/-- **Theorem 2** (`main.tex` lines 329–331, sequential equivalence): for $3 \le k$, two projective
$[n, k]_q$ codes $C_1$ and $C_2$ with full-row-rank generator matrices $G_1$ and $G_2$ are
sequentially equivalent if and only if their characteristic vectors $\chi(C_1, G_1)$ and
$\chi(C_2, G_2)$ lie in the same orbit under $\mathrm{Aut}_k$. -/
theorem theorem_two_projectiveCodes_seqEquivalent_iff_orbit {k n : ℕ} (hk : 3 ≤ k)
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂) :
    IsSeqCodeEquivalent C₁ C₂ ↔
      ∃ σ : simplexIncidenceAut k F,
        (fun u ↦ codeCharVec G₁ (σ.1.symm u)) = codeCharVec G₂ :=
  isSeqCodeEquivalent_iff_isSemilinearEquivalent.trans
    (theorem_two_projectiveCodes_equivalent_iff_orbit hk hfull₁ hfull₂ hG₁ hG₂)

private def det2Fin2 {F : Type*} [Ring F] (u v : Fin 2 → F) : F := u 0 * v 1 - u 1 * v 0

private lemma det2Fin2_add_smul_right {F : Type*} [CommRing F] (a b : F) (u v : Fin 2 → F) :
    det2Fin2 (a • u + b • v) v = a * det2Fin2 u v := by simp [det2Fin2]; ring

private lemma det2Fin2_left_add_smul {F : Type*} [CommRing F] (a b : F) (u v : Fin 2 → F) :
    det2Fin2 u (a • u + b • v) = b * det2Fin2 u v := by simp [det2Fin2]; ring

private lemma det2Fin2_smul_left {F : Type*} [CommRing F] (a : F) (u v : Fin 2 → F) :
    det2Fin2 (a • u) v = a * det2Fin2 u v := by simp [det2Fin2]; ring

private lemma det2Fin2_smul_right {F : Type*} [CommRing F] (a : F) (u v : Fin 2 → F) :
    det2Fin2 u (a • v) = a * det2Fin2 u v := by simp [det2Fin2]; ring

private lemma linearIndependent_rows_of_identity_cols {k n : ℕ} {F : Type*} [CommRing F]
    {G : Matrix (Fin k) (Fin n) F} (f : Fin k → Fin n)
    (hf : ∀ i r : Fin k, G i (f r) = if i = r then 1 else 0) :
    LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]; intro c hc r
  have h := congrFun hc (f r)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have hsum : (∑ i : Fin k, c i * G.row i (f r)) = c r := by
    rw [Finset.sum_eq_single r]
    · have hrr : G.row r (f r) = 1 := by simpa using hf r r
      rw [hrr, mul_one]
    · intro i _ hir; have hir' : G.row i (f r) = 0 := by simpa [hir] using hf i r
      rw [hir', mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  exact hsum ▸ h

private lemma witness_code_props {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} (f : Fin k → Fin n)
    (hid : ∀ i r : Fin k, G i (f r) = if i = r then 1 else 0)
    (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    IsFullRankGenerator G.generatedBy G ∧ G.generatedBy.IsFullLength :=
  have hG : IsFullRankGenerator G.generatedBy G :=
    ⟨G.isGeneratorMatrix_generatedBy, linearIndependent_rows_of_identity_cols f hid⟩
  ⟨hG, (isFullLength_iff_col_ne_zero hG.1).mpr hcol⟩

private lemma witness_isProjective {k n : ℕ} {F : Type*} [Field F]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsFullRankGenerator G.generatedBy G)
    (hfull : G.generatedBy.IsFullLength) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (hproj : ∀ j₁ j₂ : Fin n, (∃ c : Fˣ, (c : F) • G.col j₂ = G.col j₁) → j₁ = j₂) :
    G.generatedBy.IsProjective :=
  (isProjective_iff_isProjectiveMultiset hfull hG.1).mpr
    ((isProjectiveMultiset_multisetOfCols_iff hcol).mpr fun j₁ j₂ hmk ↦
      hproj j₁ j₂ ((Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hmk))

private lemma col_mul_permMatrix_diagonal {k n : ℕ} {F : Type*} [Field F]
    (G : Matrix (Fin k) (Fin n) F) (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) (j : Fin n) :
    (G * σ.permMatrix F * Matrix.diagonal (fun s ↦ (lam s : F))).col j =
      (lam j : F) • G.col (σ.symm j) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_one]
  have hsum : (∑ x : Fin n, if σ x = j then G i x else 0) = G i (σ.symm j) := by
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ absurd ((Equiv.eq_symm_apply σ).mpr h) hx
    · intro h; exact absurd (Finset.mem_univ (σ.symm j)) h
  rw [hsum, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

private lemma diagonal_mul_permMatrix_inv {n : ℕ} {F : Type*} [Field F]
    (d : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    Matrix.diagonal d * σ⁻¹.permMatrix F =
      σ⁻¹.permMatrix F * Matrix.diagonal (fun j ↦ d (σ j)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.inv_def, Option.mem_def, Option.some.injEq]
  by_cases h : σ.symm i = j
  · subst h; simp
  · simp [h]

private def erratumDim2G1 : Matrix (Fin 2) (Fin 4) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2

private def erratumDim2G2 : Matrix (Fin 2) (Fin 4) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 3

private lemma erratumDim2G1_col_ne : ∀ j : Fin 4, erratumDim2G1.col j ≠ 0 := by decide
private lemma erratumDim2G2_col_ne : ∀ j : Fin 4, erratumDim2G2.col j ≠ 0 := by decide
private lemma erratumDim2G1_id :
    ∀ i r : Fin 2, erratumDim2G1 i (![1, 0] r) = if i = r then 1 else 0 := by decide
private lemma erratumDim2G2_id :
    ∀ i r : Fin 2, erratumDim2G2 i (![1, 0] r) = if i = r then 1 else 0 := by decide
private lemma erratumDim2G1_proj : ∀ j₁ j₂ : Fin 4,
    (∃ c : (ZMod 7)ˣ, (c : ZMod 7) • erratumDim2G1.col j₂ = erratumDim2G1.col j₁) →
      j₁ = j₂ := by decide
private lemma erratumDim2G2_proj : ∀ j₁ j₂ : Fin 4,
    (∃ c : (ZMod 7)ˣ, (c : ZMod 7) • erratumDim2G2.col j₂ = erratumDim2G2.col j₁) →
      j₁ = j₂ := by decide
private lemma erratumDim2_ne13 : ∀ (j : Fin 3) (c : (ZMod 7)ˣ),
    (c : ZMod 7) • erratumDim2G1.col 3 ≠ erratumDim2G1.col j.castSucc := by decide
private lemma erratumDim2_ne23 : ∀ (j : Fin 3) (c : (ZMod 7)ˣ),
    (c : ZMod 7) • erratumDim2G2.col 3 ≠ erratumDim2G1.col j.castSucc := by decide
private lemma erratumDim2_col_eq : ∀ j : Fin 3,
    erratumDim2G1.col j.castSucc = erratumDim2G2.col j.castSucc := by decide
private lemma erratumDim2G2_c2 :
    erratumDim2G2.col 0 + erratumDim2G2.col 1 = erratumDim2G2.col 2 := by decide
private lemma erratumDim2G2_c3 :
    (3 : ZMod 7) • erratumDim2G2.col 0 + erratumDim2G2.col 1 = erratumDim2G2.col 3 := by decide
private lemma erratumDim2_det_ne : ∀ τ : Equiv.Perm (Fin 4),
    3 * det2Fin2 (erratumDim2G1.col (τ.symm 2)) (erratumDim2G1.col (τ.symm 1)) *
      det2Fin2 (erratumDim2G1.col (τ.symm 0)) (erratumDim2G1.col (τ.symm 3)) ≠
      det2Fin2 (erratumDim2G1.col (τ.symm 3)) (erratumDim2G1.col (τ.symm 1)) *
      det2Fin2 (erratumDim2G1.col (τ.symm 0)) (erratumDim2G1.col (τ.symm 2)) := by decide

/-- **Dimension sharpness counterexample for Theorem 2**: for $k = 2$, $n = 4$, and
$F = \mathbb{F}_7$, the two projective $[4, 2]_7$ codes generated by
$G_1 = \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & 1 & 2 \end{pmatrix}$ and
$G_2 = \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & 1 & 3 \end{pmatrix}$
have characteristic vectors in the same $\mathrm{Aut}_2$-orbit, yet are not equivalent. -/
theorem erratum_theorem_two_false_dim_two :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ := zmodLinearOrder 7
    let G₁ : Matrix (Fin 2) (Fin 4) (ZMod 7) := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2
    let G₂ : Matrix (Fin 2) (Fin 4) (ZMod 7) := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 3
    G₁.generatedBy.IsProjective ∧ G₂.generatedBy.IsProjective ∧
      (∃ σ : simplexIncidenceAut 2 (ZMod 7),
        (fun u ↦ codeCharVec G₁ (σ.1.symm u)) = codeCharVec G₂) ∧
      ¬ IsSeqCodeEquivalent G₁.generatedBy G₂.generatedBy := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ := zmodLinearOrder 7
  change erratumDim2G1.generatedBy.IsProjective ∧ erratumDim2G2.generatedBy.IsProjective ∧
    (∃ σ : simplexIncidenceAut 2 (ZMod 7),
      (fun u ↦ codeCharVec erratumDim2G1 (σ.1.symm u)) = codeCharVec erratumDim2G2) ∧
    ¬ IsSeqCodeEquivalent erratumDim2G1.generatedBy erratumDim2G2.generatedBy
  obtain ⟨hG₁, hfull₁⟩ := witness_code_props ![1, 0] erratumDim2G1_id erratumDim2G1_col_ne
  obtain ⟨hG₂, hfull₂⟩ := witness_code_props ![1, 0] erratumDim2G2_id erratumDim2G2_col_ne
  refine ⟨witness_isProjective hG₁ hfull₁ erratumDim2G1_col_ne erratumDim2G1_proj,
    witness_isProjective hG₂ hfull₂ erratumDim2G2_col_ne erratumDim2G2_proj, ?_, ?_⟩
  · let P₁ : Fin 4 → ℙ (ZMod 7) (Fin 2 → ZMod 7) :=
      fun j ↦ Projectivization.mk (ZMod 7) (erratumDim2G1.col j) (erratumDim2G1_col_ne j)
    let P₂ : Fin 4 → ℙ (ZMod 7) (Fin 2 → ZMod 7) :=
      fun j ↦ Projectivization.mk (ZMod 7) (erratumDim2G2.col j) (erratumDim2G2_col_ne j)
    let e := lexProjEquiv (ZMod 7) 2
    let τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card (ZMod 7)) 2)) :=
      Equiv.swap (e.symm (P₁ 3)) (e.symm (P₂ 3))
    have hτ_mem : τ ∈ simplexIncidenceAut 2 (ZMod 7) := by
      rw [simplexIncidenceAut_dim_two_eq_top]; trivial
    have hne13 : ∀ j : Fin 3, e.symm (P₁ j.castSucc) ≠ e.symm (P₁ 3) := fun j h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (e.symm.injective h)
      exact erratumDim2_ne13 j c hc
    have hne23 : ∀ j : Fin 3, e.symm (P₁ j.castSucc) ≠ e.symm (P₂ 3) := fun j h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (e.symm.injective h)
      exact erratumDim2_ne23 j c hc
    have hmk012 : ∀ j : Fin 3, P₁ j.castSucc = P₂ j.castSucc := fun j ↦
      (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by simpa using (erratumDim2_col_eq j).symm⟩
    have hmap : ∀ j : Fin 4, τ (e.symm (P₁ j)) = e.symm (P₂ j) := fun j ↦ by
      fin_cases j
      · exact (Equiv.swap_apply_of_ne_of_ne (hne13 0) (hne23 0)).trans (congrArg e.symm (hmk012 0))
      · exact (Equiv.swap_apply_of_ne_of_ne (hne13 1) (hne23 1)).trans (congrArg e.symm (hmk012 1))
      · exact (Equiv.swap_apply_of_ne_of_ne (hne13 2) (hne23 2)).trans (congrArg e.symm (hmk012 2))
      · exact Equiv.swap_apply_left _ _
    refine ⟨⟨τ, hτ_mem⟩, funext fun u ↦ ?_⟩
    classical
    rw [codeCharVec_apply, codeCharVec_apply, multisetOfCols_def, multisetOfCols_def]
    congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmk1 : (∃ h : erratumDim2G1.col j ≠ 0,
        Projectivization.mk (ZMod 7) (erratumDim2G1.col j) h = e (τ.symm u)) ↔
        e.symm (P₁ j) = τ.symm u :=
      ⟨fun ⟨_, h⟩ ↦ (Equiv.symm_apply_eq e).mpr h,
        fun h ↦ ⟨erratumDim2G1_col_ne j, (Equiv.symm_apply_eq e).mp h⟩⟩
    have hmk2 : (∃ h : erratumDim2G2.col j ≠ 0,
        Projectivization.mk (ZMod 7) (erratumDim2G2.col j) h = e u) ↔
        e.symm (P₂ j) = u :=
      ⟨fun ⟨_, h⟩ ↦ (Equiv.symm_apply_eq e).mpr h,
        fun h ↦ ⟨erratumDim2G2_col_ne j, (Equiv.symm_apply_eq e).mp h⟩⟩
    rw [hmk1, hmk2, Equiv.eq_symm_apply, hmap j]
  · intro hseq
    rw [isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent,
      isMonomialEquivalent_iff_exists_matrix_eq hG₁ hG₂] at hseq
    obtain ⟨Q, σ, lam, hQ⟩ := hseq
    let v : Fin 4 → Fin 2 → ZMod 7 := fun j ↦ erratumDim2G1.col (σ.symm j)
    have hcol : ∀ j : Fin 4, Q.1 *ᵥ erratumDim2G2.col j = (lam j : ZMod 7) • v j := fun j ↦ by
      have hc := congrArg (fun M : Matrix (Fin 2) (Fin 4) (ZMod 7) ↦ M.col j) hQ
      rw [col_mul_permMatrix_diagonal] at hc; ext r; exact congrFun hc r
    have eq2 : (lam 0 : ZMod 7) • v 0 + (lam 1 : ZMod 7) • v 1 = (lam 2 : ZMod 7) • v 2 := by
      have h := congrArg (Q.1 *ᵥ ·) erratumDim2G2_c2
      rwa [mulVec_add, hcol 0, hcol 1, hcol 2] at h
    have eq3 : (3 * (lam 0 : ZMod 7)) • v 0 + (lam 1 : ZMod 7) • v 1 =
        (lam 3 : ZMod 7) • v 3 := by
      have h := congrArg (Q.1 *ᵥ ·) erratumDim2G2_c3
      rwa [mulVec_add, mulVec_smul, hcol 0, hcol 1, hcol 3, smul_smul] at h
    have e01 := congrArg (det2Fin2 · (v 1)) eq2; have e03 := congrArg (det2Fin2 · (v 1)) eq3
    have e12 := congrArg (det2Fin2 (v 0) ·) eq2; have e13 := congrArg (det2Fin2 (v 0) ·) eq3
    rw [det2Fin2_add_smul_right, det2Fin2_smul_left] at e01 e03
    rw [det2Fin2_left_add_smul, det2Fin2_smul_right] at e12 e13
    have hprod : ((lam 2 : ZMod 7) * (lam 3 : ZMod 7)) *
        (3 * det2Fin2 (v 2) (v 1) * det2Fin2 (v 0) (v 3)) =
        ((lam 2 : ZMod 7) * (lam 3 : ZMod 7)) *
        (det2Fin2 (v 3) (v 1) * det2Fin2 (v 0) (v 2)) := by
      calc ((lam 2 : ZMod 7) * (lam 3 : ZMod 7)) *
            (3 * det2Fin2 (v 2) (v 1) * det2Fin2 (v 0) (v 3))
          = 3 * ((lam 2 : ZMod 7) * det2Fin2 (v 2) (v 1)) *
              ((lam 3 : ZMod 7) * det2Fin2 (v 0) (v 3)) := by ring
        _ = (3 * (lam 0 : ZMod 7) * det2Fin2 (v 0) (v 1)) *
              ((lam 1 : ZMod 7) * det2Fin2 (v 0) (v 1)) := by rw [← e01, ← e13]; ring
        _ = ((lam 3 : ZMod 7) * det2Fin2 (v 3) (v 1)) *
              ((lam 2 : ZMod 7) * det2Fin2 (v 0) (v 2)) := by rw [← e03, ← e12]
        _ = ((lam 2 : ZMod 7) * (lam 3 : ZMod 7)) *
              (det2Fin2 (v 3) (v 1) * det2Fin2 (v 0) (v 2)) := by ring
    exact erratumDim2_det_ne σ
      (mul_left_cancel₀ (mul_ne_zero (lam 2).ne_zero (lam 3).ne_zero) hprod)

/-- **Semilinear matrix relation for point multisets** (`main.tex` line 340, repaired):
if $M_1$ and $M_2$ are projectively equivalent point multisets in $\mathrm{PG}(k-1, q)$, then
their canonical normalized generator matrices $G_{M_1}$ and $G_{M_2}$ satisfy
$T_\pi \cdot \rho(G_{M_1}) = G_{M_2} P_\sigma D$ for some $T_\pi \in \mathrm{GL}_k(q)$, field
automorphism $\rho \in \mathrm{Aut}(\mathbb{F}_q)$, permutation matrix $P_\sigma$, and invertible
diagonal column-normalization matrix $D$. -/
theorem exists_semilinearMatrix_eq_of_projEquiv {k : ℕ}
    {F : Type*} [Field F] (M₁ M₂ : PointMultiset F (Fin k → F))
    [Fintype (Projectivization F (Fin k → F))] [DecidableEq F]
    (hM₁ : M₁.IsSpanning) (hM₂ : M₂.IsSpanning)
    (heq : AreProjectivelyEquivalentMultisets M₁ M₂) :
    ∃ (T : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F)
      (σ : Equiv.Perm (Fin M₂.card)) (D : Fin M₂.card → Fˣ),
      T.1 * matrixMapRingEquiv ρ.toRingHom
        ((genMatrixOfMultiset M₁).submatrix id
          (Fin.castOrderIso (by
            obtain ⟨γ, rfl⟩ := heq
            exact (card_pGammaL_smul γ M₁).symm)).toEquiv.symm) =
        genMatrixOfMultiset M₂ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F)) := by
  have hcard : M₁.card = M₂.card := by
    obtain ⟨γ, rfl⟩ := heq; exact (card_pGammaL_smul γ M₁).symm
  let eCast : Fin M₁.card ≃ Fin M₂.card := (Fin.castOrderIso hcard).toEquiv
  let G₁' : Matrix (Fin k) (Fin M₂.card) F := (genMatrixOfMultiset M₁).submatrix id eCast.symm
  change ∃ (T : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F)
      (σ : Equiv.Perm (Fin M₂.card)) (D : Fin M₂.card → Fˣ),
    T.1 * matrixMapRingEquiv ρ.toRingHom G₁' =
      genMatrixOfMultiset M₂ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (D j : F))
  have hG₂ := isFullRankGenerator_genMatrixOfMultiset M₂ hM₂
  have hG₁_orig := isFullRankGenerator_genMatrixOfMultiset M₁ hM₁
  have hG₁' : IsFullRankGenerator G₁'.generatedBy G₁' := by
    refine ⟨G₁'.isGeneratorMatrix_generatedBy, ?_⟩
    have hrow : G₁'.row = fun r ↦ LinearEquiv.funCongrLeft F F eCast.symm
        ((genMatrixOfMultiset M₁).row r) := by ext r j; rfl
    rw [hrow]
    exact ((LinearEquiv.funCongrLeft F F eCast.symm).toLinearMap.linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr (LinearEquiv.funCongrLeft F F eCast.symm).injective)).mpr
      hG₁_orig.2
  have hcol_ne : ∀ (M : PointMultiset F (Fin k → F)) (j : Fin M.card),
      (genMatrixOfMultiset M).col j ≠ 0 := fun M j ↦ by
    rw [genMatrixOfMultiset_def]
    exact (isNormalizedVec_normalizeVec
      ((Fintype.equivFinOfCardEq M.card_coord).symm j).1.rep_ne_zero).ne_zero
  have hfull₁ : G₁'.generatedBy.IsFullLength :=
    (isFullLength_iff_col_ne_zero hG₁'.1).mpr fun j ↦ hcol_ne M₁ (eCast.symm j)
  have hfull₂ : (codeOfMultiset M₂).IsFullLength :=
    (isFullLength_iff_col_ne_zero hG₂.1).mpr (hcol_ne M₂)
  have hM₁' : multisetOfCols G₁' = M₁ := by
    rw [← multisetOfCols_genMatrixOfMultiset M₁]
    ext P; simp only [multisetOfCols_def, Finset.card_filter]
    exact Fintype.sum_equiv eCast.symm _ _ fun _ ↦ rfl
  have hsem : IsSemilinearEquivalent G₁'.generatedBy (codeOfMultiset M₂) :=
    (isSemilinearEquivalent_iff_areProjectivelyEquivalentMultisets
      hfull₁ hfull₂ hG₁' hG₂).mpr (by rw [hM₁', multisetOfCols_genMatrixOfMultiset]; exact heq)
  obtain ⟨Q, σ, lam, ρ, hQ⟩ := (isSemilinearEquivalent_iff_exists_matrix_eq hG₁' hG₂).mp hsem
  refine ⟨Q⁻¹, ρ, σ⁻¹, fun j ↦ (lam (σ j))⁻¹, ?_⟩
  dsimp only
  simp only [Units.val_inv_eq_inv_val]
  let G₂ := genMatrixOfMultiset M₂
  let R := matrixMapRingEquiv ρ.toRingHom G₁'
  have hQ' : Q.1 * G₂ = R * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) := hQ
  have h1 : G₂ = Q⁻¹.1 * R * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) := by
    calc G₂ = (Q⁻¹.1 * Q.1) * G₂ := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = Q⁻¹.1 * (Q.1 * G₂) := Matrix.mul_assoc _ _ _
      _ = Q⁻¹.1 * R * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) := by
          rw [hQ']; simp only [Matrix.mul_assoc]
  have h2 : G₂ * Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : F)) = Q⁻¹.1 * R * σ.permMatrix F := by
    rw [h1, Matrix.mul_assoc (Q⁻¹.1 * R * σ.permMatrix F), Matrix.diagonal_mul_diagonal]
    have hid : (Matrix.diagonal fun x ↦ (lam x : F) * ((lam x)⁻¹ : F)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hid, Matrix.mul_one]
  calc Q⁻¹.1 * R
      = (Q⁻¹.1 * R * σ.permMatrix F) * σ⁻¹.permMatrix F := by
          rw [Matrix.mul_assoc, ← Matrix.permMatrix_mul, inv_mul_cancel,
            Matrix.permMatrix_one, Matrix.mul_one]
    _ = G₂ * (Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : F)) * σ⁻¹.permMatrix F) := by
          rw [← h2, Matrix.mul_assoc]
    _ = G₂ * σ⁻¹.permMatrix F * Matrix.diagonal (fun j ↦ ((lam (σ j))⁻¹ : F)) := by
          rw [diagonal_mul_permMatrix_inv, Matrix.mul_assoc]

private def erratumDiagG1 : Matrix (Fin 3) (Fin 4) (ZMod 5) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1

private def erratumDiagG2 : Matrix (Fin 3) (Fin 4) (ZMod 5) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 3

private lemma erratumDiagG1_col_ne : ∀ j : Fin 4, erratumDiagG1.col j ≠ 0 := by decide
private lemma erratumDiagG2_col_ne : ∀ j : Fin 4, erratumDiagG2.col j ≠ 0 := by decide
private lemma erratumDiagG1_id :
    ∀ i r : Fin 3, erratumDiagG1 i (![0, 1, 2] r) = if i = r then 1 else 0 := by decide
private lemma erratumDiagG2_id :
    ∀ i r : Fin 3, erratumDiagG2 i (![0, 1, 2] r) = if i = r then 1 else 0 := by decide
private lemma erratumDiagG1_norm_coord :
    ∀ (j : Fin 4) (i : Fin 3), erratumDiagG1.col j i ≠ 0 →
      (∀ j₁ < i, erratumDiagG1.col j j₁ = 0) → erratumDiagG1.col j i = 1 := by decide
private lemma erratumDiagG2_norm_coord :
    ∀ (j : Fin 4) (i : Fin 3), erratumDiagG2.col j i ≠ 0 →
      (∀ j₁ < i, erratumDiagG2.col j j₁ = 0) → erratumDiagG2.col j i = 1 := by decide
private def erratumDiagQ : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) where
  val := Matrix.diagonal ![1, 2, 3]
  inv := Matrix.diagonal ![1, 3, 2]
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> decide
private def erratumDiagLam : Fin 4 → (ZMod 5)ˣ :=
  ![1, ⟨2, 3, by decide, by decide⟩, ⟨3, 2, by decide, by decide⟩, 1]
private lemma erratumDiag_hQG_entry (i : Fin 3) (j : Fin 4) :
    (erratumDiagQ.1 * erratumDiagG1) i j =
      (erratumDiagG2 * (1 : Equiv.Perm (Fin 4)).permMatrix (ZMod 5) *
        Matrix.diagonal (fun s ↦ (erratumDiagLam s : ZMod 5))) i j := by
  change (Matrix.diagonal (![1, 2, 3] : Fin 3 → ZMod 5) * erratumDiagG1) i j =
    (erratumDiagG2 * (1 : Equiv.Perm (Fin 4)).permMatrix (ZMod 5) *
      Matrix.diagonal (fun s ↦ (erratumDiagLam s : ZMod 5))) i j
  rw [Matrix.permMatrix_one, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> decide
private lemma erratumDiagG1_sum :
    erratumDiagG1.col 0 + erratumDiagG1.col 1 + erratumDiagG1.col 2 =
      erratumDiagG1.col 3 := by decide
private lemma erratumDiag_no : ∀ τ : Equiv.Perm (Fin 4),
    erratumDiagG2.col (τ.symm 0) + erratumDiagG2.col (τ.symm 1) +
      erratumDiagG2.col (τ.symm 2) ≠ erratumDiagG2.col (τ.symm 3) := by decide

/-- **Counterexample to $T_\pi G_1 = G_2 P$ without diagonal column normalization**
(`main.tex` line 340): on $\mathrm{PG}(2, \mathbb{F}_5)$, the normalized generator matrices
$G_1 = [I_3 \mid (1,1,1)^T]$ and $G_2 = [I_3 \mid (1,2,3)^T]$ represent projectively equivalent
point sets via $T = \mathrm{diag}(1,2,3) \in \mathrm{GL}_3(\mathbb{F}_5)$, yet no matrix $T_\pi$
and permutation $\sigma \in S_4$ satisfy $T_\pi G_1 = G_2 P_\sigma$. -/
theorem erratum_projEquiv_matrix_without_diag_false :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let G₁ : Matrix (Fin 3) (Fin 4) (ZMod 5) := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    let G₂ : Matrix (Fin 3) (Fin 4) (ZMod 5) := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 3
    (∀ j : Fin 4, IsNormalizedVec (G₁.col j) ∧ IsNormalizedVec (G₂.col j)) ∧
      AreProjectivelyEquivalentMultisets (multisetOfCols G₁) (multisetOfCols G₂) ∧
      ¬ ∃ (T : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5)) (σ : Equiv.Perm (Fin 4)),
        T.1 * G₁ = G₂ * σ.permMatrix (ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  change (∀ j : Fin 4, IsNormalizedVec (erratumDiagG1.col j) ∧
      IsNormalizedVec (erratumDiagG2.col j)) ∧
    AreProjectivelyEquivalentMultisets (multisetOfCols erratumDiagG1)
      (multisetOfCols erratumDiagG2) ∧
    ¬ ∃ (T : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5)) (σ : Equiv.Perm (Fin 4)),
      T.1 * erratumDiagG1 = erratumDiagG2 * σ.permMatrix (ZMod 5)
  refine ⟨fun j ↦ ⟨⟨fun h ↦ erratumDiagG1_col_ne j h, erratumDiagG1_norm_coord j⟩,
    ⟨fun h ↦ erratumDiagG2_col_ne j h, erratumDiagG2_norm_coord j⟩⟩, ?_, ?_⟩
  · obtain ⟨hG₁, hfull₁⟩ := witness_code_props ![0, 1, 2] erratumDiagG1_id erratumDiagG1_col_ne
    obtain ⟨hG₂, hfull₂⟩ := witness_code_props ![0, 1, 2] erratumDiagG2_id erratumDiagG2_col_ne
    exact ((isSemilinearEquivalent_iff_areProjectivelyEquivalentMultisets
      hfull₂ hfull₁ hG₂ hG₁).mp (isSeqCodeEquivalent_iff_isSemilinearEquivalent.mp
      (isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent.mpr
        ((isMonomialEquivalent_iff_exists_matrix_eq hG₂ hG₁).mpr
          ⟨erratumDiagQ, 1, erratumDiagLam, ext erratumDiag_hQG_entry⟩)))).symm
  · rintro ⟨T, σ, hT⟩
    have hcol : ∀ j : Fin 4, T.1 *ᵥ erratumDiagG1.col j = erratumDiagG2.col (σ.symm j) := fun j ↦ by
      have hc := congrArg (fun M : Matrix (Fin 3) (Fin 4) (ZMod 5) ↦ M.col j) hT
      have h1 := col_mul_permMatrix_diagonal erratumDiagG2 σ (fun _ ↦ (1 : (ZMod 5)ˣ)) j
      simp only [Units.val_one, Matrix.diagonal_one, Matrix.mul_one, one_smul] at h1
      rw [h1] at hc; ext r; exact congrFun hc r
    have hsum_eq : erratumDiagG2.col (σ.symm 0) + erratumDiagG2.col (σ.symm 1) +
        erratumDiagG2.col (σ.symm 2) = erratumDiagG2.col (σ.symm 3) := by
      rw [← hcol 0, ← hcol 1, ← hcol 2, ← hcol 3, ← mulVec_add, ← mulVec_add]
      exact congrArg (T.1 *ᵥ ·) erratumDiagG1_sum
    exact erratumDiag_no σ hsum_eq

/-- Binary $(\theta(k-1, q) + 1) \times \theta(k-1, q)$ matrix $G_C$ associated to a projective
code with generator matrix $G$ (`main.tex` line 347), stacking $\mathcal{N}(A_k)$ above the
binary characteristic vector $\chi(C, G) \bmod 2$. -/
noncomputable def augmentedIncidenceBinMatrix {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F) :
    Matrix (Fin (qarySimplexLength (Fintype.card F) k + 1))
      (Fin (qarySimplexLength (Fintype.card F) k)) (ZMod 2) :=
  Matrix.of fun i j ↦
    if h : i.1 < qarySimplexLength (Fintype.card F) k then
      normalizeMatrix (simplexGramMatrix k F) ⟨i.1, h⟩ j
    else (codeCharVec G j : ZMod 2)

theorem augmentedIncidenceBinMatrix_def {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F) :
    augmentedIncidenceBinMatrix G =
      Matrix.of fun i j ↦
        if h : i.1 < qarySimplexLength (Fintype.card F) k then
          normalizeMatrix (simplexGramMatrix k F) ⟨i.1, h⟩ j
        else (codeCharVec G j : ZMod 2) := rfl

@[simp, grind =] theorem augmentedIncidenceBinMatrix_apply_castSucc {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F)
    (i j : Fin (qarySimplexLength (Fintype.card F) k)) :
    augmentedIncidenceBinMatrix G i.castSucc j =
      normalizeMatrix (simplexGramMatrix k F) i j := by
  simp [augmentedIncidenceBinMatrix_def, i.isLt]

@[simp, grind =] theorem augmentedIncidenceBinMatrix_apply_last {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F)
    (j : Fin (qarySimplexLength (Fintype.card F) k)) :
    augmentedIncidenceBinMatrix G (Fin.last _) j = (codeCharVec G j : ZMod 2) := by
  simp [augmentedIncidenceBinMatrix_def]

/-- Integer-colored $(\theta(k-1, q) + 1) \times \theta(k-1, q)$ matrix $G_C$ (`main.tex` line 347
and Remark 1), stacking $\mathcal{N}(A_k)$ (embedded into $\mathbb{Z}$) above the full
characteristic vector $\chi(C, G) \in \mathbb{Z}^{\theta(k-1, q)}$ for both projective and
non-projective codes. -/
noncomputable def augmentedIncidenceMatrix {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F) :
    Matrix (Fin (qarySimplexLength (Fintype.card F) k + 1))
      (Fin (qarySimplexLength (Fintype.card F) k)) ℤ :=
  Matrix.of fun i j ↦
    if h : i.1 < qarySimplexLength (Fintype.card F) k then
      ((normalizeMatrix (simplexGramMatrix k F) ⟨i.1, h⟩ j : ZMod 2).val : ℤ)
    else codeCharVec G j

theorem augmentedIncidenceMatrix_def {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F) :
    augmentedIncidenceMatrix G =
      Matrix.of fun i j ↦
        if h : i.1 < qarySimplexLength (Fintype.card F) k then
          ((normalizeMatrix (simplexGramMatrix k F) ⟨i.1, h⟩ j : ZMod 2).val : ℤ)
        else codeCharVec G j := rfl

@[simp, grind =] theorem augmentedIncidenceMatrix_apply_castSucc {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F)
    (i j : Fin (qarySimplexLength (Fintype.card F) k)) :
    augmentedIncidenceMatrix G i.castSucc j =
      ((normalizeMatrix (simplexGramMatrix k F) i j : ZMod 2).val : ℤ) := by
  simp [augmentedIncidenceMatrix_def, i.isLt]

@[simp, grind =] theorem augmentedIncidenceMatrix_apply_last {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (G : Matrix (Fin k) (Fin n) F)
    (j : Fin (qarySimplexLength (Fintype.card F) k)) :
    augmentedIncidenceMatrix G (Fin.last _) j = codeCharVec G j := by
  simp [augmentedIncidenceMatrix_def]

private lemma weight_row_normalizeMatrix_simplexGramMatrix {k : ℕ} (hk : 1 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F]
    (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (∑ j : Fin (qarySimplexLength (Fintype.card F) k),
      ((normalizeMatrix (simplexGramMatrix k F) i j : ZMod 2).val : ℤ)) =
      ((Fintype.card F ^ (k - 1) : ℕ) : ℤ) := by
  classical
  have hw := hammingNorm_eq_of_mem_simplexLinearCode hk F
    (row_simplexGramMatrix_mem i) (row_simplexGramMatrix_ne_zero i)
  simp only [hammingNorm, Finset.card_filter] at hw
  rw [← hw, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (((normalizeMatrix (simplexGramMatrix k F) i j : ZMod 2).val : ℕ) : ℤ) =
    (((if (simplexGramMatrix k F).row i j ≠ 0 then 1 else 0 : ℕ)) : ℤ)
  congr 1; rw [Matrix.row_apply, normalizeMatrix_apply]
  split_ifs <;> first | contradiction | decide

private def extendPermLast {m : ℕ} (τ₀ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i.1 < m then (τ₀ ⟨i.1, h⟩).castSucc else Fin.last m
  invFun i := if h : i.1 < m then (τ₀.symm ⟨i.1, h⟩).castSucc else Fin.last m
  left_inv i := by cases i using Fin.lastCases with | cast j => simp [j.isLt] | last => simp
  right_inv i := by cases i using Fin.lastCases with | cast j => simp [j.isLt] | last => simp

private lemma extendPermLast_castSucc {m : ℕ} (τ₀ : Equiv.Perm (Fin m)) (r : Fin m) :
    extendPermLast τ₀ r.castSucc = (τ₀ r).castSucc := by
  change (if h : (r.castSucc : Fin (m + 1)).1 < m then (τ₀ ⟨r.1, h⟩).castSucc else Fin.last m) = _
  simp [r.isLt]

private lemma extendPermLast_last {m : ℕ} (τ₀ : Equiv.Perm (Fin m)) :
    extendPermLast τ₀ (Fin.last m) = Fin.last m := by
  change (if h : (Fin.last m).1 < m then (τ₀ ⟨m, h⟩).castSucc else Fin.last m) = _
  simp

private lemma restrictPermLast {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hfix : τ (Fin.last m) = Fin.last m) :
    ∃ τ₀ : Equiv.Perm (Fin m), ∀ i : Fin m, τ i.castSucc = (τ₀ i).castSucc := by
  have hlt : ∀ i : Fin m, (τ i.castSucc).1 < m := fun i ↦
    Fin.lt_last_iff_ne_last.mpr fun h ↦ Fin.castSucc_ne_last i (τ.injective (h.trans hfix.symm))
  have hinj : Function.Injective (fun i : Fin m ↦ (⟨(τ i.castSucc).1, hlt i⟩ : Fin m)) :=
    fun i₁ i₂ h ↦ Fin.castSucc_injective m (τ.injective (Fin.ext (Fin.mk.inj h)))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun i ↦ Fin.ext rfl⟩

private lemma matrixIsomorphic_augmented_iff {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (hk : 3 ≤ k)
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    {α : Type*} (f : ZMod 2 → α) (hf : Function.Injective f)
    (w : α → ℤ) (hw1 : ∀ b : ZMod 2, w (f b) = (b.val : ℤ))
    (M₁ M₂ : Matrix (Fin (qarySimplexLength (Fintype.card F) k + 1))
      (Fin (qarySimplexLength (Fintype.card F) k)) α)
    (hM₁_cast : ∀ i j, M₁ i.castSucc j = f (normalizeMatrix (simplexGramMatrix k F) i j))
    (hM₂_cast : ∀ i j, M₂ i.castSucc j = f (normalizeMatrix (simplexGramMatrix k F) i j))
    (hM₁_last : ∀ j, w (M₁ (Fin.last _) j) = codeCharVec G₁ j)
    (hM₂_last : ∀ j, w (M₂ (Fin.last _) j) = codeCharVec G₂ j)
    (hlast_eq : ∀ j₁ j₂, (M₁ (Fin.last _) j₁ = M₂ (Fin.last _) j₂ ↔
      codeCharVec G₁ j₁ = codeCharVec G₂ j₂)) :
    MatrixIsomorphic M₁ M₂ ↔ IsSemilinearEquivalent C₁ C₂ := by
  classical
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofEquiv _ (lexProjEquiv F k)
  let θ := qarySimplexLength (Fintype.card F) k
  constructor
  · rintro ⟨τ, σ, hτσ⟩
    have hcol_wt : ∀ c : Fin θ,
        (∑ i : Fin θ, ((normalizeMatrix (simplexGramMatrix k F) i c : ZMod 2).val : ℤ)) =
          ((Fintype.card F ^ (k - 1) : ℕ) : ℤ) := by
      intro c
      have hsymm : ∀ i : Fin θ, normalizeMatrix (simplexGramMatrix k F) i c =
          normalizeMatrix (simplexGramMatrix k F) c i := fun i ↦ by
        rw [normalizeMatrix_eq_iff_zero_iff, simplexGramMatrix_apply, simplexGramMatrix_apply,
          dotProduct_comm]
      simp_rw [hsymm]
      exact weight_row_normalizeMatrix_simplexGramMatrix (by omega : 1 ≤ k) F c
    have hchi_eq : ∀ j : Fin θ, codeCharVec G₁ (σ j) = codeCharVec G₂ j := by
      intro j
      have hcol_sum : (∑ i : Fin (θ + 1), w (M₂ i j)) =
          ∑ i : Fin (θ + 1), w (M₁ i (σ j)) :=
        (Finset.sum_congr rfl fun i _ ↦ by
          have h := congrFun (congrFun hτσ i) j
          rw [Matrix.submatrix_apply] at h; exact congrArg w h.symm).trans
          (Fintype.sum_equiv τ _ _ fun _ ↦ rfl)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hcol_sum
      simp only [hM₁_cast, hM₂_cast, hw1] at hcol_sum
      rw [hcol_wt j, hcol_wt (σ j), hM₁_last, hM₂_last] at hcol_sum
      exact (add_left_cancel hcol_sum).symm
    have hlast_match : ∀ j : Fin θ, M₁ (Fin.last θ) (σ j) = M₂ (Fin.last θ) j :=
      fun j ↦ (hlast_eq (σ j) j).mpr (hchi_eq j)
    have hperm0 : ∃ τ₀ : Equiv.Perm (Fin θ), ∀ i j : Fin θ,
        normalizeMatrix (simplexGramMatrix k F) (τ₀ i) (σ j) =
          normalizeMatrix (simplexGramMatrix k F) i j := by
      by_cases hfix : τ (Fin.last θ) = Fin.last θ
      · obtain ⟨τ₀, hτ₀⟩ := restrictPermLast τ hfix
        refine ⟨τ₀, fun i j ↦ ?_⟩
        have h := congrFun (congrFun hτσ i.castSucc) j
        rw [Matrix.submatrix_apply, hτ₀ i, hM₁_cast, hM₂_cast] at h
        exact hf h
      · obtain ⟨r₀, hr₀⟩ := Fin.exists_castSucc_eq.mpr hfix
        have hne_symm : τ.symm (Fin.last θ) ≠ Fin.last θ := fun hs ↦ by
          have := Equiv.apply_symm_apply τ (Fin.last θ)
          rw [hs] at this; exact hfix this
        obtain ⟨r₁, hr₁⟩ := Fin.exists_castSucc_eq.mpr hne_symm
        have hτr₁ : τ r₁.castSucc = Fin.last θ := by rw [hr₁, Equiv.apply_symm_apply]
        have hlt : ∀ {i : Fin θ}, i ≠ r₁ → (τ i.castSucc).1 < θ := fun {i} hi ↦
          Fin.lt_last_iff_ne_last.mpr fun h ↦
            hi (Fin.castSucc_injective θ (τ.injective (h.trans hτr₁.symm)))
        let g : Fin θ → Fin θ := fun i ↦
          if hi : i = r₁ then r₀ else ⟨(τ i.castSucc).1, hlt hi⟩
        have hg_inj : Function.Injective g := by
          intro i₁ i₂ h
          by_cases h1 : i₁ = r₁ <;> by_cases h2 : i₂ = r₁
          · exact h1.trans h2.symm
          · simp only [g, h1, ↓reduceDIte, h2] at h
            have hcast : τ i₂.castSucc = r₀.castSucc :=
              Fin.ext (congrArg (Fin.val : Fin θ → ℕ) h.symm)
            exact absurd (τ.injective (hcast.trans hr₀)) (Fin.castSucc_ne_last i₂)
          · simp only [g, h1, ↓reduceDIte, h2] at h
            have hcast : τ i₁.castSucc = r₀.castSucc :=
              Fin.ext (congrArg (Fin.val : Fin θ → ℕ) h)
            exact absurd (τ.injective (hcast.trans hr₀)) (Fin.castSucc_ne_last i₁)
          · simp only [g, h1, ↓reduceDIte, h2] at h
            exact Fin.castSucc_injective θ (τ.injective (Fin.ext (Fin.mk.inj h)))
        let τ₀ : Equiv.Perm (Fin θ) :=
          Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        refine ⟨τ₀, fun i j ↦ hf ?_⟩
        rw [← hM₁_cast, ← hM₂_cast]
        by_cases hi : i = r₁
        · have hτ0 : τ₀ i = r₀ := by simp [τ₀, g, hi]
          rw [hτ0, hr₀]
          have hA := congrFun (congrFun hτσ (Fin.last θ)) j
          have hB := congrFun (congrFun hτσ i.castSucc) j
          rw [Matrix.submatrix_apply] at hA hB
          have hτi : τ i.castSucc = Fin.last θ := hi ▸ hτr₁
          rw [hτi] at hB
          exact hA.trans (hlast_match j).symm |>.trans hB
        · have hτ0 : (τ₀ i).castSucc = τ i.castSucc := Fin.ext (by simp [τ₀, g, hi])
          have h := congrFun (congrFun hτσ i.castSucc) j
          rw [Matrix.submatrix_apply] at h
          exact hτ0 ▸ h
    obtain ⟨τ₀, hτ₀⟩ := hperm0
    have hσ_aut : σ ∈ simplexIncidenceAut k F := by
      rw [simplexIncidenceAut_def, mem_matrixColAutGroup]
      exact ⟨τ₀, ext hτ₀⟩
    have hchi : (fun u ↦ codeCharVec G₁ ((⟨σ, hσ_aut⟩ : simplexIncidenceAut k F)⁻¹.1.symm u)) =
        codeCharVec G₂ := funext hchi_eq
    exact (theorem_two_projectiveCodes_equivalent_iff_orbit hk hfull₁ hfull₂ hG₁ hG₂).mpr
      ⟨⟨σ, hσ_aut⟩⁻¹, hchi⟩
  · intro hsem
    obtain ⟨σ, hσ⟩ :=
      (theorem_two_projectiveCodes_equivalent_iff_orbit hk hfull₁ hfull₂ hG₁ hG₂).mp hsem
    obtain ⟨τ₀, hτ₀⟩ := mem_matrixColAutGroup.mp ((simplexIncidenceAut k F).inv_mem σ.2)
    refine ⟨extendPermLast τ₀, σ.1.symm, ext fun i j ↦ ?_⟩
    rw [Matrix.submatrix_apply]
    cases i using Fin.lastCases with
    | cast r =>
      have hsub := congrFun (congrFun hτ₀ r) j
      rw [Matrix.submatrix_apply] at hsub
      rw [extendPermLast_castSucc]
      change M₁ (τ₀ r).castSucc (σ.1.symm j) = M₂ r.castSucc j
      rw [hM₁_cast, hM₂_cast]; exact congrArg f hsub
    | last =>
      rw [extendPermLast_last]
      exact (hlast_eq (σ.1.symm j) j).mpr (congrFun hσ j)

/-- **Correctness of Algorithm 1 (binary $G_C$ for projective codes)** (`main.tex` lines 345–350):
for $3 \le k$ and projective $[n, k]_q$ codes $C_1, C_2$, $C_1$ and $C_2$ are equivalent if and
only if their binary augmented matrices $G_{C_1}$ and $G_{C_2}$ are isomorphic. -/
theorem matrixIsomorphic_augmentedIncidenceBinMatrix_iff {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (hk : 3 ≤ k)
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (hproj₁ : IsProjectiveMultiset (multisetOfCols G₁))
    (hproj₂ : IsProjectiveMultiset (multisetOfCols G₂)) :
    MatrixIsomorphic (augmentedIncidenceBinMatrix G₁) (augmentedIncidenceBinMatrix G₂) ↔
      IsSemilinearEquivalent C₁ C₂ := by
  refine matrixIsomorphic_augmented_iff hk hfull₁ hfull₂ hG₁ hG₂ id (fun _ _ h ↦ h)
    (fun b ↦ (b.val : ℤ)) (fun _ ↦ rfl)
    (augmentedIncidenceBinMatrix G₁) (augmentedIncidenceBinMatrix G₂)
    (augmentedIncidenceBinMatrix_apply_castSucc G₁)
    (augmentedIncidenceBinMatrix_apply_castSucc G₂) (fun j ↦ ?_) (fun j ↦ ?_) (fun j₁ j₂ ↦ ?_)
  · simp only [augmentedIncidenceBinMatrix_apply_last, codeCharVec_apply]
    have hj := hproj₁ (lexProjEquiv F k j)
    interval_cases multisetOfCols G₁ (lexProjEquiv F k j) <;> decide
  · simp only [augmentedIncidenceBinMatrix_apply_last, codeCharVec_apply]
    have hj := hproj₂ (lexProjEquiv F k j)
    interval_cases multisetOfCols G₂ (lexProjEquiv F k j) <;> decide
  · simp only [augmentedIncidenceBinMatrix_apply_last, codeCharVec_apply]
    have h1 := hproj₁ (lexProjEquiv F k j₁); have h2 := hproj₂ (lexProjEquiv F k j₂)
    interval_cases multisetOfCols G₁ (lexProjEquiv F k j₁) <;>
      interval_cases multisetOfCols G₂ (lexProjEquiv F k j₂) <;> decide

/-- **Correctness of Algorithm 1 with column coloring (Remark 1)** (`main.tex` lines 345–352):
for $3 \le k$ and any full-length $[n, k]_q$ codes $C_1, C_2$ (including non-projective codes),
$C_1$ and $C_2$ are equivalent if and only if their multiplicity-colored augmented matrices
`augmentedIncidenceMatrix G₁` and `augmentedIncidenceMatrix G₂` are isomorphic. -/
theorem matrixIsomorphic_augmentedIncidenceMatrix_iff {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (hk : 3 ≤ k)
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂) :
    MatrixIsomorphic (augmentedIncidenceMatrix G₁) (augmentedIncidenceMatrix G₂) ↔
      IsSemilinearEquivalent C₁ C₂ :=
  matrixIsomorphic_augmented_iff hk hfull₁ hfull₂ hG₁ hG₂
    (fun b : ZMod 2 ↦ (b.val : ℤ))
    (fun _ _ h ↦ ZMod.val_injective 2 (Nat.cast_injective h))
    id (fun _ ↦ rfl)
    (augmentedIncidenceMatrix G₁) (augmentedIncidenceMatrix G₂)
    (augmentedIncidenceMatrix_apply_castSucc G₁)
    (augmentedIncidenceMatrix_apply_castSucc G₂)
    (augmentedIncidenceMatrix_apply_last G₁)
    (augmentedIncidenceMatrix_apply_last G₂)
    (fun _ _ ↦ by simp)

private def witnessPG2G1 : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1

private def witnessPG2G2 : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 2

private lemma witnessPG2G1_col_ne : ∀ j : Fin 4, witnessPG2G1.col j ≠ 0 := by decide
private lemma witnessPG2G2_col_ne : ∀ j : Fin 4, witnessPG2G2.col j ≠ 0 := by decide
private lemma witnessPG2G1_id :
    ∀ i r : Fin 3, witnessPG2G1 i (![0, 1, 2] r) = if i = r then 1 else 0 := by decide
private lemma witnessPG2G2_id :
    ∀ i r : Fin 3, witnessPG2G2 i (![0, 1, 2] r) = if i = r then 1 else 0 := by decide
private lemma witnessPG2G1_proj : ∀ j₁ j₂ : Fin 4,
    (∃ c : (ZMod 3)ˣ, (c : ZMod 3) • witnessPG2G1.col j₂ = witnessPG2G1.col j₁) →
      j₁ = j₂ := by decide
private lemma witnessPG2G2_proj : ∀ j₁ j₂ : Fin 4,
    (∃ c : (ZMod 3)ˣ, (c : ZMod 3) • witnessPG2G2.col j₂ = witnessPG2G2.col j₁) →
      j₁ = j₂ := by decide
private def witnessPG2Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) where
  val := Matrix.diagonal ![1, 2, 2]
  inv := Matrix.diagonal ![1, 2, 2]
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> decide
private def witnessPG2Lam : Fin 4 → (ZMod 3)ˣ :=
  ![1, ⟨2, 2, by decide, by decide⟩, ⟨2, 2, by decide, by decide⟩, 1]
private lemma witnessPG2_hQG_entry (i : Fin 3) (j : Fin 4) :
    (witnessPG2Q.1 * witnessPG2G1) i j =
      (witnessPG2G2 * (1 : Equiv.Perm (Fin 4)).permMatrix (ZMod 3) *
        Matrix.diagonal (fun s ↦ (witnessPG2Lam s : ZMod 3))) i j := by
  change (Matrix.diagonal (![1, 2, 2] : Fin 3 → ZMod 3) * witnessPG2G1) i j =
    (witnessPG2G2 * (1 : Equiv.Perm (Fin 4)).permMatrix (ZMod 3) *
      Matrix.diagonal (fun s ↦ (witnessPG2Lam s : ZMod 3))) i j
  rw [Matrix.permMatrix_one, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> decide

/-- **Non-vacuity witness for Section 3.1**: on $\mathrm{PG}(2, \mathbb{F}_3)$,
$\mathrm{P\Gamma L}_3(\mathbb{F}_3) \simeq^* \mathrm{Aut}_3$ (`simplexIncidenceAut 3 (ZMod 3)`)
and the two equivalent $[4, 3]_3$ projective codes $C_1$ (generated by $[I_3 \mid (1,1,1)^T]$) and
$C_2$ (generated by $[I_3 \mid (1,2,2)^T]$) have characteristic vectors in the same
$\mathrm{Aut}_3$-orbit and isomorphic binary augmented matrices $G_{C_1} \cong G_{C_2}$. -/
theorem pgTwoZModThree_ceimpg_witness :
    let _ := zmodLinearOrder 3
    let G₁ : Matrix (Fin 3) (Fin 4) (ZMod 3) := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    let G₂ : Matrix (Fin 3) (Fin 4) (ZMod 3) := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 2
    Nonempty (PGammaL 3 (ZMod 3) ≃* simplexIncidenceAut 3 (ZMod 3)) ∧
      IsSeqCodeEquivalent G₁.generatedBy G₂.generatedBy ∧
      (∃ σ : simplexIncidenceAut 3 (ZMod 3),
        (fun u ↦ codeCharVec G₁ (σ.1.symm u)) = codeCharVec G₂) ∧
      MatrixIsomorphic (augmentedIncidenceBinMatrix G₁) (augmentedIncidenceBinMatrix G₂) := by
  let _ := zmodLinearOrder 3
  change Nonempty (PGammaL 3 (ZMod 3) ≃* simplexIncidenceAut 3 (ZMod 3)) ∧
    IsSeqCodeEquivalent witnessPG2G1.generatedBy witnessPG2G2.generatedBy ∧
    (∃ σ : simplexIncidenceAut 3 (ZMod 3),
      (fun u ↦ codeCharVec witnessPG2G1 (σ.1.symm u)) = codeCharVec witnessPG2G2) ∧
    MatrixIsomorphic (augmentedIncidenceBinMatrix witnessPG2G1)
      (augmentedIncidenceBinMatrix witnessPG2G2)
  obtain ⟨hG₁, hfull₁⟩ := witness_code_props ![0, 1, 2] witnessPG2G1_id witnessPG2G1_col_ne
  obtain ⟨hG₂, hfull₂⟩ := witness_code_props ![0, 1, 2] witnessPG2G2_id witnessPG2G2_col_ne
  have hseq : IsSeqCodeEquivalent witnessPG2G1.generatedBy witnessPG2G2.generatedBy :=
    (isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent.mpr
      ((isMonomialEquivalent_iff_exists_matrix_eq hG₂ hG₁).mpr
        ⟨witnessPG2Q, 1, witnessPG2Lam, ext witnessPG2_hQG_entry⟩)).symm
  have hsem := isSeqCodeEquivalent_iff_isSemilinearEquivalent.mp hseq
  have hproj₁ : IsProjectiveMultiset (multisetOfCols witnessPG2G1) :=
    (isProjectiveMultiset_multisetOfCols_iff witnessPG2G1_col_ne).mpr fun j₁ j₂ hmk ↦
      witnessPG2G1_proj j₁ j₂ ((Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hmk)
  have hproj₂ : IsProjectiveMultiset (multisetOfCols witnessPG2G2) :=
    (isProjectiveMultiset_multisetOfCols_iff witnessPG2G2_col_ne).mpr fun j₁ j₂ hmk ↦
      witnessPG2G2_proj j₁ j₂ ((Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hmk)
  refine ⟨⟨pGammaLMulEquivSimplexIncidenceAut (by decide : 3 ≤ 3) (ZMod 3)⟩, hseq,
    (theorem_two_projectiveCodes_equivalent_iff_orbit
      (by decide : 3 ≤ 3) hfull₁ hfull₂ hG₁ hG₂).mp hsem,
    (matrixIsomorphic_augmentedIncidenceBinMatrix_iff
      (by decide : 3 ≤ 3) hfull₁ hfull₂ hG₁ hG₂ hproj₁ hproj₂).mpr hsem⟩

end TheoremTwoAndAlgorithmOne

end Papers.arxiv_2202_02086

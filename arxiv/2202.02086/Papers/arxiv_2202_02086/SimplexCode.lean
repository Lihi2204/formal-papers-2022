module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iliya Bouyukliev and Stefka Bouyuklieva, "About Code Equivalence -- a Geometric Approach",
arXiv:2202.02086 (v1), https://arxiv.org/abs/2202.02086. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Papers.arxiv_2202_02086.MultisetCodes

/-!
# The $q$-ary Simplex Code $\mathcal{S}_{q,k}$ and Generator Matrix $G_{q,k}$

Formalizes the first part of Section 3.1 ("Algorithm for Code Equivalence using the Incidence
Matrix of Projective Geometry") of Bouyukliev and Bouyuklieva, *"About Code Equivalence -- a
Geometric Approach"* (`arXiv:2202.02086v1`), establishing:

* The $k \times \theta(k-1, q)$ generator matrix $G_{q,k}$ whose columns are the normalized
  coordinate vectors of the points of $\mathrm{PG}(k-1, q)$ ordered lexicographically.
* Full row rank of $G_{q,k}$, dimension $k$, full-length and projectivity of the simplex code
  $\mathcal{S}_{q,k}$, and its characteristic vector $(1, \ldots, 1)$.
* The constant nonzero codeword weight $q^{k-1}$ for $k \ge 1$ (correcting $\theta(k-1, q)/2$ in the
  source) and its $[\theta(k-1, q), k, q^{k-1}]_q$ parameters, with an explicit counterexample on
  $\mathcal{S}_{3,2}$.

## Main declarations

* `simplexGenMatrix`, `simplexLinearCode`, `linearIndependent_rows_simplexGenMatrix`,
  `isFullRankGenerator_simplexLinearCode`, `finrank_simplexLinearCode`,
  `isFullLength_simplexLinearCode`, `isProjective_simplexLinearCode`,
  `multisetOfCols_simplexGenMatrix`, `codeCharVec_simplexGenMatrix`,
  `hammingNorm_eq_of_mem_simplexLinearCode`, `hammingMinDist_simplexLinearCode`,
  `isQaryCode_simplexLinearCode`, `erratum_simplexCode_weight_ne_half_theta`.

## Source correspondence

* `main.tex` (Section 3.1, lines 318–319):
  * `simplexGenMatrix`, `simplexLinearCode`, `linearIndependent_rows_simplexGenMatrix`,
    `isFullRankGenerator_simplexLinearCode`, `finrank_simplexLinearCode`,
    `isFullLength_simplexLinearCode`, `isProjective_simplexLinearCode`,
    `multisetOfCols_simplexGenMatrix`, `codeCharVec_simplexGenMatrix`,
    `hammingNorm_eq_of_mem_simplexLinearCode`, `hammingMinDist_simplexLinearCode`,
    `isQaryCode_simplexLinearCode`, `erratum_simplexCode_weight_ne_half_theta`.

## Formalization Notes

* Line 318 states that all nonzero codewords of $\mathcal{S}_{q,k}$ have weight $\theta(k-1,q)/2$;
  the exact constant weight for $k \ge 1$ is $q^{k-1}$ (`hammingNorm_eq_of_mem_simplexLinearCode`,
  counterexample on $\mathcal{S}_{3,2}$ in `erratum_simplexCode_weight_ne_half_theta`). Line 318
  also writes "dimension $\theta(k-1,q)$ and dimension $k$" where the first parameter is length.
-/

@[expose] public section

namespace Papers.arxiv_2202_02086

open Finset Function Matrix Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

private lemma isNormalizedVec_single (k : ℕ) (F : Type*) [Field F] (r : Fin k) :
    IsNormalizedVec (Pi.single (M := fun _ ↦ F) r (1 : F)) := by
  refine ⟨fun h0 ↦ by have h := congrFun h0 r; simp at h, fun i hi _ ↦ ?_⟩
  by_cases hir : i = r
  · subst hir; simp
  · exact absurd (Pi.single_eq_of_ne (M := fun _ ↦ F) hir (1 : F)) hi

private def dotDual {k : ℕ} {F : Type*} [CommSemiring F] (u : Fin k → F) :
    Module.Dual F (Fin k → F) where
  toFun v := u ⬝ᵥ v
  map_add' := dotProduct_add u
  map_smul' c x := by simp [dotProduct_smul, smul_eq_mul]

section SimplexCodeSection

variable (k : ℕ) (F : Type*) [Field F] [Fintype F] [LinearOrder F]

/-- The $k \times \theta(k-1, q)$ generator matrix $G_{q,k}$ of the $q$-ary simplex code, whose
columns are the normalized coordinate vectors of the points of $\mathrm{PG}(k-1, q)$ ordered
lexicographically. -/
noncomputable def simplexGenMatrix :
    Matrix (Fin k) (Fin (qarySimplexLength (Fintype.card F) k)) F :=
  Matrix.of fun i u ↦ (projEquivNormalizedVec F k (lexProjEquiv F k u)).1 i

theorem simplexGenMatrix_def : simplexGenMatrix k F =
    Matrix.of fun i u ↦ (projEquivNormalizedVec F k (lexProjEquiv F k u)).1 i := rfl

@[simp, grind =] theorem simplexGenMatrix_apply
    (i : Fin k) (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    simplexGenMatrix k F i u = (projEquivNormalizedVec F k (lexProjEquiv F k u)).1 i := rfl

theorem simplexGenMatrix_col (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    (simplexGenMatrix k F).col u = (projEquivNormalizedVec F k (lexProjEquiv F k u)).1 := rfl

theorem isNormalizedVec_simplexGenMatrix_col (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    IsNormalizedVec ((simplexGenMatrix k F).col u) :=
  (projEquivNormalizedVec F k (lexProjEquiv F k u)).2

theorem simplexGenMatrix_col_ne_zero (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    (simplexGenMatrix k F).col u ≠ 0 :=
  (isNormalizedVec_simplexGenMatrix_col k F u).ne_zero

@[simp, grind =] theorem mk_simplexGenMatrix_col
    (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    Projectivization.mk F ((simplexGenMatrix k F).col u) (simplexGenMatrix_col_ne_zero k F u) =
      lexProjEquiv F k u := by
  change (projEquivNormalizedVec F k).symm (projEquivNormalizedVec F k (lexProjEquiv F k u)) =
    lexProjEquiv F k u
  exact (projEquivNormalizedVec F k).symm_apply_apply _

/-- The $q$-ary simplex code $\mathcal{S}_{q,k}$ of length $\theta(k-1, q)$ and dimension $k$
generated by $G_{q,k}$. -/
noncomputable def simplexLinearCode :
    LinearCode F (Fin (qarySimplexLength (Fintype.card F) k)) :=
  (simplexGenMatrix k F).generatedBy

theorem simplexLinearCode_def :
    simplexLinearCode k F = (simplexGenMatrix k F).generatedBy := rfl

/-- The rows of $G_{q,k}$ are linearly independent over $F$. -/
theorem linearIndependent_rows_simplexGenMatrix :
    LinearIndependent F (simplexGenMatrix k F).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc r
  let u_r := (lexProjEquiv F k).symm
    ((projEquivNormalizedVec F k).symm ⟨Pi.single r 1, isNormalizedVec_single k F r⟩)
  have hcol : (simplexGenMatrix k F).col u_r = Pi.single r 1 := by
    rw [simplexGenMatrix_col]; simp only [u_r, Equiv.apply_symm_apply]
  have hdot := congrFun hc u_r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hdot
  have hsingle : (∑ i : Fin k, c i * (simplexGenMatrix k F).row i u_r) = c r := by
    rw [Finset.sum_eq_single r]
    · have hrr : (simplexGenMatrix k F).row r u_r = 1 := by simpa [hcol] using congrFun hcol r
      rw [hrr, mul_one]
    · intro i _ hir
      have hir' : (simplexGenMatrix k F).row i u_r = 0 := by
        change (simplexGenMatrix k F).col u_r i = 0; rw [hcol, Pi.single_eq_of_ne hir]
      rw [hir', mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  exact hsingle ▸ hdot

/-- $G_{q,k}$ is a full-row-rank generator matrix of $\mathcal{S}_{q,k}$. -/
theorem isFullRankGenerator_simplexLinearCode :
    IsFullRankGenerator (simplexLinearCode k F) (simplexGenMatrix k F) :=
  ⟨(simplexGenMatrix k F).isGeneratorMatrix_generatedBy,
    linearIndependent_rows_simplexGenMatrix k F⟩

/-- The dimension of $\mathcal{S}_{q,k}$ over $F$ is $k$. -/
@[simp] theorem finrank_simplexLinearCode :
    Module.finrank F (simplexLinearCode k F) = k := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isFullRankGenerator_simplexLinearCode k F).1 (isFullRankGenerator_simplexLinearCode k F).2
  simpa using h.symm

/-- $\mathcal{S}_{q,k}$ is a full-length linear code. -/
theorem isFullLength_simplexLinearCode : (simplexLinearCode k F).IsFullLength :=
  (isFullLength_iff_col_ne_zero
    (isFullRankGenerator_simplexLinearCode k F).1).mpr (simplexGenMatrix_col_ne_zero k F)

/-- $\mathcal{S}_{q,k}$ is a projective linear code. -/
theorem isProjective_simplexLinearCode : (simplexLinearCode k F).IsProjective := by
  refine (isProjective_iff_isProjectiveMultiset
    (isFullLength_simplexLinearCode k F) (isFullRankGenerator_simplexLinearCode k F).1).mpr ?_
  rw [isProjectiveMultiset_multisetOfCols_iff (simplexGenMatrix_col_ne_zero k F)]
  intro j₁ j₂ hmk; simp only [mk_simplexGenMatrix_col] at hmk
  exact (lexProjEquiv F k).injective hmk

/-- The point multiset of columns of $G_{q,k}$ gives multiplicity $1$ to every point. -/
@[simp] theorem multisetOfCols_simplexGenMatrix (P : Projectivization F (Fin k → F)) :
    multisetOfCols (simplexGenMatrix k F) P = 1 := by
  classical
  rw [multisetOfCols_def, Finset.card_eq_one]
  refine ⟨(lexProjEquiv F k).symm P, ?_⟩
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ (Equiv.eq_symm_apply _).mpr (by simpa using h),
    fun h ↦ h ▸ ⟨simplexGenMatrix_col_ne_zero k F _, by simp⟩⟩

/-- The characteristic vector $\chi(\mathcal{S}_{q,k}, G_{q,k})$ is the all-ones vector
$(1, 1, \ldots, 1)$. -/
@[simp] theorem codeCharVec_simplexGenMatrix :
    codeCharVec (simplexGenMatrix k F) = fun _ ↦ 1 := by
  ext u; rw [codeCharVec_apply, multisetOfCols_simplexGenMatrix]; rfl

private noncomputable def simplexRep : Projectivization F (Fin k → F) → (Fin k → F) :=
  fun P ↦ (projEquivNormalizedVec F k P).1

private lemma mem_simplexLinearCode_iff_comp
    {w : Fin (qarySimplexLength (Fintype.card F) k) → F} :
    w ∈ simplexLinearCode k F ↔
      w ∘ (lexProjEquiv F k).symm ∈ simplexCodeWith F (Fin k → F) (simplexRep k F) := by
  rw [simplexLinearCode_def, Matrix.mem_generatedBy_iff, mem_simplexCodeWith]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨dotDual a, funext fun P ↦ ?_⟩
    simp only [projectiveEvalLinearMapWith_apply, dotDual, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, simplexRep]
    conv_lhs => rw [← (lexProjEquiv F k).apply_symm_apply P, ← simplexGenMatrix_col]
    rfl
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i ↦ φ (Pi.single i 1), funext fun u ↦ ?_⟩
    have hP := congrFun hφ (lexProjEquiv F k u)
    simp only [projectiveEvalLinearMapWith_apply, Function.comp_apply,
      Equiv.symm_apply_apply, simplexRep] at hP
    have hsum : (projEquivNormalizedVec F k (lexProjEquiv F k u)).1 =
        ∑ i : Fin k, (projEquivNormalizedVec F k (lexProjEquiv F k u)).1 i •
          Pi.single (M := fun _ ↦ F) i (1 : F) := by ext i; simp [Pi.single_apply]
    change ((fun i ↦ φ (Pi.single i 1)) ᵥ* simplexGenMatrix k F) u = w u
    simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      simplexGenMatrix_apply]
    conv_rhs => rw [← hP, hsum, map_sum]; simp only [map_smul, smul_eq_mul]
    simp_rw [mul_comm]

end SimplexCodeSection

/-- **Constant-weight property of $\mathcal{S}_{q,k}$** (repaired from $\theta(k-1,q)/2$):
for $k \ge 1$, every nonzero codeword $w \in \mathcal{S}_{q,k}$ has exact Hamming weight
$q^{k-1}$. -/
theorem hammingNorm_eq_of_mem_simplexLinearCode {k : ℕ} (hk : 1 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F]
    {w : Fin (qarySimplexLength (Fintype.card F) k) → F}
    (hw : w ∈ simplexLinearCode k F) (hw0 : w ≠ 0) :
    hammingNorm w = Fintype.card F ^ (k - 1) := by
  classical
  have hrep : ∀ P : Projectivization F (Fin k → F),
      ∃ hr : simplexRep k F P ≠ 0, Projectivization.mk F (simplexRep k F P) hr = P :=
    fun P ↦ ⟨(projEquivNormalizedVec F k P).2.ne_zero,
      (projEquivNormalizedVec F k).symm_apply_apply P⟩
  obtain ⟨u, σ, hmap⟩ := isMonomialEquivalent_iff.mp
    (isMonomialEquivalent_simplexCodeWith F (Fin k → F) hrep)
  have hmem1 : w ∘ (lexProjEquiv F k).symm ∈ simplexCodeWith F (Fin k → F) (simplexRep k F) :=
    (mem_simplexLinearCode_iff_comp k F).mp hw
  rw [← hmap, Submodule.mem_map_equiv] at hmem1
  have hne1 : (monomialEquiv u σ).symm (w ∘ (lexProjEquiv F k).symm) ≠ 0 := fun hz ↦ hw0 (by
    have h0 : w ∘ (lexProjEquiv F k).symm = 0 := (monomialEquiv u σ).symm.map_eq_zero_iff.mp hz
    ext j; simpa using congrFun h0 (lexProjEquiv F k j))
  have : Nontrivial (Fin k → F) :=
    ⟨⟨Pi.single ⟨0, hk⟩ 1, 0, fun h ↦ by simpa using congrFun h ⟨0, hk⟩⟩⟩
  let _ : Fintype (ℙ F (Fin k → F)) := Fintype.ofEquiv _ (lexProjEquiv F k)
  have hnorm1 := hammingNorm_eq_of_mem_simplexCode hmem1 hne1
  rw [Module.finrank_fin_fun] at hnorm1
  have hnorm2 : hammingNorm ((monomialEquiv u σ).symm (w ∘ (lexProjEquiv F k).symm)) =
      hammingNorm (w ∘ (lexProjEquiv F k).symm) := by
    let y := (monomialEquiv u σ).symm (w ∘ (lexProjEquiv F k).symm)
    have hy : w ∘ (lexProjEquiv F k).symm = monomialEquiv u σ y :=
      ((monomialEquiv u σ).apply_symm_apply _).symm
    change hammingNorm y = hammingNorm (w ∘ (lexProjEquiv F k).symm)
    rw [hy]; simp only [hammingNorm, Finset.card_filter]
    refine Fintype.sum_equiv σ _ _ fun P ↦ ?_; simp [monomialEquiv_apply]
  rwa [hnorm2, Equiv.hammingNorm_comp] at hnorm1

/-- For $k \ge 1$, $\mathcal{S}_{q,k}$ has minimum Hamming distance $q^{k-1}$. -/
@[simp] theorem hammingMinDist_simplexLinearCode {k : ℕ} (hk : 1 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    (simplexLinearCode k F :
        Set (Fin (qarySimplexLength (Fintype.card F) k) → F)).hammingMinDist =
      Fintype.card F ^ (k - 1) := by
  have hne : (simplexLinearCode k F).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hsub : simplexLinearCode k F = ⊥ := Submodule.toAddSubgroup_injective hbot
    have hfin : Module.finrank F (simplexLinearCode k F) = 0 := by rw [hsub, finrank_bot]
    rw [finrank_simplexLinearCode] at hfin; omega
  obtain ⟨w, hw, hw0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
  rw [Submodule.coe_toAddSubgroup] at hmin
  exact hmin.symm.trans (hammingNorm_eq_of_mem_simplexLinearCode hk F hw hw0)

/-- For $k \ge 1$, $\mathcal{S}_{q,k}$ is a $q$-ary `[\theta(k-1, q), k, q^{k-1}]_q` code. -/
theorem isQaryCode_simplexLinearCode {k : ℕ} (hk : 1 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    IsQaryCode (simplexLinearCode k F) k (Fintype.card F ^ (k - 1)) :=
  ⟨finrank_simplexLinearCode k F, hammingMinDist_simplexLinearCode hk F⟩

/-- **Erratum 1 counterexample**: For $q = 3, k = 2$, $\theta(1, 3)/2 = 2$, yet every nonzero
codeword of $\mathcal{S}_{3,2}$ has Hamming weight $3 \ne 2$. -/
theorem erratum_simplexCode_weight_ne_half_theta :
    qarySimplexLength 3 2 / 2 = 2 ∧
      (let _ := zmodLinearOrder 3
       ∃ w ∈ simplexLinearCode 2 (ZMod 3),
         w ≠ 0 ∧ hammingNorm w = 3 ∧ hammingNorm w ≠ qarySimplexLength 3 2 / 2) := by
  have hlen : qarySimplexLength 3 2 = 4 := by
    rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_succ]
    simp
  refine ⟨by rw [hlen], ?_⟩
  let _ := zmodLinearOrder 3
  let w := (simplexGenMatrix 2 (ZMod 3)).row 0
  have hw : w ∈ simplexLinearCode 2 (ZMod 3) :=
    (simplexGenMatrix 2 (ZMod 3)).row_mem_generatedBy 0
  have hw0 : w ≠ 0 := fun h ↦ by
    have hli := Fintype.linearIndependent_iff.mp
      (linearIndependent_rows_simplexGenMatrix 2 (ZMod 3)) (Pi.single 0 1) ?_ 0
    · simp at hli
    · ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      exact congrFun h j
  have hwt := hammingNorm_eq_of_mem_simplexLinearCode (by decide : 1 ≤ 2) (ZMod 3) hw hw0
  have hcard3 : Fintype.card (ZMod 3) ^ (2 - 1) = 3 := by decide
  rw [hcard3] at hwt
  exact ⟨w, hw, hw0, hwt, by rw [hlen]; erw [hwt]; decide⟩

end Papers.arxiv_2202_02086

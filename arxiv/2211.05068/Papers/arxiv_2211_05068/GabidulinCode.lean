module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habibul Islam, Anna-Lena Horlemann, "Galois
   Hull Dimensions of Gabidulin Codes", arXiv:2211.05068 (v1), https://arxiv.org/abs/2211.05068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2211_05068.SelfDualBasis
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Gabidulin Codes, MDS/MRD Properties, and $e$-Galois Dual Generator Matrices

This module formalizes the coding-theoretic constructions and Theorem 2.2 of Section 2 of Islam and
Horlemann, *Galois Hull Dimensions of Gabidulin Codes* (`arXiv:2211.05068v1`), stated directly on
`PaperLib`'s canonical `RankMetric.gabidulinCode` and `TauCeti`'s `RingEquiv.galoisDual`:

1. **Gabidulin generator matrix and code $G_k(\boldsymbol{\alpha})$ (Equation (1), `\label{eq1}`)**
   (`gabidulinGeneratorMatrix`, `generatedBy_gabidulinGeneratorMatrix`,
   `mem_gabidulinCode_iff_exists_qLinearizedMap`):
   proves that the row code of the $k \times m$ Frobenius Moore matrix $G$ of a $K$-basis
   $\boldsymbol{\alpha}$ of $L$ equals `RankMetric.gabidulinCode K α k`, and equivalently equals
   the evaluation code of $q$-linearized polynomials of $q$-degree strictly less than $k$.
2. **Dimension, rank-metric MRD optimality, and Hamming MDS optimality** (`finrank_gabidulinCode`,
   `isMRD_gabidulinCode`, `sub_add_one_le_finrank_span_range_of_mem_gabidulinCode`,
   `hammingMinDist_gabidulinCode`, `isMDS_gabidulinCode`): when $\boldsymbol{\alpha}$ is a
   $K$-basis of $L$ and $1 \le k \le m = [L : K]$, the rows of $G$ are $L$-linearly independent,
   $\dim_L G_k(\boldsymbol{\alpha}) = k$, its matrix expansion is MRD (`RankMetric.IsMRD`) with
   minimum rank distance $m - k + 1$, and $G_k(\boldsymbol{\alpha})$ is MDS (`TauCeti.IsMDS`) with
   minimum Hamming distance $d = m - k + 1$.
3. **Euclidean parity-check matrix $H$ (Equation (2), `\label{eq2}`), $e$-Galois inner product, and
   Theorem 2.2** (`gabidulinParityCheckMatrix`, `galoisInner`, `galoisDual`,
   `gabidulinGaloisDualMatrix`, `generatedBy_gabidulinGaloisDualMatrix`,
   `isGeneratorMatrix_gabidulinGaloisDualMatrix`): from the dual basis $\boldsymbol{\beta}$ to
   $\boldsymbol{\alpha}$, $H$ checks $G_k(\boldsymbol{\alpha})$ and generates its Euclidean dual,
   and $G^{\perp_e} = H^{q^{m-e}}$ is a full-row-rank generator matrix for the $e$-Galois dual
   $G_k(\boldsymbol{\alpha})^{\perp_e}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_05068

open Module Matrix Polynomial RankMetric Set TauCeti
open scoped Matrix

/-! ### 1. Gabidulin Generator Matrix and Linearized Polynomial Evaluation -/

section GabidulinDefinitions

variable (K : Type*)

/-- The $k \times \iota$ **Gabidulin generator matrix** $G$ (Equation (1), `\label{eq1}` of
`arXiv:2211.05068v1`) with rows
$\boldsymbol{\alpha}, \boldsymbol{\alpha}^q, \dots, \boldsymbol{\alpha}^{q^{k-1}}$. -/
def gabidulinGeneratorMatrix {L ι : Type*} [CommRing L] (α : ι → L) (k : ℕ) :
    Matrix (Fin k) ι L :=
  frobeniusMooreMatrix K α k

@[simp, grind =]
theorem gabidulinGeneratorMatrix_apply {L ι : Type*} [CommRing L] (α : ι → L) (k : ℕ)
    (r : Fin k) (j : ι) :
    gabidulinGeneratorMatrix K α k r j = α j ^ (Nat.card K ^ (r : ℕ)) :=
  frobeniusMooreMatrix_apply K α k r j

@[simp]
theorem row_gabidulinGeneratorMatrix {L ι : Type*} [CommRing L] (α : ι → L) (k : ℕ) (r : Fin k) :
    (gabidulinGeneratorMatrix K α k).row r = frobeniusVec K (r : ℕ) α :=
  row_frobeniusMooreMatrix K α k r

/-- **Equation (1) generator-matrix characterization of `RankMetric.gabidulinCode`** (Section 2,
lines 59–68): the row code of `gabidulinGeneratorMatrix K α k` equals the canonical Gabidulin code
`RankMetric.gabidulinCode K α k`. -/
theorem generatedBy_gabidulinGeneratorMatrix [Field K] [Fintype K] {L ι : Type*} [Field L]
    [Algebra K L] (α : ι → L) (k : ℕ) :
    (gabidulinGeneratorMatrix K α k).generatedBy = RankMetric.gabidulinCode K α k := by
  ext x
  rw [Matrix.mem_generatedBy_iff, RankMetric.mem_gabidulinCode_iff]
  refine exists_congr fun a ↦ ?_
  simp only [funext_iff, Matrix.vecMul, dotProduct, gabidulinGeneratorMatrix_apply,
    RankMetric.qPolyEval_apply, Nat.card_eq_fintype_card]

theorem isGeneratorMatrix_gabidulinGeneratorMatrix [Field K] [Fintype K] {L ι : Type*} [Field L]
    [Algebra K L] (α : ι → L) (k : ℕ) :
    LinearCode.IsGeneratorMatrix (RankMetric.gabidulinCode K α k)
      (gabidulinGeneratorMatrix K α k) := by
  rw [LinearCode.isGeneratorMatrix_def]
  exact generatedBy_gabidulinGeneratorMatrix K α k

theorem gabidulinCode_zero [Field K] [Fintype K] {L ι : Type*} [Field L] [Algebra K L]
    (α : ι → L) :
    RankMetric.gabidulinCode K α 0 = ⊥ := by
  rw [← generatedBy_gabidulinGeneratorMatrix, eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  ext j
  simp [Matrix.vecMul, dotProduct]

/-- **Linearized-polynomial evaluation characterization of $G_k(\boldsymbol{\alpha})$** (Section 2,
line 69): a word $x : \iota \to L$ belongs to `RankMetric.gabidulinCode K α k` if and only if it is
the evaluation on $\boldsymbol{\alpha}$ of $\mathcal{L}_q(f)$ (`Polynomial.qLinearizedMap`) for
some polynomial $f \in L[X]$ of degree strictly less than $k$. -/
theorem mem_gabidulinCode_iff_exists_qLinearizedMap [Field K] [Fintype K] {L ι : Type*} [Field L]
    [Algebra K L] (α : ι → L) (k : ℕ) (x : ι → L) :
    x ∈ RankMetric.gabidulinCode K α k ↔
      ∃ f : L[X], f ∈ Polynomial.degreeLT L k ∧
        ∀ j : ι, (Polynomial.qLinearizedMap L (Nat.card K) f).eval (α j) = x j := by
  rw [← generatedBy_gabidulinGeneratorMatrix, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    let f : L[X] := ∑ r : Fin k, Polynomial.monomial (r : ℕ) (a r)
    refine ⟨f, ?_, fun j ↦ ?_⟩
    · refine Submodule.sum_mem (Polynomial.degreeLT L k) fun r _ ↦ ?_
      rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_monomial_le (r : ℕ) (a r)).trans_lt (Nat.cast_lt.mpr r.isLt)
    · simp only [f, map_sum, Polynomial.qLinearizedMap_monomial,
        ← Polynomial.coe_evalRingHom (α j), Matrix.vecMul, dotProduct,
        gabidulinGeneratorMatrix_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  · rintro ⟨f, hf, hfx⟩
    refine ⟨fun r : Fin k ↦ f.coeff (r : ℕ), ?_⟩
    have hf_sum : f = ∑ r : Fin k, Polynomial.monomial (r : ℕ) (f.coeff (r : ℕ)) := by
      ext m
      rw [finsetSum_coeff]
      simp only [coeff_monomial, Finsupp.single_apply]
      by_cases hm : m < k
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro r _ hne
          exact ite_eq_right (Fin.val_ne_of_ne hne)
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)]
        rw [Polynomial.mem_degreeLT] at hf
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (hf.trans_le (Nat.cast_le.mpr (not_lt.mp hm)))
    ext j
    rw [← hfx j]
    conv_rhs => rw [hf_sum]
    simp only [map_sum, Polynomial.qLinearizedMap_monomial,
      ← Polynomial.coe_evalRingHom (α j), Matrix.vecMul, dotProduct,
      gabidulinGeneratorMatrix_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

end GabidulinDefinitions

/-! ### 2. Row Linear Independence, Exact Dimension, MRD Property, and MDS Optimality -/

section DimensionAndMDS

variable {K L ι : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

/-- The $m$ rows of the square Frobenius Moore matrix of a $K$-basis $\boldsymbol{\alpha}$ of $L$
are $L$-linearly independent. -/
theorem linearIndependent_row_squareFrobeniusMooreMatrix [Finite K] [Finite ι]
    (α : Module.Basis ι K L) :
    LinearIndependent L (squareFrobeniusMooreMatrix K α).row := by
  classical
  let _ := Fintype.ofFinite ι
  have hinv := mul_transpose_squareFrobeniusMooreMatrix_eq_one_of_isDualBasis
    (isDualBasis_traceDual α)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* squareFrobeniusMooreMatrix K α = 0 := by
    ext j
    simpa [Matrix.vecMul, dotProduct] using congrFun hc j
  have hmul := congrArg (fun v ↦ v ᵥ* (squareFrobeniusMooreMatrix K α.traceDual)ᵀ) hvec
  rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
  exact congrFun hmul

/-- For any $K$-basis $\boldsymbol{\alpha}$ of $L$ and $k \le [L : K]$, the $k$ rows of the
Gabidulin generator matrix `gabidulinGeneratorMatrix K α k` are $L$-linearly independent. -/
theorem linearIndependent_row_gabidulinGeneratorMatrix [Finite K] [Finite ι]
    (α : Module.Basis ι K L) {k : ℕ} (hk : k ≤ Module.finrank K L) :
    LinearIndependent L (gabidulinGeneratorMatrix K α k).row := by
  have hcomp : (gabidulinGeneratorMatrix K α k).row =
      (squareFrobeniusMooreMatrix K α).row ∘ Fin.castLE hk := by
    ext r j
    simp
  rw [hcomp]
  exact (linearIndependent_row_squareFrobeniusMooreMatrix α).comp _
    (Fin.strictMono_castLE hk).injective

/-- For a $K$-basis $\boldsymbol{\alpha}$ of $L$ and $k \le [L : K]$, the Gabidulin code
`RankMetric.gabidulinCode K α k` has dimension $k$ over $L$. -/
theorem finrank_gabidulinCode [Fintype K] [Finite ι] (α : Module.Basis ι K L) {k : ℕ}
    (hk : k ≤ Module.finrank K L) :
    Module.finrank L (RankMetric.gabidulinCode K α k) = k := by
  rw [← generatedBy_gabidulinGeneratorMatrix, Matrix.generatedBy_eq_span_rows,
    finrank_span_eq_card (linearIndependent_row_gabidulinGeneratorMatrix α hk),
    Fintype.card_fin]

/-- For a $K$-basis $\boldsymbol{\alpha}$ of $L$ and $k \le [L : K]$, the $L$-rank of
`gabidulinGeneratorMatrix K α k` is $k$. -/
theorem rank_gabidulinGeneratorMatrix [Finite K] [Fintype ι] (α : Module.Basis ι K L) {k : ℕ}
    (hk : k ≤ Module.finrank K L) :
    (gabidulinGeneratorMatrix K α k).rank = k := by
  let _ := Fintype.ofFinite K
  rw [← Matrix.finrank_generatedBy, generatedBy_gabidulinGeneratorMatrix,
    finrank_gabidulinCode α hk]

/-- When $k = [L : K]$, the Gabidulin code $G_m(\boldsymbol{\alpha})$ is the entire word space
$\iota \to L$. -/
theorem gabidulinCode_finrank_eq_top [Fintype K] [Finite ι] (α : Module.Basis ι K L) :
    RankMetric.gabidulinCode K α (Module.finrank K L) = ⊤ := by
  let _ := Fintype.ofFinite ι
  have : FiniteDimensional K L := Module.Finite.of_finite
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_gabidulinCode α le_rfl, Module.finrank_fintype_fun_eq_card,
    Module.finrank_eq_card_basis α]

/-- **Maximum Rank Distance (MRD) optimality of Gabidulin codes** (Section 2, line 69): for any
$K$-basis $\boldsymbol{\alpha}$ of $L$ and $1 \le k \le [L : K]$, the matrix expansion of
`RankMetric.gabidulinCode K α k` is MRD (`RankMetric.IsMRD`) with minimum rank distance
$m - k + 1$. -/
theorem isMRD_gabidulinCode [Fintype K] [Fintype ι] (α : Module.Basis ι K L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank K L) :
    RankMetric.IsMRD (RankMetric.matrixGabidulinCode α (α : ι → L) k) ∧
      RankMetric.minRankDist
        (RankMetric.matrixGabidulinCode α (α : ι → L) k : Set (Matrix ι ι K)) =
        Fintype.card ι - k + 1 := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card ι = Module.finrank K L := (Module.finrank_eq_card_basis α).symm
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hkn : k ≤ Fintype.card ι := by omega
  exact ⟨RankMetric.isMRD_matrixGabidulinCode α α.linearIndependent hk1 hkn,
    RankMetric.minRankDist_matrixGabidulinCode α α.linearIndependent hk1 hkn⟩

/-- **MRD rank-weight bound** (Section 2, line 69): for any $K$-basis $\boldsymbol{\alpha}$ of $L$,
$k \le [L : K]$, and any nonzero codeword $x \in G_k(\boldsymbol{\alpha})$, the $K$-dimension of
the $K$-span of the coordinates of $x$ is at least $[L : K] - k + 1$. -/
theorem sub_add_one_le_finrank_span_range_of_mem_gabidulinCode [Fintype K] [Finite ι]
    (α : Module.Basis ι K L) {k : ℕ} (hk : k ≤ Module.finrank K L)
    {x : ι → L} (hx : x ∈ RankMetric.gabidulinCode K α k) (hx0 : x ≠ 0) :
    Module.finrank K L - k + 1 ≤ Module.finrank K (Submodule.span K (Set.range x)) := by
  let _ := Fintype.ofFinite ι
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card ι = Module.finrank K L := (Module.finrank_eq_card_basis α).symm
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    subst this
    rw [gabidulinCode_zero, Submodule.mem_bot] at hx
    exact hx0 hx
  rw [RankMetric.gabidulinCode_def, LinearMap.mem_range] at hx
  obtain ⟨f, rfl⟩ := hx
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero _)
  have hwt := RankMetric.le_vectorRankWeight_gabidulinEvalMap (F := K) α.linearIndependent hk1
    (hcard.symm ▸ hk) hf0
  rw [RankMetric.vectorRankWeight_def, hcard] at hwt
  exact hwt

/-- For any tuple $x : \iota \to L$, the $K$-dimension of $\mathrm{span}_K(\mathrm{range}\ x)$ is
at most the Hamming weight `hammingNorm x`. -/
theorem finrank_span_range_le_hammingNorm [Fintype ι] [DecidableEq L] (x : ι → L) :
    Module.finrank K (Submodule.span K (Set.range x)) ≤ hammingNorm x := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  let s : Finset ι := Finset.univ.filter fun j : ι ↦ x j ≠ 0
  let T : (s → K) →ₗ[K] L := Fintype.linearCombination K (fun j : s ↦ x j.1)
  have hle : Submodule.span K (Set.range x) ≤ LinearMap.range T := by
    rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro y ⟨j, rfl⟩
    by_cases hxj : x j = 0
    · rw [hxj]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩, rfl⟩
  have hdom : Module.finrank K (s → K) = hammingNorm x := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rfl
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le T).trans hdom.le)

/-- Every nonzero codeword $x \in G_k(\boldsymbol{\alpha})$ has Hamming weight at least
$m - k + 1$. -/
theorem sub_add_one_le_hammingNorm_of_mem_gabidulinCode [Fintype K] [Fintype ι] [DecidableEq L]
    (α : Module.Basis ι K L) {k : ℕ} (hk : k ≤ Module.finrank K L)
    {x : ι → L} (hx : x ∈ RankMetric.gabidulinCode K α k) (hx0 : x ≠ 0) :
    Fintype.card ι - k + 1 ≤ hammingNorm x := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  rw [← Module.finrank_eq_card_basis α]
  exact (sub_add_one_le_finrank_span_range_of_mem_gabidulinCode α hk hx hx0).trans
    (finrank_span_range_le_hammingNorm x)

/-- For $1 \le k \le [L : K]$, the Gabidulin code $G_k(\boldsymbol{\alpha})$ is nonzero. -/
theorem gabidulinCode_ne_bot [Fintype K] [Finite ι] (α : Module.Basis ι K L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank K L) :
    RankMetric.gabidulinCode K α k ≠ ⊥ := by
  intro hbot
  have hdim := finrank_gabidulinCode α hk
  rw [hbot, finrank_bot] at hdim
  omega

/-- **Exact minimum Hamming distance of Gabidulin codes** (Section 2, line 69): for a $K$-basis
$\boldsymbol{\alpha}$ of $L$ and $1 \le k \le m = |\iota|$, the minimum Hamming distance of
$G_k(\boldsymbol{\alpha})$ is $d = m - k + 1$. -/
theorem hammingMinDist_gabidulinCode [Fintype K] [Fintype ι] [DecidableEq L]
    (α : Module.Basis ι K L) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank K L) :
    (RankMetric.gabidulinCode K α k : Set (ι → L)).hammingMinDist = Fintype.card ι - k + 1 := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card ι = Module.finrank K L :=
    (Module.finrank_eq_card_basis α).symm
  have hne : RankMetric.gabidulinCode K α k ≠ ⊥ := gabidulinCode_ne_bot α hk1 hk
  have hne_add : (RankMetric.gabidulinCode K α k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  apply le_antisymm
  · have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
    rw [finrank_gabidulinCode α hk] at hsing
    omega
  · rw [← Submodule.coe_toAddSubgroup (RankMetric.gabidulinCode K α k),
      Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    exact sub_add_one_le_hammingNorm_of_mem_gabidulinCode α hk hx hx0

/-- **MDS Optimality of Gabidulin Codes** (Section 2, line 69): for a $K$-basis
$\boldsymbol{\alpha}$ of $L$ and $1 \le k \le [L : K]$, $G_k(\boldsymbol{\alpha})$ is a Maximum
Distance Separable (`TauCeti.IsMDS`) code. -/
theorem isMDS_gabidulinCode [Fintype K] [Fintype ι] [DecidableEq L]
    (α : Module.Basis ι K L) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank K L) :
    TauCeti.IsMDS (RankMetric.gabidulinCode K α k) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card ι = Module.finrank K L :=
    (Module.finrank_eq_card_basis α).symm
  rw [TauCeti.isMDS_def]
  refine ⟨gabidulinCode_ne_bot α hk1 hk, ?_⟩
  rw [finrank_gabidulinCode α hk, hammingMinDist_gabidulinCode α hk1 hk]
  omega

end DimensionAndMDS

/-! ### 3. Euclidean Parity-Check Matrix $H$, $e$-Galois Inner Product, and Theorem 2.2 -/

section ParityCheckAndGaloisDual

variable (K : Type*) [Field K]

/-- The $([L : K] - k) \times \iota$ **Euclidean parity-check matrix** $H$ (Equation (2),
`\label{eq2}` of `arXiv:2211.05068v1`) built from a tuple $\boldsymbol{\beta} : \iota \to L$, with
rows $\boldsymbol{\beta}^{q^k}, \boldsymbol{\beta}^{q^{k+1}}, \dots,
\boldsymbol{\beta}^{q^{m-1}}$. -/
def gabidulinParityCheckMatrix {L ι : Type*} [Field L] [Algebra K L] (β : ι → L) (k : ℕ) :
    Matrix (Fin (Module.finrank K L - k)) ι L :=
  Matrix.of fun (s : Fin (Module.finrank K L - k)) (j : ι) ↦
    β j ^ (Nat.card K ^ (k + (s : ℕ)))

@[simp, grind =]
theorem gabidulinParityCheckMatrix_apply {L ι : Type*} [Field L] [Algebra K L]
    (β : ι → L) (k : ℕ) (s : Fin (Module.finrank K L - k)) (j : ι) :
    gabidulinParityCheckMatrix K β k s j = β j ^ (Nat.card K ^ (k + (s : ℕ))) := by
  rfl

@[simp]
theorem row_gabidulinParityCheckMatrix {L ι : Type*} [Field L] [Algebra K L]
    (β : ι → L) (k : ℕ) (s : Fin (Module.finrank K L - k)) :
    (gabidulinParityCheckMatrix K β k).row s = frobeniusVec K (k + (s : ℕ)) β := by
  ext j
  simp

/-- $H$ is the Gabidulin generator matrix of dimension $m - k$ on the shifted tuple
$\boldsymbol{\beta}^{q^k}$. -/
theorem gabidulinParityCheckMatrix_eq_gabidulinGeneratorMatrix {L ι : Type*} [Field L]
    [Algebra K L] (β : ι → L) (k : ℕ) :
    gabidulinParityCheckMatrix K β k =
      gabidulinGeneratorMatrix K (frobeniusVec K k β) (Module.finrank K L - k) := by
  ext s j
  simp [pow_add, pow_mul]

variable {K}

/-- When $\boldsymbol{\beta}$ is the dual basis to $\boldsymbol{\alpha}$ and $k \le [L : K]$,
$G H^\top = 0$ (Section 2, line 115). -/
theorem gabidulinGeneratorMatrix_mul_transpose_parityCheckMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L) :
    gabidulinGeneratorMatrix K α k * (gabidulinParityCheckMatrix K β k)ᵀ = 0 := by
  ext r s
  have hr : (r : ℕ) < Module.finrank K L := r.isLt.trans_le hk
  have hs : k + (s : ℕ) < Module.finrank K L := by omega
  let r' : Fin (Module.finrank K L) := ⟨(r : ℕ), hr⟩
  let s' : Fin (Module.finrank K L) := ⟨k + (s : ℕ), hs⟩
  have hne : r' ≠ s' := by
    intro heq
    have : (r : ℕ) = k + (s : ℕ) := congrArg Fin.val heq
    omega
  have hdot := dotProduct_frobeniusVec_of_isDualBasis h r' s'
  rw [ite_eq_right hne] at hdot
  simpa [Matrix.mul_apply, dotProduct, r', s'] using hdot

/-- For any $K$-basis $\boldsymbol{\beta}$ of $L$, the rows of the parity-check matrix $H$ are
$L$-linearly independent. -/
theorem linearIndependent_row_gabidulinParityCheckMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Finite ι]
    (β : Module.Basis ι K L) (k : ℕ) :
    LinearIndependent L (gabidulinParityCheckMatrix K β k).row := by
  let emb : Fin (Module.finrank K L - k) ↪ Fin (Module.finrank K L) :=
    ⟨fun s ↦ ⟨k + (s : ℕ), by omega⟩, fun s₁ s₂ h ↦ by
      ext
      have : k + (s₁ : ℕ) = k + (s₂ : ℕ) := congrArg Fin.val h
      omega⟩
  have hcomp : (gabidulinParityCheckMatrix K β k).row =
      (squareFrobeniusMooreMatrix K β).row ∘ emb := by
    ext s j
    simp only [Function.comp_apply, row_gabidulinParityCheckMatrix, row_squareFrobeniusMooreMatrix,
      frobeniusVec_apply]
    rfl
  rw [hcomp]
  exact (linearIndependent_row_squareFrobeniusMooreMatrix β).comp _ emb.injective

/-- When $\boldsymbol{\beta}$ is the dual basis to $\boldsymbol{\alpha}$ and $k \le [L : K]$, the
matrix $H$ of Equation (2) (`\label{eq2}`) generates the Euclidean dual code of
$G_k(\boldsymbol{\alpha})$ (Section 2, line 90). -/
theorem generatedBy_gabidulinParityCheckMatrix
    [Fintype K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L) :
    (gabidulinParityCheckMatrix K β k).generatedBy =
      (RankMetric.gabidulinCode K α k).euclideanDual := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← generatedBy_gabidulinGeneratorMatrix, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.generatedBy_le_checkedBy_iff]
    exact gabidulinGeneratorMatrix_mul_transpose_parityCheckMatrix h hk
  · have h1 := Submodule.finrank_add_finrank_euclideanDual (RankMetric.gabidulinCode K α k)
    rw [finrank_gabidulinCode α hk, ← Module.finrank_eq_card_basis α] at h1
    have h2 : Module.finrank L (gabidulinParityCheckMatrix K β k).generatedBy =
        Module.finrank K L - k := by
      rw [Matrix.generatedBy_eq_span_rows,
        finrank_span_eq_card (linearIndependent_row_gabidulinParityCheckMatrix β k),
        Fintype.card_fin]
    omega

/-- When $\boldsymbol{\beta}$ is the dual basis to $\boldsymbol{\alpha}$ and $k \le [L : K]$, $H$
is a parity-check matrix for $G_k(\boldsymbol{\alpha})$ (Section 2, line 90). -/
theorem isParityCheckMatrix_gabidulinParityCheckMatrix
    [Fintype K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L) :
    LinearCode.IsParityCheckMatrix (RankMetric.gabidulinCode K α k)
      (gabidulinParityCheckMatrix K β k) := by
  rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    LinearCode.isGeneratorMatrix_def]
  exact generatedBy_gabidulinParityCheckMatrix h hk

variable (K)

/-- The **$e$-Galois inner product** $\boldsymbol{x} \cdot_e \boldsymbol{y} =
\sum_{i} x_i y_i^{q^e}$ on $\iota \to L$ (Section 2, line 70). -/
def galoisInner {L ι : Type*} [CommRing L] [Fintype ι] (e : ℕ) (x y : ι → L) : L :=
  ∑ i : ι, x i * y i ^ (Nat.card K ^ e)

omit [Field K] in
@[simp, grind =]
theorem galoisInner_def {L ι : Type*} [CommRing L] [Fintype ι] (e : ℕ) (x y : ι → L) :
    galoisInner K e x y = ∑ i : ι, x i * y i ^ (Nat.card K ^ e) := by
  rfl

omit [Field K] in
/-- At $e = 0$, the $0$-Galois inner product coincides with the Euclidean inner product
`dotProduct` (Section 2, line 70). -/
theorem galoisInner_zero_eq_dotProduct {L ι : Type*} [CommRing L] [Fintype ι] (x y : ι → L) :
    galoisInner K 0 x y = x ⬝ᵥ y := by
  simp [galoisInner, dotProduct]

/-- Matrix-level $e$-Galois product $A \cdot_e B^\top = A (B^{q^e})^\top$, whose $(r, s)$-entry is
$\mathrm{row}_r(A) \cdot_e \mathrm{row}_s(B)$ (used in the proof of Theorem 2.2, line 115). -/
def matrixGaloisMul {L ρ₁ ρ₂ ι : Type*} [CommRing L] [Fintype ι] (e : ℕ)
    (A : Matrix ρ₁ ι L) (B : Matrix ρ₂ ι L) : Matrix ρ₁ ρ₂ L :=
  A * (B.map (fun z ↦ z ^ (Nat.card K ^ e)))ᵀ

omit [Field K] in
@[simp, grind =]
theorem matrixGaloisMul_apply {L ρ₁ ρ₂ ι : Type*} [CommRing L] [Fintype ι] (e : ℕ)
    (A : Matrix ρ₁ ι L) (B : Matrix ρ₂ ι L) (r : ρ₁) (s : ρ₂) :
    matrixGaloisMul K e A B r s = galoisInner K e (A.row r) (B.row s) := by
  simp [matrixGaloisMul, Matrix.mul_apply, galoisInner]

/-- The **$e$-Galois dual code** $C^{\perp_e}$ of a linear code $C \le (\iota \to L)$ (Section 2,
lines 71–74 and 115), defined on `TauCeti`'s canonical `RingEquiv.galoisDual` for the
$q^e$-Frobenius automorphism $\sigma_q^e$. -/
def galoisDual [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι]
    (e : ℕ) (C : LinearCode L ι) : LinearCode L ι :=
  RingEquiv.galoisDual (qFrobeniusEquiv K L (e : ℤ)) C

theorem galoisDual_def [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι]
    (e : ℕ) (C : LinearCode L ι) :
    galoisDual K e C = RingEquiv.galoisDual (qFrobeniusEquiv K L (e : ℤ)) C := by
  rfl

@[simp]
theorem mem_galoisDual_iff [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι]
    {e : ℕ} {C : LinearCode L ι} {x : ι → L} :
    x ∈ galoisDual K e C ↔ ∀ y ∈ C, galoisInner K e y x = 0 := by
  simp [galoisDual, galoisInner]

/-- At $e = 0$, the $0$-Galois dual is the Euclidean dual `Submodule.euclideanDual` (Section 2,
line 70). -/
@[simp]
theorem galoisDual_zero_eq_euclideanDual [Finite K] {L ι : Type*} [Field L] [Finite L]
    [Algebra K L] [Fintype ι] (C : LinearCode L ι) :
    galoisDual K 0 C = C.euclideanDual := by
  ext x
  simp [mem_galoisDual_iff, Submodule.mem_euclideanDual, dotProduct]

/-- The dimensions of a linear code and its $e$-Galois dual sum to the code length $|\iota|$. -/
theorem finrank_add_finrank_galoisDual [Finite K] {L ι : Type*} [Field L] [Finite L]
    [Algebra K L] [Fintype ι] (e : ℕ) (C : LinearCode L ι) :
    Module.finrank L C + Module.finrank L (galoisDual K e C) = Fintype.card ι :=
  RingEquiv.finrank_add_finrank_galoisDual (qFrobeniusEquiv K L (e : ℤ)) C

/-- The $([L : K] - k) \times \iota$ **$e$-Galois dual generator matrix** $G^{\perp_e}$ of
Theorem 2.2 (Section 2, lines 102–111), with rows
$\boldsymbol{\beta}^{q^{k-e}}, \boldsymbol{\beta}^{q^{k-e+1}}, \dots,
\boldsymbol{\beta}^{q^{m-e-1}}$. -/
def gabidulinGaloisDualMatrix [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (β : ι → L) (k e : ℕ) : Matrix (Fin (Module.finrank K L - k)) ι L :=
  Matrix.of fun (s : Fin (Module.finrank K L - k)) (j : ι) ↦
    qFrobeniusEquiv K L (((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ)) (β j)

@[simp, grind =]
theorem gabidulinGaloisDualMatrix_apply [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (β : ι → L) (k e : ℕ) (s : Fin (Module.finrank K L - k)) (j : ι) :
    gabidulinGaloisDualMatrix K β k e s j =
      qFrobeniusEquiv K L (((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ)) (β j) := by
  rfl

@[simp]
theorem row_gabidulinGaloisDualMatrix [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (β : ι → L) (k e : ℕ) (s : Fin (Module.finrank K L - k)) :
    (gabidulinGaloisDualMatrix K β k e).row s =
      frobeniusZVec K (((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ)) β := by
  ext j
  simp

/-- **Matrix identity $G^{\perp_e} = H^{q^{m-e}}$ of Theorem 2.2** (Section 2, line 109): for
$e \le m = [L : K]$, raising each entry of the parity-check matrix $H$ to the $q^{m-e}$-th power
yields $G^{\perp_e}$. -/
theorem gabidulinGaloisDualMatrix_eq_map_pow_parityCheckMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (β : ι → L) (k : ℕ) {e : ℕ} (he : e ≤ Module.finrank K L) :
    gabidulinGaloisDualMatrix K β k e =
      (gabidulinParityCheckMatrix K β k).map
        (fun z ↦ z ^ (Nat.card K ^ (Module.finrank K L - e))) := by
  ext s j
  rw [gabidulinGaloisDualMatrix_apply, Matrix.map_apply, gabidulinParityCheckMatrix_apply,
    qFrobeniusEquiv_sub_eq_of_le K L he (k + (s : ℕ)) (β j)]

/-- $G^{\perp_e}$ is the generator matrix of the Gabidulin code
$G_{m-k}(\boldsymbol{\beta}^{q^{k-e}})$ (proof of Theorem 2.2, line 116). -/
theorem gabidulinGaloisDualMatrix_eq_gabidulinGeneratorMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (β : ι → L) (k e : ℕ) :
    gabidulinGaloisDualMatrix K β k e =
      gabidulinGeneratorMatrix K (frobeniusZVec K ((k : ℤ) - (e : ℤ)) β)
        (Module.finrank K L - k) := by
  ext s j
  rw [gabidulinGaloisDualMatrix_apply, gabidulinGeneratorMatrix_apply, frobeniusZVec_apply,
    ← qFrobeniusEquiv_natCast_apply K L (s : ℕ), ← RingEquiv.trans_apply,
    ← qFrobeniusEquiv_add]
  have hadd : ((s : ℕ) : ℤ) + ((k : ℤ) - (e : ℤ)) = (((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ)) := by
    omega
  rw [hadd]

/-- Applying $z \mapsto z^{q^e}$ entrywise to $G^{\perp_e}$ recovers the Euclidean parity-check
matrix $H$ (proof of Theorem 2.2, line 115: $(H^{q^{m-e}})^{q^e} = H$). -/
@[simp]
theorem map_pow_gabidulinGaloisDualMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L]
    (β : ι → L) (k e : ℕ) :
    (gabidulinGaloisDualMatrix K β k e).map (fun z ↦ z ^ (Nat.card K ^ e)) =
      gabidulinParityCheckMatrix K β k := by
  ext s j
  rw [Matrix.map_apply, gabidulinGaloisDualMatrix_apply, ← qFrobeniusEquiv_natCast_apply K L e,
    ← RingEquiv.trans_apply, ← qFrobeniusEquiv_add, add_sub_cancel,
    qFrobeniusEquiv_natCast_apply, gabidulinParityCheckMatrix_apply]

variable {K}

/-- **Orthogonality step of Theorem 2.2** (Section 2, line 115):
$G \cdot_e (G^{\perp_e})^\top = G \cdot ((H^{q^{m-e}})^{q^e})^\top = G \cdot H^\top = 0$. -/
theorem matrixGaloisMul_gabidulinGeneratorMatrix_galoisDualMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L)
    (e : ℕ) :
    matrixGaloisMul K e (gabidulinGeneratorMatrix K α k)
      (gabidulinGaloisDualMatrix K β k e) = 0 := by
  rw [matrixGaloisMul, map_pow_gabidulinGaloisDualMatrix,
    gabidulinGeneratorMatrix_mul_transpose_parityCheckMatrix h hk]

/-- **Full-row-rank step of Theorem 2.2** (Section 2, line 116): for any $K$-basis
$\boldsymbol{\beta}$ of $L$, the rows of $G^{\perp_e}$ are $L$-linearly independent. -/
theorem linearIndependent_row_gabidulinGaloisDualMatrix
    [Finite K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Finite ι]
    (β : Module.Basis ι K L) (k e : ℕ) :
    LinearIndependent L (gabidulinGaloisDualMatrix K β k e).row := by
  rw [gabidulinGaloisDualMatrix_eq_gabidulinGeneratorMatrix]
  let β_shift : Module.Basis ι K L :=
    β.map ((qFrobeniusAlgEquiv K L ^ ((k : ℤ) - (e : ℤ))).toLinearEquiv)
  have hβ : (β_shift : ι → L) = frobeniusZVec K ((k : ℤ) - (e : ℤ)) β := by
    ext j
    rw [frobeniusZVec_apply, Module.Basis.map_apply]
    exact qFrobeniusAlgEquiv_zpow_apply_eq_qFrobeniusEquiv K L ((k : ℤ) - (e : ℤ)) (β j)
  rw [← hβ]
  exact linearIndependent_row_gabidulinGeneratorMatrix β_shift (Nat.sub_le _ _)

/-- **Theorem 2.2 of `arXiv:2211.05068v1`** (Section 2, lines 101–117): Let
$G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension $k \le m$, and
let $\boldsymbol{\beta}$ be the dual basis to $\boldsymbol{\alpha}$. Then the rows of
$G^{\perp_e} = H^{q^{m-e}}$ (`gabidulinGaloisDualMatrix K β k e`) generate the $e$-Galois dual code
$G_k(\boldsymbol{\alpha})^{\perp_e}$. -/
theorem generatedBy_gabidulinGaloisDualMatrix
    [Fintype K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L)
    (e : ℕ) :
    (gabidulinGaloisDualMatrix K β k e).generatedBy =
      galoisDual K e (RankMetric.gabidulinCode K α k) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.generatedBy_le_iff]
    intro s
    rw [mem_galoisDual_iff]
    intro y hy
    rw [← generatedBy_gabidulinGeneratorMatrix] at hy
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    have horth := matrixGaloisMul_gabidulinGeneratorMatrix_galoisDualMatrix h hk e
    calc galoisInner K e (a ᵥ* gabidulinGeneratorMatrix K α k)
          ((gabidulinGaloisDualMatrix K β k e).row s)
        = ∑ r : Fin k, a r *
            matrixGaloisMul K e (gabidulinGeneratorMatrix K α k)
              (gabidulinGaloisDualMatrix K β k e) r s := by
          simp only [galoisInner, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum,
            matrixGaloisMul_apply, row_gabidulinGeneratorMatrix, frobeniusVec_apply,
            gabidulinGeneratorMatrix_apply, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by rw [horth]; simp
  · have h1 := finrank_add_finrank_galoisDual K e (RankMetric.gabidulinCode K α k)
    rw [finrank_gabidulinCode α hk, ← Module.finrank_eq_card_basis α] at h1
    have h2 : Module.finrank L (gabidulinGaloisDualMatrix K β k e).generatedBy =
        Module.finrank K L - k := by
      rw [Matrix.generatedBy_eq_span_rows,
        finrank_span_eq_card (linearIndependent_row_gabidulinGaloisDualMatrix β k e),
        Fintype.card_fin]
    omega

/-- **Theorem 2.2 (`IsGeneratorMatrix` form)**: $G^{\perp_e}$ is a generator matrix of the
$e$-Galois dual $G_k(\boldsymbol{\alpha})^{\perp_e}$. -/
theorem isGeneratorMatrix_gabidulinGaloisDualMatrix
    [Fintype K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L)
    (e : ℕ) :
    (galoisDual K e (RankMetric.gabidulinCode K α k)).IsGeneratorMatrix
      (gabidulinGaloisDualMatrix K β k e) := by
  rw [LinearCode.isGeneratorMatrix_def]
  exact generatedBy_gabidulinGaloisDualMatrix h hk e

/-- The $e$-Galois dual of $G_k(\boldsymbol{\alpha})$ equals the Gabidulin code
$G_{m-k}(\boldsymbol{\beta}^{q^{k-e}})$ (proof of Theorem 2.2, line 116). -/
theorem galoisDual_gabidulinCode_eq
    [Fintype K] {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    {α β : Module.Basis ι K L} (h : IsDualBasis α β) {k : ℕ} (hk : k ≤ Module.finrank K L)
    (e : ℕ) :
    galoisDual K e (RankMetric.gabidulinCode K α k) =
      RankMetric.gabidulinCode K (frobeniusZVec K ((k : ℤ) - (e : ℤ)) β)
        (Module.finrank K L - k) := by
  rw [← generatedBy_gabidulinGaloisDualMatrix h hk e,
    gabidulinGaloisDualMatrix_eq_gabidulinGeneratorMatrix,
    generatedBy_gabidulinGeneratorMatrix]

end ParityCheckAndGaloisDual

end Papers.arxiv_2211_05068

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iliyas Noman, Yuan Yao, "Spectral
   conditions for spherical 2-distance sets", arXiv:2211.12582,
   https://arxiv.org/abs/2211.12582, DOI: https://doi.org/10.1016/j.disc.2025.114795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12582.Defs
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal Compression, Cauchy Interlacing, and Regular Graph Spectra

Spectral compression of the projected adjacency matrix $P A_G P$ onto $\mathbf{1}^\perp$, Cauchy
eigenvalue interlacing between $P A_G P$ and $A_G$, and regular non-complete-multipartite
positivity for Noman and Yao, *Spectral Conditions for Spherical Two-Distance Sets*
(`arXiv:2211.12582`).

## Main declarations

* `Papers.«arxiv-2211.12582».onesOrthEucl`, `onesOrthIsoMatrix`, `projectedAdjReduced`:
  orthonormal basis compression of $P A_G P$ onto $\mathbf{1}^\perp \subset \mathbb{R}^V$.
* `Papers.«arxiv-2211.12582».charpoly_projectedAdjMatrix_eq`,
  `eigenvalueMultiplicity_projectedAdjMatrix_eq`, `maxEigenvalue_projectedAdjMatrix_eq`:
  spectral correspondence between $P A_G P$ and its $(|V|-1) \times (|V|-1)$ compression.
* `Papers.«arxiv-2211.12582».cond1Bar_spectralMatrixBBar_iff_maxEigenvalue_le`,
  `finrank_projectedNull_eq_eigenvalueMultiplicity`:
  characterizations of $\overline{(1)}$ and the projected nullspace dimension via $\mu_{\max}$ and
  multiplicity in the compressed adjacency matrix.
* `Papers.«arxiv-2211.12582».projectedAdjReduced_stepInterlaces_adjMatrix`,
  `projectedAdjReduced_eigenvalues₀_interlaces`: Cauchy interlacing for $P A_G P$ and $A_G$.
* `Papers.«arxiv-2211.12582».firstEigenvalue_eq_degree_of_isRegular`,
  `projectedAdjReduced_eigenvalues₀_eq_of_isRegular`,
  `secondEigenvalue_pos_of_isRegular_of_not_isCompleteMultipartite`: spectral properties of
  regular graphs that are not complete multipartite.

## Source correspondence

* `paper.tex`, Section `finsec` (L322--360): Cauchy interlacing theorem (Theorem 6.1), eigenvalue
  shift for regular graphs, and Corollary 6.2 on regular graphs that are not complete
  multipartite.

-/

namespace Papers.arxiv_2211_12582

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Matrix

public section

/-! ### Section 1: Orthonormal Basis and Compression onto `1⊥` -/

section Compression

/-- The Euclidean subspace corresponding to $\mathbf{1}^\perp \subseteq \mathbb{R}^V$. -/
noncomputable def onesOrthEucl (V : Type*) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) :=
  (onesOrthSubmodule V).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap

theorem onesOrthEucl_def (V : Type*) [Fintype V] :
    onesOrthEucl V =
      (onesOrthSubmodule V).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap := by rfl

theorem mem_onesOrthEucl_iff {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    x ∈ onesOrthEucl V ↔ x.ofLp ∈ onesOrthSubmodule V := by
  rw [onesOrthEucl_def, Submodule.mem_map]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩

theorem mem_onesOrthEucl_iff_sum {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    x ∈ onesOrthEucl V ↔ ∑ v : V, x v = 0 := by
  rw [mem_onesOrthEucl_iff, mem_onesOrthSubmodule_iff]

/-- `onesOrthEucl V` is the orthogonal complement of `WithLp.toLp 2 (onesVec V)` in
`EuclideanSpace ℝ V`. -/
theorem onesOrthEucl_eq_orthogonal_span (V : Type*) [Fintype V] :
    onesOrthEucl V = (ℝ ∙ WithLp.toLp 2 (onesVec V))ᗮ := by
  ext x
  rw [mem_onesOrthEucl_iff_sum, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [PiLp.inner_apply, RCLike.inner_apply]

/-- The dimension of `onesOrthEucl V` is `Fintype.card V - 1`. -/
theorem finrank_onesOrthEucl {V : Type*} [Fintype V] :
    Module.finrank ℝ (onesOrthEucl V) = Fintype.card V - 1 := by
  by_cases hV : Nonempty V
  · rw [onesOrthEucl_eq_orthogonal_span]
    have hne : (WithLp.toLp 2 (onesVec V) : EuclideanSpace ℝ V) ≠ 0 := by
      obtain ⟨v₀⟩ := hV
      intro h0
      have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
      simp [onesVec_apply] at hv
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hne,
      finrank_euclideanSpace]
  · rw [not_nonempty_iff] at hV
    rw [Fintype.card_eq_zero, Nat.zero_sub]
    exact Module.finrank_zero_of_subsingleton

private noncomputable def onesOrthBasis (V : Type*) [Fintype V] :
    OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (onesOrthEucl V) :=
  (stdOrthonormalBasis ℝ (onesOrthEucl V)).reindex (finCongr finrank_onesOrthEucl)

/-- Isometric matrix `U : Matrix V (Fin (|V| - 1)) ℝ` whose columns form an orthonormal basis of
`onesOrthEucl V`. -/
noncomputable def onesOrthIsoMatrix (V : Type*) [Fintype V] :
    Matrix V (Fin (Fintype.card V - 1)) ℝ :=
  Matrix.of fun v j ↦ (onesOrthBasis V j : EuclideanSpace ℝ V).ofLp v

theorem onesOrthIsoMatrix_def (V : Type*) [Fintype V] :
    onesOrthIsoMatrix V =
      Matrix.of fun v j ↦ ((stdOrthonormalBasis ℝ (onesOrthEucl V))
        ((finCongr finrank_onesOrthEucl).symm j) : EuclideanSpace ℝ V).ofLp v := by
  ext v j
  simp only [onesOrthIsoMatrix, Matrix.of_apply, onesOrthBasis, OrthonormalBasis.reindex_apply]

theorem onesOrthIsoMatrix_apply (V : Type*) [Fintype V] (v : V) (j : Fin (Fintype.card V - 1)) :
    onesOrthIsoMatrix V v j = ((stdOrthonormalBasis ℝ (onesOrthEucl V))
      ((finCongr finrank_onesOrthEucl).symm j) : EuclideanSpace ℝ V).ofLp v := by
  simp only [onesOrthIsoMatrix, Matrix.of_apply, onesOrthBasis, OrthonormalBasis.reindex_apply]

private lemma onesOrthIsoMatrix_apply_eq_basis (V : Type*) [Fintype V] (v : V)
    (j : Fin (Fintype.card V - 1)) :
    onesOrthIsoMatrix V v j = (onesOrthBasis V j : EuclideanSpace ℝ V).ofLp v := by rfl

private lemma onesOrthIsoMatrix_col_mem (V : Type*) [Fintype V] (j : Fin (Fintype.card V - 1)) :
    (fun v ↦ onesOrthIsoMatrix V v j) ∈ onesOrthSubmodule V := by
  simpa only [onesOrthIsoMatrix_apply_eq_basis, mem_onesOrthEucl_iff] using
    (onesOrthBasis V j).2

/-- The columns of `onesOrthIsoMatrix V` are orthonormal: `Uᵀ * U = 1`. -/
@[simp]
theorem onesOrthIsoMatrix_transpose_mul_self {V : Type*} [Fintype V] :
    (onesOrthIsoMatrix V)ᵀ * onesOrthIsoMatrix V = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot : (∑ v : V, (onesOrthIsoMatrix V)ᵀ i v * onesOrthIsoMatrix V v j) =
      ⟪onesOrthBasis V i, onesOrthBasis V j⟫_ℝ := by
    simp only [transpose_apply, onesOrthIsoMatrix_apply_eq_basis, Submodule.coe_inner,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hdot]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, (onesOrthBasis V).orthonormal.1 i, one_pow]
  · simp only [hij, ↓reduceIte]
    exact (onesOrthBasis V).orthonormal.2 hij

/-- Every vector in the column space of `onesOrthIsoMatrix V` lies in `onesOrthSubmodule V`. -/
theorem onesOrthIsoMatrix_mulVec_mem {V : Type*} [Fintype V]
    (c : Fin (Fintype.card V - 1) → ℝ) :
    onesOrthIsoMatrix V *ᵥ c ∈ onesOrthSubmodule V := by
  rw [mem_onesOrthSubmodule_iff]
  have hcol : ∀ j, ∑ v : V, onesOrthIsoMatrix V v j = 0 := fun j ↦
    (mem_onesOrthSubmodule_iff _).mp (onesOrthIsoMatrix_col_mem V j)
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hcol j, zero_mul]

private lemma onesOrthIsoMatrix_mul_transpose_mulVec_of_mem {V : Type*} [Fintype V]
    {w : V → ℝ} (hw : w ∈ onesOrthSubmodule V) :
    onesOrthIsoMatrix V *ᵥ ((onesOrthIsoMatrix V)ᵀ *ᵥ w) = w := by
  let w' : onesOrthEucl V := ⟨WithLp.toLp 2 w, (mem_onesOrthEucl_iff _).mpr hw⟩
  have hrepr : ∀ j : Fin (Fintype.card V - 1),
      ((onesOrthIsoMatrix V)ᵀ *ᵥ w) j = (onesOrthBasis V).repr w' j := fun j ↦ by
    rw [OrthonormalBasis.repr_apply_apply, Matrix.mulVec, dotProduct]
    simp only [transpose_apply, onesOrthIsoMatrix_apply_eq_basis, Submodule.coe_inner,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w']
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum := (onesOrthBasis V).sum_repr w'
  let L : onesOrthEucl V →ₗ[ℝ] (V → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap.comp (onesOrthEucl V).subtype
  ext v
  have hv := congrArg (fun f ↦ f v) ((map_sum L _ _).symm.trans (congrArg L hsum))
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin (Fintype.card V - 1), onesOrthIsoMatrix V v j * ((onesOrthIsoMatrix V)ᵀ *ᵥ w) j
      = ∑ j : Fin (Fintype.card V - 1),
          ((onesOrthBasis V).repr w' j) * L (onesOrthBasis V j) v :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hrepr j, mul_comm]; rfl
    _ = w v := hv

/-- Every vector in `onesOrthSubmodule V` lies in the column space of `onesOrthIsoMatrix V`. -/
theorem exists_onesOrthIsoMatrix_mulVec_of_mem {V : Type*} [Fintype V]
    {w : V → ℝ} (hw : w ∈ onesOrthSubmodule V) :
    ∃ c : Fin (Fintype.card V - 1) → ℝ, onesOrthIsoMatrix V *ᵥ c = w :=
  ⟨(onesOrthIsoMatrix V)ᵀ *ᵥ w, onesOrthIsoMatrix_mul_transpose_mulVec_of_mem hw⟩

private lemma onesOrthIsoMatrix_transpose_mulVec_onesVec {V : Type*} [Fintype V] :
    (onesOrthIsoMatrix V)ᵀ *ᵥ onesVec V = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, transpose_apply, onesVec_apply, mul_one, Pi.zero_apply]
  exact (mem_onesOrthSubmodule_iff _).mp (onesOrthIsoMatrix_col_mem V j)

/-- The projection matrix onto `onesOrthSubmodule V` satisfies `U * Uᵀ = onesOrthProjMatrix V`. -/
@[simp]
theorem onesOrthIsoMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V] :
    onesOrthIsoMatrix V * (onesOrthIsoMatrix V)ᵀ = onesOrthProjMatrix V := by
  by_cases hV : Nonempty V
  · have hmulVec : ∀ x : V → ℝ,
        (onesOrthIsoMatrix V * (onesOrthIsoMatrix V)ᵀ) *ᵥ x = onesOrthProjMatrix V *ᵥ x := by
      intro x
      let px := onesOrthProjMatrix V *ᵥ x
      let s : ℝ := (1 / (Fintype.card V : ℝ)) * ∑ v : V, x v
      have hx_eq : x = px + s • onesVec V := by
        ext u
        simp only [px, s, onesOrthProjMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
          allOnesMatrix_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, onesVec_apply,
          smul_eq_mul, mul_one]
        ring
      have hpx_mem : px ∈ onesOrthSubmodule V := onesOrthProjMatrix_mulVec_mem_onesOrthSubmodule x
      rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, onesOrthIsoMatrix_mul_transpose_mulVec_of_mem hpx_mem,
        onesOrthIsoMatrix_transpose_mulVec_onesVec, Matrix.mulVec_zero, smul_zero, add_zero,
        ← hx_eq]
    ext i j
    have hcol := congrFun (hmulVec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.col_apply] using hcol
  · rw [not_nonempty_iff] at hV
    ext i
    exact IsEmpty.elim hV i

/-- The `( |V| - 1 ) × ( |V| - 1 )` reduced adjacency matrix `Uᵀ * A_G * U` on `1⊥`. -/
noncomputable def projectedAdjReduced {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
  (onesOrthIsoMatrix V)ᵀ * G.adjMatrix ℝ * onesOrthIsoMatrix V

theorem projectedAdjReduced_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    projectedAdjReduced G = (onesOrthIsoMatrix V)ᵀ * G.adjMatrix ℝ * onesOrthIsoMatrix V := by rfl

/-- The reduced projected adjacency matrix `projectedAdjReduced G` is Hermitian. -/
theorem isHermitian_projectedAdjReduced {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (projectedAdjReduced G).IsHermitian := by
  rw [projectedAdjReduced_def, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, transpose_mul,
    transpose_mul, transpose_transpose, (G.isSymm_adjMatrix (α := ℝ)).eq, Matrix.mul_assoc]

end Compression

/-! ### Section 2: Block Diagonalization, Characteristic Polynomial, and Spectral Multiplicity -/

section BlockDiag

private noncomputable def onesOrthAugMatrix (V : Type*) [Fintype V] :
    Matrix V (Unit ⊕ Fin (Fintype.card V - 1)) ℝ :=
  Matrix.of fun v ↦ Sum.elim (fun _ ↦ 1 / Real.sqrt (Fintype.card V : ℝ))
    (onesOrthIsoMatrix V v)

private lemma onesOrthAugMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] :
    onesOrthAugMatrix V * (onesOrthAugMatrix V)ᵀ = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  have huv := congrFun (congrFun (onesOrthIsoMatrix_mul_transpose (V := V)) u) v
  simp only [Matrix.mul_apply, transpose_apply] at huv
  simp only [onesOrthAugMatrix, transpose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, huv,
    onesOrthProjMatrix_def]
  have hinv : (1 / Real.sqrt (Fintype.card V : ℝ)) * (1 / Real.sqrt (Fintype.card V : ℝ)) =
      1 / (Fintype.card V : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hcard.le]
  rw [hinv, Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one]
  ring

private lemma charpoly_conj_onesOrthAugMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℝ) :
    ((onesOrthAugMatrix V)ᵀ * M * onesOrthAugMatrix V).charpoly = M.charpoly := by
  have hcard : Fintype.card (Unit ⊕ Fin (Fintype.card V - 1)) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    have := Fintype.card_pos (α := V)
    omega
  have hcomm := Matrix.charpoly_mul_comm_of_le (onesOrthAugMatrix V)
    ((onesOrthAugMatrix V)ᵀ * M) hcard.le
  rw [hcard, Nat.sub_self, pow_zero, one_mul, ← Matrix.mul_assoc, onesOrthAugMatrix_mul_transpose,
    one_mul] at hcomm
  exact hcomm.symm

private lemma onesOrthAugMatrix_inl_eq_smul_onesVec (V : Type*) [Fintype V] :
    (fun v ↦ onesOrthAugMatrix V v (Sum.inl ())) =
      (1 / Real.sqrt (Fintype.card V : ℝ)) • onesVec V := by
  ext v; simp [onesOrthAugMatrix, onesVec_apply]

private lemma onesOrthAugMatrix_transpose_mul_projectedAdjMatrix_mul {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (onesOrthAugMatrix V)ᵀ * projectedAdjMatrix G * onesOrthAugMatrix V =
      Matrix.fromBlocks 0 0 0 (projectedAdjReduced G) := by
  let u₀ : V → ℝ := (1 / Real.sqrt (Fintype.card V : ℝ)) • onesVec V
  have hPu₀ : onesOrthProjMatrix V *ᵥ u₀ = 0 := by
    simp only [u₀, Matrix.mulVec_smul, onesOrthProjMatrix_mulVec_onesVec, smul_zero]
  have hu₀P : u₀ ᵥ* onesOrthProjMatrix V = 0 := by
    rw [← Matrix.mulVec_transpose, onesOrthProjMatrix_transpose, hPu₀]
  have hPU : onesOrthProjMatrix V * onesOrthIsoMatrix V = onesOrthIsoMatrix V := by
    rw [← onesOrthIsoMatrix_mul_transpose, Matrix.mul_assoc,
      onesOrthIsoMatrix_transpose_mul_self, Matrix.mul_one]
  have hUTP : (onesOrthIsoMatrix V)ᵀ * onesOrthProjMatrix V = (onesOrthIsoMatrix V)ᵀ := by
    rw [← onesOrthIsoMatrix_mul_transpose, ← Matrix.mul_assoc,
      onesOrthIsoMatrix_transpose_mul_self, Matrix.one_mul]
  have hred : (onesOrthIsoMatrix V)ᵀ * projectedAdjMatrix G * onesOrthIsoMatrix V =
      projectedAdjReduced G := by
    rw [projectedAdjMatrix_def, projectedAdjReduced_def, Matrix.mul_assoc, Matrix.mul_assoc,
      hPU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUTP]
  have hPAu₀ : (projectedAdjMatrix G *ᵥ fun v ↦ onesOrthAugMatrix V v (Sum.inl ())) = 0 := by
    rw [onesOrthAugMatrix_inl_eq_smul_onesVec, projectedAdjMatrix_def, ← Matrix.mulVec_mulVec,
      hPu₀, Matrix.mulVec_zero]
  have hu₀PA : (fun x ↦ onesOrthAugMatrix V x (Sum.inl ())) ᵥ* projectedAdjMatrix G = 0 := by
    rw [onesOrthAugMatrix_inl_eq_smul_onesVec, projectedAdjMatrix_def, Matrix.mul_assoc,
      ← Matrix.vecMul_vecMul, hu₀P, zero_vecMul]
  ext a b
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply, fromBlocks_apply₁₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hx := congrFun hPAu₀ x
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hx
      rw [hx, mul_zero]
  · simp only [Matrix.mul_apply, transpose_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hy := congrFun hu₀PA y
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hy
      rw [hy, zero_mul]
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hx := congrFun hPAu₀ x
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hx
      rw [hx, mul_zero]
  · exact congrFun (congrFun hred i) j

/-- Characteristic polynomial of `projectedAdjMatrix G` splits as
`X * (projectedAdjReduced G).charpoly`. -/
theorem charpoly_projectedAdjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (projectedAdjMatrix G).charpoly = Polynomial.X * (projectedAdjReduced G).charpoly := by
  rw [← charpoly_conj_onesOrthAugMatrix (projectedAdjMatrix G),
    onesOrthAugMatrix_transpose_mul_projectedAdjMatrix_mul,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_unit, pow_one]

/-- The eigenvalue multiplicity of `μ` in `P A_G P` equals `(if μ = 0 then 1 else 0)` plus its
multiplicity in `projectedAdjReduced G`. -/
theorem eigenvalueMultiplicity_projectedAdjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G) μ =
      (if μ = 0 then 1 else 0) +
        eigenvalueMultiplicity (isHermitian_projectedAdjReduced G) μ := by
  rw [eigenvalueMultiplicity_eq_count_roots, eigenvalueMultiplicity_eq_count_roots,
    charpoly_projectedAdjMatrix_eq,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X, Multiset.count_add, Multiset.count_singleton]

/-- For `2 ≤ |V|`, the maximum eigenvalue of `P A_G P` is
`max 0 (maxEigenvalue (projectedAdjReduced G))`. -/
theorem maxEigenvalue_projectedAdjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    maxEigenvalue (isHermitian_projectedAdjMatrix G) (by omega) =
      max 0 (maxEigenvalue (isHermitian_projectedAdjReduced G)
        (by rw [Fintype.card_fin]; omega)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hBne_zero : NeZero (Fintype.card (Fin (Fintype.card V - 1))) :=
    ⟨by rw [Fintype.card_fin]; omega⟩
  let hA := isHermitian_projectedAdjMatrix G
  let hB := isHermitian_projectedAdjReduced G
  have hBcard : 1 ≤ Fintype.card (Fin (Fintype.card V - 1)) := by rw [Fintype.card_fin]; omega
  have hchar : (projectedAdjMatrix G).charpoly =
      Polynomial.X * (projectedAdjReduced G).charpoly := charpoly_projectedAdjMatrix_eq G
  have hBne : (projectedAdjReduced G).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hAne : (projectedAdjMatrix G).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hle : maxEigenvalue hA (by omega) ≤ max 0 (maxEigenvalue hB hBcard) := by
    have hmem : hA.eigenvalues₀ ⟨0, by omega⟩ ∈ (projectedAdjMatrix G).charpoly.roots := by
      rw [hA.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr
        ⟨⟨0, by omega⟩, Multiset.mem_coe.mpr (List.mem_finRange _), rfl⟩
    rw [hchar, Polynomial.mem_roots (mul_ne_zero Polynomial.X_ne_zero hBne),
      Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X, mul_eq_zero] at hmem
    rcases hmem with h0 | hroot
    · rw [maxEigenvalue_def, h0]
      exact le_max_left _ _
    · have hmemB : hA.eigenvalues₀ ⟨0, by omega⟩ ∈ (projectedAdjReduced G).charpoly.roots :=
        (Polynomial.mem_roots hBne).mpr hroot
      rw [hB.roots_charpoly_eq_eigenvalues₀] at hmemB
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmemB
      rw [maxEigenvalue_def]
      calc hA.eigenvalues₀ ⟨0, by omega⟩
          = hB.eigenvalues₀ j := hj.symm
        _ ≤ hB.eigenvalues₀ ⟨0, hBcard⟩ := hB.eigenvalues₀_antitone (Fin.zero_le j)
        _ = maxEigenvalue hB hBcard := (maxEigenvalue_def hB hBcard).symm
        _ ≤ max 0 (maxEigenvalue hB hBcard) := le_max_right _ _
  have hge0 : 0 ≤ maxEigenvalue hA (by omega) := by
    have h0mem : (0 : ℝ) ∈ (projectedAdjMatrix G).charpoly.roots := by
      rw [Polynomial.mem_roots hAne, Polynomial.IsRoot.def, hchar, Polynomial.eval_mul,
        Polynomial.eval_X, zero_mul]
    rw [hA.roots_charpoly_eq_eigenvalues₀] at h0mem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h0mem
    rw [maxEigenvalue_def, ← hi]
    exact hA.eigenvalues₀_antitone (Fin.zero_le i)
  have hgeB : maxEigenvalue hB hBcard ≤ maxEigenvalue hA (by omega) := by
    have hBmem : hB.eigenvalues₀ ⟨0, hBcard⟩ ∈ (projectedAdjReduced G).charpoly.roots := by
      rw [hB.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr
        ⟨⟨0, hBcard⟩, Multiset.mem_coe.mpr (List.mem_finRange _), rfl⟩
    have hAmem : hB.eigenvalues₀ ⟨0, hBcard⟩ ∈ (projectedAdjMatrix G).charpoly.roots := by
      rw [Polynomial.mem_roots hAne, Polynomial.IsRoot.def, hchar, Polynomial.eval_mul,
        Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hBne).mp hBmem), mul_zero]
    rw [hA.roots_charpoly_eq_eigenvalues₀] at hAmem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hAmem
    rw [maxEigenvalue_def, maxEigenvalue_def, ← hi]
    exact hA.eigenvalues₀_antitone (Fin.zero_le i)
  exact le_antisymm hle (max_le hge0 hgeB)

/-- `Cond1Bar (spectralMatrixBBar G hV)` holds if and only if the largest eigenvalue of
`projectedAdjReduced G` is at most `secondEigenvalue G hV`. -/
theorem cond1Bar_spectralMatrixBBar_iff_maxEigenvalue_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    Cond1Bar (spectralMatrixBBar G hV) ↔
      maxEigenvalue (isHermitian_projectedAdjReduced G) (by rw [Fintype.card_fin]; omega) ≤
        secondEigenvalue G hV := by
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  let U := onesOrthIsoMatrix V
  let B := projectedAdjReduced G
  let hB := isHermitian_projectedAdjReduced G
  let hBsym : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB
  have hBcard : 1 ≤ Fintype.card (Fin (Fintype.card V - 1)) := by rw [Fintype.card_fin]; omega
  have hmax : maxEigenvalue hB hBcard = hBsym.maxEigenvalue := by
    rw [maxEigenvalue_def, hBsym.maxEigenvalue_eq_eigenvalues₀_zero]
  have hquad : ∀ c : Fin (Fintype.card V - 1) → ℝ,
      (U *ᵥ c) ⬝ᵥ (spectralMatrixBBar G hV *ᵥ (U *ᵥ c)) =
        secondEigenvalue G hV * (c ⬝ᵥ c) - c ⬝ᵥ (B *ᵥ c) := fun c ↦ by
    have hUU : (U *ᵥ c) ⬝ᵥ (U *ᵥ c) = c ⬝ᵥ c := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        onesOrthIsoMatrix_transpose_mul_self, one_mulVec]
    have hUBU : (U *ᵥ c) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (U *ᵥ c)) = c ⬝ᵥ (B *ᵥ c) := by
      rw [dotProduct_comm (U *ᵥ c), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm _ c, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rfl
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hUU, hUBU]
  rw [cond1Bar_def, hmax]
  constructor
  · intro hcond
    obtain ⟨v, hv1, heig⟩ := hBsym.exists_unit_eigenvector_maxEigenvalue
    have hspec := hcond (U *ᵥ v) (onesOrthIsoMatrix_mulVec_mem v)
    rw [hquad v, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hspec
    linarith
  · intro hle w hw
    obtain ⟨c, rfl⟩ := exists_onesOrthIsoMatrix_mulVec_of_mem hw
    rw [hquad c]
    have hray := hBsym.dotProduct_mulVec_le_maxEigenvalue_mul c
    have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i)
    have hmul := mul_le_mul_of_nonneg_right hle hcc
    linarith

/-- The dimension of `{w ∈ 1⊥ | P *ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0}` equals the
multiplicity of `secondEigenvalue G hV` in `projectedAdjReduced G`. -/
theorem finrank_projectedNull_eq_eigenvalueMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    Module.finrank ℝ
        ↥(LinearMap.ker
          (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
          onesOrthSubmodule V) =
      eigenvalueMultiplicity (isHermitian_projectedAdjReduced G) (secondEigenvalue G hV) := by
  let U := onesOrthIsoMatrix V
  let B := projectedAdjReduced G
  let hB := isHermitian_projectedAdjReduced G
  let E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (Fintype.card V - 1))) :=
    Module.End.eigenspace (Matrix.toEuclideanLin B) (secondEigenvalue G hV)
  let φ : EuclideanSpace ℝ (Fin (Fintype.card V - 1)) →ₗ[ℝ] (V → ℝ) :=
    U.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin (Fintype.card V - 1) → ℝ)).toLinearMap
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hxy' : U *ᵥ x.ofLp = U *ᵥ y.ofLp := hxy
    have hmul := congrArg (Uᵀ *ᵥ ·) hxy'
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, onesOrthIsoMatrix_transpose_mul_self,
      one_mulVec, one_mulVec] at hmul
    exact WithLp.ofLp_injective 2 hmul
  have hU_mul : ∀ c : Fin (Fintype.card V - 1) → ℝ,
      Uᵀ *ᵥ (spectralMatrixBBar G hV *ᵥ (U *ᵥ c)) =
        secondEigenvalue G hV • c - B *ᵥ c := fun c ↦ by
    rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, onesOrthIsoMatrix_transpose_mul_self, one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  have hP_mul : ∀ w ∈ onesOrthSubmodule V,
      (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ w =
        U *ᵥ (Uᵀ *ᵥ (spectralMatrixBBar G hV *ᵥ w)) := fun w hw ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      onesOrthProjMatrix_mulVec_of_mem_onesOrthSubmodule hw, ← onesOrthIsoMatrix_mul_transpose,
      ← Matrix.mulVec_mulVec]
  have hmap : E₂.map φ =
      LinearMap.ker
        (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
        onesOrthSubmodule V := by
    ext w
    rw [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hv
      have hvec : B *ᵥ v.ofLp = secondEigenvalue G hV • v.ofLp := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv
      have hw_mem : φ v ∈ onesOrthSubmodule V := onesOrthIsoMatrix_mulVec_mem v.ofLp
      refine ⟨?_, hw_mem⟩
      change (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ
          (U *ᵥ v.ofLp) = 0
      rw [hP_mul (U *ᵥ v.ofLp) hw_mem, hU_mul, hvec, sub_self, Matrix.mulVec_zero]
    · rintro ⟨hker, hw_mem⟩
      obtain ⟨c, hc⟩ := exists_onesOrthIsoMatrix_mulVec_of_mem hw_mem
      refine ⟨WithLp.toLp 2 c, ?_, hc⟩
      rw [Module.End.mem_eigenspace_iff]
      have hker' : (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ
          (U *ᵥ c) = 0 := by
        change (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ w = 0
          at hker
        rwa [← hc] at hker
      rw [hP_mul (U *ᵥ c) (hc ▸ hw_mem), hU_mul] at hker'
      have hmul := congrArg (Uᵀ *ᵥ ·) hker'
      rw [Matrix.mulVec_mulVec, onesOrthIsoMatrix_transpose_mul_self, one_mulVec,
        Matrix.mulVec_zero, sub_eq_zero] at hmul
      exact WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using hmul.symm)
  rw [← hmap, ← (Submodule.equivMapOfInjective φ hφ_inj E₂).finrank_eq,
    eigenvalueMultiplicity_eq_finrank_eigenspace hB (secondEigenvalue G hV)]

end BlockDiag

/-! ### Section 3: Cauchy Eigenvalue Interlacing (Theorem 6.1) -/

section CauchyInterlacing

/-- Single-step Cauchy interlacing: `projectedAdjReduced G` interlaces `G.adjMatrix ℝ`. -/
theorem projectedAdjReduced_stepInterlaces_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.StepInterlaces (isHermitian_projectedAdjReduced G) G.isHermitian_adjMatrix_real := by
  rw [Matrix.stepInterlaces_iff_card_succ_eq_and_interlaces]
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_fin]
    have := Fintype.card_pos (α := V)
    omega
  · have hU : (onesOrthIsoMatrix V)ᴴ * onesOrthIsoMatrix V = 1 := by
      rw [conjTranspose_eq_transpose_of_trivial]
      exact onesOrthIsoMatrix_transpose_mul_self
    have hinter := Matrix.Interlaces.conjTranspose_mul_mul G.isHermitian_adjMatrix_real hU
    have heq : (onesOrthIsoMatrix V)ᴴ * G.adjMatrix ℝ * onesOrthIsoMatrix V =
        projectedAdjReduced G := by
      rw [conjTranspose_eq_transpose_of_trivial, projectedAdjReduced_def]
    refine ⟨hinter.card_le, fun i ↦ ?_⟩
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr heq
      (Matrix.isHermitian_conjTranspose_mul_mul (onesOrthIsoMatrix V)
        G.isHermitian_adjMatrix_real)
      (isHermitian_projectedAdjReduced G)
    rw [← hcongr]
    exact hinter.2 i

/-- Descending Cauchy interlacing bounds: for `j : Fin (|V| - 1)`,
`λ_{j+1}(G) ≤ μ_j(P A_G P) ≤ λ_j(G)`. -/
theorem projectedAdjReduced_eigenvalues₀_interlaces {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : Fin (Fintype.card V - 1)) :
    G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩ ≤
        (isHermitian_projectedAdjReduced G).eigenvalues₀
          (Fin.cast (Fintype.card_fin _).symm j) ∧
      (isHermitian_projectedAdjReduced G).eigenvalues₀
          (Fin.cast (Fintype.card_fin _).symm j) ≤
        G.adjEigenvalues ⟨j.1, by have := j.2; omega⟩ := by
  have hinter := projectedAdjReduced_stepInterlaces_adjMatrix G
  have hB := isHermitian_projectedAdjReduced G
  have hA := G.isHermitian_adjMatrix_real
  let j' : Fin (Fintype.card (Fin (Fintype.card V - 1))) := Fin.cast (Fintype.card_fin _).symm j
  let i : Fin (Fintype.card (Fin (Fintype.card V - 1))) := j'.rev
  obtain ⟨hlow, hup⟩ := hinter.2 i
  have hjB : hB.eigenvaluesInc i = hB.eigenvalues₀ j' := by
    rw [← hB.eigenvaluesInc_rev_eq_eigenvalues₀ j']
  have hcard : Fintype.card (Fin (Fintype.card V - 1)) + 1 = Fintype.card V := hinter.1
  have hlow_idx : (Fin.cast hcard i.castSucc).rev = ⟨j.1 + 1, by have := j.2; omega⟩ := by
    ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castSucc, i, j', Fintype.card_fin]
    have := j.2; omega
  have hup_idx : (Fin.cast hcard i.succ).rev = ⟨j.1, by have := j.2; omega⟩ := by
    ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_succ, i, j', Fintype.card_fin]
    have := j.2; omega
  rw [hjB, hA.eigenvaluesInc_def, hlow_idx] at hlow
  rw [hjB, hA.eigenvaluesInc_def, hup_idx] at hup
  rw [G.adjEigenvalues_def]
  exact ⟨hlow, hup⟩

end CauchyInterlacing

/-! ### Section 4: Regular Graphs Not Complete Multipartite (Corollary 6.2) -/

section RegularGraphs

private lemma adjMatrix_mulVec_onesVec_of_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjMatrix ℝ *ᵥ onesVec V = (r : ℝ) • onesVec V := by
  ext v
  have hv := G.adjMatrix_mulVec_const_apply_of_regular hreg (α := ℝ) (a := (1 : ℝ)) (v := v)
  simpa [onesVec_def, Function.const_def] using hv

/-- For an `r`-regular graph on a nonempty finite vertex set, `firstEigenvalue G = r`. -/
theorem firstEigenvalue_eq_degree_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) :
    firstEigenvalue G Fintype.card_pos = (r : ℝ) := by
  rw [firstEigenvalue_def, ← G.adjSpectralRadius_eq_adjEigenvalues_zero, G.adjSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num)
    (fun _ ↦ by simp) (adjMatrix_mulVec_onesVec_of_isRegular hreg)

private lemma onesOrthAugMatrix_conj_adjMatrix_of_regular {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (onesOrthAugMatrix V)ᵀ * G.adjMatrix ℝ * onesOrthAugMatrix V =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (r : ℝ)) 0 0 (projectedAdjReduced G) := by
  let c : ℝ := 1 / Real.sqrt (Fintype.card V : ℝ)
  let u₀ : V → ℝ := c • onesVec V
  have hAu₀ : G.adjMatrix ℝ *ᵥ u₀ = (r : ℝ) • u₀ := by
    rw [Matrix.mulVec_smul, adjMatrix_mulVec_onesVec_of_isRegular hreg, smul_comm]
  have hu₀A : u₀ ᵥ* G.adjMatrix ℝ = (r : ℝ) • u₀ := by
    rw [← Matrix.mulVec_transpose, (G.isSymm_adjMatrix (α := ℝ)).eq, hAu₀]
  have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : Real.sqrt (Fintype.card V : ℝ) ^ 2 = (Fintype.card V : ℝ) := Real.sq_sqrt hcard.le
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    simp only [c, dotProduct, onesVec_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    calc 1 / Real.sqrt (Fintype.card V : ℝ) *
            (1 / Real.sqrt (Fintype.card V : ℝ) * (Fintype.card V : ℝ))
        = (Fintype.card V : ℝ) / Real.sqrt (Fintype.card V : ℝ) ^ 2 := by ring
      _ = 1 := by rw [hsq, div_self hcard.ne']
  have hu₀_orth : ∀ k : Fin (Fintype.card V - 1),
      u₀ ⬝ᵥ (fun v ↦ onesOrthIsoMatrix V v k) = 0 := fun k ↦ by
    simp only [u₀, smul_dotProduct, smul_eq_mul]
    rw [onesVec_dotProduct_of_mem_onesOrthSubmodule (onesOrthIsoMatrix_col_mem V k), mul_zero]
  ext a b
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply, fromBlocks_apply₁₁, of_apply]
    have h1 : (∑ x : V, onesOrthAugMatrix V x (Sum.inl ()) *
        ∑ y : V, G.adjMatrix ℝ x y * onesOrthAugMatrix V y (Sum.inl ())) =
        u₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₀) := by
      simp [dotProduct, Matrix.mulVec, onesOrthAugMatrix, u₀, c, onesVec_apply]
    rw [h1, hAu₀, dotProduct_smul, smul_eq_mul, hu₀_dot, mul_one]
  · simp only [Matrix.mul_apply, transpose_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    calc ∑ y : V, (∑ x : V, onesOrthAugMatrix V x (Sum.inl ()) * G.adjMatrix ℝ x y) *
            onesOrthAugMatrix V y (Sum.inr k)
        = ∑ y : V, (u₀ ᵥ* G.adjMatrix ℝ) y * onesOrthIsoMatrix V y k :=
          Finset.sum_congr rfl fun y _ ↦ by
            simp [onesOrthAugMatrix, vecMul, dotProduct, u₀, c, onesVec_apply]
      _ = (r : ℝ) * (u₀ ⬝ᵥ fun y ↦ onesOrthIsoMatrix V y k) := by
          rw [hu₀A]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hu₀_orth k, mul_zero]
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    calc ∑ x : V, onesOrthAugMatrix V x (Sum.inr i) *
            ∑ y : V, G.adjMatrix ℝ x y * onesOrthAugMatrix V y (Sum.inl ())
        = ∑ x : V, onesOrthIsoMatrix V x i * (G.adjMatrix ℝ *ᵥ u₀) x :=
          Finset.sum_congr rfl fun x _ ↦ by
            simp [onesOrthAugMatrix, Matrix.mulVec, dotProduct, u₀, c, onesVec_apply]
      _ = (r : ℝ) * (u₀ ⬝ᵥ fun x ↦ onesOrthIsoMatrix V x i) := by
          rw [hAu₀]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hu₀_orth i, mul_zero]
  · simp only [Matrix.mul_apply, transpose_apply, onesOrthAugMatrix, of_apply, Sum.elim_inr,
      fromBlocks_apply₂₂]
    simpa only [Matrix.mul_apply, transpose_apply] using
      (congrFun (congrFun (projectedAdjReduced_def G) i) k).symm

/-- For an `r`-regular graph on a nonempty finite vertex set, the eigenvalues of
`projectedAdjReduced G` match `G.adjEigenvalues ⟨j + 1⟩` exactly. -/
theorem projectedAdjReduced_eigenvalues₀_eq_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (j : Fin (Fintype.card V - 1)) :
    (isHermitian_projectedAdjReduced G).eigenvalues₀
        (Fin.cast (Fintype.card_fin _).symm j) =
      G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩ := by
  have hchar : (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (r : ℝ)) * (projectedAdjReduced G).charpoly := by
    rw [← charpoly_conj_onesOrthAugMatrix (G.adjMatrix ℝ),
      onesOrthAugMatrix_conj_adjMatrix_of_regular hreg,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix_apply_eq]
  have hroots : ((G.adjMatrix ℝ).charpoly).roots =
      (r : ℝ) ::ₘ (projectedAdjReduced G).charpoly.roots := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hB := isHermitian_projectedAdjReduced G
  let L₁ : List ℝ := List.ofFn G.adjEigenvalues
  let L₂ : List ℝ := (r : ℝ) :: List.ofFn hB.eigenvalues₀
  have hp₁ : List.Pairwise (· ≥ ·) L₁ :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ G.adjEigenvalues_antitone hij.le
  have hp₂ : List.Pairwise (· ≥ ·) L₂ := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, List.pairwise_ofFn.mpr fun _ _ hij ↦ hB.eigenvalues₀_antitone hij.le⟩
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    let k' : Fin (Fintype.card V - 1) := Fin.cast (Fintype.card_fin _) k
    have hk := (projectedAdjReduced_eigenvalues₀_interlaces G k').2
    have hk_eq : hB.eigenvalues₀ k =
        hB.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm k') := by congr 1
    have h0 : G.adjEigenvalues ⟨k'.1, by have := k'.2; omega⟩ ≤
        G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := G.adjEigenvalues_antitone (Fin.zero_le _)
    rw [← firstEigenvalue_def, firstEigenvalue_eq_degree_of_isRegular hreg] at h0
    exact (hk_eq ▸ hk).trans h0
  have hperm : List.Perm L₁ L₂ := by
    rw [← Multiset.coe_eq_coe]
    have h1 : (L₁ : Multiset ℝ) = (G.adjMatrix ℝ).charpoly.roots := by
      have hs := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
      simp only [RCLike.re_to_real, Multiset.map_id'] at hs
      have h1' := congrArg (fun l : List ℝ ↦ (l : Multiset ℝ)) hs
      rw [Multiset.sort_eq] at h1'
      simpa [L₁, G.adjEigenvalues_def] using h1'.symm
    have h2 : (List.ofFn hB.eigenvalues₀ : Multiset ℝ) =
        (projectedAdjReduced G).charpoly.roots := by
      have hs := hB.sort_roots_charpoly_eq_eigenvalues₀
      simp only [RCLike.re_to_real, Multiset.map_id'] at hs
      have h2' := congrArg (fun l : List ℝ ↦ (l : Multiset ℝ)) hs
      rw [Multiset.sort_eq] at h2'
      exact h2'.symm
    rw [h1, hroots, ← h2]
    rfl
  have hget := congrArg (fun l : List ℝ ↦ l[j.1 + 1]?) (hperm.eq_of_pairwise' hp₁ hp₂)
  have hj1 : j.1 + 1 < Fintype.card V := by have := j.2; omega
  have hj2 : j.1 < Fintype.card (Fin (Fintype.card V - 1)) := by rw [Fintype.card_fin]; exact j.2
  simp only [L₁, L₂, List.getElem?_cons_succ, List.getElem?_ofFn, hj1, hj2, ↓reduceDIte,
    Option.some.injEq] at hget
  exact hget.symm

private lemma secondEigenvalue_pos_of_two_dim_pos_quad {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (e₁ e₂ : V → ℝ) (hli : LinearIndependent ℝ ![e₁, e₂])
    (hpos : ∀ a b : ℝ, a • e₁ + b • e₂ ≠ 0 →
      0 < (a • e₁ + b • e₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (a • e₁ + b • e₂))) :
    0 < secondEigenvalue G hV := by
  let W : Submodule ℝ (V → ℝ) := Submodule.span ℝ (Set.range ![e₁, e₂])
  have hW : Module.finrank ℝ W = 2 := by
    dsimp only [W]; rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW_pos : ∀ w ∈ W, w ≠ 0 → 0 < w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := fun w hw hw0 ↦ by
    have hrange : Set.range ![e₁, e₂] = ({e₁, e₂} : Set (V → ℝ)) := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hw' : w ∈ Submodule.span ℝ ({e₁, e₂} : Set (V → ℝ)) := by
      dsimp only [W] at hw; rwa [← hrange]
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw'
    exact hpos a b hw0
  let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hW' : Module.finrank ℝ (W.map e.symm.toLinearMap) = 1 + 1 := by
    rw [LinearEquiv.finrank_map_eq, hW]
  obtain ⟨u, huW, hu1, hule⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue
    finrank_euclideanSpace ⟨1, hV⟩ (W.map e.symm.toLinearMap) hW'
  obtain ⟨w, hwW, hwu⟩ := Submodule.mem_map.mp huW
  have hwu' : w = u.ofLp := (e.apply_symm_apply w).symm.trans (congrArg e hwu)
  have hu0 : u.ofLp ≠ 0 := fun h0 ↦ by
    have hu0' : u = 0 := WithLp.ofLp_injective 2 h0
    rw [hu0', norm_zero] at hu1
    norm_num at hu1
  have hden : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu1, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simpa only [Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct] using hsq
  have hray : u.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ u.ofLp) =
      RCLike.re ⟪(G.adjMatrix ℝ).toEuclideanLin u, u⟫_ℝ := by
    rw [← Matrix.rayleighQuotient_eq_inner_of_norm_eq_one (G.adjMatrix ℝ) hu1,
      Matrix.rayleighQuotient_def, hden, div_one, RCLike.re_to_real]
  have hlt : 0 < u.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ u.ofLp) := hW_pos u.ofLp (hwu' ▸ hwW) hu0
  have hle : RCLike.re ⟪(G.adjMatrix ℝ).toEuclideanLin u, u⟫_ℝ ≤ secondEigenvalue G hV := by
    simpa only [secondEigenvalue_def, G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
      using hule
  linarith

private lemma single_dotProduct_adjMatrix_mulVec_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (Pi.single x (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (Pi.single y (1 : ℝ))) = G.adjMatrix ℝ x y := by
  have hmul : G.adjMatrix ℝ *ᵥ (Pi.single y (1 : ℝ)) = fun i ↦ G.adjMatrix ℝ i y := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul, dotProduct]
  exact (Finset.sum_eq_single x (fun _ _ hix ↦ by simp [hix])
    (fun h ↦ absurd (Finset.mem_univ x) h)).trans (by simp)

/-- Every regular graph on at least `2` vertices that is not complete multipartite has strictly
positive second eigenvalue `0 < secondEigenvalue G hV`. -/
theorem secondEigenvalue_pos_of_isRegular_of_not_isCompleteMultipartite
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hncmp : ¬ G.IsCompleteMultipartite) :
    0 < secondEigenvalue G hV := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exfalso; apply hncmp
    have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; intro huv
      have hpos := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      rw [G.card_neighborFinset_eq_degree, hreg u] at hpos
      exact Nat.lt_irrefl 0 hpos
    exact hbot ▸ IsCompleteMultipartite.bot
  · by_cases hconn : G.Connected
    · obtain ⟨v, w₁, w₂, hpat⟩ := G.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hncmp
      have hdegv : 0 < (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree, hreg v]; exact hr
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hdegv
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have huv_ne : u ≠ v := (G.ne_of_adj hvu).symm
      have huw₁_ne : u ≠ w₁ := fun h ↦ hpat.not_adj_fst (h ▸ hvu)
      let e₁ : V → ℝ := (2 : ℝ) • Pi.single v 1 + Pi.single u 1
      let e₂ : V → ℝ := Pi.single w₁ 1 + Pi.single w₂ 1
      have he₁_v : e₁ v = 2 := by simp [e₁, huv_ne.symm]
      have he₁_w₁ : e₁ w₁ = 0 := by simp [e₁, hpat.ne_fst.symm, huw₁_ne.symm]
      have he₂_v : e₂ v = 0 := by simp [e₂, hpat.ne_fst, hpat.ne_snd]
      have he₂_w₁ : e₂ w₁ = 1 := by simp [e₂, hpat.fst_ne_snd.symm]
      have hli : LinearIndependent ℝ ![e₁, e₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc0 := congrFun hc v
        have hc1 := congrFun hc w₁
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, Pi.zero_apply, he₁_v, he₁_w₁, he₂_v, he₂_w₁, mul_zero,
          add_zero, zero_add, mul_one] at hc0 hc1
        fin_cases i
        · dsimp; linarith
        · exact hc1
      refine secondEigenvalue_pos_of_two_dim_pos_quad hV e₁ e₂ hli fun a b hab0 ↦ ?_
      have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hab; push Not at hab; apply hab0; simp [hab.1, hab.2]
      let A := G.adjMatrix ℝ
      have hsym : ∀ x y : V → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := fun x y ↦ by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_adjMatrix (α := ℝ)).eq,
          dotProduct_comm]
      have h11 : e₁ ⬝ᵥ (A *ᵥ e₁) = 4 := by
        simp only [e₁, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul,
          single_dotProduct_adjMatrix_mulVec_single, A, adjMatrix_apply,
          G.loopless.irrefl, ↓reduceIte, hvu, hvu.symm]
        norm_num
      have h22 : e₂ ⬝ᵥ (A *ᵥ e₂) = 2 := by
        simp only [e₂, add_dotProduct, dotProduct_add, Matrix.mulVec_add,
          single_dotProduct_adjMatrix_mulVec_single, A, adjMatrix_apply,
          G.loopless.irrefl, ↓reduceIte, hpat.adj, hpat.adj.symm]
        norm_num
      let s : ℝ := G.adjMatrix ℝ u w₁ + G.adjMatrix ℝ u w₂
      have h12 : e₁ ⬝ᵥ (A *ᵥ e₂) = s := by
        simp only [e₁, e₂, add_dotProduct, dotProduct_add, smul_dotProduct, Matrix.mulVec_add,
          smul_eq_mul, single_dotProduct_adjMatrix_mulVec_single, A, adjMatrix_apply,
          hpat.not_adj_fst, hpat.not_adj_snd, ↓reduceIte]
        simp [s, adjMatrix_apply]
      have hs_range : 0 ≤ s ∧ s ≤ 2 := by
        have hle1 : ∀ x y : V, 0 ≤ G.adjMatrix ℝ x y ∧ G.adjMatrix ℝ x y ≤ 1 := fun x y ↦ by
          simp only [adjMatrix_apply]; split_ifs <;> norm_num
        exact ⟨add_nonneg (hle1 u w₁).1 (hle1 u w₂).1,
          by linarith [(hle1 u w₁).2, (hle1 u w₂).2]⟩
      have hexp : (a • e₁ + b • e₂) ⬝ᵥ (A *ᵥ (a • e₁ + b • e₂)) =
          4 * a ^ 2 + 2 * s * a * b + 2 * b ^ 2 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_dotProduct,
          dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          hsym e₂ e₁, h11, h22, h12]
        simp only [smul_eq_mul]; ring
      rw [hexp, show 4 * a ^ 2 + 2 * s * a * b + 2 * b ^ 2 =
          (2 * a + (s / 2) * b) ^ 2 + (2 - s ^ 2 / 4) * b ^ 2 by ring]
      have hs2 : 1 ≤ 2 - s ^ 2 / 4 := by nlinarith [hs_range.1, hs_range.2]
      by_cases hb : b = 0
      · have ha : a ≠ 0 := hab_ne.resolve_right (not_not.mpr hb)
        subst hb
        have hpos_a : 0 < (2 * a) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero ha)
        nlinarith
      · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
        nlinarith [sq_nonneg (2 * a + (s / 2) * b)]
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hnot_pre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
      simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
      obtain ⟨u₀, v₀, hnot_reach⟩ := hnot_pre
      let c₁ : V → ℝ := fun x ↦ if G.Reachable u₀ x then 1 else 0
      let c₂ : V → ℝ := fun x ↦ if G.Reachable v₀ x then 1 else 0
      have hc₁_u₀ : c₁ u₀ = 1 := by simp [c₁]
      have hc₁_v₀ : c₁ v₀ = 0 := by simp [c₁, hnot_reach]
      have hc₂_v₀ : c₂ v₀ = 1 := by simp [c₂]
      have hc₂_u₀ : c₂ u₀ = 0 := by
        have hn : ¬ G.Reachable v₀ u₀ := fun h ↦ hnot_reach h.symm
        simp [c₂, hn]
      have heig_reach : ∀ z : V,
          G.adjMatrix ℝ *ᵥ (fun x ↦ if G.Reachable z x then (1 : ℝ) else 0) =
            (r : ℝ) • (fun x ↦ if G.Reachable z x then (1 : ℝ) else 0) := fun z ↦ by
        ext x
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hzx : G.Reachable z x
        · simp only [hzx, ↓reduceIte, mul_one]
          have hsum : (∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) *
              if G.Reachable z y then 1 else 0) =
              ∑ y : V, if G.Adj x y then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hxy : G.Adj x y
            · simp [hxy, hzx.trans hxy.reachable]
            · simp [hxy]
          have hfilt : (Finset.univ.filter (G.Adj x)) = G.neighborFinset x := by
            ext y; simp [SimpleGraph.mem_neighborFinset]
          rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt,
            G.card_neighborFinset_eq_degree, hreg x]
        · simp only [hzx, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hxy : G.Adj x y
          · have hnzy : ¬ G.Reachable z y := fun hzy ↦ hzx (hzy.trans hxy.symm.reachable)
            simp [hxy, hnzy]
          · simp [hxy]
      have hli : LinearIndependent ℝ ![c₁, c₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hcu := congrFun hc u₀
        have hcv := congrFun hc v₀
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, Pi.zero_apply, hc₁_u₀, hc₁_v₀, hc₂_u₀, hc₂_v₀, mul_one,
          mul_zero, add_zero, zero_add] at hcu hcv
        fin_cases i <;> assumption
      refine secondEigenvalue_pos_of_two_dim_pos_quad hV c₁ c₂ hli fun a b hab0 ↦ ?_
      have hAw : G.adjMatrix ℝ *ᵥ (a • c₁ + b • c₂) = (r : ℝ) • (a • c₁ + b • c₂) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heig_reach u₀,
          heig_reach v₀, smul_add, smul_comm (r : ℝ) a c₁, smul_comm (r : ℝ) b c₂]
      rw [hAw, dotProduct_smul, smul_eq_mul]
      have hdot_pos : 0 < (a • c₁ + b • c₂) ⬝ᵥ (a • c₁ + b • c₂) := by
        simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff).mpr hab0
      exact mul_pos (Nat.cast_pos.mpr hr) hdot_pos

end RegularGraphs

end

end Papers.arxiv_2211_12582

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Papers.arxiv_2210_16759.FiniteDimDecomposition
public import TauCeti.Analysis.InnerProductSpace.NormalOperator
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Spectral Formula for Normal Pseudo-Unitary Operators

Eigenvalues and eigenspaces of the $2m \times 2m$ scalar block matrix $S(m, a, \delta)$
(`\label{l2}`), full spectral decomposition and explicit eigenvectors of normal pseudo-unitary
operators on $H \oplus_2 \mathbb{C}^n$ (`\label{f}`), strict separation of block eigenvalues
across distinct active blocks and signs (`main.tex` line 779), and the remainder eigenvector
criterion on $(\mathrm{ran}\,C)^\perp \oplus K'^\perp$ (`\label{R1}`) for `arXiv:2210.16759v1`.

## Main declarations
* `blockScaleMatrix`, `blockScalePlusVec`, `blockScaleMinusVec`,
  `hasEigenvalue_blockScaleMatrix_iff`, `spectrum_blockScaleMatrix_toEuclideanCLM`,
  `eigenspace_blockScaleMatrix_add_eq_span`, `eigenspace_blockScaleMatrix_sub_eq_span`
* `IsPseudoUnitary.eigenbasisFinDimEigSpaceK`, `IsPseudoUnitary.eigenvalFinDimEigSpaceK`,
  `IsPseudoUnitary.blockEigenvectorPlus`, `IsPseudoUnitary.blockEigenvectorMinus`,
  `IsPseudoUnitary.spectrum_restrict_finDimBlockSubmodule`, `IsPseudoUnitary.spectrum_eq_union`
* `IsPseudoUnitary.block_eigenvalue_ne_of_ne`, `IsPseudoUnitary.block_eigenvalue_plus_ne_minus`
* `IsPseudoUnitary.apply_toLp_eq_smul_iff_of_mem_orthogonal_rem`,
  `IsPseudoUnitary.hasEigenvector_toLp_iff_of_mem_orthogonal_rem`

## Source correspondence
* Lemma `\label{l2}` (`main.tex` lines 694–732): `blockScaleMatrix`, `blockScalePlusVec`,
  `blockScaleMinusVec`, `hasEigenvalue_blockScaleMatrix_iff`,
  `spectrum_blockScaleMatrix_toEuclideanCLM`, `eigenspace_blockScaleMatrix_add_eq_span`,
  `eigenspace_blockScaleMatrix_sub_eq_span`.
* Proposition `\label{f}` & eigenvalue separation (`main.tex` lines 734–779):
  `IsPseudoUnitary.eigenbasisFinDimEigSpaceK`, `IsPseudoUnitary.eigenvalFinDimEigSpaceK`,
  `IsPseudoUnitary.blockEigenvectorPlus`, `IsPseudoUnitary.blockEigenvectorMinus`,
  `IsPseudoUnitary.apply_blockEigenvectorPlus`, `IsPseudoUnitary.apply_blockEigenvectorMinus`,
  `IsPseudoUnitary.spectrum_restrict_finDimBlockSubmodule`, `IsPseudoUnitary.spectrum_eq_union`,
  `IsPseudoUnitary.block_eigenvalue_ne_of_ne`, `IsPseudoUnitary.block_eigenvalue_plus_ne_minus`.
* Remark `\label{R1}` (`main.tex` lines 781–789):
  `IsPseudoUnitary.apply_toLp_eq_smul_iff_of_mem_orthogonal_rem`,
  `IsPseudoUnitary.hasEigenvector_toLp_iff_of_mem_orthogonal_rem`.

## Formalization notes
None.
-/

public section

open ContinuousLinearMap Submodule
open scoped InnerProductSpace InnerProduct Matrix

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

/-! ### 1. Eigenvalues and eigenspaces of $S_i = \begin{pmatrix} a I & I \\ \delta^2 I & a I
\end{pmatrix}$ (`\label{l2}`) -/
section BlockScaleMatrix

/-- The $2m \times 2m$ scalar block matrix $S(m, a, \delta) =
\begin{pmatrix} a I_m & I_m \\ \delta^2 I_m & a I_m \end{pmatrix}$ (`\label{l2}`). -/
def blockScaleMatrix (m : ℕ) (a δ : ℝ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks ((a : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) 1
    (((δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    ((a : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))

lemma blockScaleMatrix_def (m : ℕ) (a δ : ℝ) :
    blockScaleMatrix m a δ = Matrix.fromBlocks ((a : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) 1
      (((δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((a : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by rfl

/-- Generator $\Delta^+_{j}$ of the $(a + \delta)$-eigenspace of `blockScaleMatrix`
(`\label{l2}`). -/
def blockScalePlusVec {m : ℕ} (δ : ℝ) (j : Fin m) : EuclideanSpace ℂ (Fin m ⊕ Fin m) :=
  ((δ⁻¹ : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl j) (1 : ℂ) +
    EuclideanSpace.single (Sum.inr j) (1 : ℂ)

lemma blockScalePlusVec_def {m : ℕ} (δ : ℝ) (j : Fin m) :
    blockScalePlusVec δ j = ((δ⁻¹ : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl j) (1 : ℂ) +
      EuclideanSpace.single (Sum.inr j) (1 : ℂ) := by rfl

/-- Generator $\Delta^-_{j}$ of the $(a - \delta)$-eigenspace of `blockScaleMatrix`
(`\label{l2}`). -/
def blockScaleMinusVec {m : ℕ} (δ : ℝ) (j : Fin m) : EuclideanSpace ℂ (Fin m ⊕ Fin m) :=
  (-((δ⁻¹ : ℝ) : ℂ)) • EuclideanSpace.single (Sum.inl j) (1 : ℂ) +
    EuclideanSpace.single (Sum.inr j) (1 : ℂ)

lemma blockScaleMinusVec_def {m : ℕ} (δ : ℝ) (j : Fin m) :
    blockScaleMinusVec δ j = (-((δ⁻¹ : ℝ) : ℂ)) • EuclideanSpace.single (Sum.inl j) (1 : ℂ) +
      EuclideanSpace.single (Sum.inr j) (1 : ℂ) := by rfl

@[simp, grind =]
lemma blockScalePlusVec_apply_inl {m : ℕ} (δ : ℝ) (j p : Fin m) :
    blockScalePlusVec δ j (Sum.inl p) = if p = j then ((δ⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [blockScalePlusVec_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
lemma blockScalePlusVec_apply_inr {m : ℕ} (δ : ℝ) (j p : Fin m) :
    blockScalePlusVec δ j (Sum.inr p) = if p = j then 1 else 0 := by
  simp [blockScalePlusVec_def, PiLp.single_apply]

@[simp, grind =]
lemma blockScaleMinusVec_apply_inl {m : ℕ} (δ : ℝ) (j p : Fin m) :
    blockScaleMinusVec δ j (Sum.inl p) = if p = j then -((δ⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [blockScaleMinusVec_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =]
lemma blockScaleMinusVec_apply_inr {m : ℕ} (δ : ℝ) (j p : Fin m) :
    blockScaleMinusVec δ j (Sum.inr p) = if p = j then 1 else 0 := by
  simp [blockScaleMinusVec_def, PiLp.single_apply]

private lemma toEuclideanLin_blockScaleMatrix_inl {m : ℕ} (a δ : ℝ)
    (v : EuclideanSpace ℂ (Fin m ⊕ Fin m)) (j : Fin m) :
    (Matrix.toEuclideanLin (blockScaleMatrix m a δ) v) (Sum.inl j) =
      (a : ℂ) * v (Sum.inl j) + v (Sum.inr j) := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sum_type,
    Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp [blockScaleMatrix_def]
  · intro p _ hpj; simp [blockScaleMatrix_def, Ne.symm hpj]
  · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro p _ hpj; simp [blockScaleMatrix_def, Ne.symm hpj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma toEuclideanLin_blockScaleMatrix_inr {m : ℕ} (a δ : ℝ)
    (v : EuclideanSpace ℂ (Fin m ⊕ Fin m)) (j : Fin m) :
    (Matrix.toEuclideanLin (blockScaleMatrix m a δ) v) (Sum.inr j) =
      ((δ ^ 2 : ℝ) : ℂ) * v (Sum.inl j) + (a : ℂ) * v (Sum.inr j) := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sum_type,
    Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp [blockScaleMatrix_def]
  · intro p _ hpj; simp [blockScaleMatrix_def, Ne.symm hpj]
  · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro p _ hpj; simp [blockScaleMatrix_def, Ne.symm hpj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Coordinate characterization of `eigenspace (toEuclideanLin (blockScaleMatrix m a δ)) μ`
(`main.tex` lines 721–728). -/
lemma mem_eigenspace_blockScaleMatrix_iff {m : ℕ} {a δ : ℝ} {μ : ℂ}
    {v : EuclideanSpace ℂ (Fin m ⊕ Fin m)} :
    v ∈ Module.End.eigenspace (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) μ ↔
      ∀ j : Fin m, (a : ℂ) * v (Sum.inl j) + v (Sum.inr j) = μ * v (Sum.inl j) ∧
        ((δ ^ 2 : ℝ) : ℂ) * v (Sum.inl j) + (a : ℂ) * v (Sum.inr j) = μ * v (Sum.inr j) := by
  rw [Module.End.mem_eigenspace_iff]
  refine ⟨fun hv j ↦ ?_, fun hall ↦ ?_⟩
  · have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin m ⊕ Fin m) ↦ w (Sum.inl j)) hv
    have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin m ⊕ Fin m) ↦ w (Sum.inr j)) hv
    rw [toEuclideanLin_blockScaleMatrix_inl, PiLp.smul_apply, smul_eq_mul] at h1
    rw [toEuclideanLin_blockScaleMatrix_inr, PiLp.smul_apply, smul_eq_mul] at h2
    exact ⟨h1, h2⟩
  · ext x; rcases x with j | j
    · rw [toEuclideanLin_blockScaleMatrix_inl, PiLp.smul_apply, smul_eq_mul]; exact (hall j).1
    · rw [toEuclideanLin_blockScaleMatrix_inr, PiLp.smul_apply, smul_eq_mul]; exact (hall j).2

/-- Each `blockScalePlusVec δ j` lies in the `(a + δ)`-eigenspace (`\label{l2}`). -/
theorem blockScalePlusVec_mem_eigenspace {m : ℕ} (a : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (j : Fin m) :
    blockScalePlusVec δ j ∈ Module.End.eigenspace
      (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) ((a + δ : ℝ) : ℂ) := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  rw [mem_eigenspace_blockScaleMatrix_iff]; intro p
  rw [blockScalePlusVec_apply_inl, blockScalePlusVec_apply_inr]
  split_ifs with hpj <;> refine ⟨?_, ?_⟩ <;> push_cast <;> field_simp [hδc] <;> ring

/-- Each `blockScaleMinusVec δ j` lies in the `(a - δ)`-eigenspace (`\label{l2}`). -/
theorem blockScaleMinusVec_mem_eigenspace {m : ℕ} (a : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (j : Fin m) :
    blockScaleMinusVec δ j ∈ Module.End.eigenspace
      (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) ((a - δ : ℝ) : ℂ) := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  rw [mem_eigenspace_blockScaleMatrix_iff]; intro p
  rw [blockScaleMinusVec_apply_inl, blockScaleMinusVec_apply_inr]
  split_ifs with hpj <;> refine ⟨?_, ?_⟩ <;> push_cast <;> field_simp [hδc] <;> ring

/-- **Eigenvalues of `blockScaleMatrix`** (`\label{l2}`): for $m > 0$ and $\delta > 0$, the
eigenvalues of $S(m, a, \delta)$ are precisely $a + \delta$ and $a - \delta$. -/
theorem hasEigenvalue_blockScaleMatrix_iff {m : ℕ} (hm : 0 < m) (a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {μ : ℂ} :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) μ ↔
      μ = ((a + δ : ℝ) : ℂ) ∨ μ = ((a - δ : ℝ) : ℂ) := by
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hall := mem_eigenspace_blockScaleMatrix_iff.mp hv_mem
    by_contra hnot; push Not at hnot; refine hv_ne ?_
    have hinl_zero : ∀ j : Fin m, v (Sum.inl j) = 0 := fun j ↦ by
      obtain ⟨h1, h2⟩ := hall j
      have h_inr : v (Sum.inr j) = (μ - (a : ℂ)) * v (Sum.inl j) := by linear_combination h1
      rw [h_inr] at h2
      have hfac : ((μ - ((a + δ : ℝ) : ℂ)) * (μ - ((a - δ : ℝ) : ℂ))) * v (Sum.inl j) = 0 := by
        push_cast at h2 ⊢; linear_combination -h2
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr hnot.1) (sub_ne_zero.mpr hnot.2))
    ext x; rcases x with j | j <;> simp only [PiLp.zero_apply]
    · exact hinl_zero j
    · have h1 := (hall j).1; rw [hinl_zero j, mul_zero, mul_zero, zero_add] at h1; exact h1
  · let j₀ : Fin m := ⟨0, hm⟩
    rcases hμ with rfl | rfl
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨blockScalePlusVec_mem_eigenspace a hδ.ne' j₀, fun h0 ↦ ?_⟩
      have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin m ⊕ Fin m) ↦ w (Sum.inr j₀)) h0
      simp at h1
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨blockScaleMinusVec_mem_eigenspace a hδ.ne' j₀, fun h0 ↦ ?_⟩
      have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin m ⊕ Fin m) ↦ w (Sum.inr j₀)) h0
      simp at h1

/-- **Spectrum of `blockScaleMatrix`** (`\label{l2}`): $\sigma(S_i) = \{a + \delta, a - \delta\}$.
-/
theorem spectrum_blockScaleMatrix_toEuclideanCLM {m : ℕ} (hm : 0 < m) (a : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockScaleMatrix m a δ)) =
      {((a + δ : ℝ) : ℂ), ((a - δ : ℝ) : ℂ)} := by
  ext μ; rw [ContinuousLinearMap.spectrum_eq]
  change μ ∈ spectrum ℂ (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) ↔ _
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, hasEigenvalue_blockScaleMatrix_iff hm a hδ,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **$(a + \delta)$-eigenspace of `blockScaleMatrix`** (`\label{l2}`): spanned by
`{blockScalePlusVec δ j | j : Fin m}`. -/
theorem eigenspace_blockScaleMatrix_add_eq_span {m : ℕ} (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Module.End.eigenspace (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) ((a + δ : ℝ) : ℂ) =
      Submodule.span ℂ (Set.range (blockScalePlusVec (m := m) δ)) := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hall := mem_eigenspace_blockScaleMatrix_iff.mp hv
    have hv_eq : v = ∑ j : Fin m, v (Sum.inr j) • blockScalePlusVec δ j := by
      ext x; rcases x with p | p
      · have hp : v (Sum.inl p) = v (Sum.inr p) * (δ : ℂ)⁻¹ := by
          have h1 := (hall p).1
          have hrel : (δ : ℂ) * v (Sum.inl p) = v (Sum.inr p) := by
            push_cast at h1; linear_combination -h1
          rw [← hrel]; field_simp [hδc]
        simp [Finset.sum_apply, blockScalePlusVec_apply_inl, hp]
      · simp [Finset.sum_apply, blockScalePlusVec_apply_inr]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; exact blockScalePlusVec_mem_eigenspace a hδ.ne' j

/-- **$(a - \delta)$-eigenspace of `blockScaleMatrix`** (`\label{l2}`): spanned by
`{blockScaleMinusVec δ j | j : Fin m}`. -/
theorem eigenspace_blockScaleMatrix_sub_eq_span {m : ℕ} (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Module.End.eigenspace (Matrix.toEuclideanLin (blockScaleMatrix m a δ)) ((a - δ : ℝ) : ℂ) =
      Submodule.span ℂ (Set.range (blockScaleMinusVec (m := m) δ)) := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hall := mem_eigenspace_blockScaleMatrix_iff.mp hv
    have hv_eq : v = ∑ j : Fin m, v (Sum.inr j) • blockScaleMinusVec δ j := by
      ext x; rcases x with p | p
      · have hp : v (Sum.inl p) = -(v (Sum.inr p) * (δ : ℂ)⁻¹) := by
          have h1 := (hall p).1
          have hrel : v (Sum.inr p) = -(δ : ℂ) * v (Sum.inl p) := by
            push_cast at h1; linear_combination h1
          rw [hrel]; field_simp [hδc]
        simp [Finset.sum_apply, blockScaleMinusVec_apply_inl, hp]
      · simp [Finset.sum_apply, blockScaleMinusVec_apply_inr]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; exact blockScaleMinusVec_mem_eigenspace a hδ.ne' j

end BlockScaleMatrix

/-! ### 2. Spectrum of an operator reducing an orthogonal direct sum -/
section OrthogonalDirectSumSpectrum

private lemma isUnit_restrict_sup_iff_of_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : L[E, E]} {U V W : Submodule ℂ E}
    [CompleteSpace U] [CompleteSpace V] [CompleteSpace W]
    (hUV : U ⟂ V) (hW_eq : U ⊔ V = W)
    (hU : ∀ x ∈ U, A x ∈ U) (hV : ∀ x ∈ V, A x ∈ V) (hW : ∀ x ∈ W, A x ∈ W) :
    IsUnit (A.restrict hW) ↔ IsUnit (A.restrict hU) ∧ IsUnit (A.restrict hV) := by
  have hdisj : U ⊓ V = ⊥ := hUV.disjoint.eq_bot
  have hsplit : ∀ w ∈ W, ∃ u ∈ U, ∃ v ∈ V, w = u + v := by
    intro w hw; rw [← hW_eq] at hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  simp only [ContinuousLinearMap.isUnit_iff_bijective, Function.Bijective]
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩,
      ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩⟩,
    fun ⟨⟨hinjU, hsurjU⟩, ⟨hinjV, hsurjV⟩⟩ ↦ ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩⟩
  · have hUw : U ≤ W := hW_eq ▸ le_sup_left
    have hxy_val : A x.1 = A y.1 := congrArg Subtype.val hxy
    have hxy_W : (A.restrict hW) ⟨x.1, hUw x.2⟩ = (A.restrict hW) ⟨y.1, hUw y.2⟩ :=
      Subtype.ext hxy_val
    have hsub := congrArg Subtype.val (hinj hxy_W)
    exact Subtype.ext hsub
  · have hUw : U ≤ W := hW_eq ▸ le_sup_left
    obtain ⟨w, hw⟩ := hsurj ⟨y.1, hUw y.2⟩
    obtain ⟨u, hu, v, hv, hw_eq⟩ := hsplit w.1 w.2
    have hAv : A v ∈ U ⊓ V := ⟨by
      have hsum : A u + A v = y.1 := by simpa [hw_eq, map_add] using congrArg Subtype.val hw
      have heq : A v = y.1 - A u := eq_sub_iff_add_eq'.mpr hsum
      rw [heq]; exact U.sub_mem y.2 (hU u hu), hV v hv⟩
    rw [hdisj, Submodule.mem_bot] at hAv
    exact ⟨⟨u, hu⟩, Subtype.ext (by simpa [hw_eq, map_add, hAv] using congrArg Subtype.val hw)⟩
  · have hVw : V ≤ W := hW_eq ▸ le_sup_right
    have hxy_val : A x.1 = A y.1 := congrArg Subtype.val hxy
    have hxy_W : (A.restrict hW) ⟨x.1, hVw x.2⟩ = (A.restrict hW) ⟨y.1, hVw y.2⟩ :=
      Subtype.ext hxy_val
    have hsub := congrArg Subtype.val (hinj hxy_W)
    exact Subtype.ext hsub
  · have hVw : V ≤ W := hW_eq ▸ le_sup_right
    obtain ⟨w, hw⟩ := hsurj ⟨y.1, hVw y.2⟩
    obtain ⟨u, hu, v, hv, hw_eq⟩ := hsplit w.1 w.2
    have hAu : A u ∈ U ⊓ V := ⟨hU u hu, by
      have hsum : A u + A v = y.1 := by simpa [hw_eq, map_add] using congrArg Subtype.val hw
      have heq : A u = y.1 - A v := eq_sub_iff_add_eq.mpr hsum
      rw [heq]; exact V.sub_mem y.2 (hV v hv)⟩
    rw [hdisj, Submodule.mem_bot] at hAu
    exact ⟨⟨v, hv⟩, Subtype.ext (by simpa [hw_eq, map_add, hAu] using congrArg Subtype.val hw)⟩
  · have hsub : A (x.1 - y.1) = 0 := by
      rw [map_sub, show A x.1 = A y.1 from congrArg Subtype.val hxy, sub_self]
    obtain ⟨u, hu, v, hv, hxy_eq⟩ := hsplit (x.1 - y.1) (W.sub_mem x.2 y.2)
    have hAu : A u ∈ U ⊓ V := ⟨hU u hu, by
      have h0 : A u + A v = 0 := by simpa [hxy_eq, map_add] using hsub
      rw [eq_neg_of_add_eq_zero_left h0]; exact V.neg_mem (hV v hv)⟩
    rw [hdisj, Submodule.mem_bot] at hAu
    have hu0 : u = 0 := congrArg Subtype.val
      (hinjU (a₁ := ⟨u, hu⟩) (a₂ := 0) (Subtype.ext (by simpa using hAu)))
    have hAv : A v = 0 := by simpa [hxy_eq, hu0, map_add] using hsub
    have hv0 : v = 0 := congrArg Subtype.val
      (hinjV (a₁ := ⟨v, hv⟩) (a₂ := 0) (Subtype.ext (by simpa using hAv)))
    exact Subtype.ext (sub_eq_zero.mp (by rw [hxy_eq, hu0, hv0, add_zero]))
  · obtain ⟨u, hu, v, hv, hz_eq⟩ := hsplit z.1 z.2
    obtain ⟨u₀, hu₀⟩ := hsurjU ⟨u, hu⟩
    obtain ⟨v₀, hv₀⟩ := hsurjV ⟨v, hv⟩
    have hUw : U ≤ W := hW_eq ▸ le_sup_left
    have hVw : V ≤ W := hW_eq ▸ le_sup_right
    refine ⟨⟨u₀.1 + v₀.1, W.add_mem (hUw u₀.2) (hVw v₀.2)⟩, Subtype.ext ?_⟩
    change A (u₀.1 + v₀.1) = z.1
    rw [map_add, hz_eq]
    exact congrArg₂ (· + ·) (congrArg Subtype.val hu₀) (congrArg Subtype.val hv₀)

private lemma spectrum_restrict_sup_eq_union_of_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : L[E, E]} {U V W : Submodule ℂ E}
    [CompleteSpace U] [CompleteSpace V] [CompleteSpace W]
    (hUV : U ⟂ V) (hW_eq : U ⊔ V = W)
    (hU : ∀ x ∈ U, A x ∈ U) (hV : ∀ x ∈ V, A x ∈ V) (hW : ∀ x ∈ W, A x ∈ W) :
    spectrum ℂ (A.restrict hW) = spectrum ℂ (A.restrict hU) ∪ spectrum ℂ (A.restrict hV) := by
  ext μ
  simp only [spectrum.mem_iff, Set.mem_union, ← not_and_or]
  refine not_congr ?_
  have hμU : ∀ x ∈ U, (algebraMap ℂ L[E, E] μ - A) x ∈ U :=
    fun x hx ↦ U.sub_mem (U.smul_mem μ hx) (hU x hx)
  have hμV : ∀ x ∈ V, (algebraMap ℂ L[E, E] μ - A) x ∈ V :=
    fun x hx ↦ V.sub_mem (V.smul_mem μ hx) (hV x hx)
  have hμW : ∀ x ∈ W, (algebraMap ℂ L[E, E] μ - A) x ∈ W :=
    fun x hx ↦ W.sub_mem (W.smul_mem μ hx) (hW x hx)
  have hresU : (algebraMap ℂ L[E, E] μ - A).restrict hμU =
      algebraMap ℂ L[U, U] μ - A.restrict hU := by ext; rfl
  have hresV : (algebraMap ℂ L[E, E] μ - A).restrict hμV =
      algebraMap ℂ L[V, V] μ - A.restrict hV := by ext; rfl
  have hresW : (algebraMap ℂ L[E, E] μ - A).restrict hμW =
      algebraMap ℂ L[W, W] μ - A.restrict hW := by ext; rfl
  rw [← hresW, ← hresU, ← hresV]
  exact isUnit_restrict_sup_iff_of_ortho hUV hW_eq hμU hμV hμW

private lemma spectrum_eq_restrict_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : L[E, E]) :
    let _ : CompleteSpace (⊤ : Submodule ℂ E) := isClosed_univ.completeSpace_coe
    spectrum ℂ A = spectrum ℂ
      (A.restrict (fun _ (_ : _ ∈ (⊤ : Submodule ℂ E)) ↦ Submodule.mem_top)) := by
  let _ : CompleteSpace (⊤ : Submodule ℂ E) := isClosed_univ.completeSpace_coe
  have htop : ∀ x ∈ (⊤ : Submodule ℂ E), A x ∈ (⊤ : Submodule ℂ E) :=
    fun _ _ ↦ Submodule.mem_top
  ext μ
  simp only [spectrum.mem_iff]
  refine not_congr ?_
  have hμ : ∀ x ∈ (⊤ : Submodule ℂ E), (algebraMap ℂ L[E, E] μ - A) x ∈ (⊤ : Submodule ℂ E) :=
    fun _ _ ↦ Submodule.mem_top
  have hres : (algebraMap ℂ L[E, E] μ - A).restrict hμ =
      algebraMap ℂ L[(⊤ : Submodule ℂ E), (⊤ : Submodule ℂ E)] μ -
        A.restrict htop := by ext; rfl
  rw [← hres, ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)),
      fun y ↦ let ⟨x, hx⟩ := hsurj y.1; ⟨⟨x, trivial⟩, Subtype.ext hx⟩⟩,
    fun ⟨hinj, hsurj⟩ ↦ ⟨fun x y hxy ↦
      congrArg Subtype.val (hinj (a₁ := ⟨x, trivial⟩) (a₂ := ⟨y, trivial⟩) (Subtype.ext hxy)),
      fun y ↦ let ⟨x, hx⟩ := hsurj ⟨y, trivial⟩; ⟨x.1, congrArg Subtype.val hx⟩⟩⟩

private lemma hasEigenvalue_iSup_ortho_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : L[E, E]} {ι : Type*} [Finite ι]
    (W : ι → Submodule ℂ E) (hortho : Pairwise fun i j ↦ W i ⟂ W j)
    (hW : ∀ i, ∀ x ∈ W i, A x ∈ W i) (hWinv : ∀ x ∈ ⨆ i, W i, A x ∈ ⨆ i, W i) {μ : ℂ} :
    Module.End.HasEigenvalue ((A : Module.End ℂ E).restrict hWinv) μ ↔
      ∃ i : ι, Module.End.HasEigenvalue ((A : Module.End ℂ E).restrict (hW i)) μ := by
  classical
  let _ := Fintype.ofFinite ι
  have hexists_sum : ∀ v ∈ ⨆ i, W i, ∃ f : ∀ i, W i, v = ∑ i, (f i : E) := by
    intro v hv_mem
    induction hv_mem using Submodule.iSup_induction' with
    | mem i u hu =>
        refine ⟨fun j ↦ if h : j = i then ⟨u, h ▸ hu⟩ else 0, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
        rcases hx with ⟨fx, rfl⟩; rcases hy with ⟨fy, rfl⟩
        exact ⟨fx + fy, by simp [Finset.sum_add_distrib]⟩
  refine ⟨fun hμ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨⟨v, hv_mem⟩, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    have hvA : A v = μ • v := by
      simpa [Subtype.ext_iff] using Module.End.mem_eigenspace_iff.mp hv_eig
    obtain ⟨f, hf_eq⟩ := hexists_sum v hv_mem
    have hnot_all_zero : ∃ i : ι, f i ≠ 0 := by
      by_contra hall0; push Not at hall0
      apply hv_ne; apply Subtype.ext
      change v = 0; rw [hf_eq]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, ZeroMemClass.coe_zero]
    obtain ⟨i, hfi_ne⟩ := hnot_all_zero
    refine ⟨i, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hfi_ne⟩⟩
    rw [Module.End.mem_eigenspace_iff]; apply Subtype.ext
    change A (f i) = μ • (f i : E)
    have hsum_zero : ∑ j : ι, (A (f j) - μ • (f j : E)) = 0 := by
      rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, ← hf_eq, hvA, sub_self]
    have h_mem : ∀ j : ι, A (f j) - μ • (f j : E) ∈ W j :=
      fun j ↦ (W j).sub_mem (hW j _ (f j).2) ((W j).smul_mem μ (f j).2)
    have hinner : ⟪A (f i) - μ • (f i : E), ∑ j : ι, (A (f j) - μ • (f j : E))⟫_ℂ = 0 := by
      rw [hsum_zero, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at hinner
    · exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
    · intro j _ hji; exact (hortho (Ne.symm hji)).inner_eq (h_mem i) (h_mem j)
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · obtain ⟨⟨w, hw⟩, hw_eig, hw_ne⟩ := hi.exists_hasEigenvector
    have hwA : A w = μ • w := by
      simpa [Subtype.ext_iff] using Module.End.mem_eigenspace_iff.mp hw_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := ⟨w, Submodule.mem_iSup_of_mem i hw⟩) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]; exact Subtype.ext hwA
    · intro h0
      have hw0 : w = 0 := congrArg Subtype.val h0
      exact hw_ne (Subtype.ext hw0)

end OrthogonalDirectSumSpectrum

/-! ### 3. Full spectrum, explicit eigenvectors, and eigenvalue separation (`\label{f}`) -/
section NormalSpectrum

section ReciprocalBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- Reciprocal relation $(a_i + \delta_i)(a_i - \delta_i) = 1$, with
$a_i + \delta_i > 1 > a_i - \delta_i > 0$. -/
theorem finDimEigVal_add_sub_delta_bounds (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) :
    (finDimEigVal T i + finDimDelta T i) * (finDimEigVal T i - finDimDelta T i) = 1 ∧
      1 < finDimEigVal T i + finDimDelta T i ∧
      0 < finDimEigVal T i - finDimDelta T i ∧
      finDimEigVal T i - finDimDelta T i < 1 := by
  have ha := one_lt_finDimEigVal T i
  have hδ := pos_finDimDelta T i
  have hsq := finDimEigVal_sq_eq_one_add_delta_sq T i
  have hprod :
      (finDimEigVal T i + finDimDelta T i) * (finDimEigVal T i - finDimDelta T i) = 1 := by
    nlinarith
  have hgt1 : 1 < finDimEigVal T i + finDimDelta T i := by linarith
  have hpos : 0 < finDimEigVal T i - finDimDelta T i := by nlinarith
  have hlt1 : finDimEigVal T i - finDimDelta T i < 1 := by nlinarith
  exact ⟨hprod, hgt1, hpos, hlt1⟩

end ReciprocalBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

private lemma exists_eigenbasis_polarV_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ (finDimEigSpaceK T i))) ℂ
        (finDimEigSpaceK T i))
      (μ : Fin (Module.finrank ℂ (finDimEigSpaceK T i)) → ℂ),
      ∀ j, ((polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict
        (fun _ hw ↦ hT.polarV_mem_finDimEigSpaceK hN i hw)) (b j) = μ j • b j := by
  let ι := Fin (Module.finrank ℂ (finDimEigSpaceK T i))
  let e := (stdOrthonormalBasis ℂ (finDimEigSpaceK T i)).repr
  let Vₗ := (polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict
    (fun _ hw ↦ hT.polarV_mem_finDimEigSpaceK hN i hw)
  let Vadjₗ := ((polarV T)† : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict
    (fun _ hw ↦ hT.adjoint_polarV_mem_finDimEigSpaceK hN i hw)
  let W : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    e.toLinearEquiv.toLinearMap ∘ₗ Vₗ ∘ₗ e.symm.toLinearEquiv.toLinearMap
  let Wadj : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    e.toLinearEquiv.toLinearMap ∘ₗ Vadjₗ ∘ₗ e.symm.toLinearEquiv.toLinearMap
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  have hadj : LinearMap.adjoint W = Wadj := by
    apply LinearMap.ext; intro x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    simp only [W, Wadj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [e.inner_map_eq_flip, ← e.symm.inner_map_map y, e.symm_apply_apply]
    exact (adjoint_inner_right (polarV T) (e.symm y).1 (e.symm x).1).symm
  have _ : IsStarNormal W := by
    rw [_root_.isStarNormal_iff, commute_iff_eq, LinearMap.star_eq_adjoint, hadj]
    ext x
    have hL : (Wadj * W) x = x := by
      simp only [W, Wadj, _root_.mul_apply_eq_comp, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, e.symm_apply_apply]
      have hsub : Vadjₗ (Vₗ (e.symm x)) = e.symm x := by
        apply Subtype.ext
        change ((polarV T)†) (polarV T (e.symm x).1) = (e.symm x).1
        simpa [_root_.mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint] using
          congr($h1 (e.symm x).1)
      rw [hsub, e.apply_symm_apply]
    have hR : (W * Wadj) x = x := by
      simp only [W, Wadj, _root_.mul_apply_eq_comp, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, e.symm_apply_apply]
      have hsub : Vₗ (Vadjₗ (e.symm x)) = e.symm x := by
        apply Subtype.ext
        change polarV T (((polarV T)†) (e.symm x).1) = (e.symm x).1
        simpa [_root_.mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint] using
          congr($h2 (e.symm x).1)
      rw [hsub, e.apply_symm_apply]
    rw [hR, hL]
  obtain ⟨b₀, μ, hb₀⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal W
    (finrank_euclideanSpace.symm)
  refine ⟨b₀.map e.symm, μ, fun j ↦ ?_⟩
  rw [OrthonormalBasis.map_apply]
  apply e.injective
  rw [map_smul, e.apply_symm_apply]
  simpa only [W, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv] using hb₀ j

/-- Canonical orthonormal eigenbasis $\{z_{i_j}\}$ of $K_i$ for $V|_{K_i}$ (`\label{eq:37}`,
`\label{f}`). -/
def IsPseudoUnitary.eigenbasisFinDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) :
    OrthonormalBasis (Fin (Module.finrank ℂ (finDimEigSpaceK T i))) ℂ (finDimEigSpaceK T i) :=
  (exists_eigenbasis_polarV_finDimEigSpaceK hT hN i).choose

/-- Eigenvalues $\{\lambda_{i_j}\}$ of $V|_{K_i}$ (and hence of $U|_{M_i}$ by `\label{eq:36}`)
associated to `eigenbasisFinDimEigSpaceK` (`\label{f}`). -/
def IsPseudoUnitary.eigenvalFinDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) : ℂ :=
  (exists_eigenbasis_polarV_finDimEigSpaceK hT hN i).choose_spec.choose j

/-- `polarV T` scales each `eigenbasisFinDimEigSpaceK` vector by `eigenvalFinDimEigSpaceK`. -/
@[simp, grind =]
theorem IsPseudoUnitary.polarV_eigenbasisFinDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    polarV T (hT.eigenbasisFinDimEigSpaceK hN i j) =
      hT.eigenvalFinDimEigSpaceK hN i j • (hT.eigenbasisFinDimEigSpaceK hN i j :
        EuclideanSpace ℂ (Fin n)) :=
  congrArg Subtype.val
    ((exists_eigenbasis_polarV_finDimEigSpaceK hT hN i).choose_spec.choose_spec j)

/-- `polarU T` scales `polarC T (z_{i_j})` by the same $\lambda_{i_j}$ (`\label{eq:36}`,
`\label{eq:38}`). -/
theorem IsPseudoUnitary.polarU_polarC_eigenbasisFinDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    polarU T (polarC T (hT.eigenbasisFinDimEigSpaceK hN i j)) =
      hT.eigenvalFinDimEigSpaceK hN i j • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j) := by
  have hUC := (hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).2.2
  rw [hUC _ (hT.eigenbasisFinDimEigSpaceK hN i j).2, hT.polarV_eigenbasisFinDimEigSpaceK hN i j,
    map_smul]

/-- Each $\lambda_{i_j}$ is unimodular: $\|\lambda_{i_j}\| = 1$ (`main.tex` line 779). -/
theorem IsPseudoUnitary.norm_eigenvalFinDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    ‖hT.eigenvalFinDimEigSpaceK hN i j‖ = 1 := by
  set z : EuclideanSpace ℂ (Fin n) := (hT.eigenbasisFinDimEigSpaceK hN i j :
    EuclideanSpace ℂ (Fin n))
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖(hT.eigenbasisFinDimEigSpaceK hN i j : finDimEigSpaceK T i)‖ = 1 :=
      (hT.eigenbasisFinDimEigSpaceK hN i).orthonormal.1 j
    exact (Submodule.norm_coe _).trans h1
  have hVV : (polarV T)† ∘L polarV T = 1 := (Unitary.mem_iff.mp hT.polarV_mem_unitary).1
  have hVz_norm : ‖polarV T z‖ = 1 := by
    have hsq : ‖polarV T z‖ ^ 2 = ‖z‖ ^ 2 := by
      have h0 := congr(RCLike.re ⟪$hVV z, z⟫_ℂ)
      rw [comp_apply, adjoint_inner_left] at h0
      simpa only [one_apply_eq_self, inner_self_eq_norm_sq] using h0
    rw [hz_norm, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (polarV T z)])
  rw [hT.polarV_eigenbasisFinDimEigSpaceK hN i j, norm_smul, hz_norm, mul_one] at hVz_norm
  exact hVz_norm

/-- Explicit eigenvector $\left(\delta_i^{-1} C(z_{i_j}), z_{i_j}\right)$ of $T$ for the
eigenvalue $\lambda_{i_j}(a_i + \delta_i)$ (`\label{f}`). -/
def IsPseudoUnitary.blockEigenvectorPlus
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    Lp₂[H, EuclideanSpace ℂ (Fin n)] :=
  WithLp.toLp 2
    ((((finDimDelta T i)⁻¹ : ℝ) : ℂ) • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j),
      (hT.eigenbasisFinDimEigSpaceK hN i j : EuclideanSpace ℂ (Fin n)))

lemma IsPseudoUnitary.blockEigenvectorPlus_def
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    hT.blockEigenvectorPlus hN i j = WithLp.toLp 2
      ((((finDimDelta T i)⁻¹ : ℝ) : ℂ) • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j),
        (hT.eigenbasisFinDimEigSpaceK hN i j : EuclideanSpace ℂ (Fin n))) := by rfl

/-- Explicit eigenvector $\left(-\delta_i^{-1} C(z_{i_j}), z_{i_j}\right)$ of $T$ for the
eigenvalue $\lambda_{i_j}(a_i - \delta_i)$ (`\label{f}`). -/
def IsPseudoUnitary.blockEigenvectorMinus
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    Lp₂[H, EuclideanSpace ℂ (Fin n)] :=
  WithLp.toLp 2
    ((-(((finDimDelta T i)⁻¹ : ℝ) : ℂ)) • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j),
      (hT.eigenbasisFinDimEigSpaceK hN i j : EuclideanSpace ℂ (Fin n)))

lemma IsPseudoUnitary.blockEigenvectorMinus_def
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    hT.blockEigenvectorMinus hN i j = WithLp.toLp 2
      ((-(((finDimDelta T i)⁻¹ : ℝ) : ℂ)) • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j),
        (hT.eigenbasisFinDimEigSpaceK hN i j : EuclideanSpace ℂ (Fin n))) := by rfl

/-- `blockEigenvectorPlus` is nonzero (`\label{f}`). -/
theorem IsPseudoUnitary.blockEigenvectorPlus_ne_zero
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    hT.blockEigenvectorPlus hN i j ≠ 0 := by
  intro h0
  have hz0 : (hT.eigenbasisFinDimEigSpaceK hN i j : EuclideanSpace ℂ (Fin n)) = 0 := by
    simpa [IsPseudoUnitary.blockEigenvectorPlus_def] using
      congrArg (fun x : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ x.ofLp.2) h0
  have hnorm : ‖(hT.eigenbasisFinDimEigSpaceK hN i j : finDimEigSpaceK T i)‖ = 1 :=
    (hT.eigenbasisFinDimEigSpaceK hN i).orthonormal.1 j
  rw [← Submodule.norm_coe, hz0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `blockEigenvectorMinus` is nonzero (`\label{f}`). -/
theorem IsPseudoUnitary.blockEigenvectorMinus_ne_zero
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    hT.blockEigenvectorMinus hN i j ≠ 0 := by
  intro h0
  have hz0 : (hT.eigenbasisFinDimEigSpaceK hN i j : EuclideanSpace ℂ (Fin n)) = 0 := by
    simpa [IsPseudoUnitary.blockEigenvectorMinus_def] using
      congrArg (fun x : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ x.ofLp.2) h0
  have hnorm : ‖(hT.eigenbasisFinDimEigSpaceK hN i j : finDimEigSpaceK T i)‖ = 1 :=
    (hT.eigenbasisFinDimEigSpaceK hN i).orthonormal.1 j
  rw [← Submodule.norm_coe, hz0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `blockEigenvectorPlus` belongs to `finDimBlockSubmodule T i`. -/
theorem IsPseudoUnitary.blockEigenvectorPlus_mem_finDimBlockSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    hT.blockEigenvectorPlus hN i j ∈ finDimBlockSubmodule T i := by
  rw [IsPseudoUnitary.blockEigenvectorPlus_def, mem_finDimBlockSubmodule_iff]
  refine ⟨(finDimRangeM T i).smul_mem _ ?_, (hT.eigenbasisFinDimEigSpaceK hN i j).2⟩
  rw [finDimRangeM_def]; exact ⟨_, (hT.eigenbasisFinDimEigSpaceK hN i j).2, rfl⟩

/-- `blockEigenvectorMinus` belongs to `finDimBlockSubmodule T i`. -/
theorem IsPseudoUnitary.blockEigenvectorMinus_mem_finDimBlockSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    hT.blockEigenvectorMinus hN i j ∈ finDimBlockSubmodule T i := by
  rw [IsPseudoUnitary.blockEigenvectorMinus_def, mem_finDimBlockSubmodule_iff]
  refine ⟨(finDimRangeM T i).smul_mem _ ?_, (hT.eigenbasisFinDimEigSpaceK hN i j).2⟩
  rw [finDimRangeM_def]; exact ⟨_, (hT.eigenbasisFinDimEigSpaceK hN i j).2, rfl⟩

/-- **Explicit eigenvector equation for $\lambda_{i_j}(a_i + \delta_i)$** (`\label{f}`). -/
theorem IsPseudoUnitary.apply_blockEigenvectorPlus
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    T (hT.blockEigenvectorPlus hN i j) =
      (hT.eigenvalFinDimEigSpaceK hN i j * ((finDimEigVal T i + finDimDelta T i : ℝ) : ℂ)) •
        hT.blockEigenvectorPlus hN i j := by
  have hz := (hT.eigenbasisFinDimEigSpaceK hN i j).2
  have hCz : (((finDimDelta T i)⁻¹ : ℝ) : ℂ) • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j) ∈
      finDimRangeM T i := by rw [finDimRangeM_def]; exact Submodule.smul_mem _ _ ⟨_, hz, rfl⟩
  have hδ : (finDimDelta T i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne'
  rw [IsPseudoUnitary.blockEigenvectorPlus_def, hT.apply_toLp_of_mem_finDimBlock hN hCz hz]
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · simp only [map_smul, hT.polarU_polarC_eigenbasisFinDimEigSpaceK hN i j,
      hT.polarV_eigenbasisFinDimEigSpaceK hN i j, WithLp.ofLp_smul, Prod.smul_fst,
      smul_smul, ← add_smul]
    congr 1; push_cast; field_simp [hδ]
  · simp only [map_smul, hT.polarU_polarC_eigenbasisFinDimEigSpaceK hN i j,
      hT.polarV_eigenbasisFinDimEigSpaceK hN i j,
      hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hz, WithLp.ofLp_smul, Prod.smul_snd,
      smul_smul, ← add_smul]
    congr 1; push_cast; field_simp [hδ]; ring

/-- **Explicit eigenvector equation for $\lambda_{i_j}(a_i - \delta_i)$** (`\label{f}`). -/
theorem IsPseudoUnitary.apply_blockEigenvectorMinus
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T))
    (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))) :
    T (hT.blockEigenvectorMinus hN i j) =
      (hT.eigenvalFinDimEigSpaceK hN i j * ((finDimEigVal T i - finDimDelta T i : ℝ) : ℂ)) •
        hT.blockEigenvectorMinus hN i j := by
  have hz := (hT.eigenbasisFinDimEigSpaceK hN i j).2
  have hCz : (-(((finDimDelta T i)⁻¹ : ℝ) : ℂ)) • polarC T (hT.eigenbasisFinDimEigSpaceK hN i j) ∈
      finDimRangeM T i := by rw [finDimRangeM_def]; exact Submodule.smul_mem _ _ ⟨_, hz, rfl⟩
  have hδ : (finDimDelta T i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne'
  rw [IsPseudoUnitary.blockEigenvectorMinus_def, hT.apply_toLp_of_mem_finDimBlock hN hCz hz]
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · simp only [map_smul, hT.polarU_polarC_eigenbasisFinDimEigSpaceK hN i j,
      hT.polarV_eigenbasisFinDimEigSpaceK hN i j, WithLp.ofLp_smul, Prod.smul_fst,
      smul_smul, ← add_smul]
    congr 1; push_cast; field_simp [hδ]; ring
  · simp only [map_smul, hT.polarU_polarC_eigenbasisFinDimEigSpaceK hN i j,
      hT.polarV_eigenbasisFinDimEigSpaceK hN i j,
      hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hz, WithLp.ofLp_smul, Prod.smul_snd,
      smul_smul, ← add_smul]
    congr 1; push_cast; field_simp [hδ]; ring

private lemma hasEigenvalue_restrict_finDimBlockSubmodule_iff
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) {μ : ℂ} :
    Module.End.HasEigenvalue
      ((T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict
        (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)) μ ↔
      ∃ j : Fin (Module.finrank ℂ (finDimEigSpaceK T i)),
        μ = hT.eigenvalFinDimEigSpaceK hN i j *
            ((finDimEigVal T i + finDimDelta T i : ℝ) : ℂ) ∨
          μ = hT.eigenvalFinDimEigSpaceK hN i j *
            ((finDimEigVal T i - finDimDelta T i : ℝ) : ℂ) := by
  let TresEnd := (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict
    (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)
  let B := finDimBlockBasis hT i (hT.eigenbasisFinDimEigSpaceK hN i)
  have hδc : (finDimDelta T i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne'
  refine ⟨fun hμ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
    have hw_span : w ∈ Submodule.span ℂ
        (Set.range (fun j ↦ (⟨hT.blockEigenvectorPlus hN i j,
            hT.blockEigenvectorPlus_mem_finDimBlockSubmodule hN i j⟩ :
              finDimBlockSubmodule T i)) ∪
          Set.range (fun j ↦ (⟨hT.blockEigenvectorMinus hN i j,
            hT.blockEigenvectorMinus_mem_finDimBlockSubmodule hN i j⟩ :
              finDimBlockSubmodule T i))) := by
      have hw_B : w = ∑ r, B.repr w r • B r := (B.sum_repr w).symm
      rw [hw_B, Fintype.sum_sum_type]
      refine add_mem (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
      · set vp : finDimBlockSubmodule T i := ⟨hT.blockEigenvectorPlus hN i j,
          hT.blockEigenvectorPlus_mem_finDimBlockSubmodule hN i j⟩
        set vm : finDimBlockSubmodule T i := ⟨hT.blockEigenvectorMinus hN i j,
          hT.blockEigenvectorMinus_mem_finDimBlockSubmodule hN i j⟩
        have heq : B (Sum.inl j) = ((2⁻¹ : ℂ) * (finDimDelta T i : ℂ)) • (vp - vm) := by
          apply Subtype.ext
          change (B (Sum.inl j) : Lp₂[H, EuclideanSpace ℂ (Fin n)]) =
            ((2⁻¹ : ℂ) * (finDimDelta T i : ℂ)) • ((vp : Lp₂[H, _]) - (vm : Lp₂[H, _]))
          dsimp [vp, vm]
          rw [coe_finDimBlockBasis_inl, IsPseudoUnitary.blockEigenvectorPlus_def,
            IsPseudoUnitary.blockEigenvectorMinus_def]
          apply WithLp.ofLp_injective 2; apply Prod.ext
          · simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.fst_sub,
              ← sub_smul, smul_smul]
            have hsc : ((2⁻¹ : ℂ) * (finDimDelta T i : ℂ)) *
                ((((finDimDelta T i)⁻¹ : ℝ) : ℂ) - -(((finDimDelta T i)⁻¹ : ℝ) : ℂ)) = 1 := by
              push_cast; field_simp [hδc]; ring
            rw [hsc, one_smul]
          · simp
        rw [heq]
        exact Submodule.smul_mem _ _ (sub_mem
          (Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩))
          (Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)))
      · set vp : finDimBlockSubmodule T i := ⟨hT.blockEigenvectorPlus hN i j,
          hT.blockEigenvectorPlus_mem_finDimBlockSubmodule hN i j⟩
        set vm : finDimBlockSubmodule T i := ⟨hT.blockEigenvectorMinus hN i j,
          hT.blockEigenvectorMinus_mem_finDimBlockSubmodule hN i j⟩
        have heq : B (Sum.inr j) = (2⁻¹ : ℂ) • (vp + vm) := by
          apply Subtype.ext
          change (B (Sum.inr j) : Lp₂[H, EuclideanSpace ℂ (Fin n)]) =
            (2⁻¹ : ℂ) • ((vp : Lp₂[H, _]) + (vm : Lp₂[H, _]))
          dsimp [vp, vm]
          rw [coe_finDimBlockBasis_inr, IsPseudoUnitary.blockEigenvectorPlus_def,
            IsPseudoUnitary.blockEigenvectorMinus_def]
          apply WithLp.ofLp_injective 2; apply Prod.ext
          · simp [← add_smul]
          · simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Prod.smul_snd, Prod.snd_add]
            rw [← two_smul ℂ, smul_smul]; norm_num
        rw [heq]
        exact Submodule.smul_mem _ _ (add_mem
          (Submodule.subset_span (Set.mem_union_left _ ⟨j, rfl⟩))
          (Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)))
    by_contra hnot; push Not at hnot
    have hortho_eig : ∀ {ν : ℂ} (u : finDimBlockSubmodule T i),
        TresEnd u = ν • u → μ ≠ ν → ⟪u, w⟫_ℂ = 0 := by
      intro ν u hu hμν
      have hw_T : T (w : Lp₂[H, EuclideanSpace ℂ (Fin n)]) = μ • (w : Lp₂[H, _]) :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem)
      have hu_T : T (u : Lp₂[H, EuclideanSpace ℂ (Fin n)]) = ν • (u : Lp₂[H, _]) :=
        congrArg Subtype.val hu
      have hw_eig' : (w : Lp₂[H, EuclideanSpace ℂ (Fin n)]) ∈
          Module.End.eigenspace (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) μ :=
        Module.End.mem_eigenspace_iff.mpr hw_T
      have hu_eig' : (u : Lp₂[H, EuclideanSpace ℂ (Fin n)]) ∈
          Module.End.eigenspace (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) ν :=
        Module.End.mem_eigenspace_iff.mpr hu_T
      exact (hN.orthogonalFamily_eigenspaces.isOrtho hμν.symm).inner_eq hu_eig' hw_eig'
    have hw_ortho_span : w ∈ (Submodule.span ℂ
        (Set.range (fun j ↦ (⟨hT.blockEigenvectorPlus hN i j,
            hT.blockEigenvectorPlus_mem_finDimBlockSubmodule hN i j⟩ :
              finDimBlockSubmodule T i)) ∪
          Set.range (fun j ↦ (⟨hT.blockEigenvectorMinus hN i j,
            hT.blockEigenvectorMinus_mem_finDimBlockSubmodule hN i j⟩ :
              finDimBlockSubmodule T i))))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact hortho_eig ⟨hT.blockEigenvectorPlus hN i j,
              hT.blockEigenvectorPlus_mem_finDimBlockSubmodule hN i j⟩
              (Subtype.ext (hT.apply_blockEigenvectorPlus hN i j)) (hnot j).1
          · exact hortho_eig ⟨hT.blockEigenvectorMinus hN i j,
              hT.blockEigenvectorMinus_mem_finDimBlockSubmodule hN i j⟩
              (Subtype.ext (hT.apply_blockEigenvectorMinus hN i j)) (hnot j).2
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact hw_ne (inner_self_eq_zero.mp (hw_ortho_span w hw_span))
  · rcases hj with rfl | rfl
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := ⟨hT.blockEigenvectorPlus hN i j,
          hT.blockEigenvectorPlus_mem_finDimBlockSubmodule hN i j⟩)
        ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext (hT.apply_blockEigenvectorPlus hN i j)),
          fun h0 ↦ hT.blockEigenvectorPlus_ne_zero hN i j (congrArg Subtype.val h0)⟩
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := ⟨hT.blockEigenvectorMinus hN i j,
          hT.blockEigenvectorMinus_mem_finDimBlockSubmodule hN i j⟩)
        ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext (hT.apply_blockEigenvectorMinus hN i j)),
          fun h0 ↦ hT.blockEigenvectorMinus_ne_zero hN i j (congrArg Subtype.val h0)⟩

/-- Spectrum of `T` restricted to the $i$-th block $M_i \oplus K_i$ (`\label{f}`). -/
theorem IsPseudoUnitary.spectrum_restrict_finDimBlockSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) :
    spectrum ℂ (T.restrict (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)) =
      ⋃ j : Fin (Module.finrank ℂ (finDimEigSpaceK T i)),
        {hT.eigenvalFinDimEigSpaceK hN i j * ((finDimEigVal T i + finDimDelta T i : ℝ) : ℂ),
          hT.eigenvalFinDimEigSpaceK hN i j *
            ((finDimEigVal T i - finDimDelta T i : ℝ) : ℂ)} := by
  ext μ
  rw [ContinuousLinearMap.spectrum_eq]
  have hcoe : (T.restrict (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)).toLinearMap =
      (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict
        (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx) := rfl
  rw [hcoe, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    hasEigenvalue_restrict_finDimBlockSubmodule_iff hT hN i]
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma spectrum_restrict_finDimRemHSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    let _ : CompleteSpace (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ :=
      (Submodule.isClosed_orthogonal _).completeSpace_coe
    spectrum ℂ (T.restrict (fun _ hx ↦ hT.mem_finDimRemHSubmodule_apply hN hx)) =
      spectrum ℂ ((polarU T).restrict (fun _ hh ↦ hT.polarU_mem_orthogonal_range hN hh)) := by
  let S := (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ
  let _ : CompleteSpace S := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let Tres := T.restrict (fun _ hx ↦ hT.mem_finDimRemHSubmodule_apply hN hx)
  let Ures := (polarU T).restrict (fun _ (hh : _ ∈ S) ↦ hT.polarU_mem_orthogonal_range hN hh)
  have hmem1 : ∀ h : S, WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) h.1 ∈ finDimRemHSubmodule T :=
    fun h ↦ mem_finDimRemHSubmodule_iff.mpr ⟨by simp, by simp⟩
  have hmem2 : ∀ x : finDimRemHSubmodule T, WithLp.fstL 2 ℂ H (EuclideanSpace ℂ (Fin n)) x.1 ∈ S :=
    fun x ↦ by simpa using (mem_finDimRemHSubmodule_iff.mp x.2).1
  let e : S ≃L[ℂ] finDimRemHSubmodule T :=
    { toFun := fun h ↦ ⟨WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) h.1, hmem1 h⟩
      map_add' := fun p q ↦ Subtype.ext (map_add (WithLp.inlL 2 ℂ H _) p.1 q.1)
      map_smul' := fun c p ↦ Subtype.ext (map_smul (WithLp.inlL 2 ℂ H _) c p.1)
      invFun := fun x ↦ ⟨WithLp.fstL 2 ℂ H (EuclideanSpace ℂ (Fin n)) x.1, hmem2 x⟩
      left_inv := fun h ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (by simp)
        (by simpa using (mem_finDimRemHSubmodule_iff.mp x.2).2.symm)))
      continuous_toFun :=
        ((WithLp.inlL 2 ℂ H _).continuous.comp continuous_subtype_val).subtype_mk hmem1
      continuous_invFun :=
        ((WithLp.fstL 2 ℂ H _).continuous.comp continuous_subtype_val).subtype_mk hmem2 }
  have hconj : ∀ h : S, Tres (e h) = e (Ures h) := fun h ↦
    Subtype.ext (hT.apply_inlL_of_mem_orthogonal_range hN h.2).1
  ext μ
  simp only [spectrum.mem_iff]
  refine not_congr ?_
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  have hconj_μ : ∀ h : S,
      (algebraMap ℂ L[finDimRemHSubmodule T, finDimRemHSubmodule T] μ - Tres) (e h) =
        e ((algebraMap ℂ L[S, S] μ - Ures) h) := fun h ↦ by
    change μ • e h - Tres (e h) = e (μ • h - Ures h)
    rw [map_sub, map_smul, hconj]
  have hconj_μ' : ∀ x : finDimRemHSubmodule T,
      e ((algebraMap ℂ L[S, S] μ - Ures) (e.symm x)) =
        (algebraMap ℂ L[finDimRemHSubmodule T, finDimRemHSubmodule T] μ - Tres) x := by
    intro x; rw [← hconj_μ (e.symm x), e.apply_symm_apply]
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨fun x y hxy ↦ e.injective (hinj (by rw [hconj_μ, hconj_μ, hxy])),
      fun y ↦ let ⟨x, hx⟩ := hsurj (e y); ⟨e.symm x, e.injective ((hconj_μ' x).trans hx)⟩⟩,
    fun ⟨hinj, hsurj⟩ ↦ ⟨fun x y hxy ↦ ?_,
      fun y ↦ let ⟨x, hx⟩ := hsurj (e.symm y); ⟨e x, by rw [hconj_μ, hx, e.apply_symm_apply]⟩⟩⟩
  · have h := hinj (a₁ := e.symm x) (a₂ := e.symm y) (e.injective ?_)
    · simpa using congrArg e h
    · exact (hconj_μ' x).trans (hxy.trans (hconj_μ' y).symm)

private lemma spectrum_restrict_finDimRemKSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    spectrum ℂ (T.restrict (fun _ hx ↦ hT.mem_finDimRemKSubmodule_apply hN hx)) =
      {μ : ℂ | Module.End.HasEigenvalue
        ((polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict
          (fun _ hz ↦ hT.polarV_mem_orthogonal_finDimActiveSpaceK hN hz)) μ} := by
  let S := (finDimActiveSpaceK T)ᗮ
  let TresEnd : Module.End ℂ (finDimRemKSubmodule T) :=
    (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict
      (fun _ hx ↦ hT.mem_finDimRemKSubmodule_apply hN hx)
  let VresEnd : Module.End ℂ S :=
    (polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict
      (fun _ hz ↦ hT.polarV_mem_orthogonal_finDimActiveSpaceK hN hz)
  let e : S ≃ₗ[ℂ] finDimRemKSubmodule T :=
    { toFun := fun z ↦
        ⟨WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)) z.1,
          mem_finDimRemKSubmodule_iff.mpr ⟨by simp, by simp⟩⟩
      map_add' := fun p q ↦ Subtype.ext (map_add (WithLp.inrL 2 ℂ H _) p.1 q.1)
      map_smul' := fun c p ↦ Subtype.ext (map_smul (WithLp.inrL 2 ℂ H _) c p.1)
      invFun := fun x ↦ ⟨x.1.ofLp.2, (mem_finDimRemKSubmodule_iff.mp x.2).2⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
        (by simpa using (mem_finDimRemKSubmodule_iff.mp x.2).1.symm) (by simp))) }
  have hconj : ∀ z : S, TresEnd (e z) = e (VresEnd z) := fun z ↦
    Subtype.ext (hT.apply_inrL_of_mem_orthogonal_finDimActiveSpaceK hN z.2).1
  have hcoe : (T.restrict (fun _ hx ↦ hT.mem_finDimRemKSubmodule_apply hN hx)).toLinearMap =
      TresEnd := rfl
  ext μ
  rw [ContinuousLinearMap.spectrum_eq, hcoe, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  change Module.End.HasEigenvalue TresEnd μ ↔ Module.End.HasEigenvalue VresEnd μ
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨x, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm x) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff] at hx_eig ⊢
      apply e.injective
      rw [map_smul, e.apply_symm_apply, ← hconj, e.apply_symm_apply, hx_eig]
    · intro h0; exact hx_ne (e.symm.injective (by simpa using h0))
  · obtain ⟨z, hz_eig, hz_ne⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e z) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff] at hz_eig ⊢
      rw [hconj, hz_eig, map_smul]
    · intro h0; exact hz_ne (e.injective (by simpa using h0))

/-- **Full spectral formula for normal pseudo-unitary operators** (`\label{f}`):
$$\sigma(T) = \bigcup_{i=1}^l \{\lambda_{i_j}(a_i \pm \delta_i)\} \cup
\sigma(U|_{(\mathrm{ran}\,C)^\perp}) \cup \sigma_{\mathrm{pt}}(V|_{K'^\perp}).$$ -/
theorem IsPseudoUnitary.spectrum_eq_union
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    let _ : CompleteSpace (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ :=
      (Submodule.isClosed_orthogonal _).completeSpace_coe
    spectrum ℂ T =
      (⋃ (i : Fin (finDimIndexCount T))
          (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))),
        {hT.eigenvalFinDimEigSpaceK hN i j * ((finDimEigVal T i + finDimDelta T i : ℝ) : ℂ),
          hT.eigenvalFinDimEigSpaceK hN i j * ((finDimEigVal T i - finDimDelta T i : ℝ) : ℂ)}) ∪
      spectrum ℂ ((polarU T).restrict (fun _ hh ↦ hT.polarU_mem_orthogonal_range hN hh)) ∪
      {μ : ℂ | Module.End.HasEigenvalue
        ((polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict
          (fun _ hz ↦ hT.polarV_mem_orthogonal_finDimActiveSpaceK hN hz)) μ} := by
  let _ : CompleteSpace (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  let Bsum := ⨆ i, finDimBlockSubmodule T i
  let _ : FiniteDimensional ℂ Bsum := finiteDimensional_iSup _
  let _ : CompleteSpace Bsum := FiniteDimensional.completeSpace ℂ _
  let _ : CompleteSpace (⊤ : Submodule ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) :=
    isClosed_univ.completeSpace_coe
  let BH := Bsum ⊔ finDimRemHSubmodule T
  have hB_ortho_remH : Bsum ⟂ finDimRemHSubmodule T := by
    rw [Submodule.isOrtho_iSup_left]; exact fun i ↦ hT.orthogonal_finDimBlockSubmodule_remH i
  have hBH_ortho_remK : BH ⟂ finDimRemKSubmodule T := by
    rw [Submodule.isOrtho_sup_left, Submodule.isOrtho_iSup_left]
    exact ⟨fun i ↦ orthogonal_finDimBlockSubmodule_remK T i,
      orthogonal_finDimRemHSubmodule_remK T⟩
  have hBH_eq_perp : BH = (finDimRemKSubmodule T)ᗮ := by
    refine le_antisymm hBH_ortho_remK ?_
    have hsup := hT.iSup_finDimBlockSubmodule_sup_rem_eq_top
    have h1 : (finDimRemKSubmodule T)ᗮ =
        (BH ⊔ finDimRemKSubmodule T) ⊓ (finDimRemKSubmodule T)ᗮ := by rw [hsup, top_inf_eq]
    have h2 : (BH ⊔ finDimRemKSubmodule T) ⊓ (finDimRemKSubmodule T)ᗮ =
        BH ⊔ finDimRemKSubmodule T ⊓ (finDimRemKSubmodule T)ᗮ :=
      sup_inf_assoc_of_le _ hBH_ortho_remK
    have h3 : BH ⊔ finDimRemKSubmodule T ⊓ (finDimRemKSubmodule T)ᗮ = BH := by
      rw [(finDimRemKSubmodule T).inf_orthogonal_eq_bot, sup_bot_eq]
    exact (h1.trans (h2.trans h3)).le
  let _ : CompleteSpace BH := by
    rw [hBH_eq_perp]; exact (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hB_inv : ∀ x ∈ Bsum, T x ∈ Bsum := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem i u hu => exact Submodule.mem_iSup_of_mem i (hT.mem_finDimBlockSubmodule_apply hN i hu)
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  have hBH_inv : ∀ x ∈ BH, T x ∈ BH := by
    intro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩; rw [map_add]
    exact Submodule.mem_sup.mpr ⟨T a, hB_inv a ha, T b,
      hT.mem_finDimRemHSubmodule_apply hN hb, rfl⟩
  have hspec_top := spectrum_restrict_sup_eq_union_of_ortho hBH_ortho_remK
    hT.iSup_finDimBlockSubmodule_sup_rem_eq_top hBH_inv
    (fun _ hx ↦ hT.mem_finDimRemKSubmodule_apply hN hx)
    (fun _ (_ : _ ∈ (⊤ : Submodule ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)])) ↦ Submodule.mem_top)
  have hspec_BH := spectrum_restrict_sup_eq_union_of_ortho hB_ortho_remH rfl hB_inv
    (fun _ hx ↦ hT.mem_finDimRemHSubmodule_apply hN hx) hBH_inv
  have hspec_Bsum : spectrum ℂ (T.restrict hB_inv) =
      ⋃ (i : Fin (finDimIndexCount T))
        (j : Fin (Module.finrank ℂ (finDimEigSpaceK T i))),
        {hT.eigenvalFinDimEigSpaceK hN i j * ((finDimEigVal T i + finDimDelta T i : ℝ) : ℂ),
          hT.eigenvalFinDimEigSpaceK hN i j *
            ((finDimEigVal T i - finDimDelta T i : ℝ) : ℂ)} := by
    have hcoe : (T.restrict hB_inv).toLinearMap =
        (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict hB_inv := rfl
    ext μ
    rw [ContinuousLinearMap.spectrum_eq, hcoe, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      hasEigenvalue_iSup_ortho_iff (finDimBlockSubmodule T)
        (fun _ _ hij ↦ hT.orthogonal_finDimBlockSubmodule hij)
        (fun i _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx) hB_inv]
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
      hasEigenvalue_restrict_finDimBlockSubmodule_iff hT hN]
  rw [spectrum_eq_restrict_top T, hspec_top, hspec_BH, hspec_Bsum,
    spectrum_restrict_finDimRemHSubmodule hT hN, spectrum_restrict_finDimRemKSubmodule hT hN]

/-! ### 4. Separation of block eigenvalues across indices and signs (`main.tex` line 779) -/

/-- Plus and minus block eigenvalues are strictly separated in modulus and never coincide
($\sigma(T_i|_{E_i}) \cap \sigma(T_i|_{E'_i}) = \emptyset$, `main.tex` line 779). -/
theorem IsPseudoUnitary.block_eigenvalue_plus_ne_minus
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i₁ i₂ : Fin (finDimIndexCount T))
    (j₁ : Fin (Module.finrank ℂ (finDimEigSpaceK T i₁)))
    (j₂ : Fin (Module.finrank ℂ (finDimEigSpaceK T i₂))) :
    hT.eigenvalFinDimEigSpaceK hN i₁ j₁ * ((finDimEigVal T i₁ + finDimDelta T i₁ : ℝ) : ℂ) ≠
      hT.eigenvalFinDimEigSpaceK hN i₂ j₂ * ((finDimEigVal T i₂ - finDimDelta T i₂ : ℝ) : ℂ) := by
  intro heq
  have hn := congrArg norm heq
  obtain ⟨_, hgt1, _, _⟩ := finDimEigVal_add_sub_delta_bounds T i₁
  obtain ⟨_, _, hpos2, hlt1_2⟩ := finDimEigVal_add_sub_delta_bounds T i₂
  rw [norm_mul, norm_mul, hT.norm_eigenvalFinDimEigSpaceK hN i₁ j₁,
    hT.norm_eigenvalFinDimEigSpaceK hN i₂ j₂, one_mul, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
    abs_of_pos hpos2] at hn
  linarith

/-- Block eigenvalues $\lambda_{i_j}(a_i \pm \delta_i)$ are distinct for distinct block indices
$i_1 \ne i_2$ (`main.tex` line 779). -/
theorem IsPseudoUnitary.block_eigenvalue_ne_of_ne
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {i₁ i₂ : Fin (finDimIndexCount T)} (hi : i₁ ≠ i₂)
    (j₁ : Fin (Module.finrank ℂ (finDimEigSpaceK T i₁)))
    (j₂ : Fin (Module.finrank ℂ (finDimEigSpaceK T i₂))) (s₁ s₂ : Bool) :
    hT.eigenvalFinDimEigSpaceK hN i₁ j₁ *
        ((if s₁ then finDimEigVal T i₁ + finDimDelta T i₁
          else finDimEigVal T i₁ - finDimDelta T i₁ : ℝ) : ℂ) ≠
      hT.eigenvalFinDimEigSpaceK hN i₂ j₂ *
        ((if s₂ then finDimEigVal T i₂ + finDimDelta T i₂
          else finDimEigVal T i₂ - finDimDelta T i₂ : ℝ) : ℂ) := by
  have hsum_inj : ∀ {k₁ k₂ : Fin (finDimIndexCount T)},
      finDimEigVal T k₁ + finDimDelta T k₁ = finDimEigVal T k₂ + finDimDelta T k₂ → k₁ = k₂ := by
    intro k₁ k₂ hsum
    obtain ⟨hprod1, _, _, _⟩ := finDimEigVal_add_sub_delta_bounds T k₁
    obtain ⟨hprod2, hgt2, _, _⟩ := finDimEigVal_add_sub_delta_bounds T k₂
    have hdiff : finDimEigVal T k₁ - finDimDelta T k₁ = finDimEigVal T k₂ - finDimDelta T k₂ := by
      have hne : finDimEigVal T k₂ + finDimDelta T k₂ ≠ 0 := by linarith
      apply mul_left_cancel₀ hne
      calc (finDimEigVal T k₂ + finDimDelta T k₂) * (finDimEigVal T k₁ - finDimDelta T k₁)
          = (finDimEigVal T k₁ + finDimDelta T k₁) * (finDimEigVal T k₁ - finDimDelta T k₁) := by
            rw [hsum]
        _ = 1 := hprod1
        _ = (finDimEigVal T k₂ + finDimDelta T k₂) *
            (finDimEigVal T k₂ - finDimDelta T k₂) := hprod2.symm
    exact finDimEigVal_injective T (by linarith)
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _
  · intro heq; have hn := congrArg norm heq
    obtain ⟨hprod1, _, hpos1, _⟩ := finDimEigVal_add_sub_delta_bounds T i₁
    obtain ⟨hprod2, _, hpos2, _⟩ := finDimEigVal_add_sub_delta_bounds T i₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hn
    rw [norm_mul, norm_mul, hT.norm_eigenvalFinDimEigSpaceK hN i₁ j₁,
      hT.norm_eigenvalFinDimEigSpaceK hN i₂ j₂, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos1,
      abs_of_pos hpos2] at hn
    have hsum : finDimEigVal T i₁ + finDimDelta T i₁ = finDimEigVal T i₂ + finDimDelta T i₂ := by
      apply mul_right_cancel₀ (ne_of_gt hpos2)
      calc (finDimEigVal T i₁ + finDimDelta T i₁) * (finDimEigVal T i₂ - finDimDelta T i₂)
          = (finDimEigVal T i₁ + finDimDelta T i₁) * (finDimEigVal T i₁ - finDimDelta T i₁) := by
            rw [← hn]
        _ = 1 := hprod1
        _ = (finDimEigVal T i₂ + finDimDelta T i₂) *
            (finDimEigVal T i₂ - finDimDelta T i₂) := hprod2.symm
    exact hi (hsum_inj hsum)
  · simpa using (hT.block_eigenvalue_plus_ne_minus hN i₂ i₁ j₂ j₁).symm
  · simpa using hT.block_eigenvalue_plus_ne_minus hN i₁ i₂ j₁ j₂
  · intro heq; have hn := congrArg norm heq
    obtain ⟨_, hgt1, _, _⟩ := finDimEigVal_add_sub_delta_bounds T i₁
    obtain ⟨_, hgt2, _, _⟩ := finDimEigVal_add_sub_delta_bounds T i₂
    simp only [↓reduceIte] at hn
    rw [norm_mul, norm_mul, hT.norm_eigenvalFinDimEigSpaceK hN i₁ j₁,
      hT.norm_eigenvalFinDimEigSpaceK hN i₂ j₂, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
      abs_of_pos (by linarith)] at hn
    exact hi (hsum_inj hn)

/-! ### 5. Remainder eigenvector characterization on $(\mathrm{ran}\,C)^\perp \oplus K'^\perp$
(`\label{R1}`) -/

/-- Eigenvalue equation on $(\mathrm{ran}\,C)^\perp \oplus K'^\perp$ (`\label{R1}`):
$T(h, z) = \mu(h, z) \iff U h = \mu h \wedge V z = \mu z$. -/
theorem IsPseudoUnitary.apply_toLp_eq_smul_iff_of_mem_orthogonal_rem
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) {μ : ℂ} :
    T (WithLp.toLp 2 (h, z)) = μ • WithLp.toLp 2 (h, z) ↔
      polarU T h = μ • h ∧ polarV T z = μ • z := by
  have hsplit : WithLp.toLp 2 (h, z) =
      WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) h +
      WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)) z :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  rw [hsplit, map_add, (hT.apply_inlL_of_mem_orthogonal_range hN hh).1,
    (hT.apply_inrL_of_mem_orthogonal_finDimActiveSpaceK hN hz).1, smul_add,
    ← map_smul (WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n))),
    ← map_smul (WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)))]
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have h1 := congrArg (fun x : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ x.ofLp.1) heq
  have h2 := congrArg (fun x : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ x.ofLp.2) heq
  simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, WithLp.inlL_apply, WithLp.inrL_apply,
    add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- **Eigenvector criterion on $(\mathrm{ran}\,C)^\perp \oplus K'^\perp$** (`\label{R1}`). -/
theorem IsPseudoUnitary.hasEigenvector_toLp_iff_of_mem_orthogonal_rem
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) :
    (∃ μ : ℂ, Module.End.HasEigenvector (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) μ
        (WithLp.toLp 2 (h, z))) ↔
      (h ≠ 0 ∨ z ≠ 0) ∧ ∃ μ : ℂ, polarU T h = μ • h ∧ polarV T z = μ • z := by
  have hne_iff : WithLp.toLp 2 (h, z) ≠ 0 ↔ h ≠ 0 ∨ z ≠ 0 := by
    rw [← not_and_or]; refine not_congr ?_
    exact ⟨fun h0 ↦ ⟨by simpa using congrArg (fun x : Lp₂[H, _] ↦ x.ofLp.1) h0,
        by simpa using congrArg (fun x : Lp₂[H, _] ↦ x.ofLp.2) h0⟩,
      fun ⟨hh0, hz0⟩ ↦
        WithLp.ofLp_injective 2 (Prod.ext (by simpa using hh0) (by simpa using hz0))⟩
  simp only [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, coe_coe,
    hT.apply_toLp_eq_smul_iff_of_mem_orthogonal_rem hN hh hz, hne_iff]
  exact ⟨fun ⟨μ, hμ, hne⟩ ↦ ⟨hne, μ, hμ⟩, fun ⟨hne, μ, hμ⟩ ↦ ⟨μ, hμ, hne⟩⟩

end NormalSpectrum

end

end Papers.arxiv_2210_16759

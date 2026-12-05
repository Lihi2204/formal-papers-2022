module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pointwise Operations, Patch Extraction, and Ptychographic Bilinear Operators

This module formalizes the foundational vector operations, patch extraction operators, and Cases
I–II
bilinear forward models of Blind Phase Retrieval (BPR) from Chang–Yang–Marchesini
(arXiv:2211.06619v1, Section 2.1):

1. **Pointwise vector operations on `EuclideanSpace ℂ ι`**: Hadamard product `hadamard`, entrywise
   conjugation `vecConj`, squared modulus `vecNormSq`, amplitude `vecAbs`, real square root
   `vecSqrt`, real-vector scaling `realMulVec`, and totalized $\ell^\infty$ norm `lInfNorm`.
2. **Patch extraction operators $\mathcal{S}_j$**: canonical index-pullback operators `patchCLM σ`,
   binary matrix representation `patchMatrix σ`, exact adjoint `patchAdjCLM σ`, real pullback
   adjoint `realPatchAdj`, matrix-vector transpose realizations, and Hadamard/intensity/injectivity
   laws.
3. **Stacked multi-frame spaces and Cases I–II bilinear operators**: conventional ptychography and
   CDI (`ptychoOp`, `cdiOp`), two-grid and same-grid Fourier ptychography (`fourierPtychoOp`,
   `fourierPtychoOpSame`), and exact adjoint and normal-operator formulas (`*_adjoint`, `*_normal`).
   Cases III–IV (FROG, SHG-FROG, convolutional PR, and the Case IV reflection erratum),
   PR/BPR feasibility and ambiguities, coded ptychography, and concrete witnesses live in
   `FROGConvolutionalAndCoded`.

## Main declarations

* `Papers.arxiv_2211_06619.hadamard`, `Papers.arxiv_2211_06619.vecConj`,
  `Papers.arxiv_2211_06619.vecNormSq`, `Papers.arxiv_2211_06619.vecAbs`,
  `Papers.arxiv_2211_06619.vecSqrt`, `Papers.arxiv_2211_06619.realMulVec`,
  `Papers.arxiv_2211_06619.lInfNorm`, `Papers.arxiv_2211_06619.inner_hadamard_left`.
* `Papers.arxiv_2211_06619.patchCLM`, `Papers.arxiv_2211_06619.patchMatrix`,
  `Papers.arxiv_2211_06619.patchAdjCLM`, `Papers.arxiv_2211_06619.realPatchAdj`,
  `Papers.arxiv_2211_06619.patchCLM_eq_mulVec`,
  `Papers.arxiv_2211_06619.realPatchAdj_eq_transpose_mulVec`,
  `Papers.arxiv_2211_06619.patchAdjCLM_eq_transpose_mulVec`,
  `Papers.arxiv_2211_06619.patchCLM_adjoint`,
  `Papers.arxiv_2211_06619.patchAdjCLM_hadamard_patchCLM`,
  `Papers.arxiv_2211_06619.patchAdjCLM_realMulVec_patchCLM`.
* `Papers.arxiv_2211_06619.frameOf`, `Papers.arxiv_2211_06619.stackFrames`,
  `Papers.arxiv_2211_06619.ptychoOp`, `Papers.arxiv_2211_06619.ptychoAw`,
  `Papers.arxiv_2211_06619.ptychoAu`, `Papers.arxiv_2211_06619.ptychoAw_adjoint`,
  `Papers.arxiv_2211_06619.ptychoAu_adjoint`, `Papers.arxiv_2211_06619.ptychoAw_normal`,
  `Papers.arxiv_2211_06619.ptychoAu_normal`, `Papers.arxiv_2211_06619.cdiOp`.
* `Papers.arxiv_2211_06619.fourierPtychoOp`, `Papers.arxiv_2211_06619.fourierPtychoAw`,
  `Papers.arxiv_2211_06619.fourierPtychoAu`, `Papers.arxiv_2211_06619.fourierPtychoAw_adjoint`,
  `Papers.arxiv_2211_06619.fourierPtychoAu_adjoint`,
  `Papers.arxiv_2211_06619.fourierPtychoAw_normal`,
  `Papers.arxiv_2211_06619.fourierPtychoAu_normal`,
  `Papers.arxiv_2211_06619.fourierPtychoOpSame`, `Papers.arxiv_2211_06619.fourierPtychoAwSame`,
  `Papers.arxiv_2211_06619.fourierPtychoAuSame`,
  `Papers.arxiv_2211_06619.fourierPtychoAwSame_adjoint`,
  `Papers.arxiv_2211_06619.fourierPtychoAuSame_adjoint`,
  `Papers.arxiv_2211_06619.fourierPtychoAwSame_normal`,
  `Papers.arxiv_2211_06619.fourierPtychoAuSame_normal`.

## Source correspondence

* `main_arxiv.tex` (arXiv:2211.06619v1):
  - `\label{eq:PtychoMeasurement}`, `\label{eq:AAj}`: `patchCLM`, `patchMatrix`, `ptychoFrame`,
    `ptychoOp`, `cdiOp`.
  - `\label{Cov-1}`, `\label{eq:linearOperator}`: Cases I–II forward maps
    (`ptychoOp`, `cdiOp`, `fourierPtychoOp`, `fourierPtychoOpSame`) and linear slices
    `ptychoAw`/`ptychoAu`, `fourierPtychoAw`/`fourierPtychoAu`,
    `fourierPtychoAwSame`/`fourierPtychoAuSame`.
  - `\label{eq:AwT}`, `\label{eq:AtAu}`: exact adjoint and
    normal-operator theorems (`*_adjoint`, `*_normal`) for Cases I–II.
-/

public section

namespace Papers.arxiv_2211_06619

open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### 1. Pointwise Vector Operations on `EuclideanSpace ℂ ι` -/

section PointwiseOps

variable {ι : Type*}

/-- Entrywise Hadamard product of two complex vectors in `EuclideanSpace ℂ ι`. -/
def hadamard (x y : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun t ↦ x t * y t

theorem hadamard_def (x y : EuclideanSpace ℂ ι) :
    hadamard x y = WithLp.toLp 2 (fun t ↦ x t * y t) := by rfl

@[simp, grind =] theorem hadamard_apply (x y : EuclideanSpace ℂ ι) (t : ι) :
    hadamard x y t = x t * y t := by rfl

/-- Commutativity of the Hadamard product. -/
theorem hadamard_comm (x y : EuclideanSpace ℂ ι) : hadamard x y = hadamard y x := by
  ext t; exact mul_comm (x t) (y t)

/-- Associativity of the Hadamard product. -/
theorem hadamard_assoc (x y z : EuclideanSpace ℂ ι) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext t; exact mul_assoc (x t) (y t) (z t)

/-- Left distributivity of `hadamard` over addition. -/
theorem hadamard_add_left (x y z : EuclideanSpace ℂ ι) :
    hadamard (x + y) z = hadamard x z + hadamard y z := by ext t; simp [add_mul]

/-- Right distributivity of `hadamard` over addition. -/
theorem hadamard_add_right (x y z : EuclideanSpace ℂ ι) :
    hadamard x (y + z) = hadamard x y + hadamard x z := by ext t; simp [mul_add]

/-- Left scalar equivariance of `hadamard`. -/
theorem hadamard_smul_left (c : ℂ) (x y : EuclideanSpace ℂ ι) :
    hadamard (c • x) y = c • hadamard x y := by ext t; simp [mul_assoc]

/-- Right scalar equivariance of `hadamard`. -/
theorem hadamard_smul_right (c : ℂ) (x y : EuclideanSpace ℂ ι) :
    hadamard x (c • y) = c • hadamard x y := by ext t; simp [mul_left_comm]

@[simp] theorem hadamard_zero_left (y : EuclideanSpace ℂ ι) : hadamard 0 y = 0 := by ext t; simp

@[simp] theorem hadamard_zero_right (x : EuclideanSpace ℂ ι) : hadamard x 0 = 0 := by ext t; simp

/-- Entrywise complex conjugation on `EuclideanSpace ℂ ι`. -/
def vecConj (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun t ↦ star (x t)

theorem vecConj_def (x : EuclideanSpace ℂ ι) :
    vecConj x = WithLp.toLp 2 (fun t ↦ star (x t)) := by rfl

@[simp, grind =] theorem vecConj_apply (x : EuclideanSpace ℂ ι) (t : ι) :
    vecConj x t = star (x t) := by rfl

@[simp] theorem vecConj_vecConj (x : EuclideanSpace ℂ ι) :
    vecConj (vecConj x) = x := by ext t; simp

/-- Entrywise complex conjugation distributes over the Hadamard product. -/
theorem vecConj_hadamard (x y : EuclideanSpace ℂ ι) :
    vecConj (hadamard x y) = hadamard (vecConj x) (vecConj y) := by ext t; simp

/-- Entrywise squared modulus `t ↦ ‖x t‖ ^ 2` of a complex vector. -/
noncomputable def vecNormSq (x : EuclideanSpace ℂ ι) : ι → ℝ := fun t ↦ ‖x t‖ ^ 2

theorem vecNormSq_def (x : EuclideanSpace ℂ ι) : vecNormSq x = fun t ↦ ‖x t‖ ^ 2 := by rfl

@[simp, grind =] theorem vecNormSq_apply (x : EuclideanSpace ℂ ι) (t : ι) :
    vecNormSq x t = ‖x t‖ ^ 2 := by rfl

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg (x : EuclideanSpace ℂ ι) (t : ι) : 0 ≤ vecNormSq x t := sq_nonneg ‖x t‖

/-- Entrywise amplitude `t ↦ ‖x t‖` of a complex vector. -/
noncomputable def vecAbs (x : EuclideanSpace ℂ ι) : ι → ℝ := fun t ↦ ‖x t‖

theorem vecAbs_def (x : EuclideanSpace ℂ ι) : vecAbs x = fun t ↦ ‖x t‖ := by rfl

@[simp, grind =] theorem vecAbs_apply (x : EuclideanSpace ℂ ι) (t : ι) :
    vecAbs x t = ‖x t‖ := by rfl

/-- Entrywise real square root of a real-valued vector. -/
noncomputable def vecSqrt (f : ι → ℝ) : ι → ℝ := fun t ↦ Real.sqrt (f t)

theorem vecSqrt_def (f : ι → ℝ) : vecSqrt f = fun t ↦ Real.sqrt (f t) := by rfl

@[simp, grind =] theorem vecSqrt_apply (f : ι → ℝ) (t : ι) :
    vecSqrt f t = Real.sqrt (f t) := by rfl

@[simp] theorem vecSqrt_vecNormSq (x : EuclideanSpace ℂ ι) : vecSqrt (vecNormSq x) = vecAbs x := by
  ext t; exact Real.sqrt_sq (norm_nonneg (x t))

/-- Entrywise multiplication of a complex vector by a real-valued vector. -/
def realMulVec (r : ι → ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (r t : ℂ) * x t

theorem realMulVec_def (r : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    realMulVec r x = WithLp.toLp 2 (fun t ↦ (r t : ℂ) * x t) := by rfl

@[simp, grind =] theorem realMulVec_apply (r : ι → ℝ) (x : EuclideanSpace ℂ ι) (t : ι) :
    realMulVec r x t = (r t : ℂ) * x t := by rfl

/-- Hadamard product of `vecConj w` and `w` equals real-vector multiplication by `vecNormSq w`. -/
theorem hadamard_vecConj_self (w u : EuclideanSpace ℂ ι) :
    hadamard (vecConj w) (hadamard w u) = realMulVec (vecNormSq w) u := by
  ext t
  have hmul : star (w t) * w t = ((‖w t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hadamard_apply, vecConj_apply, realMulVec_apply, vecNormSq_apply, ← mul_assoc, hmul]

/-- The $\ell^\infty$ norm of a vector in `EuclideanSpace ℂ ι` over a finite index type `ι`. -/
noncomputable def lInfNorm [Fintype ι] (x : EuclideanSpace ℂ ι) : ℝ :=
  ((Finset.univ.sup (fun t : ι ↦ (‖x t‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)

theorem lInfNorm_def [Fintype ι] (x : EuclideanSpace ℂ ι) :
    lInfNorm x = ((Finset.univ.sup (fun t : ι ↦ (‖x t‖₊ : ℝ≥0)) : ℝ≥0) : ℝ) := by rfl

/-- Nonnegativity of `lInfNorm`. -/
theorem lInfNorm_nonneg [Fintype ι] (x : EuclideanSpace ℂ ι) : 0 ≤ lInfNorm x := by
  rw [lInfNorm_def]; exact NNReal.coe_nonneg _

/-- Every coordinate norm is bounded above by `lInfNorm`. -/
theorem norm_apply_le_lInfNorm [Fintype ι] (x : EuclideanSpace ℂ ι) (t : ι) :
    ‖x t‖ ≤ lInfNorm x := by
  rw [lInfNorm_def]
  have h : (‖x t‖₊ : ℝ≥0) ≤ Finset.univ.sup (fun s : ι ↦ (‖x s‖₊ : ℝ≥0)) :=
    Finset.le_sup (f := fun s : ι ↦ (‖x s‖₊ : ℝ≥0)) (Finset.mem_univ t)
  exact_mod_cast h

/-- Characterization of upper bounds on `lInfNorm` for nonnegative `C`. -/
theorem lInfNorm_le_iff [Fintype ι] (x : EuclideanSpace ℂ ι) {C : ℝ} (hC : 0 ≤ C) :
    lInfNorm x ≤ C ↔ ∀ t : ι, ‖x t‖ ≤ C := by
  refine ⟨fun h t ↦ (norm_apply_le_lInfNorm x t).trans h, fun h ↦ ?_⟩
  rw [lInfNorm_def]
  have hnn : Finset.univ.sup (fun s : ι ↦ (‖x s‖₊ : ℝ≥0)) ≤ ⟨C, hC⟩ :=
    Finset.sup_le fun t _ ↦ by exact_mod_cast h t
  exact_mod_cast hnn

/-- Hadamard adjoint identity on `EuclideanSpace ℂ ι`:
`⟪hadamard w u, z⟫_ℂ = ⟪u, hadamard (vecConj w) z⟫_ℂ`. -/
theorem inner_hadamard_left [Fintype ι] (w u z : EuclideanSpace ℂ ι) :
    ⟪hadamard w u, z⟫_ℂ = ⟪u, hadamard (vecConj w) z⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [RCLike.inner_apply, hadamard_apply, vecConj_apply, map_mul, Complex.star_def]; ring

/-- Right-hand Hadamard adjoint identity on `EuclideanSpace ℂ ι`:
`⟪z, hadamard w u⟫_ℂ = ⟪hadamard (vecConj w) z, u⟫_ℂ`. -/
theorem inner_hadamard_right [Fintype ι] (w u z : EuclideanSpace ℂ ι) :
    ⟪z, hadamard w u⟫_ℂ = ⟪hadamard (vecConj w) z, u⟫_ℂ := by
  rw [inner_hadamard_left, vecConj_vecConj]

/-- Pointwise multiplication by `w` as a continuous linear map on `EuclideanSpace ℂ ι`. -/
noncomputable def hadamardCLM [Fintype ι] (w : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := hadamard w
      map_add' := hadamard_add_right w
      map_smul' := fun c u ↦ by simpa using hadamard_smul_right c w u }

@[simp, grind =] theorem hadamardCLM_apply [Fintype ι] (w u : EuclideanSpace ℂ ι) :
    hadamardCLM w u = hadamard w u := by rfl

@[simp] theorem hadamardCLM_adjoint [Fintype ι] (w : EuclideanSpace ℂ ι) :
    (hadamardCLM w).adjoint = hadamardCLM (vecConj w) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro z u
  simpa only [hadamardCLM_apply] using (inner_hadamard_right w u z).symm

end PointwiseOps

/-! ### 2. Patch Extraction Operators $\mathcal{S}_j$ -/

section PatchMatrix

variable {α β : Type*}

/-- Binary matrix representation of patch extraction along `σ : α → β`: entry `(t, k)` is `1` if
`σ t = k` and `0` otherwise. -/
noncomputable def patchMatrix (σ : α → β) : Matrix α β ℝ :=
  Matrix.of fun t k ↦ by classical exact if σ t = k then 1 else 0

theorem patchMatrix_def (σ : α → β) :
    patchMatrix σ =
      Matrix.of (fun t k ↦ by classical exact if σ t = k then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem patchMatrix_apply [DecidableEq β] (σ : α → β) (t : α) (k : β) :
    patchMatrix σ t k = if σ t = k then 1 else 0 := by
  classical
  simp only [patchMatrix_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- Every entry of `patchMatrix σ` is binary (`0` or `1`). -/
theorem patchMatrix_entry_binary (σ : α → β) (t : α) (k : β) :
    patchMatrix σ t k = 0 ∨ patchMatrix σ t k = 1 := by
  classical
  rw [patchMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Real-valued patch adjoint accumulating a real vector `r : α → ℝ` onto `β` along `σ`. -/
noncomputable def realPatchAdj [Fintype α] (σ : α → β) (r : α → ℝ) (k : β) : ℝ := by
  classical exact ∑ t : α with σ t = k, r t

theorem realPatchAdj_def [Fintype α] [DecidableEq β] (σ : α → β) (r : α → ℝ) :
    realPatchAdj σ r = fun k ↦ ∑ t : α with σ t = k, r t := by
  ext k; unfold realPatchAdj
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp

@[simp, grind =]
theorem realPatchAdj_apply [Fintype α] [DecidableEq β] (σ : α → β) (r : α → ℝ) (k : β) :
    realPatchAdj σ r k = ∑ t : α with σ t = k, r t := by rw [realPatchAdj_def]

/-- Matrix-vector transpose realization of `realPatchAdj σ` via `(patchMatrix σ)ᵀ`. -/
theorem realPatchAdj_eq_transpose_mulVec [Fintype α] (σ : α → β) (r : α → ℝ) :
    realPatchAdj σ r = (patchMatrix σ)ᵀ *ᵥ r := by
  classical
  ext k
  simp only [realPatchAdj_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    patchMatrix_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

end PatchMatrix

section PatchOperators

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Patch extraction operator $\mathcal{S}_\sigma : \mathbb{C}^\beta \to \mathbb{C}^\alpha$
defined by `(patchCLM σ u) t = u (σ t)`. -/
noncomputable def patchCLM (σ : α → β) : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun t ↦ u (σ t)
      map_add' := fun _ _ ↦ by ext t; rfl
      map_smul' := fun _ _ ↦ by ext t; rfl }

theorem patchCLM_def (σ : α → β) (u : EuclideanSpace ℂ β) :
    patchCLM σ u = WithLp.toLp 2 (fun t ↦ u (σ t)) := by rfl

@[simp, grind =]
theorem patchCLM_apply (σ : α → β) (u : EuclideanSpace ℂ β) (t : α) :
    patchCLM σ u t = u (σ t) := by rfl

/-- Matrix-vector realization of `patchCLM σ` via `patchMatrix σ`. -/
theorem patchCLM_eq_mulVec (σ : α → β) (u : EuclideanSpace ℂ β) :
    WithLp.ofLp (patchCLM σ u) = (patchMatrix σ).map Complex.ofReal *ᵥ WithLp.ofLp u := by
  classical
  ext t
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, patchMatrix_apply, patchCLM_apply]
  rw [Finset.sum_eq_single (σ t)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ (σ t)) h

/-- Adjoint (transpose) patch accumulation operator $\mathcal{S}_\sigma^T : \mathbb{C}^\alpha \to
\mathbb{C}^\beta$, summing over `{t | σ t = k}` at each sample index `k : β`. -/
noncomputable def patchAdjCLM (σ : α → β) : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun k ↦ by classical exact ∑ t : α with σ t = k, v t
      map_add' := fun _ _ ↦ by classical ext k; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by classical ext k; simp [Finset.mul_sum] }

theorem patchAdjCLM_def [DecidableEq β] (σ : α → β) (v : EuclideanSpace ℂ α) :
    patchAdjCLM σ v = WithLp.toLp 2 (fun k ↦ ∑ t : α with σ t = k, v t) := by
  ext k
  unfold patchAdjCLM
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp

@[simp, grind =]
theorem patchAdjCLM_apply [DecidableEq β] (σ : α → β) (v : EuclideanSpace ℂ α) (k : β) :
    patchAdjCLM σ v k = ∑ t : α with σ t = k, v t := by rw [patchAdjCLM_def]

/-- Matrix-vector transpose realization of `patchAdjCLM σ` via `(patchMatrix σ)ᵀ`. -/
theorem patchAdjCLM_eq_transpose_mulVec (σ : α → β) (v : EuclideanSpace ℂ α) :
    WithLp.ofLp (patchAdjCLM σ v) = (patchMatrix σ)ᵀ.map Complex.ofReal *ᵥ WithLp.ofLp v := by
  classical
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    patchMatrix_apply, patchAdjCLM_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

/-- Exact Hilbert-space adjoint of `patchCLM σ` is `patchAdjCLM σ`. -/
@[simp]
theorem patchCLM_adjoint (σ : α → β) : (patchCLM σ).adjoint = patchAdjCLM σ := by
  classical
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro v u
  rw [PiLp.inner_apply, PiLp.inner_apply]
  calc
    ∑ k : β, ⟪patchAdjCLM σ v k, u k⟫_ℂ
        = ∑ k : β, ∑ t : α with σ t = k, star (v t) * u k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [RCLike.inner_apply', patchAdjCLM_apply, map_sum, Finset.sum_mul]; rfl
    _ = ∑ k : β, ∑ t : α with σ t = k, star (v t) * u (σ t) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t ht ↦ by
            rw [(Finset.mem_filter.mp ht).2]
    _ = ∑ t : α, star (v t) * u (σ t) :=
          Finset.sum_fiberwise_of_maps_to (fun t _ ↦ Finset.mem_univ (σ t)) _
    _ = ∑ t : α, ⟪v t, patchCLM σ u t⟫_ℂ :=
          Finset.sum_congr rfl fun t _ ↦ by rw [RCLike.inner_apply', patchCLM_apply]; rfl

/-- Intertwining of `patchAdjCLM`, `hadamard`, and `patchCLM`:
$\mathcal{S}_\sigma^T (a \circ \mathcal{S}_\sigma u) = (\mathcal{S}_\sigma^T a) \circ u$. -/
theorem patchAdjCLM_hadamard_patchCLM (σ : α → β) (a : EuclideanSpace ℂ α)
    (u : EuclideanSpace ℂ β) :
    patchAdjCLM σ (hadamard a (patchCLM σ u)) = hadamard (patchAdjCLM σ a) u := by
  classical
  ext k
  simp only [patchAdjCLM_apply, hadamard_apply, patchCLM_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]

/-- Real-vector patch-Hadamard intertwining:
$\mathcal{S}_\sigma^T (r \circ \mathcal{S}_\sigma u) = (\mathcal{S}_\sigma^T r) \circ u$. -/
theorem patchAdjCLM_realMulVec_patchCLM (σ : α → β) (r : α → ℝ) (u : EuclideanSpace ℂ β) :
    patchAdjCLM σ (realMulVec r (patchCLM σ u)) = realMulVec (realPatchAdj σ r) u := by
  classical
  ext k
  simp only [patchAdjCLM_apply, realMulVec_apply, patchCLM_apply, realPatchAdj_apply,
    Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]

/-- Entrywise squared modulus of `patchCLM σ u` equals `vecNormSq u (σ t)`. -/
theorem vecNormSq_patchCLM (σ : α → β) (u : EuclideanSpace ℂ β) (t : α) :
    vecNormSq (patchCLM σ u) t = vecNormSq u (σ t) := by rfl

/-- When `σ` is injective, `patchAdjCLM σ w` evaluates to `w t` at `σ t`. -/
theorem patchAdjCLM_apply_of_injective {σ : α → β} (hσ : Function.Injective σ)
    (w : EuclideanSpace ℂ α) (t : α) :
    patchAdjCLM σ w (σ t) = w t := by
  classical
  rw [patchAdjCLM_apply, Finset.sum_eq_single t]
  · intro s hs hst; exact absurd (hσ (Finset.mem_filter.mp hs).2) hst
  · intro ht
    have hmem : t ∈ Finset.univ.filter (fun s : α ↦ σ s = σ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
    exact absurd hmem ht

/-- When `σ` is injective, `vecNormSq` commutes with `patchAdjCLM` via `realPatchAdj`. -/
theorem vecNormSq_patchAdjCLM_of_injective {σ : α → β} (hσ : Function.Injective σ)
    (w : EuclideanSpace ℂ α) (k : β) :
    vecNormSq (patchAdjCLM σ w) k = realPatchAdj σ (vecNormSq w) k := by
  classical
  by_cases hk : ∃ t : α, σ t = k
  · rcases hk with ⟨t, rfl⟩
    rw [vecNormSq_apply, patchAdjCLM_apply_of_injective hσ, realPatchAdj_apply,
      Finset.sum_eq_single t]
    · rfl
    · intro s hs hst; exact absurd (hσ (Finset.mem_filter.mp hs).2) hst
    · intro ht
      have hmem : t ∈ Finset.univ.filter (fun s : α ↦ σ s = σ t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
      exact absurd hmem ht
  · have hempty : Finset.univ.filter (fun t : α ↦ σ t = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro t _ htk; exact hk ⟨t, htk⟩
    rw [vecNormSq_apply, patchAdjCLM_apply, realPatchAdj_apply, hempty]; simp

/-- When `σ` is injective, `patchAdjCLM σ` preserves the $\ell^\infty$ norm. -/
theorem lInfNorm_patchAdjCLM_of_injective {σ : α → β} (hσ : Function.Injective σ)
    (w : EuclideanSpace ℂ α) :
    lInfNorm (patchAdjCLM σ w) = lInfNorm w := by
  classical
  apply le_antisymm
  · rw [lInfNorm_le_iff _ (lInfNorm_nonneg w)]
    intro k
    by_cases hk : ∃ t : α, σ t = k
    · rcases hk with ⟨t, rfl⟩
      rw [patchAdjCLM_apply_of_injective hσ]; exact norm_apply_le_lInfNorm w t
    · have hempty : Finset.univ.filter (fun t : α ↦ σ t = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t _ htk; exact hk ⟨t, htk⟩
      rw [patchAdjCLM_apply, hempty, Finset.sum_empty, norm_zero]; exact lInfNorm_nonneg w
  · rw [lInfNorm_le_iff _ (lInfNorm_nonneg _)]
    intro t
    have h := norm_apply_le_lInfNorm (patchAdjCLM σ w) (σ t)
    rwa [patchAdjCLM_apply_of_injective hσ] at h

@[simp] theorem patchCLM_id (u : EuclideanSpace ℂ α) : patchCLM id u = u := by ext t; rfl

@[simp] theorem patchAdjCLM_id (v : EuclideanSpace ℂ α) : patchAdjCLM id v = v := by
  ext t; exact patchAdjCLM_apply_of_injective Function.injective_id v t

@[simp] theorem realPatchAdj_id (r : α → ℝ) : realPatchAdj id r = r := by
  classical
  ext t; rw [realPatchAdj_apply, Finset.sum_eq_single t]
  · intro s hs hst; exact absurd (Finset.mem_filter.mp hs).2 hst
  · intro ht
    have hmem : t ∈ Finset.univ.filter (fun s : α ↦ id s = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
    exact absurd hmem ht

end PatchOperators

/-! ### 3. Stacked Multi-Frame Space and Unitary Helper -/

section MultiFrame

variable {ιJ α : Type*}

/-- Extract frame `j` from a stacked multi-frame vector `z : EuclideanSpace ℂ (ιJ × α)`. -/
def frameOf (z : EuclideanSpace ℂ (ιJ × α)) (j : ιJ) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun t ↦ z (j, t)

theorem frameOf_def (z : EuclideanSpace ℂ (ιJ × α)) (j : ιJ) :
    frameOf z j = WithLp.toLp 2 (fun t ↦ z (j, t)) := by rfl

@[simp, grind =] theorem frameOf_apply (z : EuclideanSpace ℂ (ιJ × α)) (j : ιJ) (t : α) :
    frameOf z j t = z (j, t) := by rfl

/-- Stack a family of frames `f : ιJ → EuclideanSpace ℂ α` into `EuclideanSpace ℂ (ιJ × α)`. -/
def stackFrames (f : ιJ → EuclideanSpace ℂ α) : EuclideanSpace ℂ (ιJ × α) :=
  WithLp.toLp 2 fun p ↦ f p.1 p.2

theorem stackFrames_def (f : ιJ → EuclideanSpace ℂ α) :
    stackFrames f = WithLp.toLp 2 (fun p ↦ f p.1 p.2) := by rfl

@[simp, grind =] theorem stackFrames_apply (f : ιJ → EuclideanSpace ℂ α) (j : ιJ) (t : α) :
    stackFrames f (j, t) = f j t := by rfl

@[simp] theorem frameOf_stackFrames (f : ιJ → EuclideanSpace ℂ α) (j : ιJ) :
    frameOf (stackFrames f) j = f j := by ext t; rfl

@[simp] theorem stackFrames_frameOf (z : EuclideanSpace ℂ (ιJ × α)) :
    stackFrames (frameOf z) = z := by ext ⟨j, t⟩; rfl

/-- Inner product on stacked multi-frame space splits as the sum of framewise inner products. -/
theorem inner_stackFrames_left [Fintype ιJ] [Fintype α]
    (f : ιJ → EuclideanSpace ℂ α) (z : EuclideanSpace ℂ (ιJ × α)) :
    ⟪stackFrames f, z⟫_ℂ = ∑ j : ιJ, ⟪f j, frameOf z j⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.inner_apply]; rfl

private lemma inner_linearIsometryEquiv_left {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (F : E ≃ₗᵢ[ℂ] E') (x : E) (y : E') :
    ⟪F x, y⟫_ℂ = ⟪x, F.symm y⟫_ℂ := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using F.inner_map_map x (F.symm y)

end MultiFrame

/-! ### 4. Case I: CDI and Conventional Ptychography -/

section CaseIDefs

variable {ιJ α β : Type*} [Fintype α] [Fintype β]

/-- Frame `j` of the Case I (ptychography / CDI) bilinear operator:
$\mathcal{A}_j(w, u) = \mathcal{F}(w \circ \mathcal{S}_j u)$. -/
noncomputable def ptychoFrame (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α :=
  F (hadamard w (patchCLM (σ j) u))

theorem ptychoFrame_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    ptychoFrame F σ j w u = F (hadamard w (patchCLM (σ j) u)) := by rfl

/-- Stacked Case I (ptychography / CDI) bilinear operator $\mathcal{A}(w, u)$. -/
noncomputable def ptychoOp (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (ιJ × α) :=
  stackFrames fun j ↦ ptychoFrame F σ j w u

theorem ptychoOp_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    ptychoOp F σ w u = stackFrames fun j ↦ ptychoFrame F σ j w u := by rfl

@[simp, grind =]
theorem frameOf_ptychoOp (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (j : ιJ) :
    frameOf (ptychoOp F σ w u) j = ptychoFrame F σ j w u := by rfl

/-- Single-frame CDI specialization of Case I ptychography (`ιJ = Unit`, `σ () = id`, `α = β`). -/
noncomputable def cdiOp (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (w u : EuclideanSpace ℂ α) : EuclideanSpace ℂ (Unit × α) :=
  ptychoOp F (fun _ ↦ id) w u

theorem cdiOp_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (w u : EuclideanSpace ℂ α) : cdiOp F w u = ptychoOp F (fun _ ↦ id) w u := by rfl

@[simp]
theorem frameOf_cdiOp (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (w u : EuclideanSpace ℂ α) : frameOf (cdiOp F w u) () = F (hadamard w u) := by
  rw [cdiOp_def, frameOf_ptychoOp, ptychoFrame_def, patchCLM_id]

end CaseIDefs

section CaseI

variable {ιJ α β : Type*} [Fintype ιJ] [Fintype α] [Fintype β]

/-- Fixed-probe linear slice $A_w : u \mapsto \mathcal{A}(w, u)$ for Case I ptychography. -/
noncomputable def ptychoAw (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ (ιJ × α) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ptychoOp F σ w u
      map_add' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [ptychoOp_def, ptychoFrame_def, hadamard_add_right]
      map_smul' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [ptychoOp_def, ptychoFrame_def, hadamard_smul_right] }

@[simp, grind =]
theorem ptychoAw_apply (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    ptychoAw F σ w u = ptychoOp F σ w u := by rfl

/-- Fixed-sample linear slice $A_u : w \mapsto \mathcal{A}(w, u)$ for Case I ptychography. -/
noncomputable def ptychoAu (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ (ιJ × α) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ptychoOp F σ w u
      map_add' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [ptychoOp_def, ptychoFrame_def, hadamard_add_left]
      map_smul' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [ptychoOp_def, ptychoFrame_def, hadamard_smul_left] }

@[simp, grind =]
theorem ptychoAu_apply (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (w : EuclideanSpace ℂ α) :
    ptychoAu F σ u w = ptychoOp F σ w u := by rfl

/-- Exact adjoint of $A_w$ for Case I ptychography:
$A_w^* z = \sum_j \mathcal{S}_j^T (\overline{w} \circ \mathcal{F}^{-1} z_j)$. -/
theorem ptychoAw_adjoint (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (z : EuclideanSpace ℂ (ιJ × α)) :
    (ptychoAw F σ w).adjoint z =
      ∑ j : ιJ, patchAdjCLM (σ j) (hadamard (vecConj w) (F.symm (frameOf z j))) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ptychoAw_apply, ptychoOp_def,
    inner_stackFrames_left, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ptychoFrame_def, inner_linearIsometryEquiv_left, inner_hadamard_left,
    ← patchCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Exact adjoint of $A_u$ for Case I ptychography:
$A_u^* z = \sum_j (\overline{\mathcal{S}_j u} \circ \mathcal{F}^{-1} z_j)$. -/
theorem ptychoAu_adjoint (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (z : EuclideanSpace ℂ (ιJ × α)) :
    (ptychoAu F σ u).adjoint z =
      ∑ j : ιJ, hadamard (vecConj (patchCLM (σ j) u)) (F.symm (frameOf z j)) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ptychoAu_apply, ptychoOp_def,
    inner_stackFrames_left, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ptychoFrame_def, inner_linearIsometryEquiv_left, hadamard_comm, inner_hadamard_left]

/-- Exact normal operator $A_w^* A_w$ for Case I ptychography:
$A_w^* A_w u = \left(\sum_j \mathcal{S}_j^T |w|^2\right) \circ u$. -/
theorem ptychoAw_normal (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    (ptychoAw F σ w).adjoint (ptychoAw F σ w u) =
      realMulVec (fun k ↦ ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k) u := by
  rw [ptychoAw_adjoint]
  have hsum :
      ∑ j : ιJ, patchAdjCLM (σ j)
          (hadamard (vecConj w) (F.symm (frameOf (ptychoAw F σ w u) j))) =
        ∑ j : ιJ, realMulVec (realPatchAdj (σ j) (vecNormSq w)) u :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [ptychoAw_apply, frameOf_ptychoOp, ptychoFrame_def,
        LinearIsometryEquiv.symm_apply_apply, hadamard_vecConj_self,
        patchAdjCLM_realMulVec_patchCLM]
  rw [hsum]; ext k; simp [Finset.sum_mul]

/-- Exact normal operator $A_u^* A_u$ for Case I ptychography:
$A_u^* A_u w = \left(\sum_j \mathcal{S}_j |u|^2\right) \circ w$. -/
theorem ptychoAu_normal (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (w : EuclideanSpace ℂ α) :
    (ptychoAu F σ u).adjoint (ptychoAu F σ u w) =
      realMulVec (fun t ↦ ∑ j : ιJ, vecNormSq u (σ j t)) w := by
  rw [ptychoAu_adjoint]
  have hsum :
      ∑ j : ιJ, hadamard (vecConj (patchCLM (σ j) u))
          (F.symm (frameOf (ptychoAu F σ u w) j)) =
        ∑ j : ιJ, realMulVec (vecNormSq (patchCLM (σ j) u)) w :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [ptychoAu_apply, frameOf_ptychoOp, ptychoFrame_def,
        LinearIsometryEquiv.symm_apply_apply, hadamard_comm w, hadamard_vecConj_self]
  rw [hsum]; ext t; simp [Finset.sum_mul]

end CaseI

/-! ### 5. Case II: Fourier Ptychography -/

section CaseIIDefs

variable {ιJ α β : Type*} [Fintype α] [Fintype β]

/-- Frame `j` of the Case II (Fourier ptychography) bilinear operator:
$\mathcal{A}_j(w, u) = \mathcal{F}_1^{-1}(\mathcal{F}_1 w \circ \mathcal{S}_j (\mathcal{F}_2 u))$.
-/
noncomputable def fourierPtychoFrame
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α :=
  F₁.symm (hadamard (F₁ w) (patchCLM (σ j) (F₂ u)))

theorem fourierPtychoFrame_def
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    fourierPtychoFrame F₁ F₂ σ j w u =
      F₁.symm (hadamard (F₁ w) (patchCLM (σ j) (F₂ u))) := by rfl

/-- Stacked Case II (Fourier ptychography) bilinear operator $\mathcal{A}(w, u)$. -/
noncomputable def fourierPtychoOp
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (ιJ × α) :=
  stackFrames fun j ↦ fourierPtychoFrame F₁ F₂ σ j w u

theorem fourierPtychoOp_def
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    fourierPtychoOp F₁ F₂ σ w u =
      stackFrames fun j ↦ fourierPtychoFrame F₁ F₂ σ j w u := by rfl

@[simp, grind =]
theorem frameOf_fourierPtychoOp
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (j : ιJ) :
    frameOf (fourierPtychoOp F₁ F₂ σ w u) j = fourierPtychoFrame F₁ F₂ σ j w u := by rfl

end CaseIIDefs

section CaseII

variable {ιJ α β : Type*} [Fintype ιJ] [Fintype α] [Fintype β]

/-- Fixed-PSF linear slice $A_w$ for Case II Fourier ptychography. -/
noncomputable def fourierPtychoAw
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ (ιJ × α) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ fourierPtychoOp F₁ F₂ σ w u
      map_add' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [fourierPtychoOp_def, fourierPtychoFrame_def, hadamard_add_right]
      map_smul' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [fourierPtychoOp_def, fourierPtychoFrame_def, hadamard_smul_right] }

@[simp, grind =]
theorem fourierPtychoAw_apply
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    fourierPtychoAw F₁ F₂ σ w u = fourierPtychoOp F₁ F₂ σ w u := by rfl

/-- Fixed-sample linear slice $A_u$ for Case II Fourier ptychography. -/
noncomputable def fourierPtychoAu
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ (ιJ × α) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ fourierPtychoOp F₁ F₂ σ w u
      map_add' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [fourierPtychoOp_def, fourierPtychoFrame_def, hadamard_add_left]
      map_smul' := fun _ _ ↦ by
        ext ⟨j, t⟩; simp [fourierPtychoOp_def, fourierPtychoFrame_def, hadamard_smul_left] }

@[simp, grind =]
theorem fourierPtychoAu_apply
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (w : EuclideanSpace ℂ α) :
    fourierPtychoAu F₁ F₂ σ u w = fourierPtychoOp F₁ F₂ σ w u := by rfl

/-- Exact adjoint of $A_w$ for Case II Fourier ptychography:
$A_w^* z = \mathcal{F}_2^{-1} \sum_j \mathcal{S}_j^T (\overline{\mathcal{F}_1 w} \circ
\mathcal{F}_1 z_j)$. -/
theorem fourierPtychoAw_adjoint
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (z : EuclideanSpace ℂ (ιJ × α)) :
    (fourierPtychoAw F₁ F₂ σ w).adjoint z =
      F₂.symm (∑ j : ιJ, patchAdjCLM (σ j) (hadamard (vecConj (F₁ w)) (F₁ (frameOf z j)))) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fourierPtychoAw_apply, fourierPtychoOp_def,
    inner_stackFrames_left, ← inner_linearIsometryEquiv_left F₂, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierPtychoFrame_def, inner_linearIsometryEquiv_left F₁.symm,
    LinearIsometryEquiv.symm_symm, inner_hadamard_left, ← patchCLM_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- Exact adjoint of $A_u$ for Case II Fourier ptychography:
$A_u^* z = \mathcal{F}_1^{-1} \sum_j (\overline{\mathcal{S}_j \mathcal{F}_2 u} \circ
\mathcal{F}_1 z_j)$. -/
theorem fourierPtychoAu_adjoint
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (z : EuclideanSpace ℂ (ιJ × α)) :
    (fourierPtychoAu F₁ F₂ σ u).adjoint z =
      F₁.symm (∑ j : ιJ, hadamard (vecConj (patchCLM (σ j) (F₂ u))) (F₁ (frameOf z j))) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fourierPtychoAu_apply, fourierPtychoOp_def,
    inner_stackFrames_left, ← inner_linearIsometryEquiv_left F₁, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierPtychoFrame_def, inner_linearIsometryEquiv_left F₁.symm,
    LinearIsometryEquiv.symm_symm, hadamard_comm, inner_hadamard_left]

/-- Exact normal operator $A_w^* A_w$ for Case II Fourier ptychography:
$A_w^* A_w u = \mathcal{F}_2^{-1}((\sum_j \mathcal{S}_j^T |\mathcal{F}_1 w|^2) \circ
\mathcal{F}_2 u)$. -/
theorem fourierPtychoAw_normal
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    (fourierPtychoAw F₁ F₂ σ w).adjoint (fourierPtychoAw F₁ F₂ σ w u) =
      F₂.symm (realMulVec (fun k ↦ ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq (F₁ w)) k) (F₂ u)) := by
  rw [fourierPtychoAw_adjoint]; congr 1
  have hsum :
      ∑ j : ιJ, patchAdjCLM (σ j)
          (hadamard (vecConj (F₁ w)) (F₁ (frameOf (fourierPtychoAw F₁ F₂ σ w u) j))) =
        ∑ j : ιJ, realMulVec (realPatchAdj (σ j) (vecNormSq (F₁ w))) (F₂ u) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [fourierPtychoAw_apply, frameOf_fourierPtychoOp, fourierPtychoFrame_def,
        LinearIsometryEquiv.apply_symm_apply, hadamard_vecConj_self,
        patchAdjCLM_realMulVec_patchCLM]
  rw [hsum]; ext k; simp [Finset.sum_mul]

/-- Exact normal operator $A_u^* A_u$ for Case II Fourier ptychography:
$A_u^* A_u w = \mathcal{F}_1^{-1}((\sum_j \mathcal{S}_j |\mathcal{F}_2 u|^2) \circ
\mathcal{F}_1 w)$. -/
theorem fourierPtychoAu_normal
    (F₁ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (F₂ : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (σ : ιJ → α → β) (u : EuclideanSpace ℂ β) (w : EuclideanSpace ℂ α) :
    (fourierPtychoAu F₁ F₂ σ u).adjoint (fourierPtychoAu F₁ F₂ σ u w) =
      F₁.symm (realMulVec (fun t ↦ ∑ j : ιJ, vecNormSq (F₂ u) (σ j t)) (F₁ w)) := by
  rw [fourierPtychoAu_adjoint]; congr 1
  have hsum :
      ∑ j : ιJ, hadamard (vecConj (patchCLM (σ j) (F₂ u)))
          (F₁ (frameOf (fourierPtychoAu F₁ F₂ σ u w) j)) =
        ∑ j : ιJ, realMulVec (vecNormSq (patchCLM (σ j) (F₂ u))) (F₁ w) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [fourierPtychoAu_apply, frameOf_fourierPtychoOp, fourierPtychoFrame_def,
        LinearIsometryEquiv.apply_symm_apply, hadamard_comm (F₁ w), hadamard_vecConj_self]
  rw [hsum]; ext t; simp [Finset.sum_mul]

end CaseII

section CaseIISameDefs

variable {ιJ α : Type*} [Fintype α]

/-- Same-grid frame `j` of Case II (Fourier ptychography) with $\mathcal{F}_1 = \mathcal{F}_2 =
\mathcal{F}$: $\mathcal{A}_j(w, u) = \mathcal{F}^{-1}(\mathcal{F} w \circ
\mathcal{S}_j(\mathcal{F} u))$. -/
noncomputable def fourierPtychoFrameSame
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (j : ιJ) (w u : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α :=
  fourierPtychoFrame F F σ j w u

theorem fourierPtychoFrameSame_def
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (j : ιJ) (w u : EuclideanSpace ℂ α) :
    fourierPtychoFrameSame F σ j w u =
      F.symm (hadamard (F w) (patchCLM (σ j) (F u))) := by rfl

/-- Same-grid stacked Case II (Fourier ptychography) bilinear operator
($\mathcal{F}_1 = \mathcal{F}_2 = \mathcal{F}$). -/
noncomputable def fourierPtychoOpSame
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w u : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (ιJ × α) :=
  fourierPtychoOp F F σ w u

theorem fourierPtychoOpSame_def
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w u : EuclideanSpace ℂ α) :
    fourierPtychoOpSame F σ w u = fourierPtychoOp F F σ w u := by rfl

@[simp, grind =]
theorem frameOf_fourierPtychoOpSame
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w u : EuclideanSpace ℂ α) (j : ιJ) :
    frameOf (fourierPtychoOpSame F σ w u) j = fourierPtychoFrameSame F σ j w u := by rfl

end CaseIISameDefs

section CaseIISame

variable {ιJ α : Type*} [Fintype ιJ] [Fintype α]

/-- Fixed-PSF linear slice $A_w$ for same-grid Case II Fourier ptychography. -/
noncomputable def fourierPtychoAwSame
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ (ιJ × α) :=
  fourierPtychoAw F F σ w

@[simp, grind =]
theorem fourierPtychoAwSame_apply
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w u : EuclideanSpace ℂ α) :
    fourierPtychoAwSame F σ w u = fourierPtychoOpSame F σ w u := by rfl

/-- Fixed-sample linear slice $A_u$ for same-grid Case II Fourier ptychography. -/
noncomputable def fourierPtychoAuSame
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (u : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ (ιJ × α) :=
  fourierPtychoAu F F σ u

@[simp, grind =]
theorem fourierPtychoAuSame_apply
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (u w : EuclideanSpace ℂ α) :
    fourierPtychoAuSame F σ u w = fourierPtychoOpSame F σ w u := by rfl

/-- Exact adjoint of $A_w$ for same-grid Case II Fourier ptychography:
$A_w^* z = \mathcal{F}^{-1} \sum_j \mathcal{S}_j^T (\overline{\mathcal{F} w} \circ
\mathcal{F} z_j)$. -/
theorem fourierPtychoAwSame_adjoint
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w : EuclideanSpace ℂ α) (z : EuclideanSpace ℂ (ιJ × α)) :
    (fourierPtychoAwSame F σ w).adjoint z =
      F.symm (∑ j : ιJ, patchAdjCLM (σ j) (hadamard (vecConj (F w)) (F (frameOf z j)))) :=
  fourierPtychoAw_adjoint F F σ w z

/-- Exact adjoint of $A_u$ for same-grid Case II Fourier ptychography:
$A_u^* z = \mathcal{F}^{-1} \sum_j (\overline{\mathcal{S}_j \mathcal{F} u} \circ
\mathcal{F} z_j)$. -/
theorem fourierPtychoAuSame_adjoint
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (u : EuclideanSpace ℂ α) (z : EuclideanSpace ℂ (ιJ × α)) :
    (fourierPtychoAuSame F σ u).adjoint z =
      F.symm (∑ j : ιJ, hadamard (vecConj (patchCLM (σ j) (F u))) (F (frameOf z j))) :=
  fourierPtychoAu_adjoint F F σ u z

/-- Exact normal operator $A_w^* A_w$ for same-grid Case II Fourier ptychography:
$A_w^* A_w u = \mathcal{F}^{-1}((\sum_j \mathcal{S}_j^T |\mathcal{F} w|^2) \circ
\mathcal{F} u)$. -/
theorem fourierPtychoAwSame_normal
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (w u : EuclideanSpace ℂ α) :
    (fourierPtychoAwSame F σ w).adjoint (fourierPtychoAwSame F σ w u) =
      F.symm (realMulVec (fun k ↦ ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq (F w)) k) (F u)) :=
  fourierPtychoAw_normal F F σ w u

/-- Exact normal operator $A_u^* A_u$ for same-grid Case II Fourier ptychography:
$A_u^* A_u w = \mathcal{F}^{-1}((\sum_j \mathcal{S}_j |\mathcal{F} u|^2) \circ
\mathcal{F} w)$. -/
theorem fourierPtychoAuSame_normal
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → α) (u w : EuclideanSpace ℂ α) :
    (fourierPtychoAuSame F σ u).adjoint (fourierPtychoAuSame F σ u w) =
      F.symm (realMulVec (fun t ↦ ∑ j : ιJ, vecNormSq (F u) (σ j t)) (F w)) :=
  fourierPtychoAu_normal F F σ u w

end CaseIISame

end Papers.arxiv_2211_06619

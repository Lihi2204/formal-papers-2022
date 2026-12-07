module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v2),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Combinatorics.SetFamily.Shatter
public import TauCeti.Analysis.Convex.Caratheodory

/-!
# Preliminaries, Hyperplane Arrangements, and the Constrained Nuclear Norm

Foundational definitions and preliminary theorems for *Unraveling Attention via Convex Duality:
Analysis and Interpretations of Vision Transformers* (`arXiv:2205.08078v2`, §2, §2.1, Appendix C.1).

## Main declarations

- `frobNorm`, `l2OpNorm`, `nuclearNorm_submatrix_equiv`: Frobenius and spectral matrix norms and
  bijective reindexing invariance.
- `reluVec`, `reluMatrix`, `diagMask`, `signPatternOf`, `gatedMask`, `hyperplanePatterns`,
  `constraintMatrix`, `card_hyperplanePatterns_le_sum_choose`: entrywise ReLU/gated masks,
  hyperplane arrangements, and exact Cover–Sauer–Shelah rank bound.
- `constrainedNuclearAtoms`, `constrainedNuclearBall`, `constrainedNuclearCone`,
  `constrainedNuclearNorm`, `fig2_constrainedNuclearNorm_symmetry_breaking`: Minkowski-gauge
  constrained nuclear norm and symmetry-breaking witness.
- `linearMLPPrimalObj`, `linearMLPConvexObj`, `reluMLPPrimalObj`, `reluMLPConvexObj`,
  `gatedMLPPrimalObj`, `gatedMLPConvexObj`: two-layer MLP primal and convex objectives.

## Source correspondence

- §2 (`icml2022.tex:214–223`), §2.1 (`sec:cvx_background`, `const_nuc_norm`, `eq:relu_mlp_convex`,
  `eq:linear_mlp_convex`, `icml2022.tex:224–260`), Appendix C.1 (`sec:constrained_nuc`,
  `fig:cvx-hull`, `icml2022.tex:1210–1221`).

## Formalization Notes

Replaces the `2r(e(n-1)/r)^r` arrangement-count formula (`icml2022.tex:235`, which vanishes at
`n = 1, r = 1`) with the exact binomial sum `∑ k ≤ rank(X), choose(card μ, k)`; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Real
def relu (x : ℝ) : ℝ := max 0 x
theorem relu_def (x : ℝ) : relu x = max 0 x := rfl
@[simp] theorem relu_zero : relu 0 = 0 := max_self 0
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx
theorem le_relu (x : ℝ) : x ≤ relu x := le_max_right 0 x
theorem relu_le_abs (x : ℝ) : relu x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
theorem relu_mono : Monotone relu := fun _ _ h ↦ max_le_max le_rfl h
theorem abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [relu_of_nonneg hx, relu_of_nonneg hy]
  · rw [relu_of_nonneg hx, relu_of_nonpos hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
  · rw [relu_of_nonpos hx, relu_of_nonneg hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
  · rw [relu_of_nonpos hx, relu_of_nonpos hy, sub_self, abs_zero]; exact abs_nonneg _
theorem relu_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg (mul_nonneg hc hx), relu_of_nonneg hx]
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx), relu_of_nonpos hx, mul_zero]
end Real

namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

/-! ### 1. Matrix Norms, Reindexing, and Entrywise Activations -/
section MatrixNorms
section FrobeniusScope
open scoped Matrix.Norms.Frobenius
variable {α β : Type*} [Fintype α] [Fintype β]
/-- Frobenius norm `‖A‖_F` of a real matrix `A`, packaged without ambient norm-scope clashes. -/
noncomputable def frobNorm (A : Matrix α β ℝ) : ℝ := ‖A‖
theorem frobNorm_def (A : Matrix α β ℝ) : frobNorm A = ‖A‖ := rfl
theorem frobNorm_nonneg (A : Matrix α β ℝ) : 0 ≤ frobNorm A := norm_nonneg A
@[simp, grind =] theorem frobNorm_zero : frobNorm (0 : Matrix α β ℝ) = 0 := norm_zero
@[simp] theorem frobNorm_eq_zero_iff {A : Matrix α β ℝ} : frobNorm A = 0 ↔ A = 0 := norm_eq_zero
@[simp, grind =] theorem frobNorm_neg (A : Matrix α β ℝ) : frobNorm (-A) = frobNorm A := norm_neg A
@[simp, grind =] theorem frobNorm_smul (c : ℝ) (A : Matrix α β ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by rw [frobNorm_def, norm_smul, Real.norm_eq_abs]; rfl
theorem frobNorm_add_le (A B : Matrix α β ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B :=
  norm_add_le A B
theorem frobNorm_sq (A : Matrix α β ℝ) : frobNorm A ^ 2 = ∑ i : α, ∑ j : β, A i j ^ 2 := by
  rw [frobNorm_def, ← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
@[fun_prop] theorem continuous_frobNorm : Continuous (frobNorm (α := α) (β := β)) := continuous_norm
theorem frobNorm_le_nuclearNorm [DecidableEq β] (A : Matrix α β ℝ) : frobNorm A ≤ A.nuclearNorm :=
  Matrix.frobenius_norm_le_nuclearNorm A
end FrobeniusScope
section FrobeniusIdentities
variable {α β : Type*} [Fintype α] [Fintype β]
@[simp, grind =] theorem frobNorm_transpose (A : Matrix α β ℝ) : frobNorm Aᵀ = frobNorm A :=
  (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
    (by rw [frobNorm_sq, frobNorm_sq, Finset.sum_comm]; rfl)
theorem frobNorm_sq_eq_trace_transpose_mul (A : Matrix α β ℝ) :
    frobNorm A ^ 2 = (Aᵀ * A).trace := by
  open scoped Matrix.Norms.Frobenius in rw [frobNorm_def, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    Matrix.frobeniusBilin_eq_trace_transpose_mul]
theorem frobNorm_sq_eq_trace_mul_transpose (A : Matrix α β ℝ) :
    frobNorm A ^ 2 = (A * Aᵀ).trace := by
  open scoped Matrix.Norms.Frobenius in rw [frobNorm_def, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    Matrix.frobeniusBilin_eq_trace_mul_transpose]
theorem frobNorm_submatrix_equiv {α' β' : Type*} [Fintype α'] [Fintype β']
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A : Matrix α β ℝ) : frobNorm (A.submatrix e₁ e₂) = frobNorm A :=
  (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp (by
    rw [frobNorm_sq, frobNorm_sq]
    exact Fintype.sum_equiv e₁ _ _ fun _ ↦ Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl)
theorem frobNorm_vecMulVec (u : α → ℝ) (v : β → ℝ) :
    frobNorm (Matrix.vecMulVec u v) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [frobNorm_sq, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial]; ring
end FrobeniusIdentities
section OperatorScope
open scoped Matrix.Norms.L2Operator
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
/-- Spectral (`ℓ₂ → ℓ₂`) operator norm of a real matrix `A`. -/
noncomputable def l2OpNorm (A : Matrix α β ℝ) : ℝ := ‖A‖
theorem l2OpNorm_def (A : Matrix α β ℝ) : l2OpNorm A = ‖A‖ := rfl
theorem l2OpNorm_nonneg (A : Matrix α β ℝ) : 0 ≤ l2OpNorm A := norm_nonneg A
@[simp, grind =] theorem l2OpNorm_smul (c : ℝ) (A : Matrix α β ℝ) :
    l2OpNorm (c • A) = |c| * l2OpNorm A := by rw [l2OpNorm_def, norm_smul, Real.norm_eq_abs]; rfl
theorem abs_trace_transpose_mul_le_l2OpNorm_mul_nuclearNorm (G X : Matrix α β ℝ) :
    |(Gᵀ * X).trace| ≤ l2OpNorm G * X.nuclearNorm :=
  Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G X
theorem mem_nuclearNormSubdiff_iff_l2OpNorm {X G : Matrix α β ℝ} :
    G ∈ Matrix.nuclearNormSubdiff X ↔ l2OpNorm G ≤ 1 ∧ (Gᵀ * X).trace = X.nuclearNorm :=
  Matrix.mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq
end OperatorScope
private lemma permMatrix_transpose_mul_self {α α' : Type*} [Fintype α'] [DecidableEq α]
    (e : α' ≃ α) : (Matrix.of fun (i' : α') (i : α) ↦ if e i' = i then (1 : ℝ) else 0)ᵀ *
      (Matrix.of fun (i' : α') (i : α) ↦ if e i' = i then (1 : ℝ) else 0) = 1 := by
  let _ : Fintype α := Fintype.ofEquiv α' e; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_equiv e _ (fun k : α ↦ (if k = i then (1 : ℝ) else 0) * if k = j then 1 else 0)
    fun _ ↦ rfl]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Reindexing rows and columns by bijections preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_submatrix_equiv {α β α' β' : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype α'] [Fintype β'] [DecidableEq β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (Z : Matrix α β ℝ) :
    (Z.submatrix e₁ e₂).nuclearNorm = Z.nuclearNorm := by
  classical
  have hsub : Z.submatrix e₁ e₂ = (Matrix.of fun i' i ↦ if e₁ i' = i then (1 : ℝ) else 0) * Z *
      (Matrix.of fun j' j ↦ if e₂ j' = j then (1 : ℝ) else 0)ᵀ := by ext; simp [Matrix.mul_apply]
  rw [hsub,
    Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self (permMatrix_transpose_mul_self e₂),
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self (permMatrix_transpose_mul_self e₁)]
end MatrixNorms
section Activations
variable {α β ι κ : Type*}
/-- Coordinatewise ReLU `(v)_+` on vectors `v : α → ℝ`. -/
def reluVec (v : α → ℝ) : α → ℝ := fun i ↦ Real.relu (v i)
@[simp, grind =] theorem reluVec_apply (v : α → ℝ) (i : α) : reluVec v i = Real.relu (v i) := rfl
/-- Entrywise ReLU `(A)_+` on real matrices `A : Matrix α β ℝ`. -/
def reluMatrix (A : Matrix α β ℝ) : Matrix α β ℝ := A.map Real.relu
theorem reluMatrix_def (A : Matrix α β ℝ) : reluMatrix A = A.map Real.relu := rfl
@[simp, grind =] theorem reluMatrix_apply (A : Matrix α β ℝ) (i : α) (j : β) :
    reluMatrix A i j = Real.relu (A i j) := rfl
@[simp, grind =] theorem reluMatrix_zero : reluMatrix (0 : Matrix α β ℝ) = 0 := by ext; simp
theorem reluMatrix_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix α β ℝ) :
    reluMatrix (c • A) = c • reluMatrix A := by ext i j; exact Real.relu_smul_of_nonneg hc (A i j)
/-- Diagonal `{0, 1}` mask matrix `diag(1_{b_i})` associated with `b : ι → Bool`. -/
def diagMask [DecidableEq ι] (b : ι → Bool) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ if b i then 1 else 0
@[simp] theorem diagMask_apply [DecidableEq ι] (b : ι → Bool) (i j : ι) :
    diagMask b i j = if i = j then (if b i then 1 else 0) else 0 := by
  simp [diagMask, Matrix.diagonal_apply]
@[simp, grind =] theorem diagMask_transpose [DecidableEq ι] (b : ι → Bool) :
    (diagMask b)ᵀ = diagMask b := Matrix.diagonal_transpose _
@[simp, grind =] theorem diagMask_mul_apply [Fintype ι] [DecidableEq ι] (b : ι → Bool)
    (A : Matrix ι β ℝ) (i : ι) (j : β) : (diagMask b * A) i j = if b i then A i j else 0 := by
  rw [diagMask, Matrix.diagonal_mul]; split_ifs <;> ring
@[simp, grind =] theorem mul_diagMask_apply [Fintype ι] [DecidableEq ι] (A : Matrix α ι ℝ)
    (b : ι → Bool) (i : α) (j : ι) : (A * diagMask b) i j = if b j then A i j else 0 := by
  rw [diagMask, Matrix.mul_diagonal]; split_ifs <;> ring
@[simp, grind =] theorem diagMask_mulVec_apply [Fintype ι] [DecidableEq ι] (b : ι → Bool)
    (v : ι → ℝ) (i : ι) : (diagMask b *ᵥ v) i = if b i then v i else 0 := by
  rw [diagMask, Matrix.mulVec_diagonal]; split_ifs <;> ring
theorem diagMask_injective [DecidableEq ι] : Function.Injective (diagMask (ι := ι)) :=
  fun b₁ b₂ h ↦ funext fun i ↦ by
    have hi := congrFun (congrFun h i) i; simp only [diagMask_apply, ↓reduceIte] at hi
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all
/-- Sign pattern `i ↦ decide (0 ≤ (X *ᵥ u) i)` of a hyperplane direction `u` on data `X`. -/
noncomputable def signPatternOf [Fintype κ] (X : Matrix ι κ ℝ) (u : κ → ℝ) : ι → Bool :=
  let _ := Classical.propDecidable; fun i ↦ decide (0 ≤ (X *ᵥ u) i)
@[simp] theorem signPatternOf_eq_true_iff [Fintype κ] (X : Matrix ι κ ℝ) (u : κ → ℝ) (i : ι) :
    signPatternOf X u i = true ↔ 0 ≤ (X *ᵥ u) i := by classical simp [signPatternOf]
@[simp] theorem signPatternOf_eq_false_iff [Fintype κ] (X : Matrix ι κ ℝ) (u : κ → ℝ) (i : ι) :
    signPatternOf X u i = false ↔ (X *ᵥ u) i < 0 := by classical simp [signPatternOf]
/-- Fixed-gate diagonal ReLU mask `diag(1_{X h ≥ 0})` associated with gate vector `h`. -/
noncomputable def gatedMask [Fintype κ] [DecidableEq ι] (X : Matrix ι κ ℝ) (h : κ → ℝ) :
    Matrix ι ι ℝ := diagMask (signPatternOf X h)
theorem gatedMask_def [Fintype κ] [DecidableEq ι] (X : Matrix ι κ ℝ) (h : κ → ℝ) :
    gatedMask X h = diagMask (signPatternOf X h) := rfl
end Activations

/-! ### 2. Hyperplane Arrangements, Cone–ReLU Equivalence, and Sauer–Shelah Rank Bound -/
section HyperplaneArrangements
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Finite set of boolean hyperplane sign patterns `{1_{X u ≥ 0} : u ∈ ℝ^κ}` realized by `X`. -/
noncomputable def hyperplanePatterns (X : Matrix ι κ ℝ) : Finset (ι → Bool) :=
  let _ := Classical.decEq ι
  let _ : DecidablePred (fun b : ι → Bool ↦ ∃ u : κ → ℝ, signPatternOf X u = b) :=
    Classical.decPred _
  Finset.univ.filter fun b ↦ ∃ u : κ → ℝ, signPatternOf X u = b
@[simp] theorem mem_hyperplanePatterns_iff {X : Matrix ι κ ℝ} {b : ι → Bool} :
    b ∈ hyperplanePatterns X ↔ ∃ u : κ → ℝ, signPatternOf X u = b := by
  classical simp [hyperplanePatterns]
theorem signPatternOf_mem_hyperplanePatterns (X : Matrix ι κ ℝ) (u : κ → ℝ) :
    signPatternOf X u ∈ hyperplanePatterns X := mem_hyperplanePatterns_iff.mpr ⟨u, rfl⟩
theorem hyperplanePatterns_nonempty (X : Matrix ι κ ℝ) : (hyperplanePatterns X).Nonempty :=
  ⟨_, signPatternOf_mem_hyperplanePatterns X 0⟩
theorem card_hyperplanePatterns_le_two_pow (X : Matrix ι κ ℝ) :
    (hyperplanePatterns X).card ≤ 2 ^ Fintype.card ι := by
  classical exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
section DecidableRow
variable [DecidableEq ι]
/-- Finite set `D(X) = {diag(1_{X u ≥ 0}) : u ∈ ℝ^κ}` of diagonal arrangement matrices. -/
noncomputable def hyperplaneArrangements (X : Matrix ι κ ℝ) : Finset (Matrix ι ι ℝ) :=
  (hyperplanePatterns X).image diagMask
theorem card_hyperplaneArrangements_eq (X : Matrix ι κ ℝ) :
    (hyperplaneArrangements X).card = (hyperplanePatterns X).card :=
  Finset.card_image_of_injective _ diagMask_injective
omit [Fintype κ] in
/-- Halfspace cone constraint matrix `K_b := (2 D_b - I) X`. -/
def constraintMatrix (b : ι → Bool) (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  ((2 : ℝ) • diagMask b - 1) * X
omit [Fintype κ] in
@[simp, grind =] theorem constraintMatrix_apply (b : ι → Bool) (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    constraintMatrix b X i j = if b i then X i j else -X i j := by
  rw [constraintMatrix, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
    Matrix.smul_apply, diagMask_mul_apply, smul_eq_mul]; cases b i; · simp
  · simp; ring
@[simp, grind =] theorem constraintMatrix_mulVec_apply (b : ι → Bool) (X : Matrix ι κ ℝ)
    (u : κ → ℝ) (i : ι) :
    (constraintMatrix b X *ᵥ u) i = if b i then (X *ᵥ u) i else -(X *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct, constraintMatrix_apply]; cases b i <;> simp
theorem cone_nonneg_of_signPatternOf (X : Matrix ι κ ℝ) (u : κ → ℝ) (i : ι) :
    0 ≤ (constraintMatrix (signPatternOf X u) X *ᵥ u) i := by
  rw [constraintMatrix_mulVec_apply]; cases hb : signPatternOf X u i
  · simp [((signPatternOf_eq_false_iff X u i).mp hb).le]
  · simp [(signPatternOf_eq_true_iff X u i).mp hb]
theorem relu_mulVec_eq_diagMask_of_cone_nonneg {b : ι → Bool} {X : Matrix ι κ ℝ} {u : κ → ℝ}
    (h : ∀ i, 0 ≤ (constraintMatrix b X *ᵥ u) i) : reluVec (X *ᵥ u) = diagMask b *ᵥ (X *ᵥ u) := by
  ext i; have hi := h i; rw [constraintMatrix_mulVec_apply] at hi
  rw [reluVec_apply, diagMask_mulVec_apply]; cases hb : b i <;> rw [hb] at hi
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢; exact Real.relu_of_nonpos (neg_nonneg.mp hi)
  · simp only [↓reduceIte] at hi ⊢; exact Real.relu_of_nonneg hi
theorem vecMulVec_reluVec_mulVec_eq_of_cone_nonneg {q : Type*} {b : ι → Bool} {X : Matrix ι κ ℝ}
    {u : κ → ℝ} (v : q → ℝ) (h : ∀ i, 0 ≤ (constraintMatrix b X *ᵥ u) i) :
    Matrix.vecMulVec (reluVec (X *ᵥ u)) v = diagMask b * X * Matrix.vecMulVec u v := by
  rw [relu_mulVec_eq_diagMask_of_cone_nonneg h]; ext i j
  rw [Matrix.vecMulVec_apply, diagMask_mulVec_apply, Matrix.mul_apply]
  simp only [diagMask_mul_apply, Matrix.vecMulVec_apply]; cases b i; · simp
  · simp only [↓reduceIte, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
end DecidableRow
/-- **Sharp Sauer–Shelah rank bound on hyperplane sign patterns**. -/
theorem card_hyperplanePatterns_le_sum_choose (X : Matrix ι κ ℝ) :
    (hyperplanePatterns X).card ≤ ∑ k ∈ Finset.Iic X.rank, (Fintype.card ι).choose k := by
  classical
  let toSet : (ι → Bool) → Finset ι := fun b ↦ Finset.univ.filter fun i ↦ b i
  have htoSet_inj : Function.Injective toSet := fun b₁ b₂ h ↦ funext fun i ↦ by
    have hi := Finset.ext_iff.mp h i; simp only [toSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi; exact Bool.eq_iff_iff.mpr hi
  let 𝒜 : Finset (Finset ι) := (hyperplanePatterns X).image toSet
  have hvc : 𝒜.vcDim ≤ X.rank := by
    refine Finset.sup_le fun S hS ↦ ?_; rw [Finset.mem_shatterer] at hS; by_contra! hlt
    let res : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
      (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap.comp (LinearMap.funLeft ℝ ℝ Subtype.val)
    let T : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S := res.comp X.mulVecLin
    have hfinrank_le : Module.finrank ℝ (LinearMap.range T) ≤ X.rank := by
      rw [LinearMap.range_comp]; exact Submodule.finrank_map_le res (LinearMap.range X.mulVecLin)
    have horth_ne_bot : (LinearMap.range T)ᗮ ≠ ⊥ := fun hbot ↦ by
      rw [(Submodule.orthogonal_eq_bot_iff).mp hbot, finrank_top, finrank_euclideanSpace,
        Fintype.card_coe] at hfinrank_le; omega
    obtain ⟨lam, hlam_mem, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    obtain ⟨i₀, hi₀_nz⟩ : ∃ i₀ : S, lam.ofLp i₀ ≠ 0 := by
      by_contra! hall; exact hlam_ne ((WithLp.equiv 2 (S → ℝ)).injective (funext hall))
    let sgn : ℝ := if 0 < lam.ofLp i₀ then 1 else -1; let w : S → ℝ := fun i ↦ sgn * lam.ofLp i
    have hw_pos : 0 < w i₀ := by
      dsimp only [w, sgn]; split_ifs with hp; · linarith
      · linarith [lt_of_le_of_ne (not_lt.mp hp) hi₀_nz]
    have hw_orth (u : κ → ℝ) : ∑ i : S, w i * (X *ᵥ u) i.1 = 0 := by
      have h0 := (Submodule.mem_orthogonal' (LinearMap.range T) lam).mp hlam_mem (T u) ⟨u, rfl⟩
      rw [PiLp.inner_apply] at h0; have h0' : ∑ i : S, (X *ᵥ u) i.1 * lam.ofLp i = 0 := by
        simpa [RCLike.inner_apply, T, res] using h0
      rw [show ∑ i : S, w i * (X *ᵥ u) i.1 = sgn * ∑ i : S, (X *ᵥ u) i.1 * lam.ofLp i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring,
        h0', mul_zero]
    obtain ⟨A, hA_mem, hSA⟩ :=
      hS (Finset.filter_subset (fun j ↦ (if hj : j ∈ S then w ⟨j, hj⟩ else 0) ≤ 0) S)
    simp only [𝒜, Finset.mem_image, mem_hyperplanePatterns_iff] at hA_mem
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hA_mem; have hiff (i : S) : w i ≤ 0 ↔ 0 ≤ (X *ᵥ u) i.1 := by
      simpa only [Finset.mem_inter, i.2, true_and, toSet, Finset.mem_filter, Finset.mem_univ,
        signPatternOf_eq_true_iff, dite_true] using (Finset.ext_iff.mp hSA i.1).symm
    have hnonpos (i : S) : w i * (X *ᵥ u) i.1 ≤ 0 := by
      rcases le_or_gt (w i) 0 with hle | hgt
      · exact mul_nonpos_of_nonpos_of_nonneg hle ((hiff i).mp hle)
      · exact (mul_neg_of_pos_of_neg hgt
          (not_le.mp fun hge ↦ not_le_of_gt hgt ((hiff i).mpr hge))).le
    have hstrict : w i₀ * (X *ᵥ u) i₀.1 < 0 :=
      mul_neg_of_pos_of_neg hw_pos (not_le.mp fun hge ↦ not_le_of_gt hw_pos ((hiff i₀).mpr hge))
    linarith [hw_orth u, Finset.sum_nonpos (s := Finset.univ.erase i₀) (fun i _ ↦ hnonpos i),
      Finset.add_sum_erase Finset.univ (fun i : S ↦ w i * (X *ᵥ u) i.1) (Finset.mem_univ i₀)]
  rw [← Finset.card_image_of_injective _ htoSet_inj]
  exact 𝒜.card_le_card_shatterer.trans (𝒜.card_shatterer_le_sum_vcDim.trans
    (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)))
end HyperplaneArrangements

/-! ### 3. Constrained Nuclear Norm and Symmetry-Breaking Slice -/
section ConstrainedNuclearNorm
private lemma col_toLp_norm_eq_one {r' s' : Type*} [Fintype r'] [DecidableEq s']
    {Q : Matrix r' s' ℝ} (hQ : Qᵀ * Q = 1) (k : s') : ‖WithLp.toLp 2 (fun i : r' ↦ Q i k)‖ = 1 := by
  have hkk := congrFun (congrFun hQ k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, one_pow]
  simpa only [RCLike.inner_apply, conj_trivial] using hkk

section FixedShape
variable {μ p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
/-- Rank-one cone-constrained unit atoms `{u vᵀ : K u ≥ 0, ‖u vᵀ‖_* ≤ 1}`. -/
def constrainedNuclearAtoms (K : Matrix μ p ℝ) : Set (Matrix p q ℝ) :=
  {Z | ∃ (u : p → ℝ) (v : q → ℝ),
    (∀ i, 0 ≤ (K *ᵥ u) i) ∧ (Matrix.vecMulVec u v).nuclearNorm ≤ 1 ∧ Z = Matrix.vecMulVec u v}
theorem zero_mem_constrainedNuclearAtoms (K : Matrix μ p ℝ) :
    (0 : Matrix p q ℝ) ∈ constrainedNuclearAtoms K :=
  ⟨0, 0, fun _ ↦ by simp, by simp [show Matrix.vecMulVec (0 : p → ℝ) (0 : q → ℝ) = 0 by ext; simp],
    by ext; simp⟩
theorem constrainedNuclearAtoms_eq_unitBalls (K : Matrix μ p ℝ) :
    constrainedNuclearAtoms (q := q) K = {Z | ∃ (u : p → ℝ) (v : q → ℝ),
      (∀ i, 0 ≤ (K *ᵥ u) i) ∧ ‖WithLp.toLp 2 u‖ ≤ 1 ∧ ‖WithLp.toLp 2 v‖ ≤ 1 ∧
        Z = Matrix.vecMulVec u v} := by
  ext Z; refine ⟨?_, fun ⟨u, v, hKu, hu, hv, hZ⟩ ↦ ⟨u, v, hKu, ?_, hZ⟩⟩
  · rintro ⟨u, v, hKu, hnn, rfl⟩; rw [Matrix.nuclearNorm_vecMulVec] at hnn
    by_cases hu0 : ‖WithLp.toLp 2 u‖ = 0
    · have hu_eq : u = 0 := funext fun i ↦ congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hu0)) i
      exact ⟨0, 0, fun _ ↦ by simp, by simp, by simp, by ext; simp [hu_eq, Matrix.vecMulVec_apply]⟩
    · have hu_pos : 0 < ‖WithLp.toLp 2 u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      refine ⟨‖WithLp.toLp 2 u‖⁻¹ • u, ‖WithLp.toLp 2 u‖ • v, fun i ↦ ?_, ?_, ?_, ?_⟩
      · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hu_pos.le) (hKu i)
      · rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
          inv_mul_cancel₀ hu0]
      · rwa [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos]
      · ext i j; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        exact ((mul_div_cancel_right₀ (u i * v j) hu0).symm).trans (by ring)
  · rw [Matrix.nuclearNorm_vecMulVec]
    nlinarith [norm_nonneg (WithLp.toLp 2 u), norm_nonneg (WithLp.toLp 2 v)]

theorem isCompact_constrainedNuclearAtoms (K : Matrix μ p ℝ) :
    IsCompact (constrainedNuclearAtoms (q := q) K) := by
  rw [constrainedNuclearAtoms_eq_unitBalls]
  have hU_cl : IsClosed {u : EuclideanSpace ℝ p | ∀ i : μ, 0 ≤ (K *ᵥ u.ofLp) i} := by
    rw [show {u : EuclideanSpace ℝ p | ∀ i : μ, 0 ≤ (K *ᵥ u.ofLp) i} =
      ⋂ i : μ, {u : EuclideanSpace ℝ p | 0 ≤ ∑ j : p, K i j * u.ofLp j} by
        ext u; simp [Matrix.mulVec, dotProduct]]
    exact isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
  have hUV := (((isCompact_closedBall (0 : EuclideanSpace ℝ p) 1).inter_left hU_cl).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ q) 1)).image
    (f := fun uv : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ Matrix.vecMulVec uv.1.ofLp uv.2.ofLp)
    (continuous_matrix fun i j ↦ by
      change Continuous fun uv : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
        uv.1.ofLp i * uv.2.ofLp j; fun_prop)
  convert hUV using 1; ext Z; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists,
    Set.mem_prod, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨u, v, hKu, hu, hv, hZ⟩ ↦
      ⟨WithLp.toLp 2 u, WithLp.toLp 2 v, ⟨⟨hKu, hu⟩, hv⟩, hZ.symm⟩,
    fun ⟨u, v, ⟨⟨hKu, hu⟩, hv⟩, hZ⟩ ↦ ⟨u.ofLp, v.ofLp, hKu, hu, hv, hZ.symm⟩⟩
/-- Convex hull `C_K = conv(constrainedNuclearAtoms K)` (constrained nuclear unit ball). -/
def constrainedNuclearBall (K : Matrix μ p ℝ) : Set (Matrix p q ℝ) :=
  convexHull ℝ (constrainedNuclearAtoms K)
theorem subset_constrainedNuclearBall (K : Matrix μ p ℝ) :
    constrainedNuclearAtoms (q := q) K ⊆ constrainedNuclearBall K := subset_convexHull ℝ _
theorem zero_mem_constrainedNuclearBall (K : Matrix μ p ℝ) :
    (0 : Matrix p q ℝ) ∈ constrainedNuclearBall K :=
  subset_constrainedNuclearBall K (zero_mem_constrainedNuclearAtoms K)
theorem convex_constrainedNuclearBall (K : Matrix μ p ℝ) :
    Convex ℝ (constrainedNuclearBall (q := q) K) := convex_convexHull ℝ _
theorem isCompact_constrainedNuclearBall (K : Matrix μ p ℝ) :
    IsCompact (constrainedNuclearBall (q := q) K) :=
  (isCompact_constrainedNuclearAtoms K).convexHull
theorem constrainedNuclearBall_subset_nuclearUnitBall (K : Matrix μ p ℝ) :
    ∀ Z ∈ constrainedNuclearBall (q := q) K, Z.nuclearNorm ≤ 1 := by
  have hsub : constrainedNuclearBall (q := q) K ⊆ {Z | Z.nuclearNorm ≤ 1} :=
    convexHull_min (fun _ ⟨_, _, _, hnn, hZ⟩ ↦ hZ ▸ hnn)
      (by simpa using Matrix.convexOn_nuclearNorm.convex_le 1); exact fun Z hZ ↦ hsub hZ
theorem smul_mem_constrainedNuclearBall_of_mem_Icc {K : Matrix μ p ℝ} {Z : Matrix p q ℝ} {c : ℝ}
    (hc : c ∈ Set.Icc 0 1) (hZ : Z ∈ constrainedNuclearBall K) :
    c • Z ∈ constrainedNuclearBall K := by
  simpa using (convex_constrainedNuclearBall K) hZ (zero_mem_constrainedNuclearBall K)
    hc.1 (sub_nonneg.mpr hc.2) (add_sub_cancel c 1)
/-- Extended Minkowski gauge `inf {t ≥ 0 : Z ∈ t C_K} ∈ ℝ≥0∞` of `constrainedNuclearBall K`. -/
noncomputable def constrainedNuclearENorm (K : Matrix μ p ℝ) (Z : Matrix p q ℝ) : ℝ≥0∞ :=
  egauge ℝ≥0 (constrainedNuclearBall K) Z
/-- Feasible cone `{Z : constrainedNuclearENorm K Z ≠ ⊤}` where `Z ∈ ℝ_{≥ 0} · C_K`. -/
def constrainedNuclearCone (K : Matrix μ p ℝ) : Set (Matrix p q ℝ) :=
  {Z | constrainedNuclearENorm K Z ≠ ⊤}
/-- Real-valued constrained nuclear norm `(constrainedNuclearENorm K Z).toReal`. -/
noncomputable def constrainedNuclearNorm (K : Matrix μ p ℝ) (Z : Matrix p q ℝ) : ℝ :=
  (constrainedNuclearENorm K Z).toReal
theorem constrainedNuclearENorm_le_of_mem_smul {K : Matrix μ p ℝ} {Z : Matrix p q ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hZ : Z ∈ t • constrainedNuclearBall K) :
    constrainedNuclearENorm K Z ≤ ENNReal.ofReal t := by
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg ht]; exact egauge_le_of_mem_smul hZ
theorem mem_constrainedNuclearCone_iff {K : Matrix μ p ℝ} {Z : Matrix p q ℝ} :
    Z ∈ constrainedNuclearCone K ↔ ∃ t : ℝ, 0 ≤ t ∧ Z ∈ t • constrainedNuclearBall K := by
  simp only [constrainedNuclearCone, Set.mem_ofPred_eq, constrainedNuclearENorm, ne_eq,
    egauge_eq_top, not_forall, not_not]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, c.2, hc⟩, fun ⟨t, ht, hZ⟩ ↦ ⟨⟨t, ht⟩, hZ⟩⟩
@[simp, grind =] theorem constrainedNuclearENorm_zero (K : Matrix μ p ℝ) :
    constrainedNuclearENorm K (0 : Matrix p q ℝ) = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : (0 : Matrix p q ℝ) ∈ (0 : ℝ) • constrainedNuclearBall K :=
    ⟨0, zero_mem_constrainedNuclearBall K, zero_smul _ _⟩
  simpa using constrainedNuclearENorm_le_of_mem_smul le_rfl h0
theorem zero_mem_constrainedNuclearCone (K : Matrix μ p ℝ) :
    (0 : Matrix p q ℝ) ∈ constrainedNuclearCone K := by simp [constrainedNuclearCone]
@[simp, grind =] theorem constrainedNuclearNorm_zero (K : Matrix μ p ℝ) :
    constrainedNuclearNorm K (0 : Matrix p q ℝ) = 0 := by simp [constrainedNuclearNorm]
theorem constrainedNuclearNorm_nonneg (K : Matrix μ p ℝ) (Z : Matrix p q ℝ) :
    0 ≤ constrainedNuclearNorm K Z := ENNReal.toReal_nonneg
/-- Exact attainment of the Minkowski gauge on `constrainedNuclearBall K`. -/
theorem mem_smul_constrainedNuclearBall_of_mem_cone {K : Matrix μ p ℝ} {Z : Matrix p q ℝ}
    (hZ : Z ∈ constrainedNuclearCone K) :
    Z ∈ constrainedNuclearNorm K Z • constrainedNuclearBall K := by
  set r : ℝ := constrainedNuclearNorm K Z; have hr_nn : 0 ≤ r := constrainedNuclearNorm_nonneg K Z
  have hr_coe : ENNReal.ofReal r = constrainedNuclearENorm K Z := ENNReal.ofReal_toReal hZ
  let W : Set (ℝ × Matrix p q ℝ) :=
    (Set.Icc 0 (r + 1) ×ˢ constrainedNuclearBall K) ∩ {p | p.1 • p.2 = Z}
  have hcl : IsClosed (Prod.fst '' W) :=
    (((isCompact_Icc.prod (isCompact_constrainedNuclearBall K)).inter_right
      (isClosed_eq (continuous_fst.smul continuous_snd) continuous_const)).image
        continuous_fst).isClosed; have hr_mem : r ∈ closure (Prod.fst '' W) := by
    rw [Metric.mem_closure_iff]; intro ε hε; set δ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
    obtain ⟨c, ⟨B, hB, hZB⟩, hc_ub⟩ := egauge_lt_iff.mp (hr_coe ▸
      (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hr_nn hδ)).mpr (by linarith))
    have hc_lo : r ≤ (c : ℝ) := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp
      (hr_coe ▸ egauge_le_of_mem_smul ⟨B, hB, hZB⟩); have hc_hi : (c : ℝ) < r + δ := by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ r + δ)] using
        ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hc_ub
    refine ⟨(c : ℝ), ⟨(c, B), ⟨⟨⟨c.2, by linarith [min_le_right (ε / 2) 1]⟩, hB⟩, hZB⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [min_le_left (ε / 2) 1]
  rw [hcl.closure_eq] at hr_mem
  obtain ⟨⟨_, B⟩, ⟨⟨_, hB⟩, htB⟩, htr⟩ := hr_mem; dsimp only at htr htB; exact ⟨B, hB, htr ▸ htB⟩
/-- Attainment of the Minkowski-gauge constrained nuclear norm: for every `Z` in
`constrainedNuclearCone K`, `constrainedNuclearNorm K Z` is the least nonnegative `t` satisfying
`Z ∈ t • constrainedNuclearBall K`. -/
theorem isLeast_constrainedNuclearNorm {K : Matrix μ p ℝ} {Z : Matrix p q ℝ}
    (hZ : Z ∈ constrainedNuclearCone K) :
    IsLeast {t : ℝ | 0 ≤ t ∧ Z ∈ t • constrainedNuclearBall K} (constrainedNuclearNorm K Z) :=
  ⟨⟨constrainedNuclearNorm_nonneg K Z, mem_smul_constrainedNuclearBall_of_mem_cone hZ⟩,
    fun _ ⟨ht, hZt⟩ ↦ ENNReal.toReal_ofReal ht ▸
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (constrainedNuclearENorm_le_of_mem_smul ht hZt)⟩
theorem mem_constrainedNuclearCone_and_norm_le_iff {K : Matrix μ p ℝ} {Z : Matrix p q ℝ} {t : ℝ}
    (ht : 0 ≤ t) : (Z ∈ constrainedNuclearCone K ∧ constrainedNuclearNorm K Z ≤ t) ↔
      Z ∈ t • constrainedNuclearBall K := by
  refine ⟨fun ⟨hZ, hle⟩ ↦ ?_, fun hZt ↦ ⟨mem_constrainedNuclearCone_iff.mpr ⟨t, ht, hZt⟩,
    (isLeast_constrainedNuclearNorm (mem_constrainedNuclearCone_iff.mpr ⟨t, ht, hZt⟩)).2
      ⟨ht, hZt⟩⟩⟩
  obtain ⟨B, hB, hZB⟩ := mem_smul_constrainedNuclearBall_of_mem_cone hZ; dsimp only at hZB
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [← hZB, le_antisymm hle (constrainedNuclearNorm_nonneg K Z), zero_smul]
    exact ⟨0, zero_mem_constrainedNuclearBall K, zero_smul _ _⟩
  · refine ⟨(constrainedNuclearNorm K Z / t) • B, smul_mem_constrainedNuclearBall_of_mem_Icc
      ⟨div_nonneg (constrainedNuclearNorm_nonneg K Z) ht, (div_le_one ht_pos).mpr hle⟩ hB, ?_⟩
    dsimp only; rw [smul_smul, mul_div_cancel₀ _ ht_pos.ne', hZB]
theorem nuclearNorm_le_constrainedNuclearNorm {K : Matrix μ p ℝ} {Z : Matrix p q ℝ}
    (hZ : Z ∈ constrainedNuclearCone K) : Z.nuclearNorm ≤ constrainedNuclearNorm K Z := by
  obtain ⟨B, hB, hZB⟩ := mem_smul_constrainedNuclearBall_of_mem_cone hZ; dsimp only at hZB
  calc Z.nuclearNorm = (constrainedNuclearNorm K Z • B).nuclearNorm := by conv_lhs => rw [← hZB]
    _ = constrainedNuclearNorm K Z * B.nuclearNorm := by
          rw [Matrix.nuclearNorm_smul, abs_of_nonneg (constrainedNuclearNorm_nonneg K Z)]
    _ ≤ constrainedNuclearNorm K Z := mul_le_of_le_one_right (constrainedNuclearNorm_nonneg K Z)
          (constrainedNuclearBall_subset_nuclearUnitBall K B hB)

private lemma vecMulVec_mem_smul_ball_of_cone_nonneg {K : Matrix μ p ℝ} {u : p → ℝ}
    (hu : ∀ i, 0 ≤ (K *ᵥ u) i) (v : q → ℝ) : Matrix.vecMulVec u v ∈
      (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) • constrainedNuclearBall K := by
  set r := ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖
  have hr : (Matrix.vecMulVec u v).nuclearNorm = r := Matrix.nuclearNorm_vecMulVec u v
  by_cases hr0 : r = 0
  · rw [Matrix.nuclearNorm_eq_zero_iff.mp (hr.trans hr0), hr0]
    exact ⟨0, zero_mem_constrainedNuclearBall K, zero_smul _ _⟩
  · have hr_pos := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hr0)
    have hsmul : Matrix.vecMulVec u (r⁻¹ • v) = r⁻¹ • Matrix.vecMulVec u v := by
      ext i j; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    refine ⟨Matrix.vecMulVec u (r⁻¹ • v), subset_constrainedNuclearBall K ⟨u, r⁻¹ • v, hu, ?_,
      rfl⟩, by dsimp only; rw [hsmul, smul_inv_smul₀ hr0]⟩
    rw [hsmul, Matrix.nuclearNorm_smul, hr, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr0]
theorem vecMulVec_mem_constrainedNuclearCone {K : Matrix μ p ℝ} {u : p → ℝ}
    (hu : ∀ i, 0 ≤ (K *ᵥ u) i) (v : q → ℝ) : Matrix.vecMulVec u v ∈ constrainedNuclearCone K :=
  ((mem_constrainedNuclearCone_and_norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (vecMulVec_mem_smul_ball_of_cone_nonneg hu v)).1
theorem constrainedNuclearNorm_vecMulVec_of_cone_nonneg {K : Matrix μ p ℝ} {u : p → ℝ}
    (hu : ∀ i, 0 ≤ (K *ᵥ u) i) (v : q → ℝ) :
    constrainedNuclearNorm K (Matrix.vecMulVec u v) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hmem := (mem_constrainedNuclearCone_and_norm_le_iff
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (vecMulVec_mem_smul_ball_of_cone_nonneg hu v)
  exact le_antisymm hmem.2 (Matrix.nuclearNorm_vecMulVec u v ▸
    nuclearNorm_le_constrainedNuclearNorm hmem.1)

theorem smul_mem_constrainedNuclearCone {K : Matrix μ p ℝ} {Z : Matrix p q ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hZ : Z ∈ constrainedNuclearCone K) : c • Z ∈ constrainedNuclearCone K := by
  obtain ⟨t, ht, B, hB, hZB⟩ := mem_constrainedNuclearCone_iff.mp hZ; dsimp only at hZB
  exact mem_constrainedNuclearCone_iff.mpr
    ⟨c * t, mul_nonneg hc ht, B, hB, by dsimp only; rw [mul_smul, hZB]⟩
theorem constrainedNuclearNorm_smul_of_nonneg (K : Matrix μ p ℝ) {c : ℝ} (hc : 0 ≤ c)
    {Z : Matrix p q ℝ} (hZ : Z ∈ constrainedNuclearCone K) :
    constrainedNuclearNorm K (c • Z) = c * constrainedNuclearNorm K Z := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  obtain ⟨B, hB, hZB⟩ := mem_smul_constrainedNuclearBall_of_mem_cone hZ; dsimp only at hZB
  obtain ⟨B', hB', hcZB⟩ :=
    mem_smul_constrainedNuclearBall_of_mem_cone (smul_mem_constrainedNuclearCone hc hZ)
  dsimp only at hcZB; exact le_antisymm (((mem_constrainedNuclearCone_and_norm_le_iff
      (mul_nonneg hc (constrainedNuclearNorm_nonneg K Z))).mpr
        ⟨B, hB, by dsimp only; rw [mul_smul, hZB]⟩).2)
    ((le_inv_mul_iff₀ hc_pos).mp (((mem_constrainedNuclearCone_and_norm_le_iff
      (mul_nonneg (inv_nonneg.mpr hc) (constrainedNuclearNorm_nonneg K _))).mpr
        ⟨B', hB', by dsimp only; rw [mul_smul, hcZB, inv_smul_smul₀ hc_pos.ne']⟩).2))
theorem constrainedNuclearENorm_smul (K : Matrix μ p ℝ) {c : ℝ} (hc : 0 < c) (Z : Matrix p q ℝ) :
    constrainedNuclearENorm K (c • Z) = ENNReal.ofReal c * constrainedNuclearENorm K Z := by
  by_cases hZ : Z ∈ constrainedNuclearCone K
  · have hcZ := smul_mem_constrainedNuclearCone hc.le hZ
    exact (ENNReal.ofReal_toReal hcZ).symm.trans ((congrArg ENNReal.ofReal
      (constrainedNuclearNorm_smul_of_nonneg K hc.le hZ)).trans
        ((ENNReal.ofReal_mul hc.le).trans (congrArg _ (ENNReal.ofReal_toReal hZ))))
  · have hcZ : c • Z ∉ constrainedNuclearCone K := fun hmem ↦ hZ (by
      simpa [inv_smul_smul₀ hc.ne'] using
        smul_mem_constrainedNuclearCone (inv_nonneg.mpr hc.le) hmem)
    simp only [constrainedNuclearCone, Set.mem_ofPred_eq, not_not] at hZ hcZ
    rw [hcZ, hZ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

/-- Subadditivity of `constrainedNuclearENorm K` on all of `Matrix p q ℝ`. -/
theorem constrainedNuclearENorm_add_le (K : Matrix μ p ℝ) (Z₁ Z₂ : Matrix p q ℝ) :
    constrainedNuclearENorm K (Z₁ + Z₂) ≤
      constrainedNuclearENorm K Z₁ + constrainedNuclearENorm K Z₂ := by
  by_cases h₁ : Z₁ ∈ constrainedNuclearCone K
  · by_cases h₂ : Z₂ ∈ constrainedNuclearCone K
    · obtain ⟨B₁, hB₁, hZB₁⟩ := mem_smul_constrainedNuclearBall_of_mem_cone h₁
      obtain ⟨B₂, hB₂, hZB₂⟩ := mem_smul_constrainedNuclearBall_of_mem_cone h₂
      dsimp only at hZB₁ hZB₂; set t₁ := constrainedNuclearNorm K Z₁
      set t₂ := constrainedNuclearNorm K Z₂; have ht₁ : 0 ≤ t₁ := constrainedNuclearNorm_nonneg K Z₁
      have ht₂ : 0 ≤ t₂ := constrainedNuclearNorm_nonneg K Z₂
      have hsum_mem : Z₁ + Z₂ ∈ (t₁ + t₂) • constrainedNuclearBall K := by
        rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with h0 | hpos
        · rw [← h0, ← hZB₁, ← hZB₂, show t₁ = 0 by linarith, show t₂ = 0 by linarith,
            zero_smul, zero_smul, add_zero]
          exact ⟨0, zero_mem_constrainedNuclearBall K, zero_smul _ _⟩
        · refine ⟨(t₁ / (t₁ + t₂)) • B₁ + (t₂ / (t₁ + t₂)) • B₂,
            (convex_constrainedNuclearBall K) hB₁ hB₂
              (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le) (by field_simp [hpos.ne']), ?_⟩
          dsimp only; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne', hZB₁, hZB₂]
      calc constrainedNuclearENorm K (Z₁ + Z₂) ≤ ENNReal.ofReal (t₁ + t₂) :=
            constrainedNuclearENorm_le_of_mem_smul (add_nonneg ht₁ ht₂) hsum_mem
        _ = constrainedNuclearENorm K Z₁ + constrainedNuclearENorm K Z₂ := by
            rw [ENNReal.ofReal_add ht₁ ht₂]; dsimp only [t₁, t₂, constrainedNuclearNorm]
            rw [ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂]
    · simp only [constrainedNuclearCone, Set.mem_ofPred_eq, not_not] at h₂; simp [h₂]
  · simp only [constrainedNuclearCone, Set.mem_ofPred_eq, not_not] at h₁; simp [h₁]
theorem add_mem_constrainedNuclearCone {K : Matrix μ p ℝ} {Z₁ Z₂ : Matrix p q ℝ}
    (h₁ : Z₁ ∈ constrainedNuclearCone K) (h₂ : Z₂ ∈ constrainedNuclearCone K) :
    Z₁ + Z₂ ∈ constrainedNuclearCone K := fun htop ↦ by
  have hle := constrainedNuclearENorm_add_le K Z₁ Z₂
  rw [htop, top_le_iff, ENNReal.add_eq_top] at hle; exact hle.elim h₁ h₂
theorem constrainedNuclearNorm_add_le {K : Matrix μ p ℝ} {Z₁ Z₂ : Matrix p q ℝ}
    (h₁ : Z₁ ∈ constrainedNuclearCone K) (h₂ : Z₂ ∈ constrainedNuclearCone K) :
    constrainedNuclearNorm K (Z₁ + Z₂) ≤
      constrainedNuclearNorm K Z₁ + constrainedNuclearNorm K Z₂ :=
  ENNReal.toReal_add h₁ h₂ ▸ ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
    (constrainedNuclearENorm_add_le K Z₁ Z₂)
theorem sum_mem_constrainedNuclearCone {ι : Type*} {K : Matrix μ p ℝ} (s : Finset ι)
    {f : ι → Matrix p q ℝ} (hf : ∀ i ∈ s, f i ∈ constrainedNuclearCone K) :
    (∑ i ∈ s, f i) ∈ constrainedNuclearCone K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mem_constrainedNuclearCone]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact add_mem_constrainedNuclearCone (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem constrainedNuclearNorm_sum_le {ι : Type*} {K : Matrix μ p ℝ} (s : Finset ι)
    {f : ι → Matrix p q ℝ} (hf : ∀ i ∈ s, f i ∈ constrainedNuclearCone K) :
    constrainedNuclearNorm K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, constrainedNuclearNorm K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (constrainedNuclearNorm_add_le (hf a (Finset.mem_insert_self a t))
      (sum_mem_constrainedNuclearCone t ht)).trans (add_le_add_right (ih ht) _)

private lemma mem_cone_and_norm_le_zero_left (Z : Matrix p q ℝ) :
    Z ∈ constrainedNuclearCone (0 : Matrix μ p ℝ) ∧
      constrainedNuclearNorm (0 : Matrix μ p ℝ) Z ≤ Z.nuclearNorm := by
  obtain ⟨U, V, σ, hU, hV, hσ, hZ_svd⟩ := Matrix.exists_compactSVD_pos Z
  have hsum_σ : ∑ k : Fin Z.rank, σ k = Z.nuclearNorm := by
    conv_rhs => rw [hZ_svd]
    exact (Matrix.nuclearNorm_of_svd hU hV fun k ↦ (hσ k).le).symm
  let f : Fin Z.rank → Matrix p q ℝ :=
    fun k ↦ σ k • Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k)
  have hdecomp : Z = ∑ k : Fin Z.rank, f k := by
    ext i j; conv_lhs => rw [hZ_svd]
    rw [Matrix.mul_apply, Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; simp only [f, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]; ring
  have hf_cone (k : Fin Z.rank) : f k ∈ constrainedNuclearCone (0 : Matrix μ p ℝ) :=
    smul_mem_constrainedNuclearCone (hσ k).le
      (vecMulVec_mem_constrainedNuclearCone (fun _ ↦ by simp) _)
  refine ⟨hdecomp ▸ sum_mem_constrainedNuclearCone Finset.univ (fun k _ ↦ hf_cone k), ?_⟩
  rw [← hsum_σ]; conv_lhs => rw [hdecomp]
  refine (constrainedNuclearNorm_sum_le Finset.univ (fun k _ ↦ hf_cone k)).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [constrainedNuclearNorm_smul_of_nonneg _ (hσ k).le
    (vecMulVec_mem_constrainedNuclearCone (fun _ ↦ by simp) _),
    constrainedNuclearNorm_vecMulVec_of_cone_nonneg (fun _ ↦ by simp),
    col_toLp_norm_eq_one hU k, col_toLp_norm_eq_one hV k, mul_one, mul_one]
@[simp] theorem constrainedNuclearCone_zero :
    constrainedNuclearCone (0 : Matrix μ p ℝ) = (Set.univ : Set (Matrix p q ℝ)) :=
  Set.eq_univ_of_forall fun Z ↦ (mem_cone_and_norm_le_zero_left Z).1
/-- When `K = 0` (linear activation), `constrainedNuclearNorm 0 Z = Z.nuclearNorm`. -/
@[simp] theorem constrainedNuclearNorm_zero_left (Z : Matrix p q ℝ) :
    constrainedNuclearNorm (0 : Matrix μ p ℝ) Z = Z.nuclearNorm :=
  le_antisymm (mem_cone_and_norm_le_zero_left Z).2
    (nuclearNorm_le_constrainedNuclearNorm (mem_cone_and_norm_le_zero_left Z).1)
end FixedShape

private lemma constrainedNuclearENorm_submatrix_right_le {μ p a b : Type*} [Fintype p]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (K : Matrix μ p ℝ) (π : b ≃ a)
    (M : Matrix p a ℝ) :
    constrainedNuclearENorm K (M.submatrix id π) ≤ constrainedNuclearENorm K M := by
  let f : Matrix p a ℝ →ₗ[ℝ] Matrix p b ℝ :=
    { toFun := fun A ↦ A.submatrix id π, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmaps : Set.MapsTo f (constrainedNuclearBall (q := a) K)
      (constrainedNuclearBall (q := b) K) := by
    refine convexHull_min ?_ ((convex_constrainedNuclearBall K).linear_preimage f)
    rw [constrainedNuclearAtoms_eq_unitBalls]; rintro _ ⟨u, v, hKu, hu, hv, rfl⟩
    refine subset_constrainedNuclearBall K ?_; rw [constrainedNuclearAtoms_eq_unitBalls]
    refine ⟨u, v ∘ π, hKu, hu, ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_).trans_le hv,
      by ext; rfl⟩
    simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Function.comp_apply]; exact Fintype.sum_equiv π _ _ fun _ ↦ rfl
  refine le_iInf₂ fun c ⟨B, hB, hMB⟩ ↦ egauge_le_of_mem_smul ⟨f B, hmaps hB, ?_⟩
  dsimp only at hMB ⊢; rw [NNReal.smul_def, ← map_smul, ← NNReal.smul_def, hMB]; rfl
theorem constrainedNuclearENorm_submatrix_right {μ p q q' : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype q'] [DecidableEq q'] (K : Matrix μ p ℝ) (Z : Matrix p q ℝ)
    (e : q' ≃ q) : constrainedNuclearENorm K (Z.submatrix id e) = constrainedNuclearENorm K Z := by
  refine le_antisymm (constrainedNuclearENorm_submatrix_right_le K e Z) ?_
  simpa [show (Z.submatrix id e).submatrix id e.symm = Z by ext; simp] using
    constrainedNuclearENorm_submatrix_right_le K e.symm (Z.submatrix id e)
theorem mem_constrainedNuclearCone_submatrix_right {μ p q q' : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype q'] [DecidableEq q'] (K : Matrix μ p ℝ) (Z : Matrix p q ℝ)
    (e : q' ≃ q) : Z.submatrix id e ∈ constrainedNuclearCone K ↔ Z ∈ constrainedNuclearCone K := by
  simp [constrainedNuclearCone, constrainedNuclearENorm_submatrix_right]
theorem constrainedNuclearNorm_submatrix_right {μ p q q' : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype q'] [DecidableEq q'] (K : Matrix μ p ℝ) (Z : Matrix p q ℝ)
    (e : q' ≃ q) : constrainedNuclearNorm K (Z.submatrix id e) = constrainedNuclearNorm K Z := by
  simp [constrainedNuclearNorm, constrainedNuclearENorm_submatrix_right]

private lemma norm_toLp_fin_two (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ = √(a ^ 2 + b ^ 2) :=
  (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity)]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, sq])
private lemma cone_fin_two_vecMulVec {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    Matrix.vecMulVec ![a, b] ![0, c] ∈ constrainedNuclearCone (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      constrainedNuclearNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.vecMulVec ![a, b] ![0, c]) = √(a ^ 2 + b ^ 2) * |c| := by
  have hc : ∀ i : Fin 2, 0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![a, b]) i := fun i ↦ by
    fin_cases i <;> simp [ha, hb]
  refine ⟨vecMulVec_mem_constrainedNuclearCone hc _, ?_⟩
  rw [constrainedNuclearNorm_vecMulVec_of_cone_nonneg hc, norm_toLp_fin_two, norm_toLp_fin_two,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
/-- Positive-orthant `2 × 2` benchmark matrix `[[0, 1/√2], [0, 1/√2]]` on the `z_3 = 0` slice. -/
noncomputable def fig2PosMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (Real.sqrt 2)⁻¹], ![0, (Real.sqrt 2)⁻¹]]
/-- Sign-changing `2 × 2` benchmark matrix `[[0, 1/√2], [0, -1/√2]]` on the `z_3 = 0` slice. -/
noncomputable def fig2NegMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (Real.sqrt 2)⁻¹], ![0, -(Real.sqrt 2)⁻¹]]

/-- **Symmetry breaking of the constrained nuclear norm on the `2 × 2`, `z_3 = 0` slice**. -/
theorem fig2_constrainedNuclearNorm_symmetry_breaking :
    fig2PosMatrix 1 0 = 0 ∧ fig2NegMatrix 1 0 = 0 ∧
      fig2PosMatrix.nuclearNorm = 1 ∧ fig2NegMatrix.nuclearNorm = 1 ∧
      fig2PosMatrix ∈ constrainedNuclearAtoms (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      fig2NegMatrix ∉ constrainedNuclearAtoms (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      constrainedNuclearNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) fig2PosMatrix = 1 ∧
      constrainedNuclearNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) fig2NegMatrix = Real.sqrt 2 ∧
      1 < constrainedNuclearNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) fig2NegMatrix := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); have hs2_ne := hs2_pos.ne'
  have hinv_nn : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr hs2_pos.le
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpos_vec : fig2PosMatrix = Matrix.vecMulVec ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fig2PosMatrix, Matrix.vecMulVec_apply]
  have hneg_vec :
      fig2NegMatrix = Matrix.vecMulVec ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fig2NegMatrix, Matrix.vecMulVec_apply]
  have hpos_nn : fig2PosMatrix.nuclearNorm = 1 := by
    rw [hpos_vec, Matrix.nuclearNorm_vecMulVec, norm_toLp_fin_two, norm_toLp_fin_two, hinv_sq]; simp
  have hneg_nn : fig2NegMatrix.nuclearNorm = 1 := by
    rw [hneg_vec, Matrix.nuclearNorm_vecMulVec, norm_toLp_fin_two, norm_toLp_fin_two, neg_sq,
      hinv_sq]; simp
  have hpos_atom : fig2PosMatrix ∈ constrainedNuclearAtoms I₂ :=
    ⟨_, _, fun i ↦ by fin_cases i <;> simp [I₂, hinv_nn], hpos_vec ▸ hpos_nn.le, hpos_vec⟩
  have hneg_not_atom : fig2NegMatrix ∉ constrainedNuclearAtoms I₂ := by
    rintro ⟨u, v, hu, _, hZ⟩
    have h01 := (congrFun (congrFun hZ 0) 1).symm; have h11 := (congrFun (congrFun hZ 1) 1).symm
    simp only [fig2NegMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.vecMulVec_apply] at h01 h11
    have hv1_pos : 0 < v 1 := by
      by_contra! hv1_le
      linarith [mul_nonpos_of_nonneg_of_nonpos (by simpa [I₂] using hu 0) hv1_le,
        inv_pos.mpr hs2_pos]
    linarith [mul_nonneg (by simpa [I₂] using hu 1) hv1_pos.le, inv_pos.mpr hs2_pos]
  have hpos_cn : constrainedNuclearNorm I₂ fig2PosMatrix = 1 := by
    rw [hpos_vec, (cone_fin_two_vecMulVec hinv_nn hinv_nn 1).2, hinv_sq]; simp
  have hneg_cn : constrainedNuclearNorm I₂ fig2NegMatrix = Real.sqrt 2 := by
    have hdecomp : fig2NegMatrix = Matrix.vecMulVec ![1, 0] ![0, (Real.sqrt 2)⁻¹] +
        Matrix.vecMulVec ![0, 1] ![0, -(Real.sqrt 2)⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [fig2NegMatrix]
    have h1 := cone_fin_two_vecMulVec zero_le_one le_rfl (Real.sqrt 2)⁻¹
    have h2 := cone_fin_two_vecMulVec le_rfl zero_le_one (-(Real.sqrt 2)⁻¹)
    have hupper : constrainedNuclearNorm I₂ fig2NegMatrix ≤ Real.sqrt 2 := by
      calc constrainedNuclearNorm I₂ fig2NegMatrix
          ≤ _ + _ := hdecomp ▸ constrainedNuclearNorm_add_le h1.1 h2.1
        _ = (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ := by
              rw [h1.2, h2.2, abs_neg, abs_of_nonneg hinv_nn]; norm_num
        _ = Real.sqrt 2 := by
              field_simp [hs2_ne]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    let ℓ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ M 0 1 - M 1 1, map_add' := fun _ _ ↦ by simp; ring,
        map_smul' := fun _ _ ↦ by simp; ring }
    have hlp_sq (w : Fin 2 → ℝ) (hw : ‖WithLp.toLp 2 w‖ ≤ 1) : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
      have h : ‖WithLp.toLp 2 w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 w)]
      rwa [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, ← sq, ← sq] at h
    have hball_sub : constrainedNuclearBall I₂ ⊆ {M : Matrix (Fin 2) (Fin 2) ℝ | ℓ M ≤ 1} := by
      refine convexHull_min ?_ (by simpa using (ℓ.convexOn convex_univ).convex_le 1)
      rw [constrainedNuclearAtoms_eq_unitBalls]; rintro _ ⟨u, v, hu, hnu, hnv, rfl⟩
      change u 0 * v 1 - u 1 * v 1 ≤ 1; have hprod_sq : ((u 0 - u 1) * v 1) ^ 2 ≤ 1 := by
        rw [mul_pow]; nlinarith [hlp_sq u hnu, hlp_sq v hnv,
          mul_nonneg (by simpa [I₂] using hu 0) (by simpa [I₂] using hu 1),
          sq_nonneg (v 0), sq_nonneg (u 0 - u 1), sq_nonneg (v 1)]
      nlinarith [sq_nonneg ((u 0 - u 1) * v 1 - 1)]
    obtain ⟨B, hB, hZB⟩ := mem_smul_constrainedNuclearBall_of_mem_cone
      (hdecomp ▸ add_mem_constrainedNuclearCone h1.1 h2.1); dsimp only at hZB
    have hℓZ : ℓ fig2NegMatrix = Real.sqrt 2 := by
      change (Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹ = Real.sqrt 2
      field_simp [hs2_ne]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hℓ_smul : ℓ fig2NegMatrix = constrainedNuclearNorm I₂ fig2NegMatrix * ℓ B := by
      conv_lhs => rw [← hZB]; rw [map_smul, smul_eq_mul]
    exact le_antisymm hupper (by nlinarith [show ℓ B ≤ 1 from hball_sub hB,
      constrainedNuclearNorm_nonneg I₂ fig2NegMatrix])
  have hgt1 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨rfl, rfl, hpos_nn, hneg_nn, hpos_atom, hneg_not_atom, hpos_cn, hneg_cn,
    hneg_cn.symm ▸ hgt1⟩
end ConstrainedNuclearNorm

/-! ### 4. Two-Layer Linear, ReLU, and Gated-ReLU MLP Background Objectives -/
section MLPBackground
variable {ι d c : Type*} [Fintype d] [Fintype c]
/-- Primal weight-decay objective of a two-layer linear MLP with `m` hidden units. -/
noncomputable def linearMLPPrimalObj (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ} (w₁ : Fin m → d → ℝ)
    (w₂ : Fin m → c → ℝ) : ℝ := L (∑ j : Fin m, Matrix.vecMulVec (X *ᵥ w₁ j) (w₂ j)) Y +
  (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2)
/-- Equivalent nuclear-norm convex objective of a two-layer linear MLP. -/
noncomputable def linearMLPConvexObj [DecidableEq c] (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) (Z : Matrix d c ℝ) : ℝ :=
  L (X * Z) Y + β * Z.nuclearNorm
/-- Primal weight-decay objective of a two-layer ReLU MLP with `m` hidden units. -/
noncomputable def reluMLPPrimalObj (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ} (w₁ : Fin m → d → ℝ)
    (w₂ : Fin m → c → ℝ) : ℝ := L (∑ j : Fin m, Matrix.vecMulVec (reluVec (X *ᵥ w₁ j)) (w₂ j)) Y +
  (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2)
/-- Constrained-nuclear-norm convex objective of a two-layer ReLU MLP on feasible cone variables. -/
noncomputable def reluMLPConvexObj [Fintype ι] [DecidableEq ι] [DecidableEq c] (X : Matrix ι d ℝ)
    (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ)
    (Z : hyperplanePatterns X → Matrix d c ℝ) : ℝ :=
  L (∑ j : hyperplanePatterns X, diagMask j.1 * X * Z j) Y +
    β * ∑ j : hyperplanePatterns X, constrainedNuclearNorm (constraintMatrix j.1 X) (Z j)
/-- Primal weight-decay objective of a two-layer gated-ReLU MLP with fixed gates `gates`. -/
noncomputable def gatedMLPPrimalObj [Fintype ι] [DecidableEq ι] (X : Matrix ι d ℝ)
    (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (gates : Fin m → d → ℝ) (w₁ : Fin m → d → ℝ) (w₂ : Fin m → c → ℝ) : ℝ :=
  L (∑ j : Fin m, Matrix.vecMulVec (gatedMask X (gates j) *ᵥ (X *ᵥ w₁ j)) (w₂ j)) Y +
    (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2)
/-- Nuclear-norm convex objective of a two-layer gated-ReLU MLP with fixed gates `gates`. -/
noncomputable def gatedMLPConvexObj [Fintype ι] [DecidableEq ι] [DecidableEq c] (X : Matrix ι d ℝ)
    (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (gates : Fin m → d → ℝ) (Z : Fin m → Matrix d c ℝ) : ℝ :=
  L (∑ j : Fin m, gatedMask X (gates j) * X * Z j) Y + β * ∑ j : Fin m, (Z j).nuclearNorm
theorem linearMLPPrimalObj_def (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ} (w₁ : Fin m → d → ℝ)
    (w₂ : Fin m → c → ℝ) : linearMLPPrimalObj X Y L β w₁ w₂ =
      L (∑ j : Fin m, Matrix.vecMulVec (X *ᵥ w₁ j) (w₂ j)) Y +
        (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) := rfl
theorem linearMLPConvexObj_def [DecidableEq c] (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) (Z : Matrix d c ℝ) :
    linearMLPConvexObj X Y L β Z = L (X * Z) Y + β * Z.nuclearNorm := rfl
theorem reluMLPPrimalObj_def (X : Matrix ι d ℝ) (Y : Matrix ι c ℝ)
    (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ} (w₁ : Fin m → d → ℝ)
    (w₂ : Fin m → c → ℝ) : reluMLPPrimalObj X Y L β w₁ w₂ =
      L (∑ j : Fin m, Matrix.vecMulVec (reluVec (X *ᵥ w₁ j)) (w₂ j)) Y +
        (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) := rfl
theorem reluMLPConvexObj_def [Fintype ι] [DecidableEq ι] [DecidableEq c] (X : Matrix ι d ℝ)
    (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ)
    (Z : hyperplanePatterns X → Matrix d c ℝ) : reluMLPConvexObj X Y L β Z =
      L (∑ j : hyperplanePatterns X, diagMask j.1 * X * Z j) Y +
        β * ∑ j : hyperplanePatterns X, constrainedNuclearNorm (constraintMatrix j.1 X) (Z j) := rfl
theorem gatedMLPPrimalObj_def [Fintype ι] [DecidableEq ι] (X : Matrix ι d ℝ)
    (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (gates : Fin m → d → ℝ) (w₁ : Fin m → d → ℝ) (w₂ : Fin m → c → ℝ) :
    gatedMLPPrimalObj X Y L β gates w₁ w₂ =
      L (∑ j : Fin m, Matrix.vecMulVec (gatedMask X (gates j) *ᵥ (X *ᵥ w₁ j)) (w₂ j)) Y +
        (β / 2) * ∑ j : Fin m, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) := rfl
theorem gatedMLPConvexObj_def [Fintype ι] [DecidableEq ι] [DecidableEq c] (X : Matrix ι d ℝ)
    (Y : Matrix ι c ℝ) (L : Matrix ι c ℝ → Matrix ι c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (gates : Fin m → d → ℝ) (Z : Fin m → Matrix d c ℝ) : gatedMLPConvexObj X Y L β gates Z =
      L (∑ j : Fin m, gatedMask X (gates j) * X * Z j) Y +
        β * ∑ j : Fin m, (Z j).nuclearNorm := rfl
end MLPBackground

end Papers.arxiv_2205_08078

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Hehui Wang, "New error bounds
   for the extended vertical LCP", arXiv:2202.13036, https://arxiv.org/abs/2202.13036. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.PlanarDetPerturbation
public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Extended Vertical Linear Complementarity Problem: Core Definitions

Core definitions, convex-combination operators, row-rearrangement actions, and error-bound
constants for the extended vertical linear complementarity problem $\mathrm{EVLCP}(\mathbf{A},
\mathbf{q})$ studied in Wu and Wang (`arXiv:2202.13036`).

## Main declarations

- `Papers.arxiv_2202_13036.evlcpResidual`, `Papers.arxiv_2202_13036.IsEVLCPSolution`,
  `Papers.arxiv_2202_13036.isEVLCPSolution_finTwo_iff_isLCPSolution`: componentwise minimum
  residual $r(x) = \min_{j} (A_j x + q_j)$ and equivalence with standard $\mathrm{LCP}(A_1, q_1)$
  when $\kappa = \mathrm{Fin}\,2$, $A_0 = I$, and $q_0 = 0$.
- `Papers.arxiv_2202_13036.HasRowWProperty`, `Papers.arxiv_2202_13036.hasRowWProperty_iff`:
  the row $\mathcal{W}$-property on a finite block family of real square matrices.
- `Papers.arxiv_2202_13036.RowSimplex`, `Papers.arxiv_2202_13036.diagConvexComb`:
  row-wise diagonal convex-combination weights $D_j = \mathrm{diag}(d_j)$ with $d_j \ge 0$ and
  $\sum_j D_j = I$, together with compactness and nonemptiness of `RowSimplex`.
- `Papers.arxiv_2202_13036.RowRearrangementPerm`,
  `Papers.arxiv_2202_13036.applyRowRearrangement`,
  `Papers.arxiv_2202_13036.rowRearrangementSet`: row-wise permutations and the row
  rearrangement set $\mathcal{R}(\mathbf{A})$.
- `Papers.arxiv_2202_13036.rearrangementErrorConst`,
  `Papers.arxiv_2202_13036.convexErrorConst`, `Papers.arxiv_2202_13036.convexLowerConst`,
  `Papers.arxiv_2202_13036.xiuZhangAlpha`, `Papers.arxiv_2202_13036.evlcpXiAlpha`:
  error-bound constants $\alpha_\infty(\mathbf{A})$, $\max_D \|(\sum_j D_j A_j)^{-1}\|_\infty$,
  $\max_D \|\sum_j D_j A_j\|_\infty$, and $\alpha\{A_0, A_1, \dots, A_k\}$.
- `Papers.arxiv_2202_13036.diagPart`, `Papers.arxiv_2202_13036.offDiagNegPart`,
  `Papers.arxiv_2202_13036.supScaledOffDiag`: diagonal-splitting operators $\Lambda_j$, $C_j$,
  and $\max_j \Lambda_j^{-1} |C_j|$ used in Theorem 3.2.

## Source correspondence

- `main.tex`, Section 1 (`\label{eq:11}`, `\label{eq:16}`),
  Section 2, and Section 3 (`\label{eq:35}`, `\label{eq:36}`, `\label{eq:37}`, `\label{eq:38}`,
  `\label{eq:310}`).
-/

@[expose] public section

open Matrix
open scoped NNReal Topology

namespace Papers.arxiv_2202_13036

/-! ### 1. EVLCP residual, solution predicate, and LCP specialization -/

section Residual

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

/-- The componentwise minimum residual vector
`r(x)_i = min_{j} (A_j x + q_j)_i` of `EVLCP(A, q)`. -/
def evlcpResidual (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ (A j *ᵥ x + q j) i

theorem evlcpResidual_def (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) :
    evlcpResidual A q x =
      fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ (A j *ᵥ x + q j) i :=
  rfl

@[simp, grind =]
theorem evlcpResidual_apply (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) (i : ι) :
    evlcpResidual A q x i = Finset.univ.inf' Finset.univ_nonempty fun j ↦ (A j *ᵥ x + q j) i :=
  rfl

theorem evlcpResidual_le (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) (j : κ) (i : ι) :
    evlcpResidual A q x i ≤ (A j *ᵥ x + q j) i :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem le_evlcpResidual_iff (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ)
    {i : ι} {c : ℝ} :
    c ≤ evlcpResidual A q x i ↔ ∀ j : κ, c ≤ (A j *ᵥ x + q j) i := by
  simp [evlcpResidual_apply, Finset.le_inf'_iff]

/-- A vector `x : ι → ℝ` solves `EVLCP(A, q)` if `evlcpResidual A q x = 0`. -/
def IsEVLCPSolution (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) : Prop :=
  evlcpResidual A q x = 0

theorem isEVLCPSolution_def (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) :
    IsEVLCPSolution A q x ↔ evlcpResidual A q x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isEVLCPSolution_iff (A : κ → Matrix ι ι ℝ) (q : κ → ι → ℝ) (x : ι → ℝ) :
    IsEVLCPSolution A q x ↔ ∀ i : ι, evlcpResidual A q x i = 0 :=
  funext_iff

/-- When `κ = Fin 2`, `A 0 = 1`, and `q 0 = 0`, `IsEVLCPSolution A q x` coincides with
`Complementarity.IsLCPSolution (A 1) (q 1) x`. -/
theorem isEVLCPSolution_finTwo_iff_isLCPSolution [DecidableEq ι] (A : Fin 2 → Matrix ι ι ℝ)
    (q : Fin 2 → ι → ℝ) (hA0 : A 0 = 1) (hq0 : q 0 = 0) (x : ι → ℝ) :
    IsEVLCPSolution A q x ↔ Complementarity.IsLCPSolution (A 1) (q 1) x := by
  rw [isEVLCPSolution_iff, Complementarity.isLCPSolution_iff]
  have hres : ∀ i : ι, evlcpResidual A q x i = min (x i) ((A 1 *ᵥ x + q 1) i) := by
    intro i
    apply le_antisymm
    · refine le_min ?_ ?_
      · simp [hA0, hq0]
      · exact evlcpResidual_le A q x 1 i
    · rw [le_evlcpResidual_iff]
      intro j
      fin_cases j
      · simp [hA0, hq0]
      · exact min_le_right (x i) ((A 1 *ᵥ x + q 1) i)
  simp_rw [hres, min_eq_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases h i with ⟨hx, _⟩ | ⟨hy, hle⟩
      · exact le_of_eq hx.symm
      · exact le_trans (le_of_eq hy.symm) hle
    · rcases h i with ⟨hx, hle⟩ | ⟨hy, _⟩
      · exact le_trans (le_of_eq hx.symm) hle
      · exact le_of_eq hy.symm
    · rcases h i with ⟨hx, _⟩ | ⟨hy, _⟩
      · rw [hx, zero_mul]
      · rw [hy, mul_zero]
  · rintro ⟨hx, hy, hmul⟩ i
    rcases mul_eq_zero.mp (hmul i) with hx0 | hy0
    · exact Or.inl ⟨hx0, hx0 ▸ hy i⟩
    · exact Or.inr ⟨hy0, hy0 ▸ hx i⟩

end Residual

/-! ### 2. Row W-property -/

section RowWDef

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]

/-- A block matrix family `A : κ → Matrix ι ι ℝ` has the **row `W`-property** if
`min_j (A_j x)_i ≤ 0 ≤ max_j (A_j x)_i` for every `i : ι` forces `x = 0`. -/
def HasRowWProperty (A : κ → Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ,
    (∀ i : ι,
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (A j *ᵥ x) i) ≤ 0 ∧
        0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A j *ᵥ x) i)) →
    x = 0

theorem hasRowWProperty_def (A : κ → Matrix ι ι ℝ) :
    HasRowWProperty A ↔
      ∀ x : ι → ℝ,
        (∀ i : ι,
          (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (A j *ᵥ x) i) ≤ 0 ∧
            0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A j *ᵥ x) i)) →
        x = 0 :=
  Iff.rfl

theorem hasRowWProperty_iff (A : κ → Matrix ι ι ℝ) :
    HasRowWProperty A ↔
      ∀ x : ι → ℝ, (∀ i : ι, (∃ j₁ : κ, (A j₁ *ᵥ x) i ≤ 0) ∧ (∃ j₂ : κ, 0 ≤ (A j₂ *ᵥ x) i)) →
        x = 0 := by
  simp only [hasRowWProperty_def, Finset.inf'_le_iff, Finset.le_sup'_iff, Finset.mem_univ,
    true_and]

end RowWDef

/-! ### 3. Diagonal convex combinations and simplex topology -/

section Simplex

/-- The set of row-wise diagonal convex-combination weight families `d : κ → ι → ℝ` satisfying
`0 ≤ d j i` and `∑ j, d j i = 1` for every row `i : ι`. -/
def RowSimplex (κ ι : Type*) [Fintype κ] : Set (κ → ι → ℝ) :=
  {d | (∀ j i, 0 ≤ d j i) ∧ ∀ i, ∑ j : κ, d j i = 1}

theorem mem_rowSimplex_iff {κ ι : Type*} [Fintype κ] {d : κ → ι → ℝ} :
    d ∈ RowSimplex κ ι ↔ (∀ j i, 0 ≤ d j i) ∧ ∀ i, ∑ j : κ, d j i = 1 :=
  Iff.rfl

/-- Every coordinate of a weight family in `RowSimplex κ ι` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_rowSimplex {κ ι : Type*} [Fintype κ] {d : κ → ι → ℝ}
    (hd : d ∈ RowSimplex κ ι) (j : κ) (i : ι) :
    d j i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hd.1 j i, ?_⟩
  calc
    d j i ≤ ∑ l : κ, d l i :=
      Finset.single_le_sum (fun l _ ↦ hd.1 l i) (Finset.mem_univ j)
    _ = 1 := hd.2 i

/-- `RowSimplex κ ι` is closed in the product topology on `κ → ι → ℝ`. -/
theorem isClosed_rowSimplex {κ ι : Type*} [Fintype κ] : IsClosed (RowSimplex κ ι) := by
  have h1 : IsClosed {d : κ → ι → ℝ | ∀ j i, 0 ≤ d j i} := by
    rw [show {d : κ → ι → ℝ | ∀ j i, 0 ≤ d j i} =
        ⋂ (j : κ) (i : ι), {d : κ → ι → ℝ | 0 ≤ d j i} by ext; simp]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ ?_
    exact isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply j))
  have h2 : IsClosed {d : κ → ι → ℝ | ∀ i, ∑ j : κ, d j i = 1} := by
    rw [show {d : κ → ι → ℝ | ∀ i, ∑ j : κ, d j i = 1} =
        ⋂ i : ι, {d : κ → ι → ℝ | ∑ j : κ, d j i = 1} by ext; simp]
    refine isClosed_iInter fun i ↦ ?_
    exact isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- `RowSimplex κ ι` is compact in `κ → ι → ℝ`. -/
theorem isCompact_rowSimplex {κ ι : Type*} [Fintype κ] : IsCompact (RowSimplex κ ι) := by
  have hsub : RowSimplex κ ι ⊆ Set.pi Set.univ fun _ : κ ↦ Set.pi Set.univ fun _ : ι ↦
      Set.Icc (0 : ℝ) 1 := by
    intro d hd j _ i _
    exact mem_Icc_of_mem_rowSimplex hd j i
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    isClosed_rowSimplex hsub

/-- When `κ` is nonempty, `RowSimplex κ ι` is nonempty (via uniform weights `1 / card κ`). -/
theorem nonempty_rowSimplex {κ ι : Type*} [Fintype κ] [Nonempty κ] :
    (RowSimplex κ ι).Nonempty := by
  refine ⟨fun _ _ ↦ (1 : ℝ) / (Fintype.card κ : ℝ), fun _ _ ↦ by positivity, fun _ ↦ ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The diagonal convex combination `∑ j, diagonal (d j) * A j` of a matrix family `A`. -/
def diagConvexComb {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) (d : κ → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ j : κ, diagonal (d j) * A j

theorem diagConvexComb_def {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) (d : κ → ι → ℝ) :
    diagConvexComb A d = ∑ j : κ, diagonal (d j) * A j :=
  rfl

@[simp, grind =]
theorem diagConvexComb_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) (d : κ → ι → ℝ) (i l : ι) :
    diagConvexComb A d i l = ∑ j : κ, d j i * A j i l := by
  simp [diagConvexComb_def, Matrix.sum_apply, Matrix.diagonal_mul]

theorem continuous_diagConvexComb {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) :
    Continuous (diagConvexComb A) := by
  refine continuous_matrix fun i l ↦ ?_
  simp_rw [diagConvexComb_apply]
  fun_prop

/-- Induced `ℓ_∞` operator norm bound on matrix-vector multiplication. -/
theorem norm_mulVec_le_linftyOpNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ M.linftyOpNorm * ‖v‖ := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  have hnorm : M.linftyOpNorm = ‖M‖ := by
    rw [M.linftyOpNorm_def, Matrix.linfty_opNorm_def]
  rw [hnorm]
  exact Matrix.linfty_opNorm_mulVec M v

/-- Induced `ℓ_∞` operator norm submultiplicativity. -/
private lemma linftyOpNorm_mul_le' {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    (M * N).linftyOpNorm ≤ M.linftyOpNorm * N.linftyOpNorm :=
  M.linftyOpNorm_mul_le N

end Simplex

/-! ### 4. Row rearrangements and error-bound constants -/

section Constants

/-- A row-wise permutation family `(σ_i)_{i ∈ ι}` acting independently on each row of a block
matrix `A : κ → Matrix ι ι ℝ`. -/
abbrev RowRearrangementPerm (κ ι : Type*) := ι → Equiv.Perm κ

/-- Apply a row-wise permutation `σ : RowRearrangementPerm κ ι` to a matrix family `A`:
row `i` of block `j` becomes row `i` of block `σ i j`. -/
def applyRowRearrangement {κ ι : Type*} (A : κ → Matrix ι ι ℝ) (σ : RowRearrangementPerm κ ι) :
    κ → Matrix ι ι ℝ :=
  fun j i l ↦ A (σ i j) i l

theorem applyRowRearrangement_def {κ ι : Type*} (A : κ → Matrix ι ι ℝ)
    (σ : RowRearrangementPerm κ ι) :
    applyRowRearrangement A σ = fun j i l ↦ A (σ i j) i l :=
  rfl

@[simp, grind =]
theorem applyRowRearrangement_apply {κ ι : Type*} (A : κ → Matrix ι ι ℝ)
    (σ : RowRearrangementPerm κ ι) (j : κ) (i l : ι) :
    applyRowRearrangement A σ j i l = A (σ i j) i l :=
  rfl

/-- The set `R(A)` of all row rearrangements of `A : κ → Matrix ι ι ℝ`. -/
def rowRearrangementSet {κ ι : Type*} (A : κ → Matrix ι ι ℝ) : Set (κ → Matrix ι ι ℝ) :=
  Set.range (applyRowRearrangement A)

theorem mem_rowRearrangementSet_iff {κ ι : Type*} {A B : κ → Matrix ι ι ℝ} :
    B ∈ rowRearrangementSet A ↔ ∃ σ : RowRearrangementPerm κ ι, applyRowRearrangement A σ = B :=
  Iff.rfl

/-- The row-rearrangement error-bound constant `α_∞(A)` from Eq. (1.6) of `arXiv:2202.13036`:
`sup_{A' ∈ R(A)} sup_{j < l} sup_{d ∈ [0, 1]^ι} ‖((1 - diag(d)) A'_j + diag(d) A'_l)⁻¹‖_∞`. -/
noncomputable def rearrangementErrorConst {κ ι : Type*} [LinearOrder κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (A' : κ → Matrix ι ι ℝ) (_ : A' ∈ rowRearrangementSet A)
    (j l : κ) (_ : j < l) (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
    r = (((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹).linftyOpNorm}

theorem rearrangementErrorConst_def {κ ι : Type*} [LinearOrder κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) :
    rearrangementErrorConst A =
      sSup {r : ℝ | ∃ (A' : κ → Matrix ι ι ℝ) (_ : A' ∈ rowRearrangementSet A)
        (j l : κ) (_ : j < l) (d : ι → ℝ) (_ : d ∈ Set.Icc (0 : ι → ℝ) 1),
        r = (((1 - diagonal d) * A' j + diagonal d * A' l)⁻¹).linftyOpNorm} :=
  rfl

/-- The convex-combination upper error-bound constant
`max_{d ∈ RowSimplex κ ι} ‖(∑_j diag(d_j) A_j)⁻¹‖_∞` from Theorem 3.1 (Eq. (3.5)). -/
noncomputable def convexErrorConst {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) : ℝ :=
  sSup ((fun d ↦ (diagConvexComb A d)⁻¹.linftyOpNorm) '' RowSimplex κ ι)

theorem convexErrorConst_def {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) :
    convexErrorConst A =
      sSup ((fun d ↦ (diagConvexComb A d)⁻¹.linftyOpNorm) '' RowSimplex κ ι) :=
  rfl

/-- The convex-combination forward norm constant
`max_{d ∈ RowSimplex κ ι} ‖∑_j diag(d_j) A_j‖_∞` appearing in the lower error bound after
Remark 3.2. -/
noncomputable def convexLowerConst {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) : ℝ :=
  sSup ((fun d ↦ (diagConvexComb A d).linftyOpNorm) '' RowSimplex κ ι)

theorem convexLowerConst_def {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) :
    convexLowerConst A =
      sSup ((fun d ↦ (diagConvexComb A d).linftyOpNorm) '' RowSimplex κ ι) :=
  rfl

/-- The Xiu–Zhang characteristic quantity
`α{B₀, B₁} := inf_{‖z‖_∞ = 1} max_i (B₀ z)_i (B₁ z)_i` for a pair of matrices `(B₀, B₁)`. -/
noncomputable def xiuZhangAlpha {ι : Type*} [Fintype ι] [Nonempty ι]
    (B₀ B₁ : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun z : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i) ''
    Metric.sphere (0 : ι → ℝ) 1)

theorem xiuZhangAlpha_def {ι : Type*} [Fintype ι] [Nonempty ι] (B₀ B₁ : Matrix ι ι ℝ) :
    xiuZhangAlpha B₀ B₁ =
      sInf ((fun z : ι → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i) ''
        Metric.sphere (0 : ι → ℝ) 1) :=
  rfl

/-- The multi-block characteristic quantity `α{A₀, A₁, ..., A_k}` from Theorem 3.4, evaluated at
tail simplex weights `d : κ' → ι → ℝ` (`κ'` indexing `{1, ..., k}`):
`xiuZhangAlpha A₀ (∑_{j ∈ κ'} diag(d_j) A_{tail j})`. -/
noncomputable def evlcpXiAlpha {κ' ι : Type*} [Fintype κ'] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A₀ : Matrix ι ι ℝ) (Atail : κ' → Matrix ι ι ℝ) (d : κ' → ι → ℝ) : ℝ :=
  xiuZhangAlpha A₀ (diagConvexComb Atail d)

theorem evlcpXiAlpha_def {κ' ι : Type*} [Fintype κ'] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A₀ : Matrix ι ι ℝ) (Atail : κ' → Matrix ι ι ℝ) (d : κ' → ι → ℝ) :
    evlcpXiAlpha A₀ Atail d = xiuZhangAlpha A₀ (diagConvexComb Atail d) :=
  rfl

end Constants

/-! ### 5. Diagonal splitting operators for Theorem 3.2 -/

section Splitting

/-- Diagonal part `Λ = diag(A_{ii})` of a square matrix `A`. -/
def diagPart {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal fun i ↦ A i i

theorem diagPart_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    diagPart A = diagonal fun i ↦ A i i := rfl

@[simp, grind =]
theorem diagPart_apply_self {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    diagPart A i i = A i i := by
  simp [diagPart_def]

@[simp, grind =]
theorem diagPart_apply_ne {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    diagPart A i j = 0 := by
  simp [diagPart_def, hij]

/-- Off-diagonal negative part `C := Λ - A` so that `A = Λ - C`. -/
def offDiagNegPart {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagPart A - A

theorem offDiagNegPart_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    offDiagNegPart A = diagPart A - A := rfl

@[simp, grind =]
theorem offDiagNegPart_apply_self {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    offDiagNegPart A i i = 0 := by
  simp [offDiagNegPart_def]

@[simp, grind =]
theorem offDiagNegPart_apply_ne {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι}
    (hij : i ≠ j) :
    offDiagNegPart A i j = -A i j := by
  simp [offDiagNegPart_def, hij]

theorem diagPart_sub_offDiagNegPart {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    diagPart A - offDiagNegPart A = A := by
  simp [offDiagNegPart_def]

/-- Entrywise maximum `max_j Λ_j⁻¹ |C_j|` of the Jacobi-type scaled off-diagonal modulus matrices
for a block family `A : κ → Matrix ι ι ℝ`. -/
noncomputable def supScaledOffDiag {κ ι : Type*} [Fintype κ] [Nonempty κ] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i l ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
    (A j i i)⁻¹ * |offDiagNegPart (A j) i l|

theorem supScaledOffDiag_def {κ ι : Type*} [Fintype κ] [Nonempty κ] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) :
    supScaledOffDiag A = fun i l ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
      (A j i i)⁻¹ * |offDiagNegPart (A j) i l| :=
  rfl

@[simp, grind =]
theorem supScaledOffDiag_apply {κ ι : Type*} [Fintype κ] [Nonempty κ] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) (i l : ι) :
    supScaledOffDiag A i l = Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
      (A j i i)⁻¹ * |offDiagNegPart (A j) i l| :=
  rfl

end Splitting

end Papers.arxiv_2202_13036

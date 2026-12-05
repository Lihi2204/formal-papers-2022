module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Keurti, Hsiao-Ru Pan, Michel
   Besserve, Benjamin F. Grewe, Bernhard Schölkopf, "Homomorphism Autoencoder -- Learning Group
   Structured Representations from Observed Transitions", arXiv:2207.12067 (v1),
   https://arxiv.org/abs/2207.12067v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2207_12067.GroupRepresentations
public import Papers.arxiv_2207_12067.LieExponential
public import Papers.arxiv_2207_12067.Losses

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disentanglement, Orbit Separation, and $\mathrm{SO}(3)$ Conjugation (`arXiv:2207.12067v1`)

This module formalizes the disentanglement constraints, multi-object orbit quotient separation,
and three-dimensional rotation conjugation representation from Sections 5 and 6 of Hamza Keurti,
Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, and Bernhard Schölkopf, *"Homomorphism
Autoencoder -- Learning Group Structured Representations from Observed Transitions"*
(`arXiv:2207.12067v1`):

1. **Strong block-diagonal exponential constraint (Section 5.1, Eq. (4))**:
   Given block dimensions `d : Fin n → ℕ` and Lie-algebra blocks `ϕ i : Matrix (Fin (d i))
   (Fin (d i)) ℝ`, assembling `blockDiagLie ϕ = Matrix.blockDiagonal' ϕ` and exponentiating via
   `blockDiagExp ϕ = NormedSpace.exp (blockDiagLie ϕ)` yields an invertible block-diagonal matrix
   `blockDiagExp ϕ = blockDiagLie (fun i ↦ NormedSpace.exp (ϕ i))` (`blockDiagExp_eq`,
   `blockDiagExp_offBlock_eq_zero`, `blockDiagExp_isUnit`).
2. **Soft structured sparsity regularization (Section 5.2, Eq. (5) & Appendix B.2)**:
   For a `D × D` representation matrix `M`, each cut `i : Fin D` contributes the group-sparsity
   penalty `cutSparsityTerm M i = √(∑ k ≤ i < j, (M k j ^ 2 + M j k ^ 2))`, summing to
   `matrixSparsityLoss M`, trajectory loss `seqSparsityLoss ρ g`, and composite objective
   `compositeSparsityLoss`. We prove non-negativity, continuity, single-cut and cut-subset
   block-diagonal vanishing characterizations (`cutSparsityTerm_eq_zero_iff`,
   `subset_cutSparsityTerm_eq_zero_iff`), and equivalence between full sparsity vanishing and
   diagonality (`matrixSparsityLoss_eq_zero_iff_isDiag`).
3. **Unsupervised separation of object identity as orbit invariants (Section 6.3 & Appendix C.3)**:
   Under a non-transitive group action on world states `W`, the orbit quotient
   `orbitQuotient G W` collapses to a subsingleton if and only if the action is transitive
   (`orbitQuotient_subsingleton_of_transitive`). When the representation space decomposes into a
   `G`-invariant pose subspace and a trivial subrepresentation `V_id`, the `V_id`-projection of
   `h ∘ b` is constant along every `G`-orbit (`eq_on_orbit_of_trivial_subrep`) and factors
   uniquely through `orbitQuotient G W` (`factors_through_orbitQuotient_of_trivial_subrep`). On
   multi-object spaces `W_pose × I` equipped with `prodAction`, pairing a pose-equivariant encoder
   with an orbit-invariant identity encoder yields a group-structured representation
   (`prodAction_isGroupStructured_of_orbitInvariant`).
4. **$\mathrm{SO}(3)$ conjugation representation and $1 + 3 + 5 = 9$ decomposition (Section 6.4
   & Footnote 1)**:
   The conjugation action $R \cdot M = R M R^\top$ of $R \in \mathrm{SO}(3)$ on $3 \times 3$ real
   matrices defines a continuous representation `so3ConjRep`, admits the Kronecker vectorization
   identity $\mathrm{vec}(R M R^\top) = (R \otimes R)\mathrm{vec}(M)$ (`so3ConjCLM_kronecker`),
   leaves invariant the scalar (`so3ScalarSubmodule`), skew-symmetric (`so3SkewSubmodule`), and
   traceless symmetric (`so3TracelessSymmSubmodule`) subspaces of dimensions `1`, `3`, and `5`,
   acts trivially on `so3ScalarSubmodule` (`so3ConjCLM_trivial_on_scalar`), and decomposes
   $M_3(\mathbb{R})$ as their internal direct sum (`so3Decomposition_isInternal`).

## Main declarations

* `blockDiagLie`, `blockDiagExp`, `blockDiagExp_eq`, `blockDiagExp_onBlock_eq`,
  `blockDiagExp_offBlock_eq_zero`, `blockDiagExp_isUnit`, `blockDiagExp_mul_of_commute`.
* `cutSparsityTerm`, `matrixSparsityLoss`, `seqSparsityLoss`, `matrixToEuclideanCLM`,
  `compositeSparsityLoss`, `cutSparsityTerm_nonneg`, `matrixSparsityLoss_nonneg`,
  `seqSparsityLoss_nonneg`, `compositeSparsityLoss_nonneg`, `continuous_cutSparsityTerm`,
  `continuous_matrixSparsityLoss`, `continuous_seqSparsityLoss`, `continuous_compositeSparsityLoss`,
  `cutSparsityTerm_eq_zero_iff`, `subset_cutSparsityTerm_eq_zero_iff`,
  `subset_cutSparsityTerm_eq_zero_iff_blockPartition`, `matrixSparsityLoss_eq_zero_iff_isDiag`.
* `orbitQuotient`, `toOrbitQuotient`, `toOrbitQuotient_eq_iff`, `toOrbitQuotient_smul`,
  `orbitQuotient_subsingleton_iff_transitive`, `orbitQuotient_subsingleton_of_transitive`,
  `eq_on_orbit_of_trivial_subrep`, `factors_through_orbitQuotient_of_trivial_subrep`,
  `prodAction`, `prodAction_smul`, `prodTrivialRep`,
  `prodAction_isGroupStructured_of_orbitInvariant`, `prodOrbitQuotientEquiv`.
* `so3ConjCLM`, `so3ConjCLM_apply`, `so3ConjCLM_one`, `so3ConjCLM_mul`, `continuous_so3ConjCLM`,
  `so3ConjRep`, `matVec`, `kroneckerMatrix`, `so3ConjCLM_kronecker`, `so3ScalarSubmodule`,
  `so3SkewSubmodule`, `so3TracelessSymmSubmodule`, `so3ConjCLM_trivial_on_scalar`,
  `so3ConjCLM_mem_so3ScalarSubmodule`, `so3ConjCLM_mem_so3SkewSubmodule`,
  `so3ConjCLM_mem_so3TracelessSymmSubmodule`, `so3Submodules`, `so3Decomposition_isInternal`,
  `finrank_so3ScalarSubmodule`, `finrank_so3SkewSubmodule`,
  `finrank_so3TracelessSymmSubmodule`, `finrank_so3Decomposition_sum`.

## Source correspondence

* Section 5.1, Eq. (4) (`main.tex` lines 641–654): `blockDiagLie`, `blockDiagExp`,
  `blockDiagExp_eq`, `blockDiagExp_offBlock_eq_zero`, `blockDiagExp_isUnit`.
* Section 5.2, Eq. (5) & Appendix B.2, Fig. `fig:softblock` (`main.tex` lines 655–668;
  `supplement.tex` lines 493–516): `cutSparsityTerm`, `matrixSparsityLoss`, `seqSparsityLoss`,
  `compositeSparsityLoss`, non-negativity, continuity, and vanishing theorems.
* Section 6.3 & Appendix C.3 (`main.tex` lines 749–772, 879; `supplement.tex` lines 707–718):
  `orbitQuotient`, `toOrbitQuotient`, `toOrbitQuotient_smul`,
  `orbitQuotient_subsingleton_of_transitive`, `eq_on_orbit_of_trivial_subrep`,
  `factors_through_orbitQuotient_of_trivial_subrep`, `prodAction`,
  `prodAction_isGroupStructured_of_orbitInvariant`.
* Section 6.4 & Footnote 1 (`main.tex` lines 503, 780–805): `so3ConjCLM`, `so3ConjRep`,
  `so3ConjCLM_kronecker`, `so3ScalarSubmodule`, `so3SkewSubmodule`, `so3TracelessSymmSubmodule`,
  invariance, `so3ConjCLM_trivial_on_scalar`, `so3Decomposition_isInternal`, and `finrank` lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

open scoped Matrix

/-! ### Section 5.1 Eq. (4): Strong Block-Diagonal Exponential Constraint -/

section StrongBlockConstraint

/-- Block-diagonal Lie-algebra matrix $\phi = \mathrm{diag}(\phi_1, \dots, \phi_n)$ with block
dimensions `d : Fin n → ℕ` (Section 5.1, Eq. (4)). -/
def blockDiagLie {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    Matrix (Σ i : Fin n, Fin (d i)) (Σ i : Fin n, Fin (d i)) ℝ :=
  Matrix.blockDiagonal' ϕ

/-- Diagonal block entry of `blockDiagLie ϕ` at block `i` and indices `(r, c)`. -/
@[simp, grind =]
theorem blockDiagLie_apply_eq {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (i : Fin n) (r c : Fin (d i)) :
    blockDiagLie ϕ ⟨i, r⟩ ⟨i, c⟩ = ϕ i r c :=
  Matrix.blockDiagonal'_apply_eq ϕ i r c

/-- Off-diagonal block entry of `blockDiagLie ϕ` vanishes when `i ≠ j`. -/
@[simp, grind =]
theorem blockDiagLie_apply_ne {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    {i j : Fin n} (hij : i ≠ j) (r : Fin (d i)) (c : Fin (d j)) :
    blockDiagLie ϕ ⟨i, r⟩ ⟨j, c⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne ϕ r c hij

/-- Zero tuple maps to the zero block-diagonal Lie-algebra matrix. -/
@[simp]
theorem blockDiagLie_zero {n : ℕ} {d : Fin n → ℕ} :
    blockDiagLie (0 : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) = 0 :=
  Matrix.blockDiagonal'_zero

/-- Addition of block tuples commutes with `blockDiagLie`. -/
@[simp]
theorem blockDiagLie_add {n : ℕ} {d : Fin n → ℕ}
    (ϕ₁ ϕ₂ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    blockDiagLie (ϕ₁ + ϕ₂) = blockDiagLie ϕ₁ + blockDiagLie ϕ₂ :=
  Matrix.blockDiagonal'_add ϕ₁ ϕ₂

/-- Blockwise matrix multiplication commutes with `blockDiagLie`. -/
@[simp]
theorem blockDiagLie_mul {n : ℕ} {d : Fin n → ℕ}
    (ϕ₁ ϕ₂ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    blockDiagLie (fun i ↦ ϕ₁ i * ϕ₂ i) = blockDiagLie ϕ₁ * blockDiagLie ϕ₂ :=
  Matrix.blockDiagonal'_mul ϕ₁ ϕ₂

/-- Matrix exponential $\exp(\phi)$ of a block-diagonal Lie-algebra matrix `blockDiagLie ϕ`
(Section 5.1, Eq. (4)). -/
noncomputable def blockDiagExp {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    Matrix (Σ i : Fin n, Fin (d i)) (Σ i : Fin n, Fin (d i)) ℝ :=
  NormedSpace.exp (blockDiagLie ϕ)

/-- The matrix exponential of a block-diagonal Lie-algebra matrix `blockDiagLie ϕ` equals the
block-diagonal matrix of the individual block exponentials `fun i ↦ NormedSpace.exp (ϕ i)`. -/
theorem blockDiagExp_eq {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    blockDiagExp ϕ = blockDiagLie (fun i ↦ NormedSpace.exp (ϕ i)) := by
  rw [blockDiagExp, blockDiagLie, Matrix.exp_blockDiagonal']
  congr 1
  funext i
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • ϕ ^ k)
      (fun j ↦ ∑' k : ℕ, (k.factorial : ℚ)⁻¹ • (ϕ j) ^ k) :=
    Pi.hasSum.mpr fun j ↦
      ((NormedSpace.expSeries_summable' (𝕂 := ℚ) (ϕ j)).congr fun k ↦ by
        simp only [Pi.smul_apply, Pi.pow_apply]).hasSum
  exact congrFun hsum.tsum_eq i

/-- Within each diagonal block `i : Fin n`, `blockDiagExp ϕ` restricts to
`NormedSpace.exp (ϕ i)`. -/
@[simp, grind =]
theorem blockDiagExp_onBlock_eq {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (i : Fin n) (r c : Fin (d i)) :
    blockDiagExp ϕ ⟨i, r⟩ ⟨i, c⟩ = NormedSpace.exp (ϕ i) r c := by
  rw [blockDiagExp_eq, blockDiagLie_apply_eq]

/-- All off-diagonal block entries (`i ≠ j`) of `blockDiagExp ϕ` vanish identically. -/
@[simp, grind =]
theorem blockDiagExp_offBlock_eq_zero {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    {i j : Fin n} (hij : i ≠ j) (r : Fin (d i)) (c : Fin (d j)) :
    blockDiagExp ϕ ⟨i, r⟩ ⟨j, c⟩ = 0 := by
  rw [blockDiagExp_eq, blockDiagLie_apply_ne (fun i ↦ NormedSpace.exp (ϕ i)) hij]

/-- Every block-diagonal exponential `blockDiagExp ϕ` is invertible (`IsUnit`). -/
theorem blockDiagExp_isUnit {n : ℕ} {d : Fin n → ℕ}
    (ϕ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    IsUnit (blockDiagExp ϕ) :=
  Matrix.isUnit_exp (blockDiagLie ϕ)

/-- Blockwise commuting Lie-algebra tuples exponentiate multiplicatively under `blockDiagExp`. -/
theorem blockDiagExp_mul_of_commute {n : ℕ} {d : Fin n → ℕ}
    {ϕ₁ ϕ₂ : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (hcomm : ∀ i : Fin n, Commute (ϕ₁ i) (ϕ₂ i)) :
    blockDiagExp (ϕ₁ + ϕ₂) = blockDiagExp ϕ₁ * blockDiagExp ϕ₂ := by
  have hmat : Commute (blockDiagLie ϕ₁) (blockDiagLie ϕ₂) := by
    rw [Commute, SemiconjBy, ← blockDiagLie_mul, ← blockDiagLie_mul]
    congr 1
    funext i
    exact hcomm i
  rw [blockDiagExp, blockDiagLie_add, Matrix.exp_add_of_commute _ _ hmat]
  rfl

end StrongBlockConstraint

/-! ### Section 5.2 Eq. (5) & Fig. `fig:softblock`: Soft Structured Sparsity Regularization -/

section SoftSparsityLoss

/-- Structured group-sparsity penalty associated with cut index `i : Fin D` on a `D × D`
representation matrix `M`, measuring the Euclidean norm of the off-diagonal blocks
`{(k, j) | k ≤ i < j}` and `{(j, k) | k ≤ i < j}` (Section 5.2, Eq. (5); Appendix B.2). -/
noncomputable def cutSparsityTerm {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) : ℝ :=
  Real.sqrt (∑ k : Fin D, ∑ j : Fin D, if k ≤ i ∧ i < j then M k j ^ 2 + M j k ^ 2 else 0)

/-- Per-matrix structured block-sparsity regularization penalty
$\sum_{i=0}^{D-1} \sqrt{\sum_{j \ge i+1,\, k \le i} (M_{kj}^2 + M_{jk}^2)}$
(Section 5.2, Eq. (5)). -/
noncomputable def matrixSparsityLoss {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ∑ i : Fin D, cutSparsityTerm M i

/-- Sequence structured sparsity regularization loss
$\mathcal{L}_{\mathrm{sparse}}(\rho) = \sum_t \mathrm{matrixSparsityLoss}(\rho(g_t))$
summed over an action sequence `g : Fin n → G` (Section 5.2, Eq. (5)). -/
noncomputable def seqSparsityLoss {G : Type*} {D n : ℕ}
    (ρ : G → Matrix (Fin D) (Fin D) ℝ) (g : Fin n → G) : ℝ :=
  ∑ t : Fin n, matrixSparsityLoss (ρ (g t))

/-- Continuous `ℝ`-linear operator on `EuclideanSpace ℝ (Fin D)` induced by a `D × D` real
matrix `M`. -/
noncomputable def matrixToEuclideanCLM {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Composite HAE training objective with soft structured sparsity regularization:
$\mathcal{L}_{\mathrm{rec}} + \gamma \mathcal{L}_{\mathrm{pred}} +
\delta \mathcal{L}_{\mathrm{sparse}}$ (Section 5.2). -/
noncomputable def compositeSparsityLoss {O G : Type*} [NormedAddCommGroup O]
    {D : ℕ} (γ δ : ℝ) (ρ : G → Matrix (Fin D) (Fin D) ℝ)
    (h : O → EuclideanSpace ℝ (Fin D)) (d : EuclideanSpace ℝ (Fin D) → O)
    {N : ℕ} (o : Fin (N + 1) → O) (g : Fin N → G) : ℝ :=
  reconLoss (fun x ↦ matrixToEuclideanCLM (ρ x)) h d o g +
    γ * latentPredLoss (fun x ↦ matrixToEuclideanCLM (ρ x)) h o g +
    δ * seqSparsityLoss ρ g

private lemma cutInnerTerm_nonneg {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (i k j : Fin D) :
    0 ≤ if k ≤ i ∧ i < j then M k j ^ 2 + M j k ^ 2 else 0 := by
  split_ifs <;> positivity

/-- Each cut sparsity term `cutSparsityTerm M i` is non-negative. -/
theorem cutSparsityTerm_nonneg {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) :
    0 ≤ cutSparsityTerm M i :=
  Real.sqrt_nonneg _

/-- The per-matrix sparsity regularization penalty `matrixSparsityLoss M` is non-negative. -/
theorem matrixSparsityLoss_nonneg {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    0 ≤ matrixSparsityLoss M :=
  Finset.sum_nonneg fun i _ ↦ cutSparsityTerm_nonneg M i

/-- The sequence sparsity regularization loss `seqSparsityLoss ρ g` is non-negative. -/
theorem seqSparsityLoss_nonneg {G : Type*} {D n : ℕ}
    (ρ : G → Matrix (Fin D) (Fin D) ℝ) (g : Fin n → G) :
    0 ≤ seqSparsityLoss ρ g :=
  Finset.sum_nonneg fun t _ ↦ matrixSparsityLoss_nonneg (ρ (g t))

/-- The composite sparsity-regularized HAE objective is non-negative when `γ ≥ 0` and `δ ≥ 0`.
-/
theorem compositeSparsityLoss_nonneg {O G : Type*} [NormedAddCommGroup O]
    {D : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ρ : G → Matrix (Fin D) (Fin D) ℝ)
    (h : O → EuclideanSpace ℝ (Fin D)) (d : EuclideanSpace ℝ (Fin D) → O)
    {N : ℕ} (o : Fin (N + 1) → O) (g : Fin N → G) :
    0 ≤ compositeSparsityLoss γ δ ρ h d o g := by
  rw [compositeSparsityLoss]
  exact add_nonneg
    (add_nonneg (reconLoss_nonneg _ h d o g) (mul_nonneg hγ (latentPredLoss_nonneg _ h o g)))
    (mul_nonneg hδ (seqSparsityLoss_nonneg ρ g))

/-- Each cut sparsity term `M ↦ cutSparsityTerm M i` is continuous on `Matrix (Fin D) (Fin D) ℝ`.
-/
theorem continuous_cutSparsityTerm (D : ℕ) (i : Fin D) :
    Continuous (fun M : Matrix (Fin D) (Fin D) ℝ ↦ cutSparsityTerm M i) := by
  refine Continuous.sqrt ?_
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hkj : k ≤ i ∧ i < j
  · simp only [hkj]
    exact ((continuous_id.matrix_elem k j).pow 2).add ((continuous_id.matrix_elem j k).pow 2)
  · simp only [hkj, ite_false]
    exact continuous_const

/-- The per-matrix sparsity loss `matrixSparsityLoss` is continuous on
`Matrix (Fin D) (Fin D) ℝ`. -/
theorem continuous_matrixSparsityLoss (D : ℕ) :
    Continuous (matrixSparsityLoss : Matrix (Fin D) (Fin D) ℝ → ℝ) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_cutSparsityTerm D i

/-- The sequence sparsity loss `g ↦ seqSparsityLoss ρ g` is continuous whenever `ρ` is
continuous. -/
theorem continuous_seqSparsityLoss {G : Type*} [TopologicalSpace G] (D n : ℕ)
    {ρ : G → Matrix (Fin D) (Fin D) ℝ} (hρ : Continuous ρ) :
    Continuous (fun g : Fin n → G ↦ seqSparsityLoss ρ g) :=
  continuous_finsetSum Finset.univ fun t _ ↦
    (continuous_matrixSparsityLoss D).comp (hρ.comp (continuous_apply t))

/-- Continuity of `matrixToEuclideanCLM` on `Matrix (Fin D) (Fin D) ℝ`. -/
theorem continuous_matrixToEuclideanCLM (D : ℕ) :
    Continuous (matrixToEuclideanCLM :
      Matrix (Fin D) (Fin D) ℝ → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) := by
  let L : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    { toFun := matrixToEuclideanCLM
      map_add' A B := by
        ext x
        simp [matrixToEuclideanCLM]
      map_smul' r A := by
        ext x
        simp [matrixToEuclideanCLM] }
  exact L.continuous_of_finiteDimensional

/-- Joint continuity of the composite sparsity-regularized HAE objective in `(o, g)` when `ρ`,
`h`, and `d` are continuous. -/
theorem continuous_compositeSparsityLoss {O G : Type*} [NormedAddCommGroup O]
    [TopologicalSpace G] (D N : ℕ) (γ δ : ℝ) {ρ : G → Matrix (Fin D) (Fin D) ℝ}
    (hρ : Continuous ρ) {h : O → EuclideanSpace ℝ (Fin D)} (hh : Continuous h)
    {d : EuclideanSpace ℝ (Fin D) → O} (hd : Continuous d) :
    Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦
      compositeSparsityLoss γ δ ρ h d p.1 p.2) := by
  have hρclm : Continuous (fun x : G ↦ matrixToEuclideanCLM (ρ x)) :=
    (continuous_matrixToEuclideanCLM D).comp hρ
  exact ((continuous_reconLoss hρclm hh hd N).add
    (continuous_const.mul (continuous_latentPredLoss hρclm hh N))).add
    (continuous_const.mul ((continuous_seqSparsityLoss D N hρ).comp continuous_snd))

/-- A single cut sparsity term `cutSparsityTerm M i` vanishes if and only if all off-diagonal
entries `(k, j)` and `(j, k)` with `k ≤ i < j` vanish (Appendix B.2, Fig. 5 left). -/
theorem cutSparsityTerm_eq_zero_iff {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) :
    cutSparsityTerm M i = 0 ↔
      ∀ k j : Fin D, k ≤ i → i < j → M k j = 0 ∧ M j k = 0 := by
  have hsum_nonneg : 0 ≤ ∑ k : Fin D, ∑ j : Fin D,
      if k ≤ i ∧ i < j then M k j ^ 2 + M j k ^ 2 else 0 :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ cutInnerTerm_nonneg M i k j
  rw [cutSparsityTerm, Real.sqrt_eq_zero hsum_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun j _ ↦ cutInnerTerm_nonneg M i k j]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h k j hki hij ↦ ?_, fun h k ↦ ?_⟩
  · have hk := (Finset.sum_eq_zero_iff_of_nonneg
      fun j' _ ↦ cutInnerTerm_nonneg M i k j').mp (h k) j (Finset.mem_univ j)
    simp only [hki, hij, and_self, ↓reduceIte] at hk
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff, sq_eq_zero_iff] at hk
    exact hk
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hkj
    · obtain ⟨h1, h2⟩ := h k j hkj.1 hkj.2
      simp [h1, h2]
    · rfl

/-- Summing `cutSparsityTerm M i` over a subset of cuts `S : Finset (Fin D)` vanishes if and only
if every entry across any cut `i ∈ S` vanishes (Appendix B.2, Fig. 5 right). -/
theorem subset_cutSparsityTerm_eq_zero_iff {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (S : Finset (Fin D)) :
    (∑ i ∈ S, cutSparsityTerm M i) = 0 ↔
      ∀ k j : Fin D, (∃ i ∈ S, k ≤ i ∧ i < j) → M k j = 0 ∧ M j k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ cutSparsityTerm_nonneg M i]
  simp only [cutSparsityTerm_eq_zero_iff]
  constructor
  · rintro h k j ⟨i, hi, hki, hij⟩
    exact h i hi k j hki hij
  · intro h i hi k j hki hij
    exact h k j ⟨i, hi, hki, hij⟩

/-- Equivalent block-partition formulation of `subset_cutSparsityTerm_eq_zero_iff`: the cut-subset
penalty vanishes if and only if `M a b = 0` whenever `a` and `b` are separated by some cut
`i ∈ S`. -/
theorem subset_cutSparsityTerm_eq_zero_iff_blockPartition {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (S : Finset (Fin D)) :
    (∑ i ∈ S, cutSparsityTerm M i) = 0 ↔
      ∀ a b : Fin D, (¬ ∀ i ∈ S, a ≤ i ↔ b ≤ i) → M a b = 0 := by
  rw [subset_cutSparsityTerm_eq_zero_iff]
  constructor
  · intro h a b hab
    push Not at hab
    obtain ⟨i, hi, hne⟩ := hab
    rcases hne with ⟨hai, hib⟩ | ⟨hia, hbi⟩
    · exact (h a b ⟨i, hi, hai, hib⟩).1
    · exact (h b a ⟨i, hi, hbi, hia⟩).2
  · rintro h k j ⟨i, hi, hki, hij⟩
    have hsep : ¬ ∀ i' ∈ S, k ≤ i' ↔ j ≤ i' := by
      intro hall
      exact (not_le_of_gt hij) ((hall i hi).mp hki)
    exact ⟨h k j hsep, h j k (fun hall ↦ hsep fun i' hi' ↦ (hall i' hi').symm)⟩

/-- The per-matrix sparsity regularization penalty `matrixSparsityLoss M` vanishes if and only
if `M` is diagonal (`Matrix.IsDiag M`), trivializing all off-diagonal couplings into $1$-dimensional
subspaces (Section 5.2). -/
theorem matrixSparsityLoss_eq_zero_iff_isDiag {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    matrixSparsityLoss M = 0 ↔ Matrix.IsDiag M := by
  rw [matrixSparsityLoss, subset_cutSparsityTerm_eq_zero_iff]
  constructor
  · intro h a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (h a b ⟨a, Finset.mem_univ a, le_rfl, hlt⟩).1
    · exact (h b a ⟨b, Finset.mem_univ b, le_rfl, hgt⟩).2
  · rintro h k j ⟨i, _, hki, hij⟩
    have hne : k ≠ j := ne_of_lt (lt_of_le_of_lt hki hij)
    exact ⟨h hne, h hne.symm⟩

end SoftSparsityLoss

/-! ### Section 6.3 & Appendix C.3: Unsupervised Separation of Identity and Action via Orbits -/

section MultiObjectOrbits

/-- The orbit quotient space `W / G` of world states under a (possibly non-transitive) group
action, capturing transformation-invariant object identities across orbits (Section 6.3). -/
abbrev orbitQuotient (G W : Type*) [Group G] [MulAction G W] : Type _ :=
  MulAction.orbitRel.Quotient G W

/-- Canonical projection `W → orbitQuotient G W` sending each world state `w` to its `G`-orbit.
-/
def toOrbitQuotient (G W : Type*) [Group G] [MulAction G W] (w : W) : orbitQuotient G W :=
  Quotient.mk (MulAction.orbitRel G W) w

/-- Two world states have the same image under `toOrbitQuotient G W` if and only if one lies in
the `G`-orbit of the other. -/
@[simp]
theorem toOrbitQuotient_eq_iff {G W : Type*} [Group G] [MulAction G W] {w₁ w₂ : W} :
    toOrbitQuotient G W w₁ = toOrbitQuotient G W w₂ ↔ ∃ g : G, g • w₁ = w₂ := by
  rw [toOrbitQuotient, toOrbitQuotient, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-- The orbit projection `toOrbitQuotient G W` is `G`-invariant. -/
@[simp, grind =]
theorem toOrbitQuotient_smul {G W : Type*} [Group G] [MulAction G W] (g : G) (w : W) :
    toOrbitQuotient G W (g • w) = toOrbitQuotient G W w :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-- An action of `G` on `W` is transitive if and only if `orbitQuotient G W` is a subsingleton.
-/
theorem orbitQuotient_subsingleton_iff_transitive (G W : Type*) [Group G] [MulAction G W] :
    Subsingleton (orbitQuotient G W) ↔ IsTransitiveAction G W := by
  rw [isTransitiveAction_iff]
  constructor
  · intro hsub w₁ w₂
    exact toOrbitQuotient_eq_iff.mp (Subsingleton.elim _ _)
  · intro htrans
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    induction q₁ using Quotient.ind with
    | _ w₁ =>
      induction q₂ using Quotient.ind with
      | _ w₂ => exact toOrbitQuotient_eq_iff.mpr (htrans w₁ w₂)

/-- When the action of `G` on `W` is transitive (single object), the orbit quotient
`orbitQuotient G W` collapses to a subsingleton. -/
theorem orbitQuotient_subsingleton_of_transitive {G W : Type*} [Group G] [MulAction G W]
    (htrans : IsTransitiveAction G W) : Subsingleton (orbitQuotient G W) :=
  (orbitQuotient_subsingleton_iff_transitive G W).mpr htrans

private theorem projectionOnto_invariant_of_trivial_subrep {G Z : Type*} [Group G]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    (ρ : G →* (Z →L[ℝ] Z)ˣ) {V_id V_pose : Submodule ℝ Z} (hcompl : IsCompl V_id V_pose)
    (htriv : ∀ (g : G) (v : Z), v ∈ V_id → (ρ g : Z →L[ℝ] Z) v = v)
    (hinv : ∀ (g : G) (v : Z), v ∈ V_pose → (ρ g : Z →L[ℝ] Z) v ∈ V_pose)
    (g : G) (z : Z) :
    V_id.projectionOnto V_pose hcompl ((ρ g : Z →L[ℝ] Z) z) =
      V_id.projectionOnto V_pose hcompl z := by
  let z_id : Z := V_id.projection V_pose hcompl z
  let z_pose : Z := V_pose.projection V_id hcompl.symm z
  have hdecomp : z = z_id + z_pose :=
    (Submodule.projection_add_projection_eq_self hcompl z).symm
  have hid_mem : z_id ∈ V_id := Submodule.projection_apply_mem hcompl z
  have hpose_mem : z_pose ∈ V_pose :=
    Submodule.projection_apply_mem hcompl.symm z
  conv_lhs => rw [hdecomp, map_add, htriv g z_id hid_mem]
  rw [map_add, Submodule.projectionOnto_projection,
    Submodule.projectionOnto_apply_of_mem_right hcompl (hinv g z_pose hpose_mem), add_zero]

/-- If the representation space `Z` decomposes into a direct sum `V_id ⊕ V_pose` where `V_pose`
is `ρ`-invariant and `V_id` is a trivial subrepresentation of `ρ`, then for any group-structured
representation `(ρ, h)` of `(W, b)`, the `V_id`-projection of `h ∘ b` is constant along every
`G`-orbit (Section 6.3, Appendix C.3). -/
theorem eq_on_orbit_of_trivial_subrep {G W O Z : Type*} [Group G] [MulAction G W]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {b : W → O} {h : O → Z} {ρ : G →* (Z →L[ℝ] Z)ˣ}
    (hgs : IsGroupStructured b h ρ)
    {V_id V_pose : Submodule ℝ Z} (hcompl : IsCompl V_id V_pose)
    (htriv : ∀ (g : G) (v : Z), v ∈ V_id → (ρ g : Z →L[ℝ] Z) v = v)
    (hinv : ∀ (g : G) (v : Z), v ∈ V_pose → (ρ g : Z →L[ℝ] Z) v ∈ V_pose)
    {w₁ w₂ : W} (hw : w₂ ∈ actionOrbit G w₁) :
    V_id.projectionOnto V_pose hcompl (h (b w₁)) =
      V_id.projectionOnto V_pose hcompl (h (b w₂)) := by
  obtain ⟨g, rfl⟩ := mem_actionOrbit_iff.mp hw
  rw [hgs g w₁, projectionOnto_invariant_of_trivial_subrep ρ hcompl htriv hinv g (h (b w₁))]

/-- Under the hypotheses of `eq_on_orbit_of_trivial_subrep`, the `V_id`-component of `h ∘ b`
factors uniquely through the orbit quotient `orbitQuotient G W` (Section 6.3, Discussion). -/
theorem factors_through_orbitQuotient_of_trivial_subrep {G W O Z : Type*}
    [Group G] [MulAction G W]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {b : W → O} {h : O → Z} {ρ : G →* (Z →L[ℝ] Z)ˣ}
    (hgs : IsGroupStructured b h ρ)
    {V_id V_pose : Submodule ℝ Z} (hcompl : IsCompl V_id V_pose)
    (htriv : ∀ (g : G) (v : Z), v ∈ V_id → (ρ g : Z →L[ℝ] Z) v = v)
    (hinv : ∀ (g : G) (v : Z), v ∈ V_pose → (ρ g : Z →L[ℝ] Z) v ∈ V_pose) :
    ∃! f : orbitQuotient G W → V_id,
      ∀ w : W, f (toOrbitQuotient G W w) = V_id.projectionOnto V_pose hcompl (h (b w)) := by
  refine ⟨Quotient.lift (fun w ↦ V_id.projectionOnto V_pose hcompl (h (b w)))
    (fun w₁ w₂ hrel ↦ ?_), fun w ↦ rfl, fun f' hf' ↦ funext fun q ↦ ?_⟩
  · obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply).mp hrel
    rw [← hg, hgs g w₂,
      projectionOnto_invariant_of_trivial_subrep ρ hcompl htriv hinv g (h (b w₂))]
  · induction q using Quotient.ind with
    | _ w => exact hf' w

/-- Product action of a transformation group `G` on `W_pose × I` ("Where" pose `W_pose` paired
with "What" object identity `I`), acting on the pose coordinate while preserving object identity
(Section 6.3). -/
@[instance_reducible]
def prodAction (G W_pose I : Type*) [Group G] [MulAction G W_pose] :
    MulAction G (W_pose × I) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul g₁ g₂ p := Prod.ext (mul_smul g₁ g₂ p.1) rfl

attribute [local instance] prodAction

/-- Evaluation of `prodAction` scalar multiplication on `(w, i) : W_pose × I`. -/
@[simp, grind =]
theorem prodAction_smul {G W_pose I : Type*} [Group G] [MulAction G W_pose]
    (g : G) (p : W_pose × I) :
    g • p = (g • p.1, p.2) :=
  rfl

/-- Direct-sum representation `ρ_pose ⊕ 1` on `Z_pose × Z_id` acting via `ρ_pose` on the pose
factor and trivially on the object-identity factor (Section 6.3, Appendix C.3). -/
def prodTrivialRep {G Z_pose : Type*} [Group G]
    [AddCommGroup Z_pose] [Module ℝ Z_pose] [TopologicalSpace Z_pose]
    [IsTopologicalAddGroup Z_pose]
    (ρ_pose : G →* (Z_pose →L[ℝ] Z_pose)ˣ)
    (Z_id : Type*) [AddCommGroup Z_id] [Module ℝ Z_id] [TopologicalSpace Z_id]
    [IsTopologicalAddGroup Z_id] :
    G →* ((Z_pose × Z_id) →L[ℝ] (Z_pose × Z_id))ˣ where
  toFun g :=
    { val := (ρ_pose g : Z_pose →L[ℝ] Z_pose).prodMap (ContinuousLinearMap.id ℝ Z_id)
      inv := (↑(ρ_pose g)⁻¹ : Z_pose →L[ℝ] Z_pose).prodMap (ContinuousLinearMap.id ℝ Z_id)
      val_inv := by
        ext x
        · exact DFunLike.congr_fun (ρ_pose g).val_inv x
        · simp
        · simp
        · simp
      inv_val := by
        ext x
        · exact DFunLike.congr_fun (ρ_pose g).inv_val x
        · simp
        · simp
        · simp }
  map_one' := by
    ext x <;> simp
  map_mul' g₁ g₂ := by
    ext x <;> simp

/-- Evaluation of `prodTrivialRep ρ_pose Z_id g` on `(z_pose, z_id)`. -/
@[simp, grind =]
theorem prodTrivialRep_apply {G Z_pose : Type*} [Group G]
    [AddCommGroup Z_pose] [Module ℝ Z_pose] [TopologicalSpace Z_pose]
    [IsTopologicalAddGroup Z_pose]
    (ρ_pose : G →* (Z_pose →L[ℝ] Z_pose)ˣ)
    (Z_id : Type*) [AddCommGroup Z_id] [Module ℝ Z_id] [TopologicalSpace Z_id]
    [IsTopologicalAddGroup Z_id] (g : G) (z : Z_pose × Z_id) :
    (prodTrivialRep ρ_pose Z_id g : (Z_pose × Z_id) →L[ℝ] (Z_pose × Z_id)) z =
      ((ρ_pose g : Z_pose →L[ℝ] Z_pose) z.1, z.2) :=
  rfl

/-- Combining a pose-equivariant encoder `h_pose : O → Z_pose` with an orbit-invariant identity
encoder `h_id : O → Z_id` yields a group-structured representation
`IsGroupStructured b (fun o ↦ (h_pose o, h_id o)) (prodTrivialRep ρ_pose Z_id)` on the
multi-object world space `W_pose × I` (Section 6.3). -/
theorem prodAction_isGroupStructured_of_orbitInvariant
    {G W_pose I O Z_pose Z_id : Type*} [Group G] [MulAction G W_pose]
    [AddCommGroup Z_pose] [Module ℝ Z_pose] [TopologicalSpace Z_pose]
    [IsTopologicalAddGroup Z_pose]
    [AddCommGroup Z_id] [Module ℝ Z_id] [TopologicalSpace Z_id]
    [IsTopologicalAddGroup Z_id]
    {b : W_pose × I → O} {h_pose : O → Z_pose} {h_id : O → Z_id}
    {ρ_pose : G →* (Z_pose →L[ℝ] Z_pose)ˣ}
    (hpose : ∀ (g : G) (w : W_pose) (i : I),
      h_pose (b (g • w, i)) = (ρ_pose g : Z_pose →L[ℝ] Z_pose) (h_pose (b (w, i))))
    (hid : ∀ (g : G) (w : W_pose) (i : I),
      h_id (b (g • w, i)) = h_id (b (w, i))) :
    IsGroupStructured b (fun o ↦ (h_pose o, h_id o)) (prodTrivialRep ρ_pose Z_id) := by
  intro g p
  rcases p with ⟨w, i⟩
  exact Prod.ext (hpose g w i) (hid g w i)

/-- When `G` acts transitively on a nonempty pose space `W_pose`, the orbit quotient
`orbitQuotient G (W_pose × I)` of `prodAction` is canonically equivalent to the object-identity
set `I`. -/
noncomputable def prodOrbitQuotientEquiv {G W_pose I : Type*} [Group G] [MulAction G W_pose]
    (htrans : IsTransitiveAction G W_pose) (hne : Nonempty W_pose) :
    orbitQuotient G (W_pose × I) ≃ I where
  toFun := Quotient.lift Prod.snd fun p₁ p₂ hrel ↦ by
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply).mp hrel
    exact (congrArg Prod.snd hg).symm
  invFun i := toOrbitQuotient G (W_pose × I) (hne.some, i)
  left_inv q := by
    induction q using Quotient.ind with
    | _ p =>
      change toOrbitQuotient G (W_pose × I) (hne.some, p.2) = toOrbitQuotient G (W_pose × I) p
      rw [toOrbitQuotient_eq_iff]
      obtain ⟨g, hg⟩ := htrans hne.some p.1
      exact ⟨g, Prod.ext hg rfl⟩
  right_inv _ := rfl

end MultiObjectOrbits

/-! ### Section 6.4 & Footnote 1: $\mathrm{SO}(3)$ Conjugation Representation and $1 + 3 + 5 = 9$ -/

section SO3Conjugation

private noncomputable def elemConjCLM (p i q j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun M := Matrix.single p i (1 : ℝ) * M * Matrix.single j q (1 : ℝ)
      map_add' M₁ M₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' c M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

private lemma elemConjCLM_apply (p i q j : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℝ) (r c : Fin 3) :
    elemConjCLM p i q j M r c = if r = p ∧ c = q then M i j else 0 := by
  change (Matrix.single p i (1 : ℝ) * M * Matrix.single j q (1 : ℝ)) r c = _
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hrp : r = p <;> by_cases hcq : c = q
  · subst hrp hcq
    simp
  · subst hrp
    simp [hcq, Ne.symm hcq]
  · subst hcq
    simp [hrp, Ne.symm hrp]
  · simp [hrp, hcq, Ne.symm hrp, Ne.symm hcq]

/-- Continuous `ℝ`-linear conjugation operator $M \mapsto R M R^\top$ on $3 \times 3$ real matrices
for $R \in \mathrm{SO}(3)$ (Section 6.4). -/
noncomputable def so3ConjCLM (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun M := (R : Matrix (Fin 3) (Fin 3) ℝ) * M * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
      map_add' M₁ M₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' c M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

/-- Evaluation of `so3ConjCLM R` on a $3 \times 3$ real matrix `M`. -/
@[simp, grind =]
theorem so3ConjCLM_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    so3ConjCLM R M = (R : Matrix (Fin 3) (Fin 3) ℝ) * M * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
  rfl

/-- The identity element $1 \in \mathrm{SO}(3)$ acts as the identity operator under `so3ConjCLM`.
-/
@[simp]
theorem so3ConjCLM_one : so3ConjCLM 1 = 1 := by
  ext M r c
  simp

/-- `so3ConjCLM` preserves group multiplication in $\mathrm{SO}(3)$. -/
@[simp]
theorem so3ConjCLM_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ConjCLM (R₁ * R₂) = so3ConjCLM R₁ * so3ConjCLM R₂ := by
  ext M r c
  change (((R₁ * R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * M *
      ((R₁ * R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) r c =
    so3ConjCLM R₁ (so3ConjCLM R₂ M) r c
  rw [Submonoid.coe_mul, Matrix.transpose_mul, so3ConjCLM_apply, so3ConjCLM_apply]
  simp only [Matrix.mul_assoc]

private lemma so3ConjCLM_eq_sum (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ConjCLM R = ∑ p : Fin 3, ∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3,
      ((R : Matrix (Fin 3) (Fin 3) ℝ) p i * (R : Matrix (Fin 3) (Fin 3) ℝ) q j) •
        elemConjCLM p i q j := by
  ext M r c
  symm
  simp only [sum_apply, smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    elemConjCLM_apply, smul_eq_mul, so3ConjCLM_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single r (fun p _ hpr ↦ by simp [Ne.symm hpr])
    (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp only [true_and]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single c (fun q _ hqc ↦ by simp [Ne.symm hqc])
    (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp only [↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Continuity of `so3ConjCLM` on `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem continuous_so3ConjCLM : Continuous so3ConjCLM := by
  change Continuous (fun R ↦ so3ConjCLM R)
  simp_rw [so3ConjCLM_eq_sum]
  refine continuous_finsetSum Finset.univ fun p _ ↦
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun q _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hcoeff : Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (R : Matrix (Fin 3) (Fin 3) ℝ) p i * (R : Matrix (Fin 3) (Fin 3) ℝ) q j) :=
    (continuous_subtype_val.matrix_elem p i).mul (continuous_subtype_val.matrix_elem q j)
  exact hcoeff.smul continuous_const

/-- Continuous conjugation representation of $\mathrm{SO}(3)$ on $3 \times 3$ real matrices:
$\rho : \mathrm{SO}(3) \to \mathrm{GL}(M_3(\mathbb{R}))$, $R \mapsto (M \mapsto R M R^\top)$
(Section 6.4). -/
noncomputable def so3ConjRep :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →ₜ*
      (Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  toFun R :=
    { val := so3ConjCLM R
      inv := so3ConjCLM R⁻¹
      val_inv := by rw [← so3ConjCLM_mul, mul_inv_cancel, so3ConjCLM_one]
      inv_val := by rw [← so3ConjCLM_mul, inv_mul_cancel, so3ConjCLM_one] }
  map_one' := Units.ext so3ConjCLM_one
  map_mul' R₁ R₂ := Units.ext (so3ConjCLM_mul R₁ R₂)
  continuous_toFun := by
    have hinv : Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ R⁻¹) :=
      continuous_induced_rng.mpr continuous_subtype_val.matrix_conjTranspose
    exact Units.continuous_iff.mpr ⟨continuous_so3ConjCLM, continuous_so3ConjCLM.comp hinv⟩

/-- Evaluation of `so3ConjRep R` as a continuous linear map on `Matrix (Fin 3) (Fin 3) ℝ`. -/
@[simp, grind =]
theorem so3ConjRep_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (so3ConjRep R : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) = so3ConjCLM R :=
  rfl

/-- Row-major vectorization linear equivalence $\mathrm{vec} : M_{m \times n}(\mathbb{R})
\xrightarrow{\sim} \mathbb{R}^{mn}$ indexed via `finProdFinEquiv` (Footnote 1). -/
def matVec {m n : ℕ} : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Fin (m * n) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv A := by
    ext i j
    simp
  right_inv v := by
    ext k
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entry of `matVec A` at index `k : Fin (m * n)`. -/
@[simp, grind =]
theorem matVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin (m * n)) :
    matVec A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

/-- Kronecker product matrix $A \otimes B$ reindexed to `Matrix (Fin (m * n)) (Fin (m * n)) ℝ`
via `finProdFinEquiv` (Footnote 1). -/
def kroneckerMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker A B)

/-- Entry of `kroneckerMatrix A B` at `(a, c) : Fin (m * n) × Fin (m * n)`. -/
@[simp, grind =]
theorem kroneckerMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (a c : Fin (m * n)) :
    kroneckerMatrix A B a c =
      A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm c).1 *
        B (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm c).2 :=
  rfl

/-- Kronecker vectorization identity (Footnote 1): for every $R \in \mathrm{SO}(3)$ and
$M \in M_3(\mathbb{R})$, $\mathrm{vec}(R M R^\top) = (R \otimes R)\mathrm{vec}(M)$. -/
theorem so3ConjCLM_kronecker (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matVec (so3ConjCLM R M) =
      kroneckerMatrix (R : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        matVec M := by
  ext k
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [matVec_apply, finProdFinEquiv.symm_apply_apply, so3ConjCLM_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, kroneckerMatrix_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The $1$-dimensional scalar subspace $\{c I_3 \mid c \in \mathbb{R}\} \subseteq M_3(\mathbb{R})$
(Section 6.4). -/
def so3ScalarSubmodule : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := { M | ∃ c : ℝ, M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [add_smul]⟩
  smul_mem' := by
    rintro r _ ⟨a, rfl⟩
    exact ⟨r * a, by rw [mul_smul]⟩

/-- Membership characterization for `so3ScalarSubmodule`. -/
@[simp, grind =]
theorem mem_so3ScalarSubmodule_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ so3ScalarSubmodule ↔ ∃ c : ℝ, M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  Iff.rfl

/-- The $3$-dimensional skew-symmetric subspace $\mathfrak{so}(3) = \{M \in M_3(\mathbb{R}) \mid
M^\top = -M\}$ (Section 6.4). -/
def so3SkewSubmodule : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := { M | Mᵀ = -M }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' r {A} hA := by
    change Aᵀ = -A at hA
    change (r • A)ᵀ = -(r • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Membership characterization for `so3SkewSubmodule`. -/
@[simp, grind =]
theorem mem_so3SkewSubmodule_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ so3SkewSubmodule ↔ Mᵀ = -M :=
  Iff.rfl

/-- The $5$-dimensional traceless symmetric subspace $\{M \in M_3(\mathbb{R}) \mid
M^\top = M \wedge \mathrm{tr}(M) = 0\}$ (Section 6.4). -/
def so3TracelessSymmSubmodule : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := { M | Mᵀ = M ∧ Matrix.trace M = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.trace_add, hA.1, hB.1,
      hA.2, hB.2, add_zero, and_self]
  smul_mem' r {A} hA := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.trace_smul, smul_eq_mul,
      hA.1, hA.2, mul_zero, and_self]

/-- Membership characterization for `so3TracelessSymmSubmodule`. -/
@[simp, grind =]
theorem mem_so3TracelessSymmSubmodule_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ so3TracelessSymmSubmodule ↔ Mᵀ = M ∧ Matrix.trace M = 0 :=
  Iff.rfl

/-- $\mathrm{SO}(3)$ conjugation acts trivially on the $1$-dimensional scalar subspace
`so3ScalarSubmodule`. -/
theorem so3ConjCLM_trivial_on_scalar (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ so3ScalarSubmodule) :
    so3ConjCLM R M = M := by
  obtain ⟨c, rfl⟩ := hM
  have horth : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp R.2.1
  rw [so3ConjCLM_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, horth]

/-- The scalar subspace `so3ScalarSubmodule` is invariant under `so3ConjCLM R`. -/
theorem so3ConjCLM_mem_so3ScalarSubmodule (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ so3ScalarSubmodule) :
    so3ConjCLM R M ∈ so3ScalarSubmodule := by
  rw [so3ConjCLM_trivial_on_scalar R hM]
  exact hM

/-- The skew-symmetric subspace `so3SkewSubmodule` is invariant under `so3ConjCLM R`. -/
theorem so3ConjCLM_mem_so3SkewSubmodule (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ so3SkewSubmodule) :
    so3ConjCLM R M ∈ so3SkewSubmodule := by
  rw [mem_so3SkewSubmodule_iff] at hM ⊢
  simp only [so3ConjCLM_apply, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- The traceless symmetric subspace `so3TracelessSymmSubmodule` is invariant under
`so3ConjCLM R`. -/
theorem so3ConjCLM_mem_so3TracelessSymmSubmodule (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ so3TracelessSymmSubmodule) :
    so3ConjCLM R M ∈ so3TracelessSymmSubmodule := by
  rw [mem_so3TracelessSymmSubmodule_iff] at hM ⊢
  refine ⟨?_, ?_⟩
  · simp only [so3ConjCLM_apply, Matrix.transpose_mul, Matrix.transpose_transpose, hM.1,
      Matrix.mul_assoc]
  · have horth : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp R.2.1
    rw [so3ConjCLM_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, horth, Matrix.one_mul, hM.2]

/-- Indexed triple of $\mathrm{SO}(3)$-invariant submodules `![so3ScalarSubmodule,
so3SkewSubmodule, so3TracelessSymmSubmodule]` of $M_3(\mathbb{R})$. -/
def so3Submodules : Fin 3 → Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  ![so3ScalarSubmodule, so3SkewSubmodule, so3TracelessSymmSubmodule]

private noncomputable def so3DecompInv (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ i : Fin 3, so3Submodules i
  | ⟨0, _⟩ => ⟨((Matrix.trace M) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ),
      ⟨Matrix.trace M / 3, rfl⟩⟩
  | ⟨1, _⟩ => ⟨((1 / 2 : ℝ)) • (M - Mᵀ), by
      change ((1 / 2 : ℝ) • (M - Mᵀ)) ∈ so3SkewSubmodule
      rw [mem_so3SkewSubmodule_iff, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_transpose, ← smul_neg, neg_sub]⟩
  | ⟨2, _⟩ => ⟨((1 / 2 : ℝ)) • (M + Mᵀ) - ((Matrix.trace M) / 3) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ), by
      change (((1 / 2 : ℝ)) • (M + Mᵀ) - ((Matrix.trace M) / 3) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∈ so3TracelessSymmSubmodule
      rw [mem_so3TracelessSymmSubmodule_iff]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
          Matrix.transpose_transpose, Matrix.transpose_one, add_comm Mᵀ M]
      · simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
          Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
        ring⟩

private lemma trace_eq_zero_of_mem_so3Skew {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ so3SkewSubmodule) : Matrix.trace A = 0 := by
  have htr : Matrix.trace A = -Matrix.trace A := by
    calc
      Matrix.trace A = Matrix.trace Aᵀ := (Matrix.trace_transpose A).symm
      _ = Matrix.trace (-A) := congrArg Matrix.trace hA
      _ = -Matrix.trace A := Matrix.trace_neg A
  linarith

/-- The $9$-dimensional space $M_3(\mathbb{R})$ decomposes as the internal direct sum
`so3ScalarSubmodule ⊕ so3SkewSubmodule ⊕ so3TracelessSymmSubmodule` (Section 6.4). -/
theorem so3Decomposition_isInternal : DirectSum.IsInternal so3Submodules := by
  let equivFun : (∀ i : Fin 3, so3Submodules i) ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun f := (f 0 : Matrix (Fin 3) (Fin 3) ℝ) + (f 1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (f 2 : Matrix (Fin 3) (Fin 3) ℝ)
      map_add' f g := by
        simp only [Pi.add_apply, Submodule.coe_add]
        abel
      map_smul' r f := by
        simp only [RingHom.id_apply, Pi.smul_apply, Submodule.coe_smul, smul_add]
      invFun := so3DecompInv
      left_inv f := by
        obtain ⟨c, hc⟩ := (f 0).2
        have h0 : (f 0 : Matrix (Fin 3) (Fin 3) ℝ) = c • 1 := hc
        have h1 : (f 1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ so3SkewSubmodule := (f 1).2
        have h1T : ((f 1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = -(f 1 : Matrix (Fin 3) (Fin 3) ℝ) := h1
        have h2 : (f 2 : Matrix (Fin 3) (Fin 3) ℝ) ∈ so3TracelessSymmSubmodule := (f 2).2
        let M : Matrix (Fin 3) (Fin 3) ℝ :=
          (f 0 : Matrix (Fin 3) (Fin 3) ℝ) + (f 1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (f 2 : Matrix (Fin 3) (Fin 3) ℝ)
        have htrM : Matrix.trace M = 3 * c := by
          simp only [M, Matrix.trace_add, h0, Matrix.trace_smul, Matrix.trace_one,
            Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
            trace_eq_zero_of_mem_so3Skew h1, h2.2]
          ring
        have hTM : Mᵀ = (f 0 : Matrix (Fin 3) (Fin 3) ℝ) - (f 1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (f 2 : Matrix (Fin 3) (Fin 3) ℝ) := by
          simp only [M, Matrix.transpose_add, h0, Matrix.transpose_smul, Matrix.transpose_one,
            h1T, h2.1]
          abel
        funext i
        fin_cases i
        · apply Subtype.ext
          change ((Matrix.trace M) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
            (f 0 : Matrix (Fin 3) (Fin 3) ℝ)
          rw [htrM, mul_div_cancel_left₀ c (by norm_num), h0]
        · apply Subtype.ext
          change (1 / 2 : ℝ) • (M - Mᵀ) = (f 1 : Matrix (Fin 3) (Fin 3) ℝ)
          have hsub : M - Mᵀ = (2 : ℝ) • (f 1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            ext r c
            simp [M, hTM]
            ring
          rw [hsub, smul_smul]
          norm_num
        · apply Subtype.ext
          change (1 / 2 : ℝ) • (M + Mᵀ) - ((Matrix.trace M) / 3) •
            (1 : Matrix (Fin 3) (Fin 3) ℝ) = (f 2 : Matrix (Fin 3) (Fin 3) ℝ)
          have hadd : (1 / 2 : ℝ) • (M + Mᵀ) =
              (f 0 : Matrix (Fin 3) (Fin 3) ℝ) + (f 2 : Matrix (Fin 3) (Fin 3) ℝ) := by
            ext r c
            simp [M, hTM]
            ring
          rw [hadd, htrM, mul_div_cancel_left₀ c (by norm_num), ← h0, add_sub_cancel_left]
      right_inv M := by
        ext r c
        simp [so3DecompInv]
        ring }
  let e : DirectSum (Fin 3) (fun i ↦ so3Submodules i) ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (DirectSum.linearEquivFunOnFintype ℝ (Fin 3) (fun i ↦ so3Submodules i)).trans equivFun
  have hcoe : DirectSum.coeLinearMap so3Submodules = e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    ext x r c
    change (DirectSum.coeLinearMap so3Submodules
        (DirectSum.lof ℝ (Fin 3) (fun i ↦ so3Submodules i) i x) :
        Matrix (Fin 3) (Fin 3) ℝ) r c =
      (equivFun (DirectSum.linearEquivFunOnFintype ℝ (Fin 3) (fun i ↦ so3Submodules i)
        (DirectSum.lof ℝ (Fin 3) (fun i ↦ so3Submodules i) i x))) r c
    rw [DirectSum.coeLinearMap_lof, DirectSum.linearEquivFunOnFintype_lof]
    fin_cases i <;> simp [equivFun]
  change Function.Bijective (DirectSum.coeLinearMap so3Submodules)
  rw [hcoe]
  exact e.bijective

private noncomputable def so3ScalarEquiv : ℝ ≃ₗ[ℝ] so3ScalarSubmodule where
  toFun c := ⟨c • (1 : Matrix (Fin 3) (Fin 3) ℝ), ⟨c, rfl⟩⟩
  invFun M := M.1 0 0
  left_inv c := by simp
  right_inv M := by
    obtain ⟨c, hc⟩ := M.2
    apply Subtype.ext
    have h00 : M.1 0 0 = c := by simp [hc]
    dsimp only
    rw [h00, hc]
  map_add' a b := Subtype.ext (add_smul a b 1)
  map_smul' r a := Subtype.ext (mul_smul r a 1)

private def so3SkewMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, v 0, v 1], ![-v 0, 0, v 2], ![-v 1, -v 2, 0]]

private lemma so3SkewMatrix_mem (v : Fin 3 → ℝ) : so3SkewMatrix v ∈ so3SkewSubmodule := by
  rw [mem_so3SkewSubmodule_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3SkewMatrix]

private noncomputable def so3SkewEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] so3SkewSubmodule where
  toFun v := ⟨so3SkewMatrix v, so3SkewMatrix_mem v⟩
  invFun M := ![M.1 0 1, M.1 0 2, M.1 1 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp [so3SkewMatrix]
  right_inv M := by
    have hT : M.1ᵀ = -M.1 := M.2
    have hent : ∀ i j : Fin 3, M.1 j i = -M.1 i j := fun i j ↦
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) hT
    have h00 : M.1 0 0 = 0 := by linarith [hent 0 0]
    have h11 : M.1 1 1 = 0 := by linarith [hent 1 1]
    have h22 : M.1 2 2 = 0 := by linarith [hent 2 2]
    have h10 : M.1 1 0 = -M.1 0 1 := hent 0 1
    have h20 : M.1 2 0 = -M.1 0 2 := hent 0 2
    have h21 : M.1 2 1 = -M.1 1 2 := hent 1 2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3SkewMatrix, h00, h11, h22, h10, h20, h21]
  map_add' u v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3SkewMatrix, -neg_add_rev, neg_add]
  map_smul' r v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3SkewMatrix]

private def so3TracelessSymmMatrix (v : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![v 0, v 2, v 3], ![v 2, v 1, v 4], ![v 3, v 4, -(v 0 + v 1)]]

private lemma so3TracelessSymmMatrix_mem (v : Fin 5 → ℝ) :
    so3TracelessSymmMatrix v ∈ so3TracelessSymmSubmodule := by
  rw [mem_so3TracelessSymmSubmodule_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [so3TracelessSymmMatrix]
  · simp [so3TracelessSymmMatrix, Matrix.trace, Fin.sum_univ_three]

private noncomputable def so3TracelessSymmEquiv :
    (Fin 5 → ℝ) ≃ₗ[ℝ] so3TracelessSymmSubmodule where
  toFun v := ⟨so3TracelessSymmMatrix v, so3TracelessSymmMatrix_mem v⟩
  invFun M := ![M.1 0 0, M.1 1 1, M.1 0 1, M.1 0 2, M.1 1 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp [so3TracelessSymmMatrix]
  right_inv M := by
    obtain ⟨hT, htr⟩ := M.2
    have hent : ∀ i j : Fin 3, M.1 j i = M.1 i j := fun i j ↦
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) hT
    have htr' : M.1 0 0 + M.1 1 1 + M.1 2 2 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_three] using htr
    have h10 : M.1 1 0 = M.1 0 1 := hent 0 1
    have h20 : M.1 2 0 = M.1 0 2 := hent 0 2
    have h21 : M.1 2 1 = M.1 1 2 := hent 1 2
    have h22 : M.1 2 2 = -(M.1 0 0 + M.1 1 1) := by linarith
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3TracelessSymmMatrix, h10, h20, h21, h22]
  map_add' u v := by
    apply Subtype.ext
    ext i j
    have h22 : -v 1 + -u 1 + (-v 0 + -u 0) = -u 1 + -u 0 + (-v 1 + -v 0) := by ring
    fin_cases i <;> fin_cases j <;> simp [so3TracelessSymmMatrix, h22]
  map_smul' r v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3TracelessSymmMatrix, mul_add]

/-- The scalar invariant subspace `so3ScalarSubmodule` has real dimension `1`. -/
@[simp]
theorem finrank_so3ScalarSubmodule : Module.finrank ℝ so3ScalarSubmodule = 1 := by
  rw [← LinearEquiv.finrank_eq so3ScalarEquiv, Module.finrank_self]

/-- The skew-symmetric invariant subspace `so3SkewSubmodule` has real dimension `3`. -/
@[simp]
theorem finrank_so3SkewSubmodule : Module.finrank ℝ so3SkewSubmodule = 3 := by
  rw [← LinearEquiv.finrank_eq so3SkewEquiv, Module.finrank_fin_fun]

/-- The traceless symmetric invariant subspace `so3TracelessSymmSubmodule` has real dimension `5`.
-/
@[simp]
theorem finrank_so3TracelessSymmSubmodule : Module.finrank ℝ so3TracelessSymmSubmodule = 5 := by
  rw [← LinearEquiv.finrank_eq so3TracelessSymmEquiv, Module.finrank_fin_fun]

/-- Dimension decomposition $1 + 3 + 5 = 9$ of $M_3(\mathbb{R})$ under $\mathrm{SO}(3)$
conjugation (Section 6.4). -/
theorem finrank_so3Decomposition_sum :
    Module.finrank ℝ so3ScalarSubmodule + Module.finrank ℝ so3SkewSubmodule +
      Module.finrank ℝ so3TracelessSymmSubmodule =
      Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [finrank_so3ScalarSubmodule, finrank_so3SkewSubmodule, finrank_so3TracelessSymmSubmodule,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

end SO3Conjugation

end Papers.arxiv_2207_12067

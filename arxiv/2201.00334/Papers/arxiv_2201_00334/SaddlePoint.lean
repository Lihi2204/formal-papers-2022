module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Konnov, "Primal-Dual Method for
   Optimization Problems with Changing Constraints", arXiv:2201.00334,
   https://arxiv.org/abs/2201.00334. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saddle-Point Infrastructure for Optimization Problems with Changing Constraints

This module formalizes the finite-dimensional block-Euclidean problem setting, basic index sets,
Lagrangian saddle points, basic-index transfer, Slater saddle-point existence, and the primal-dual
stepsize condition under standard Lean axioms.

## Main declarations

- `PrimalSpace`, `DualSpace`, `PrimalDualSpace`, `primalBlock`, `primalOfBlocks`,
  `primalBlockEquiv`, `dualBlock`, `dualOfBlocks`, `dualBlockEquiv`: block-Euclidean spaces and
  isometric equivalences.
- `submatrixRow`, `subvec`, `matCLM`, `submatCLM`, `affineSet`, `feasibleSet`, `solSet`,
  `optVal`: row-indexed subproblems, feasible sets, solution sets, and `EReal`-valued infima.
- `AssumptionA1`, `AssumptionA2`, `IsBasicIndexSetWrt`, `IsBasicIndexSet`: standing assumptions
  and basic index sets.
- `lagrangian`, `indexedLagrangian`, `dualSubspace`, `IsSaddlePointFor`, `saddlePointSet`,
  `lagrangeMultiplierSet`: modified dual subspaces and saddle-point characterizations.
- `saddlePointSet_nonempty_of_isBasicIndexSet`, `fullSaddlePointSet_nonempty_of_interior`,
  `fullSaddlePointSet_nonempty_of_eq_univ`: basic-index saddle-point transfer and Slater
  existence.
- `StepsizeCond`: the primal-dual stepsize bound and its squared-norm inequality.

## Source correspondence

Formalizes Section 2 of `main.tex` (lines
123–309), together with the stepsize condition (`\eqref{eq:3.5}`, lines 434–437) and the
unconditional basic-index transfer used at the start of Section 3:
- Problem family and optimal values (`\eqref{eq:2.1}`–`\eqref{eq:2.4}`): `affineSet`,
  `feasibleSet`, `solSet`, `optVal`.
- Lemma: `unconstrainedOptVal_eq_and_inter_eq_solSet`.
- Definition: `IsBasicIndexSetWrt`, `IsBasicIndexSet`.
- Lemma: `optVal_and_feasibleSet_and_solSet_eq_of_isBasicIndexSetWrt`,
  `optVal_and_feasibleSet_and_solSet_eq_of_isBasicIndexSet`.
- Saddle-point characterizations (`\eqref{eq:2.5}`–`\eqref{eq:2.6}`):
  `isSaddlePointFor_iff_submatCLM_eq_and_le`,
  `mem_saddlePointSet_iff_mem_solSet_and_lagrangeMultiplierSet`, `lagrangeMultiplierSet_empty`.
- Proposition:
  `solSet_eq_and_lagrangeMultiplierSet_subset_of_isBasicIndexSetWrt`.
- Corollary:
  `solSet_eq_and_lagrangeMultiplierSet_subset_of_isBasicIndexSet`.
- Proposition:
  `inter_eq_solSet_and_zero_mem_lagrangeMultiplierSet`.

## Formalization Notes

In `main.tex` (Section 3, lines 303–307), the author invokes
Rockafellar Corollary 28.2.2 to state that the full saddle-point set $W^*$ is nonempty under
assumptions (A1)–(A2) alone. However, Rockafellar Corollary 28.2.2 requires either polyhedrality
of $X$ or a relative-interior Slater constraint qualification; without such a qualification,
$W^*$ can be empty even when (A1)–(A2) hold. Accordingly, this module provides
`fullSaddlePointSet_nonempty_of_interior` and `fullSaddlePointSet_nonempty_of_eq_univ` under
explicit interior Slater hypotheses, while establishing the basic-index transfer
`saddlePointSet_nonempty_of_isBasicIndexSet` ($W^* \neq \varnothing \implies W^*_I \neq
\varnothing$ for basic $I$) unconditionally.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_00334

open scoped InnerProductSpace Matrix

/-! ### Block-Euclidean primal and dual spaces -/

/-- Primal Euclidean space $\mathbb{R}^{mn}$ partitioned into $m$ blocks of size $n$. -/
abbrev PrimalSpace (m n : ℕ) : Type := EuclideanSpace ℝ (Fin m × Fin n)

/-- Dual Euclidean space $\mathbb{R}^{ln}$ partitioned into $l$ blocks of size $n$. -/
abbrev DualSpace (l n : ℕ) : Type := EuclideanSpace ℝ (Fin l × Fin n)

/-- Product primal-dual Euclidean space $\mathbb{R}^{mn} \times \mathbb{R}^{ln}$. -/
abbrev PrimalDualSpace (m l n : ℕ) : Type := WithLp 2 (PrimalSpace m n × DualSpace l n)

variable {l m n : ℕ}

/-- The $j$-th $n$-dimensional block of a vector in `PrimalSpace m n`. -/
def primalBlock (x : PrimalSpace m n) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun c ↦ x.ofLp (j, c)

/-- Assembles a vector in `PrimalSpace m n` from its $m$ $n$-dimensional blocks. -/
def primalOfBlocks (xs : Fin m → EuclideanSpace ℝ (Fin n)) : PrimalSpace m n :=
  WithLp.toLp 2 fun p ↦ (xs p.1).ofLp p.2

/-- Coordinate value of `primalBlock`. -/
@[simp, grind =] theorem primalBlock_ofLp (x : PrimalSpace m n) (j : Fin m) (c : Fin n) :
    (primalBlock x j).ofLp c = x.ofLp (j, c) := rfl

/-- Coordinate value of `primalOfBlocks`. -/
@[simp, grind =] theorem primalOfBlocks_ofLp (xs : Fin m → EuclideanSpace ℝ (Fin n))
    (p : Fin m × Fin n) : (primalOfBlocks xs).ofLp p = (xs p.1).ofLp p.2 := rfl

/-- Extracting a block from `primalOfBlocks` recovers the input block. -/
@[simp, grind =] theorem primalBlock_primalOfBlocks (xs : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin m) : primalBlock (primalOfBlocks xs) j = xs j := by ext c; rfl

/-- Assembling `primalOfBlocks` from `primalBlock` recovers the vector. -/
@[simp, grind =] theorem primalOfBlocks_primalBlock (x : PrimalSpace m n) :
    primalOfBlocks (primalBlock x) = x := by ext ⟨j, c⟩; rfl

/-- Blockwise extensionality for `PrimalSpace m n`. -/
theorem primal_ext_iff_primalBlock {x x' : PrimalSpace m n} :
    x = x' ↔ ∀ j : Fin m, primalBlock x j = primalBlock x' j := by
  refine ⟨by rintro rfl _; rfl, fun h ↦ ?_⟩
  rw [← primalOfBlocks_primalBlock x, ← primalOfBlocks_primalBlock x']
  congr 1; exact funext h

/-- The zero vector has zero primal blocks. -/
@[simp, grind =] theorem primalBlock_zero (j : Fin m) :
    primalBlock (0 : PrimalSpace m n) j = 0 := by ext c; rfl

/-- `primalBlock` preserves addition. -/
@[simp, grind =] theorem primalBlock_add (x x' : PrimalSpace m n) (j : Fin m) :
    primalBlock (x + x') j = primalBlock x j + primalBlock x' j := by ext c; rfl

/-- `primalBlock` preserves negation. -/
@[simp, grind =] theorem primalBlock_neg (x : PrimalSpace m n) (j : Fin m) :
    primalBlock (-x) j = -primalBlock x j := by ext c; rfl

/-- `primalBlock` preserves subtraction. -/
@[simp, grind =] theorem primalBlock_sub (x x' : PrimalSpace m n) (j : Fin m) :
    primalBlock (x - x') j = primalBlock x j - primalBlock x' j := by ext c; rfl

/-- `primalBlock` preserves scalar multiplication. -/
@[simp, grind =] theorem primalBlock_smul (r : ℝ) (x : PrimalSpace m n) (j : Fin m) :
    primalBlock (r • x) j = r • primalBlock x j := by ext c; rfl

/-- Inner product on `PrimalSpace m n` as the sum of block inner products. -/
@[grind =] theorem inner_primal_eq_sum_primalBlock (x x' : PrimalSpace m n) :
    ⟪x, x'⟫_ℝ = ∑ j : Fin m, ⟪primalBlock x j, primalBlock x' j⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, primalBlock_ofLp]
  exact Fintype.sum_prod_type fun p ↦ x'.ofLp p * x.ofLp p

/-- Squared norm on `PrimalSpace m n` as the sum of squared block norms. -/
@[grind =] theorem norm_sq_primal_eq_sum_primalBlock (x : PrimalSpace m n) :
    ‖x‖ ^ 2 = ∑ j : Fin m, ‖primalBlock x j‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact inner_primal_eq_sum_primalBlock x x

/-- Linear isometric equivalence between `PrimalSpace m n` and $m$ copies of $\mathbb{R}^n$. -/
def primalBlockEquiv (m n : ℕ) :
    PrimalSpace m n ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (primalBlock x)
  map_add' _ _ := by ext j c; rfl
  map_smul' _ _ := by ext j c; rfl
  invFun xs := primalOfBlocks xs.ofLp
  left_inv _ := by ext ⟨j, c⟩; rfl
  right_inv _ := by ext j c; rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_primal_eq_sum_primalBlock]; rfl

/-- Application formula for `primalBlockEquiv`. -/
@[simp, grind =] theorem primalBlockEquiv_apply (x : PrimalSpace m n) (j : Fin m) :
    primalBlockEquiv m n x j = primalBlock x j := rfl

/-- Inverse application formula for `primalBlockEquiv`. -/
@[simp, grind =] theorem primalBlockEquiv_symm_apply
    (xs : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    (primalBlockEquiv m n).symm xs = primalOfBlocks xs := rfl

/-- The $i$-th $n$-dimensional block of a vector in `DualSpace l n`. -/
def dualBlock (y : DualSpace l n) (i : Fin l) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun c ↦ y.ofLp (i, c)

/-- Assembles a vector in `DualSpace l n` from its $l$ $n$-dimensional blocks. -/
def dualOfBlocks (ys : Fin l → EuclideanSpace ℝ (Fin n)) : DualSpace l n :=
  WithLp.toLp 2 fun p ↦ (ys p.1).ofLp p.2

/-- Coordinate value of `dualBlock`. -/
@[simp, grind =] theorem dualBlock_ofLp (y : DualSpace l n) (i : Fin l) (c : Fin n) :
    (dualBlock y i).ofLp c = y.ofLp (i, c) := rfl

/-- Coordinate value of `dualOfBlocks`. -/
@[simp, grind =] theorem dualOfBlocks_ofLp (ys : Fin l → EuclideanSpace ℝ (Fin n))
    (p : Fin l × Fin n) : (dualOfBlocks ys).ofLp p = (ys p.1).ofLp p.2 := rfl

/-- Extracting a block from `dualOfBlocks` recovers the input block. -/
@[simp, grind =] theorem dualBlock_dualOfBlocks (ys : Fin l → EuclideanSpace ℝ (Fin n))
    (i : Fin l) : dualBlock (dualOfBlocks ys) i = ys i := by ext c; rfl

/-- Assembling `dualOfBlocks` from `dualBlock` recovers the vector. -/
@[simp, grind =] theorem dualOfBlocks_dualBlock (y : DualSpace l n) :
    dualOfBlocks (dualBlock y) = y := by ext ⟨i, c⟩; rfl

/-- Blockwise extensionality for `DualSpace l n`. -/
theorem dual_ext_iff_dualBlock {y y' : DualSpace l n} :
    y = y' ↔ ∀ i : Fin l, dualBlock y i = dualBlock y' i := by
  refine ⟨by rintro rfl _; rfl, fun h ↦ ?_⟩
  rw [← dualOfBlocks_dualBlock y, ← dualOfBlocks_dualBlock y']
  congr 1; exact funext h

/-- The zero vector has zero dual blocks. -/
@[simp, grind =] theorem dualBlock_zero (i : Fin l) :
    dualBlock (0 : DualSpace l n) i = 0 := by ext c; rfl

/-- `dualBlock` preserves addition. -/
@[simp, grind =] theorem dualBlock_add (y y' : DualSpace l n) (i : Fin l) :
    dualBlock (y + y') i = dualBlock y i + dualBlock y' i := by ext c; rfl

/-- `dualBlock` preserves negation. -/
@[simp, grind =] theorem dualBlock_neg (y : DualSpace l n) (i : Fin l) :
    dualBlock (-y) i = -dualBlock y i := by ext c; rfl

/-- `dualBlock` preserves subtraction. -/
@[simp, grind =] theorem dualBlock_sub (y y' : DualSpace l n) (i : Fin l) :
    dualBlock (y - y') i = dualBlock y i - dualBlock y' i := by ext c; rfl

/-- `dualBlock` preserves scalar multiplication. -/
@[simp, grind =] theorem dualBlock_smul (r : ℝ) (y : DualSpace l n) (i : Fin l) :
    dualBlock (r • y) i = r • dualBlock y i := by ext c; rfl

/-- Inner product on `DualSpace l n` as the sum of block inner products. -/
@[grind =] theorem inner_dual_eq_sum_dualBlock (y y' : DualSpace l n) :
    ⟪y, y'⟫_ℝ = ∑ i : Fin l, ⟪dualBlock y i, dualBlock y' i⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dualBlock_ofLp]
  exact Fintype.sum_prod_type fun p ↦ y'.ofLp p * y.ofLp p

/-- Squared norm on `DualSpace l n` as the sum of squared block norms. -/
@[grind =] theorem norm_sq_dual_eq_sum_dualBlock (y : DualSpace l n) :
    ‖y‖ ^ 2 = ∑ i : Fin l, ‖dualBlock y i‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact inner_dual_eq_sum_dualBlock y y

/-- Linear isometric equivalence between `DualSpace l n` and $l$ copies of $\mathbb{R}^n$. -/
def dualBlockEquiv (l n : ℕ) :
    DualSpace l n ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ (Fin n)) where
  toFun y := WithLp.toLp 2 (dualBlock y)
  map_add' _ _ := by ext i c; rfl
  map_smul' _ _ := by ext i c; rfl
  invFun ys := dualOfBlocks ys.ofLp
  left_inv _ := by ext ⟨i, c⟩; rfl
  right_inv _ := by ext i c; rfl
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_dual_eq_sum_dualBlock]; rfl

/-- Application formula for `dualBlockEquiv`. -/
@[simp, grind =] theorem dualBlockEquiv_apply (y : DualSpace l n) (i : Fin l) :
    dualBlockEquiv l n y i = dualBlock y i := rfl

/-- Inverse application formula for `dualBlockEquiv`. -/
@[simp, grind =] theorem dualBlockEquiv_symm_apply
    (ys : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ (Fin n))) :
    (dualBlockEquiv l n).symm ys = dualOfBlocks ys := rfl

/-- The squared norm on `PrimalDualSpace m l n` splits into primal and dual parts. -/
@[simp, grind =] theorem norm_sq_primalDual (x : PrimalSpace m n) (y : DualSpace l n) :
    ‖(WithLp.toLp 2 (x, y) : PrimalDualSpace m l n)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- The squared norm of an arbitrary element of `PrimalDualSpace m l n`. -/
theorem norm_sq_primalDual_ofLp (w : PrimalDualSpace m l n) :
    ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w

/-- The squared distance on `PrimalDualSpace m l n` splits into primal and dual parts. -/
@[simp, grind =] theorem dist_sq_primalDual (w₁ w₂ : PrimalDualSpace m l n) :
    dist w₁ w₂ ^ 2 = dist w₁.ofLp.1 w₂.ofLp.1 ^ 2 + dist w₁.ofLp.2 w₂.ofLp.2 ^ 2 := by
  simp only [dist_eq_norm]; exact WithLp.prod_norm_sq_eq_of_L2 (w₁ - w₂)

/-- The inner product on `PrimalDualSpace m l n` splits into primal and dual parts. -/
theorem inner_primalDual (w₁ w₂ : PrimalDualSpace m l n) :
    ⟪w₁, w₂⟫_ℝ = ⟪w₁.ofLp.1, w₂.ofLp.1⟫_ℝ + ⟪w₁.ofLp.2, w₂.ofLp.2⟫_ℝ := rfl

/-! ### Row-indexed submatrices, constraint sets, and optimal values -/

/-- The row submatrix $A_I$ formed by keeping the row blocks indexed by $I$. -/
def submatrixRow (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (I : Finset (Fin l)) :
    Matrix (↥I × Fin n) (Fin m × Fin n) ℝ :=
  A.submatrix (fun p ↦ (p.1.1, p.2)) id

/-- The subvector $b_I$ formed by keeping the blocks indexed by $I$. -/
def subvec (b : DualSpace l n) (I : Finset (Fin l)) : EuclideanSpace ℝ (↥I × Fin n) :=
  WithLp.toLp 2 fun p ↦ b.ofLp (p.1.1, p.2)

/-- The continuous linear map associated with the matrix $A$. -/
def matCLM (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) : PrimalSpace m n →L[ℝ] DualSpace l n :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- The continuous linear map associated with the row submatrix $A_I$. -/
def submatCLM (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (I : Finset (Fin l)) :
    PrimalSpace m n →L[ℝ] EuclideanSpace ℝ (↥I × Fin n) :=
  (Matrix.toEuclideanLin (submatrixRow A I)).toContinuousLinearMap

/-- Coordinate value of `subvec`. -/
@[simp, grind =] theorem subvec_ofLp (b : DualSpace l n) (I : Finset (Fin l)) (p : ↥I × Fin n) :
    (subvec b I).ofLp p = b.ofLp (p.1.1, p.2) := rfl

/-- `subvec` maps zero to zero. -/
@[simp, grind =] theorem subvec_zero (I : Finset (Fin l)) :
    subvec (0 : DualSpace l n) I = 0 := by ext p; rfl

/-- `subvec` preserves addition. -/
@[simp, grind =] theorem subvec_add (b₁ b₂ : DualSpace l n) (I : Finset (Fin l)) :
    subvec (b₁ + b₂) I = subvec b₁ I + subvec b₂ I := by ext p; rfl

/-- `subvec` preserves negation. -/
@[simp, grind =] theorem subvec_neg (b : DualSpace l n) (I : Finset (Fin l)) :
    subvec (-b) I = -subvec b I := by ext p; rfl

/-- `subvec` preserves subtraction. -/
@[simp, grind =] theorem subvec_sub (b₁ b₂ : DualSpace l n) (I : Finset (Fin l)) :
    subvec (b₁ - b₂) I = subvec b₁ I - subvec b₂ I := by ext p; rfl

/-- `subvec` preserves scalar multiplication. -/
@[simp, grind =] theorem subvec_smul (r : ℝ) (b : DualSpace l n) (I : Finset (Fin l)) :
    subvec (r • b) I = r • subvec b I := by ext p; rfl

/-- Two subvectors on $I$ agree if and only if their blocks at indices $i \in I$ agree. -/
theorem subvec_eq_iff_forall_mem {b₁ b₂ : DualSpace l n} {I : Finset (Fin l)} :
    subvec b₁ I = subvec b₂ I ↔ ∀ i ∈ I, dualBlock b₁ i = dualBlock b₂ i := by
  constructor
  · intro h i hi; ext c
    simpa [dualBlock_ofLp, subvec_ofLp] using
      congr_arg (fun v : EuclideanSpace ℝ (↥I × Fin n) ↦ v.ofLp (⟨i, hi⟩, c)) h
  · intro h; ext ⟨⟨i, hi⟩, c⟩
    simpa [dualBlock_ofLp, subvec_ofLp] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp c) (h i hi)

/-- Equality of full subvectors on `Finset.univ` is equivalent to vector equality. -/
@[simp]
theorem subvec_univ_eq_iff {b₁ b₂ : DualSpace l n} :
    subvec b₁ Finset.univ = subvec b₂ Finset.univ ↔ b₁ = b₂ := by
  rw [subvec_eq_iff_forall_mem, dual_ext_iff_dualBlock]; simp

/-- Restricting an equality of subvectors from $J$ to a subset $I \subseteq J$. -/
theorem subvec_eq_of_subset {b₁ b₂ : DualSpace l n} {I J : Finset (Fin l)}
    (hIJ : I ⊆ J) (h : subvec b₁ J = subvec b₂ J) : subvec b₁ I = subvec b₂ I := by
  rw [subvec_eq_iff_forall_mem] at h ⊢; exact fun i hi ↦ h i (hIJ hi)

/-- Applying `submatCLM A I` is restricting `matCLM A` to the index set $I$. -/
@[simp, grind =]
theorem submatCLM_eq_subvec_matCLM (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    (I : Finset (Fin l)) (x : PrimalSpace m n) : submatCLM A I x = subvec (matCLM A x) I := by
  ext ⟨⟨i, hi⟩, c⟩; rfl

/-- Application formula for `matCLM`. -/
theorem matCLM_apply_ofLp (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    (x : PrimalSpace m n) (p : Fin l × Fin n) : (matCLM A x).ofLp p = (A *ᵥ x.ofLp) p := rfl

/-- Squared norm of `subvec b I` as a sum over $i \in I$. -/
theorem norm_sq_subvec (b : DualSpace l n) (I : Finset (Fin l)) :
    ‖subvec b I‖ ^ 2 = ∑ i ∈ I, ‖dualBlock b i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subvec_ofLp]
  rw [Fintype.sum_prod_type]
  have hblk : ∀ i : ↥I, (∑ c : Fin n, b.ofLp (i.1, c) * b.ofLp (i.1, c)) =
      ‖dualBlock b i.1‖ ^ 2 := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dualBlock_ofLp, sq]
  simp_rw [hblk]
  exact Finset.sum_coe_sort I fun i ↦ ‖dualBlock b i‖ ^ 2

/-- Monotonicity of `‖subvec b I‖` with respect to the index set. -/
theorem norm_subvec_le_of_subset (b : DualSpace l n) {I J : Finset (Fin l)} (hIJ : I ⊆ J) :
    ‖subvec b I‖ ≤ ‖subvec b J‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_subvec, norm_sq_subvec]
  exact Finset.sum_le_sum_of_subset_of_nonneg hIJ fun _ _ _ ↦ sq_nonneg _

section ProblemSets

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}

/-- The affine constraint subspace $F_I = \{x \mid A_I x = b_I\}$. -/
def affineSet (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : Set (PrimalSpace m n) :=
  {x | submatCLM A I x = subvec b I}

/-- Definition of `affineSet`. -/
theorem affineSet_def (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : affineSet A b I = {x | submatCLM A I x = subvec b I} := rfl

/-- Membership in `affineSet`. -/
@[simp, grind =]
theorem mem_affineSet_iff {I : Finset (Fin l)} {x : PrimalSpace m n} :
    x ∈ affineSet A b I ↔ submatCLM A I x = subvec b I := Iff.rfl

/-- The full affine constraint set $F_L = \{x \mid Ax = b\}$. -/
def fullAffineSet (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    Set (PrimalSpace m n) :=
  affineSet A b Finset.univ

/-- Definition of `fullAffineSet`. -/
theorem fullAffineSet_def (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    fullAffineSet A b = affineSet A b Finset.univ := rfl

/-- Membership in `fullAffineSet`. -/
@[simp]
theorem mem_fullAffineSet_iff {x : PrimalSpace m n} :
    x ∈ fullAffineSet A b ↔ matCLM A x = b := by simp [fullAffineSet_def]

/-- The affine constraint set for the empty index set is the whole space. -/
@[simp]
theorem affineSet_empty (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    affineSet A b ∅ = Set.univ := by
  ext x; simp [Subsingleton.elim (subvec (matCLM A x) ∅) (subvec b ∅)]

/-- Larger index sets impose tighter affine constraints. -/
theorem affineSet_subset_of_subset {I J : Finset (Fin l)} (hIJ : I ⊆ J) :
    affineSet A b J ⊆ affineSet A b I := by
  intro x hx; rw [mem_affineSet_iff, submatCLM_eq_subvec_matCLM] at hx ⊢
  exact subvec_eq_of_subset hIJ hx

/-- Every affine constraint set $F_I$ is closed. -/
theorem isClosed_affineSet (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : IsClosed (affineSet A b I) :=
  isClosed_singleton.preimage (submatCLM A I).continuous

/-- Every affine constraint set $F_I$ is convex. -/
theorem convex_affineSet (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : Convex ℝ (affineSet A b I) :=
  (convex_singleton (subvec b I)).linear_preimage (submatCLM A I).toLinearMap

/-- The feasible set $D_I = X \cap F_I$. -/
def feasibleSet (X : Set (PrimalSpace m n)) (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    (b : DualSpace l n) (I : Finset (Fin l)) : Set (PrimalSpace m n) :=
  X ∩ affineSet A b I

/-- Definition of `feasibleSet`. -/
theorem feasibleSet_def (X : Set (PrimalSpace m n))
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : feasibleSet X A b I = X ∩ affineSet A b I := rfl

/-- Membership in `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {I : Finset (Fin l)} {x : PrimalSpace m n} :
    x ∈ feasibleSet X A b I ↔ x ∈ X ∧ submatCLM A I x = subvec b I := Iff.rfl

/-- The full feasible set $D = D_L = X \cap F_L$. -/
def fullFeasibleSet (X : Set (PrimalSpace m n)) (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    (b : DualSpace l n) : Set (PrimalSpace m n) :=
  feasibleSet X A b Finset.univ

/-- Definition of `fullFeasibleSet`. -/
theorem fullFeasibleSet_def (X : Set (PrimalSpace m n))
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    fullFeasibleSet X A b = feasibleSet X A b Finset.univ := rfl

/-- Membership in `fullFeasibleSet`. -/
@[simp]
theorem mem_fullFeasibleSet_iff {x : PrimalSpace m n} :
    x ∈ fullFeasibleSet X A b ↔ x ∈ X ∧ matCLM A x = b := by simp [fullFeasibleSet_def]

/-- The feasible set for the empty index set equals $X$. -/
@[simp]
theorem feasibleSet_empty (X : Set (PrimalSpace m n))
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    feasibleSet X A b ∅ = X := by simp [feasibleSet_def]

/-- Larger index sets yield smaller feasible sets. -/
theorem feasibleSet_subset_of_subset {I J : Finset (Fin l)} (hIJ : I ⊆ J) :
    feasibleSet X A b J ⊆ feasibleSet X A b I :=
  Set.inter_subset_inter_right X (affineSet_subset_of_subset hIJ)

/-- The solution set $D^*_I = \arg\min_{x \in D_I} f(x)$. -/
def solSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : Set (PrimalSpace m n) :=
  {x ∈ feasibleSet X A b I | IsMinOn f (feasibleSet X A b I) x}

/-- Definition of `solSet`. -/
theorem solSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) :
    solSet X f A b I = {x ∈ feasibleSet X A b I | IsMinOn f (feasibleSet X A b I) x} := rfl

/-- Membership in `solSet`. -/
@[simp, grind =]
theorem mem_solSet_iff {I : Finset (Fin l)} {x : PrimalSpace m n} :
    x ∈ solSet X f A b I ↔ x ∈ feasibleSet X A b I ∧ IsMinOn f (feasibleSet X A b I) x :=
  Iff.rfl

/-- The full solution set $D^* = D^*_L$. -/
def fullSolSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    Set (PrimalSpace m n) :=
  solSet X f A b Finset.univ

/-- Definition of `fullSolSet`. -/
theorem fullSolSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    fullSolSet X f A b = solSet X f A b Finset.univ := rfl

/-- Membership in `fullSolSet`. -/
theorem mem_fullSolSet_iff {x : PrimalSpace m n} :
    x ∈ fullSolSet X f A b ↔ x ∈ fullFeasibleSet X A b ∧ IsMinOn f (fullFeasibleSet X A b) x :=
  Iff.rfl

/-- The set $F^* = \arg\min_{x \in X} f(x)$ of minimizers without linear equality constraints. -/
def unconstrainedSolSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) :
    Set (PrimalSpace m n) :=
  {x ∈ X | IsMinOn f X x}

/-- Definition of `unconstrainedSolSet`. -/
theorem unconstrainedSolSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) :
    unconstrainedSolSet X f = {x ∈ X | IsMinOn f X x} := rfl

/-- Membership in `unconstrainedSolSet`. -/
@[simp, grind =]
theorem mem_unconstrainedSolSet_iff {x : PrimalSpace m n} :
    x ∈ unconstrainedSolSet X f ↔ x ∈ X ∧ IsMinOn f X x := Iff.rfl

/-- The solution set for the empty index set equals $F^*$. -/
@[simp]
theorem solSet_empty (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    solSet X f A b ∅ = unconstrainedSolSet X f := by simp [solSet_def, unconstrainedSolSet_def]

/-- The optimal value $f^*_I = \inf_{x \in D_I} f(x)$ in `EReal`. -/
def optVal (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : EReal :=
  sInf ((fun x ↦ (f x : EReal)) '' feasibleSet X A b I)

/-- Definition of `optVal`. -/
theorem optVal_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (I : Finset (Fin l)) :
    optVal X f A b I = sInf ((fun x ↦ (f x : EReal)) '' feasibleSet X A b I) := rfl

/-- The full optimal value $f^* = f^*_L$. -/
def fullOptVal (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) : EReal :=
  optVal X f A b Finset.univ

/-- Definition of `fullOptVal`. -/
theorem fullOptVal_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    fullOptVal X f A b = optVal X f A b Finset.univ := rfl

/-- The optimal value $f^{**} = \inf_{x \in X} f(x)$ without linear equality constraints. -/
def unconstrainedOptVal (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) : EReal :=
  sInf ((fun x ↦ (f x : EReal)) '' X)

/-- Definition of `unconstrainedOptVal`. -/
theorem unconstrainedOptVal_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) :
    unconstrainedOptVal X f = sInf ((fun x ↦ (f x : EReal)) '' X) := rfl

/-- The optimal value for the empty index set equals $f^{**}$. -/
@[simp]
theorem optVal_empty (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    optVal X f A b ∅ = unconstrainedOptVal X f := by simp [optVal_def, unconstrainedOptVal_def]

/-- Monotonicity of optimal values: $I \subseteq J \implies f^*_I \le f^*_J$. -/
theorem optVal_le_of_subset (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    {I J : Finset (Fin l)} (hIJ : I ⊆ J) : optVal X f A b I ≤ optVal X f A b J :=
  sInf_le_sInf (Set.image_mono (feasibleSet_subset_of_subset hIJ))

/-- Any point in `solSet X f A b I` achieves `optVal X f A b I`. -/
theorem optVal_eq_coe_of_mem_solSet {I : Finset (Fin l)} {x : PrimalSpace m n}
    (hx : x ∈ solSet X f A b I) : optVal X f A b I = (f x : EReal) := by
  refine le_antisymm (sInf_le ⟨x, hx.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨y, hy, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hx.2 hy)

/-- Any point in `unconstrainedSolSet X f` achieves `unconstrainedOptVal X f`. -/
theorem unconstrainedOptVal_eq_coe_of_mem {x : PrimalSpace m n}
    (hx : x ∈ unconstrainedSolSet X f) : unconstrainedOptVal X f = (f x : EReal) := by
  refine le_antisymm (sInf_le ⟨x, hx.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨y, hy, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hx.2 hy)

/-! ### Standing assumptions, basic index sets, and primal invariance -/

/-- Standing assumption (A1): $D^*$ is nonempty and $X$ is closed and convex. -/
def AssumptionA1 (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) : Prop :=
  (fullSolSet X f A b).Nonempty ∧ Convex ℝ X ∧ IsClosed X

/-- Definition of `AssumptionA1`. -/
theorem assumptionA1_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    AssumptionA1 X f A b ↔ (fullSolSet X f A b).Nonempty ∧ Convex ℝ X ∧ IsClosed X := Iff.rfl

/-- Characterization of `AssumptionA1`. -/
@[simp, grind =]
theorem assumptionA1_iff :
    AssumptionA1 X f A b ↔ (fullSolSet X f A b).Nonempty ∧ Convex ℝ X ∧ IsClosed X := Iff.rfl

/-- Under `AssumptionA1`, the full solution set $D^*$ is nonempty. -/
theorem AssumptionA1.fullSolSet_nonempty (h : AssumptionA1 X f A b) :
    (fullSolSet X f A b).Nonempty := h.1

/-- Under `AssumptionA1`, the full feasible set $D$ is nonempty. -/
theorem AssumptionA1.fullFeasibleSet_nonempty (h : AssumptionA1 X f A b) :
    (fullFeasibleSet X A b).Nonempty :=
  let ⟨x, hx⟩ := h.1; ⟨x, hx.1⟩

/-- Under `AssumptionA1`, every subproblem feasible set $D_I$ is nonempty. -/
theorem AssumptionA1.feasibleSet_nonempty (h : AssumptionA1 X f A b) (I : Finset (Fin l)) :
    (feasibleSet X A b I).Nonempty :=
  h.fullFeasibleSet_nonempty.mono (feasibleSet_subset_of_subset (Finset.subset_univ I))

/-- Under `AssumptionA1`, the set $X$ is nonempty. -/
theorem AssumptionA1.set_nonempty (h : AssumptionA1 X f A b) : X.Nonempty :=
  let ⟨x, hx⟩ := h.fullFeasibleSet_nonempty; ⟨x, hx.1⟩

/-- Under `AssumptionA1`, the set $X$ is convex. -/
theorem AssumptionA1.convex (h : AssumptionA1 X f A b) : Convex ℝ X := h.2.1

/-- Under `AssumptionA1`, the set $X$ is closed. -/
theorem AssumptionA1.isClosed (h : AssumptionA1 X f A b) : IsClosed X := h.2.2

/-- Standing assumption (A2): the objective $f$ is convex on the whole space. -/
def AssumptionA2 (f : PrimalSpace m n → ℝ) : Prop := ConvexOn ℝ Set.univ f

/-- Definition of `AssumptionA2`. -/
theorem assumptionA2_def (f : PrimalSpace m n → ℝ) :
    AssumptionA2 f ↔ ConvexOn ℝ Set.univ f := Iff.rfl

/-- Characterization of `AssumptionA2`. -/
@[simp, grind =]
theorem assumptionA2_iff : AssumptionA2 f ↔ ConvexOn ℝ Set.univ f := Iff.rfl

/-- Any function satisfying `AssumptionA2` is continuous on `PrimalSpace m n`. -/
theorem AssumptionA2.continuous (h : AssumptionA2 f) : Continuous f :=
  continuousOn_univ.mp (h.continuousOn isOpen_univ)

/-- If $F^* \cap F_I$ is nonempty, then $f^{**} = f^*_I$ and $F^* \cap F_I = D^*_I$. -/
theorem unconstrainedOptVal_eq_and_inter_eq_solSet {I : Finset (Fin l)}
    (hne : (unconstrainedSolSet X f ∩ affineSet A b I).Nonempty) :
    unconstrainedOptVal X f = optVal X f A b I ∧
      unconstrainedSolSet X f ∩ affineSet A b I = solSet X f A b I := by
  obtain ⟨x₀, hx₀F, hx₀A⟩ := hne
  have hx₀_sol : x₀ ∈ solSet X f A b I := ⟨⟨hx₀F.1, hx₀A⟩, fun y hy ↦ hx₀F.2 hy.1⟩
  have hval : unconstrainedOptVal X f = optVal X f A b I := by
    rw [unconstrainedOptVal_eq_coe_of_mem hx₀F, optVal_eq_coe_of_mem_solSet hx₀_sol]
  refine ⟨hval, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxF, hxA⟩; exact ⟨⟨hxF.1, hxA⟩, fun y hy ↦ hxF.2 hy.1⟩
  · intro x hxD; exact ⟨⟨hxD.1.1, fun y hy ↦ (hxD.2 hx₀_sol.1).trans (hx₀F.2 hy)⟩, hxD.1.2⟩

/-- Index set $I$ is a basic index set with respect to $J$ when $I \subseteq J$ and
$A_I x = b_I \implies A_J x = b_J$. -/
def IsBasicIndexSetWrt (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I J : Finset (Fin l)) : Prop :=
  I ⊆ J ∧ ∀ x : PrimalSpace m n, submatCLM A I x = subvec b I → submatCLM A J x = subvec b J

/-- Definition of `IsBasicIndexSetWrt`. -/
theorem isBasicIndexSetWrt_def (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I J : Finset (Fin l)) :
    IsBasicIndexSetWrt A b I J ↔
      I ⊆ J ∧ ∀ x : PrimalSpace m n, submatCLM A I x = subvec b I → submatCLM A J x = subvec b J :=
  Iff.rfl

/-- Characterization of `IsBasicIndexSetWrt`. -/
@[simp, grind =]
theorem isBasicIndexSetWrt_iff {I J : Finset (Fin l)} :
    IsBasicIndexSetWrt A b I J ↔
      I ⊆ J ∧ ∀ x : PrimalSpace m n, submatCLM A I x = subvec b I → submatCLM A J x = subvec b J :=
  Iff.rfl

/-- Index set $I$ is a basic index set when it is basic with respect to the full index set. -/
def IsBasicIndexSet (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : Prop :=
  IsBasicIndexSetWrt A b I Finset.univ

/-- Definition of `IsBasicIndexSet`. -/
theorem isBasicIndexSet_def (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : IsBasicIndexSet A b I ↔ IsBasicIndexSetWrt A b I Finset.univ := Iff.rfl

/-- Characterization of `IsBasicIndexSet`. -/
@[simp, grind =]
theorem isBasicIndexSet_iff {I : Finset (Fin l)} :
    IsBasicIndexSet A b I ↔
      ∀ x : PrimalSpace m n, submatCLM A I x = subvec b I → matCLM A x = b := by
  simp [isBasicIndexSet_def]

/-- The full index set is always a basic index set. -/
theorem isBasicIndexSet_univ (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    IsBasicIndexSet A b Finset.univ := by simp

/-- Every index set is basic with respect to itself. -/
theorem isBasicIndexSetWrt_refl (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : IsBasicIndexSetWrt A b I I := ⟨Finset.Subset.rfl, fun _ h ↦ h⟩

/-- Transitivity of `IsBasicIndexSetWrt`. -/
theorem IsBasicIndexSetWrt.trans {I J K : Finset (Fin l)} (hIJ : IsBasicIndexSetWrt A b I J)
    (hJK : IsBasicIndexSetWrt A b J K) : IsBasicIndexSetWrt A b I K :=
  ⟨hIJ.1.trans hJK.1, fun x hx ↦ hJK.2 x (hIJ.2 x hx)⟩

/-- If $I$ is basic with respect to $J$, then $F_I = F_J$. -/
theorem IsBasicIndexSetWrt.affineSet_eq {I J : Finset (Fin l)} (hIJ : IsBasicIndexSetWrt A b I J) :
    affineSet A b I = affineSet A b J :=
  Set.Subset.antisymm (fun x hx ↦ hIJ.2 x hx) (affineSet_subset_of_subset hIJ.1)

/-- If $I$ is a basic index set, then $F_I = F_L$. -/
theorem IsBasicIndexSet.affineSet_eq {I : Finset (Fin l)} (hI : IsBasicIndexSet A b I) :
    affineSet A b I = fullAffineSet A b := IsBasicIndexSetWrt.affineSet_eq hI

/-- If $I$ is basic with respect to the full index set and $I \subseteq J$, then $I$ is basic with
respect to $J$. -/
theorem IsBasicIndexSet.isBasicIndexSetWrt {I J : Finset (Fin l)} (hI : IsBasicIndexSet A b I)
    (hIJ : I ⊆ J) : IsBasicIndexSetWrt A b I J := by
  refine ⟨hIJ, fun x hx ↦ ?_⟩
  rw [submatCLM_eq_subvec_matCLM, (isBasicIndexSet_iff.mp hI) x hx]

/-- Any superset of a basic index set is a basic index set. -/
theorem IsBasicIndexSet.superset {I J : Finset (Fin l)} (hI : IsBasicIndexSet A b I)
    (hIJ : I ⊆ J) : IsBasicIndexSet A b J := by
  rw [isBasicIndexSet_iff] at hI ⊢
  intro x hx; rw [submatCLM_eq_subvec_matCLM] at hx
  exact hI x (by rw [submatCLM_eq_subvec_matCLM]; exact subvec_eq_of_subset hIJ hx)

/-- If $I$ is a basic index set with respect to $J$, then $f^*_I = f^*_J$, $D_I = D_J$, and
$D^*_I = D^*_J$. -/
theorem optVal_and_feasibleSet_and_solSet_eq_of_isBasicIndexSetWrt
    (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) {I J : Finset (Fin l)}
    (hIJ : IsBasicIndexSetWrt A b I J) :
    optVal X f A b I = optVal X f A b J ∧
      feasibleSet X A b I = feasibleSet X A b J ∧ solSet X f A b I = solSet X f A b J := by
  have hD : feasibleSet X A b I = feasibleSet X A b J := by
    rw [feasibleSet_def, feasibleSet_def, hIJ.affineSet_eq]
  exact ⟨by simp only [optVal_def, hD], hD, by simp only [solSet_def, hD]⟩

/-- If $I$ is a basic index set, then $f^*_I = f^*$, $D_I = D$, and $D^*_I = D^*$. -/
theorem optVal_and_feasibleSet_and_solSet_eq_of_isBasicIndexSet
    (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) {I : Finset (Fin l)}
    (hI : IsBasicIndexSet A b I) :
    optVal X f A b I = fullOptVal X f A b ∧
      feasibleSet X A b I = fullFeasibleSet X A b ∧ solSet X f A b I = fullSolSet X f A b :=
  optVal_and_feasibleSet_and_solSet_eq_of_isBasicIndexSetWrt X f hI

/-! ### Lagrangians, dual subspaces, and saddle-point characterizations -/

/-- The general Lagrangian $\mathcal{L}(x, y) = f(x) + \langle y, Ax - b \rangle$. -/
def lagrangian (f : PrimalSpace m n → ℝ) (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    (b : DualSpace l n) (x : PrimalSpace m n) (y : DualSpace l n) : ℝ :=
  f x + ⟪y, matCLM A x - b⟫_ℝ

/-- Definition of `lagrangian`. -/
theorem lagrangian_def (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (x : PrimalSpace m n) (y : DualSpace l n) :
    lagrangian f A b x y = f x + ⟪y, matCLM A x - b⟫_ℝ := rfl

/-- The reduced Lagrangian $\mathcal{L}_I(x, y_I) = f(x) + \langle y_I, A_I x - b_I \rangle$. -/
def indexedLagrangian (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (I : Finset (Fin l))
    (x : PrimalSpace m n) (yI : EuclideanSpace ℝ (↥I × Fin n)) : ℝ :=
  f x + ⟪yI, submatCLM A I x - subvec b I⟫_ℝ

/-- Definition of `indexedLagrangian`. -/
theorem indexedLagrangian_def (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (I : Finset (Fin l))
    (x : PrimalSpace m n) (yI : EuclideanSpace ℝ (↥I × Fin n)) :
    indexedLagrangian f A b I x yI = f x + ⟪yI, submatCLM A I x - subvec b I⟫_ℝ := rfl

/-- The modified dual subspace $Y_I = \{y \in \mathbb{R}^{ln} \mid y_i = 0 \text{ for }
i \notin I\}$. -/
def dualSubspace {l : ℕ} (n : ℕ) (I : Finset (Fin l)) : Submodule ℝ (DualSpace l n) where
  carrier := {y | ∀ i : Fin l, i ∉ I → dualBlock y i = 0}
  zero_mem' i _ := dualBlock_zero i
  add_mem' {y₁ y₂} hy₁ hy₂ i hi := by rw [dualBlock_add, hy₁ i hi, hy₂ i hi, add_zero]
  smul_mem' r {y} hy i hi := by rw [dualBlock_smul, hy i hi, smul_zero]

/-- Membership in `dualSubspace n I` in terms of dual blocks. -/
@[simp, grind =]
theorem mem_dualSubspace_iff {I : Finset (Fin l)} {y : DualSpace l n} :
    y ∈ dualSubspace n I ↔ ∀ i : Fin l, i ∉ I → dualBlock y i = 0 := Iff.rfl

/-- Membership in `dualSubspace n I` in terms of coordinates. -/
theorem mem_dualSubspace_iff_ofLp {I : Finset (Fin l)} {y : DualSpace l n} :
    y ∈ dualSubspace n I ↔ ∀ p : Fin l × Fin n, p.1 ∉ I → y.ofLp p = 0 := by
  refine ⟨fun hy ⟨i, c⟩ hi ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp c) (hy i hi),
    fun hy i hi ↦ ?_⟩
  ext c; exact hy (i, c) hi

/-- The dual subspace for the empty index set is $\{0\}$. -/
@[simp]
theorem dualSubspace_empty : dualSubspace n (∅ : Finset (Fin l)) = ⊥ := by
  ext y; simp [dual_ext_iff_dualBlock]

/-- The dual subspace for the full index set is the whole space. -/
@[simp]
theorem dualSubspace_univ : dualSubspace n (Finset.univ : Finset (Fin l)) = ⊤ := by ext y; simp

/-- Monotonicity of `dualSubspace` with respect to the index set. -/
theorem dualSubspace_mono {I J : Finset (Fin l)} (hIJ : I ⊆ J) :
    dualSubspace n I ≤ dualSubspace n J := fun _ hy i hiJ ↦ hy i fun hiI ↦ hiJ (hIJ hiI)

/-- Coordinate formula for the orthogonal projection onto `dualSubspace n I`. -/
theorem starProjection_dualSubspace_ofLp (I : Finset (Fin l)) (u : DualSpace l n)
    (p : Fin l × Fin n) :
    ((dualSubspace n I).starProjection u).ofLp p = if p.1 ∈ I then u.ofLp p else 0 := by
  classical
  let v : DualSpace l n := WithLp.toLp 2 fun q ↦ if q.1 ∈ I then u.ofLp q else 0
  have hv : v ∈ dualSubspace n I := by
    rw [mem_dualSubspace_iff_ofLp]; exact fun q hq ↦ ite_eq_right hq
  have hproj : (dualSubspace n I).starProjection u = v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w hw ↦ ?_
    rw [mem_dualSubspace_iff_ofLp] at hw
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q.1 ∈ I
    · have hvq : v.ofLp q = u.ofLp q := ite_eq_left hq
      change w.ofLp q * (u.ofLp q - v.ofLp q) = 0
      rw [hvq, sub_self, mul_zero]
    · simp [hw q hq]
  rw [hproj]

/-- Blockwise formula for the orthogonal projection onto `dualSubspace n I`. -/
theorem dualBlock_starProjection_dualSubspace (I : Finset (Fin l)) (u : DualSpace l n)
    (i : Fin l) :
    dualBlock ((dualSubspace n I).starProjection u) i = if i ∈ I then dualBlock u i else 0 := by
  ext c; rw [dualBlock_ofLp, starProjection_dualSubspace_ofLp]; split_ifs <;> rfl

/-- The norm of the orthogonal projection onto `dualSubspace n I` equals `‖subvec u I‖`. -/
theorem norm_starProjection_dualSubspace_eq_norm_subvec (I : Finset (Fin l)) (u : DualSpace l n) :
    ‖(dualSubspace n I).starProjection u‖ = ‖subvec u I‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_dual_eq_sum_dualBlock, norm_sq_subvec]
  simp only [dualBlock_starProjection_dualSubspace]
  have hite : ∀ i : Fin l, ‖if i ∈ I then dualBlock u i else 0‖ ^ 2 =
      if i ∈ I then ‖dualBlock u i‖ ^ 2 else 0 := fun i ↦ by split_ifs <;> simp
  simp_rw [hite]
  exact (Finset.sum_ite_mem Finset.univ I fun i ↦ ‖dualBlock u i‖ ^ 2).trans (by simp)

/-- Norm of the orthogonal projection of `matCLM A z` onto `dualSubspace n I`. -/
theorem norm_starProjection_matCLM_eq_norm_submatCLM
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (I : Finset (Fin l))
    (z : PrimalSpace m n) :
    ‖(dualSubspace n I).starProjection (matCLM A z)‖ = ‖submatCLM A I z‖ := by
  rw [norm_starProjection_dualSubspace_eq_norm_subvec, submatCLM_eq_subvec_matCLM]

/-- Inner product of an orthogonal projection with the projected vector equals the squared norm. -/
theorem inner_starProjection_self_eq_norm_sq (K : Submodule ℝ (DualSpace l n))
    (u : DualSpace l n) : ⟪K.starProjection u, u⟫_ℝ = ‖K.starProjection u‖ ^ 2 := by
  have horth : ⟪u - K.starProjection u, K.starProjection u⟫_ℝ = 0 :=
    K.starProjection_inner_eq_zero u _ (K.starProjection_apply_mem u)
  have hsymm : ⟪K.starProjection u, u - K.starProjection u⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact horth
  have hsplit : ⟪K.starProjection u, u⟫_ℝ - ‖K.starProjection u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]; exact hsymm
  linarith

/-- For $y \in Y_I$, the inner product `⟪y, z⟫_ℝ` reduces to `⟪subvec y I, subvec z I⟫_ℝ`. -/
theorem inner_eq_inner_subvec_of_mem_dualSubspace {I : Finset (Fin l)} {y : DualSpace l n}
    (hy : y ∈ dualSubspace n I) (z : DualSpace l n) : ⟪y, z⟫_ℝ = ⟪subvec y I, subvec z I⟫_ℝ := by
  rw [inner_dual_eq_sum_dualBlock]
  have hsum : (∑ i : Fin l, ⟪dualBlock y i, dualBlock z i⟫_ℝ) =
      ∑ i ∈ I, ⟪dualBlock y i, dualBlock z i⟫_ℝ := by
    refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm; intro i _ hi; simp [hy i hi]
  rw [hsum, ← Finset.sum_coe_sort I fun i ↦ ⟪dualBlock y i, dualBlock z i⟫_ℝ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subvec_ofLp, dualBlock_ofLp]
  exact (Fintype.sum_prod_type fun p : ↥I × Fin n ↦ z.ofLp (p.1.1, p.2) * y.ofLp (p.1.1, p.2)).symm

/-- For $y \in Y_I$, the general and indexed Lagrangians agree. -/
theorem lagrangian_eq_indexedLagrangian_of_mem_dualSubspace {I : Finset (Fin l)}
    {x : PrimalSpace m n} {y : DualSpace l n} (hy : y ∈ dualSubspace n I) :
    lagrangian f A b x y = indexedLagrangian f A b I x (subvec y I) := by
  rw [lagrangian_def, indexedLagrangian_def, inner_eq_inner_subvec_of_mem_dualSubspace hy,
    subvec_sub, submatCLM_eq_subvec_matCLM]

/-- Saddle point predicate for the subproblem indexed by $I$. -/
def IsSaddlePointFor (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) (w : PrimalDualSpace m l n) : Prop :=
  w.ofLp.1 ∈ X ∧ w.ofLp.2 ∈ dualSubspace n I ∧
    (∀ y ∈ dualSubspace n I, lagrangian f A b w.ofLp.1 y ≤ lagrangian f A b w.ofLp.1 w.ofLp.2) ∧
    (∀ x ∈ X, lagrangian f A b w.ofLp.1 w.ofLp.2 ≤ lagrangian f A b x w.ofLp.2)

/-- Definition of `IsSaddlePointFor`. -/
theorem isSaddlePointFor_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (I : Finset (Fin l))
    (w : PrimalDualSpace m l n) :
    IsSaddlePointFor X f A b I w ↔
      w.ofLp.1 ∈ X ∧ w.ofLp.2 ∈ dualSubspace n I ∧
        (∀ y ∈ dualSubspace n I,
          lagrangian f A b w.ofLp.1 y ≤ lagrangian f A b w.ofLp.1 w.ofLp.2) ∧
        (∀ x ∈ X, lagrangian f A b w.ofLp.1 w.ofLp.2 ≤ lagrangian f A b x w.ofLp.2) := Iff.rfl

/-- Characterization of `IsSaddlePointFor`. -/
@[simp, grind =]
theorem isSaddlePointFor_iff {I : Finset (Fin l)} {w : PrimalDualSpace m l n} :
    IsSaddlePointFor X f A b I w ↔
      w.ofLp.1 ∈ X ∧ w.ofLp.2 ∈ dualSubspace n I ∧
        (∀ y ∈ dualSubspace n I,
          lagrangian f A b w.ofLp.1 y ≤ lagrangian f A b w.ofLp.1 w.ofLp.2) ∧
        (∀ x ∈ X, lagrangian f A b w.ofLp.1 w.ofLp.2 ≤ lagrangian f A b x w.ofLp.2) := Iff.rfl

/-- The set $W^*_I$ of saddle points for the subproblem indexed by $I$. -/
def saddlePointSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : Set (PrimalDualSpace m l n) :=
  {w | IsSaddlePointFor X f A b I w}

/-- Definition of `saddlePointSet`. -/
theorem saddlePointSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (I : Finset (Fin l)) :
    saddlePointSet X f A b I = {w | IsSaddlePointFor X f A b I w} := rfl

/-- Membership in `saddlePointSet`. -/
@[simp, grind =]
theorem mem_saddlePointSet_iff {I : Finset (Fin l)} {w : PrimalDualSpace m l n} :
    w ∈ saddlePointSet X f A b I ↔ IsSaddlePointFor X f A b I w := Iff.rfl

/-- The full saddle-point set $W^* = W^*_L$. -/
def fullSaddlePointSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    Set (PrimalDualSpace m l n) :=
  saddlePointSet X f A b Finset.univ

/-- Definition of `fullSaddlePointSet`. -/
theorem fullSaddlePointSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    fullSaddlePointSet X f A b = saddlePointSet X f A b Finset.univ := rfl

/-- Membership in `fullSaddlePointSet`. -/
theorem mem_fullSaddlePointSet_iff {w : PrimalDualSpace m l n} :
    w ∈ fullSaddlePointSet X f A b ↔ IsSaddlePointFor X f A b Finset.univ w := Iff.rfl

/-- The set $Y^*_I$ of Lagrange multipliers for the subproblem indexed by $I$. -/
def lagrangeMultiplierSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : Finset (Fin l)) : Set (DualSpace l n) :=
  {y ∈ dualSubspace n I | ∃ x, IsSaddlePointFor X f A b I (WithLp.toLp 2 (x, y))}

/-- Definition of `lagrangeMultiplierSet`. -/
theorem lagrangeMultiplierSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (I : Finset (Fin l)) :
    lagrangeMultiplierSet X f A b I =
      {y ∈ dualSubspace n I | ∃ x, IsSaddlePointFor X f A b I (WithLp.toLp 2 (x, y))} := rfl

/-- Membership in `lagrangeMultiplierSet`. -/
@[simp, grind =]
theorem mem_lagrangeMultiplierSet_iff {I : Finset (Fin l)} {y : DualSpace l n} :
    y ∈ lagrangeMultiplierSet X f A b I ↔
      y ∈ dualSubspace n I ∧ ∃ x, IsSaddlePointFor X f A b I (WithLp.toLp 2 (x, y)) := Iff.rfl

/-- The full Lagrange multiplier set $Y^* = Y^*_L$. -/
def fullLagrangeMultiplierSet (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) : Set (DualSpace l n) :=
  lagrangeMultiplierSet X f A b Finset.univ

/-- Definition of `fullLagrangeMultiplierSet`. -/
theorem fullLagrangeMultiplierSet_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) :
    fullLagrangeMultiplierSet X f A b = lagrangeMultiplierSet X f A b Finset.univ := rfl

/-- Membership in `fullLagrangeMultiplierSet`. -/
theorem mem_fullLagrangeMultiplierSet_iff {y : DualSpace l n} :
    y ∈ fullLagrangeMultiplierSet X f A b ↔
      ∃ x, IsSaddlePointFor X f A b Finset.univ (WithLp.toLp 2 (x, y)) := by
  simp [fullLagrangeMultiplierSet_def]

/-- Equivalent primal-feasibility characterization of saddle points for problem $I$. -/
theorem isSaddlePointFor_iff_submatCLM_eq_and_le {I : Finset (Fin l)} {w : PrimalDualSpace m l n} :
    IsSaddlePointFor X f A b I w ↔
      w.ofLp.1 ∈ X ∧ w.ofLp.2 ∈ dualSubspace n I ∧
        submatCLM A I w.ofLp.1 = subvec b I ∧
        ∀ x ∈ X, lagrangian f A b w.ofLp.1 w.ofLp.2 ≤ lagrangian f A b x w.ofLp.2 := by
  constructor
  · rintro ⟨hx, hy, hmax, hmin⟩
    refine ⟨hx, hy, ?_, hmin⟩
    let r : DualSpace l n := matCLM A w.ofLp.1 - b
    let p : DualSpace l n := (dualSubspace n I).starProjection r
    have hle := hmax (w.ofLp.2 + p)
      ((dualSubspace n I).add_mem hy ((dualSubspace n I).starProjection_apply_mem r))
    simp only [lagrangian_def, inner_add_left] at hle
    have hpr : ⟪p, r⟫_ℝ ≤ 0 := by change ⟪p, matCLM A w.ofLp.1 - b⟫_ℝ ≤ 0; linarith
    have hnorm : ‖p‖ ^ 2 ≤ 0 := by
      rw [← inner_starProjection_self_eq_norm_sq (dualSubspace n I) r]; exact hpr
    have hp0 : ‖p‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))
    have hsub : subvec r I = 0 := norm_eq_zero.mp (by
      rw [← norm_starProjection_dualSubspace_eq_norm_subvec]; exact hp0)
    rw [submatCLM_eq_subvec_matCLM, ← sub_eq_zero, ← subvec_sub]; exact hsub
  · rintro ⟨hx, hy, heq, hmin⟩
    refine ⟨hx, hy, fun y hy_mem ↦ ?_, hmin⟩
    rw [lagrangian_eq_indexedLagrangian_of_mem_dualSubspace hy_mem,
      lagrangian_eq_indexedLagrangian_of_mem_dualSubspace hy,
      indexedLagrangian_def, indexedLagrangian_def, heq, sub_self]
    simp only [inner_zero_right, add_zero, le_rfl]

/-- At any saddle point, the Lagrangian equals the objective value. -/
theorem lagrangian_eq_apply_of_isSaddlePointFor {I : Finset (Fin l)} {w : PrimalDualSpace m l n}
    (hw : IsSaddlePointFor X f A b I w) : lagrangian f A b w.ofLp.1 w.ofLp.2 = f w.ofLp.1 := by
  obtain ⟨_, hy, heq, _⟩ := isSaddlePointFor_iff_submatCLM_eq_and_le.mp hw
  rw [lagrangian_eq_indexedLagrangian_of_mem_dualSubspace hy, indexedLagrangian_def, heq, sub_self,
    inner_zero_right, add_zero]

/-- The saddle-point set is the Cartesian product $W^*_I = D^*_I \times Y^*_I$. -/
theorem mem_saddlePointSet_iff_mem_solSet_and_lagrangeMultiplierSet {I : Finset (Fin l)}
    {w : PrimalDualSpace m l n} :
    w ∈ saddlePointSet X f A b I ↔
      w.ofLp.1 ∈ solSet X f A b I ∧ w.ofLp.2 ∈ lagrangeMultiplierSet X f A b I := by
  constructor
  · intro hw
    have hw' := mem_saddlePointSet_iff.mp hw
    obtain ⟨hx, hy, heq, hmin⟩ := isSaddlePointFor_iff_submatCLM_eq_and_le.mp hw'
    have hx_sol : w.ofLp.1 ∈ solSet X f A b I := by
      refine ⟨⟨hx, heq⟩, fun x hxD ↦ ?_⟩
      have h1 := hmin x hxD.1
      rw [lagrangian_eq_apply_of_isSaddlePointFor hw'] at h1
      have hx_lag : lagrangian f A b x w.ofLp.2 = f x := by
        rw [lagrangian_eq_indexedLagrangian_of_mem_dualSubspace hy, indexedLagrangian_def, hxD.2,
          sub_self, inner_zero_right, add_zero]
      rwa [hx_lag] at h1
    exact ⟨hx_sol, hy, w.ofLp.1, hw'⟩
  · rintro ⟨hx_sol, hy_mult⟩
    obtain ⟨hy, x₀, hx₀⟩ := mem_lagrangeMultiplierSet_iff.mp hy_mult
    obtain ⟨hx₀X, _, hx₀eq, hx₀min⟩ := isSaddlePointFor_iff_submatCLM_eq_and_le.mp hx₀
    have hx₀_sol : x₀ ∈ solSet X f A b I := by
      refine ⟨⟨hx₀X, hx₀eq⟩, fun x hxD ↦ ?_⟩
      have h0 : lagrangian f A b x₀ w.ofLp.2 = f x₀ := by
        simpa using lagrangian_eq_apply_of_isSaddlePointFor hx₀
      have h1 : f x₀ ≤ lagrangian f A b x w.ofLp.2 := by
        have h' := hx₀min x hxD.1
        change lagrangian f A b x₀ w.ofLp.2 ≤ lagrangian f A b x w.ofLp.2 at h'
        rwa [h0] at h'
      have hx_lag : lagrangian f A b x w.ofLp.2 = f x := by
        rw [lagrangian_eq_indexedLagrangian_of_mem_dualSubspace hy, indexedLagrangian_def, hxD.2,
          sub_self, inner_zero_right, add_zero]
      rwa [hx_lag] at h1
    have hfx : f w.ofLp.1 = f x₀ := le_antisymm (hx_sol.2 hx₀_sol.1) (hx₀_sol.2 hx_sol.1)
    rw [mem_saddlePointSet_iff, isSaddlePointFor_iff_submatCLM_eq_and_le]
    refine ⟨hx_sol.1.1, hy, hx_sol.1.2, fun x hxX ↦ ?_⟩
    have h_lhs : lagrangian f A b w.ofLp.1 w.ofLp.2 = f w.ofLp.1 := by
      rw [lagrangian_eq_indexedLagrangian_of_mem_dualSubspace hy, indexedLagrangian_def,
        hx_sol.1.2, sub_self, inner_zero_right, add_zero]
    have h0 : lagrangian f A b x₀ w.ofLp.2 = f x₀ := by
      simpa using lagrangian_eq_apply_of_isSaddlePointFor hx₀
    calc
      lagrangian f A b w.ofLp.1 w.ofLp.2 = f w.ofLp.1 := h_lhs
      _ = f x₀ := hfx
      _ = lagrangian f A b x₀ w.ofLp.2 := h0.symm
      _ ≤ lagrangian f A b x w.ofLp.2 := hx₀min x hxX

/-- The full saddle-point set is the Cartesian product $W^* = D^* \times Y^*$. -/
theorem mem_fullSaddlePointSet_iff_mem_fullSolSet_and_fullLagrangeMultiplierSet
    {w : PrimalDualSpace m l n} :
    w ∈ fullSaddlePointSet X f A b ↔
      w.ofLp.1 ∈ fullSolSet X f A b ∧ w.ofLp.2 ∈ fullLagrangeMultiplierSet X f A b :=
  mem_saddlePointSet_iff_mem_solSet_and_lagrangeMultiplierSet

/-- For the empty index set, $W^*_\varnothing = F^* \times \{0\}$. -/
theorem mem_saddlePointSet_empty_iff {w : PrimalDualSpace m l n} :
    w ∈ saddlePointSet X f A b ∅ ↔ w.ofLp.1 ∈ unconstrainedSolSet X f ∧ w.ofLp.2 = 0 := by
  rw [mem_saddlePointSet_iff, isSaddlePointFor_iff_submatCLM_eq_and_le, dualSubspace_empty,
    Submodule.mem_bot]
  constructor
  · rintro ⟨hx, hy0, _, hmin⟩
    refine ⟨⟨hx, fun x hxX ↦ ?_⟩, hy0⟩
    have h1 := hmin x hxX
    rwa [lagrangian_def, lagrangian_def, hy0, inner_zero_left, inner_zero_left, add_zero,
      add_zero] at h1
  · rintro ⟨⟨hx, hmin⟩, hy0⟩
    refine ⟨hx, hy0, Subsingleton.elim _ _, fun x hxX ↦ ?_⟩
    rw [lagrangian_def, lagrangian_def, hy0, inner_zero_left, inner_zero_left, add_zero, add_zero]
    exact hmin hxX

/-- If $F^*$ is nonempty, then $Y^*_\varnothing = \{0\}$. -/
theorem lagrangeMultiplierSet_empty (hne : (unconstrainedSolSet X f).Nonempty) :
    lagrangeMultiplierSet X f A b ∅ = {0} := by
  ext y
  rw [mem_lagrangeMultiplierSet_iff, dualSubspace_empty, Submodule.mem_bot, Set.mem_singleton_iff]
  refine ⟨And.left, ?_⟩
  rintro rfl; obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨rfl, x₀, mem_saddlePointSet_empty_iff.mpr ⟨hx₀, rfl⟩⟩

/-- If $I$ is basic with respect to $J$, then $W^*_I \subseteq W^*_J$. -/
theorem saddlePointSet_subset_of_isBasicIndexSetWrt (X : Set (PrimalSpace m n))
    (f : PrimalSpace m n → ℝ) {I J : Finset (Fin l)} (hIJ : IsBasicIndexSetWrt A b I J) :
    saddlePointSet X f A b I ⊆ saddlePointSet X f A b J := by
  intro w hw
  rw [mem_saddlePointSet_iff, isSaddlePointFor_iff_submatCLM_eq_and_le] at hw ⊢
  obtain ⟨hx, hy, heq, hmin⟩ := hw
  exact ⟨hx, dualSubspace_mono hIJ.1 hy, hIJ.2 w.ofLp.1 heq, hmin⟩

/-- If $I$ is basic with respect to $J$, then $D^*_I = D^*_J$ and $Y^*_I \subseteq Y^*_J$. -/
theorem solSet_eq_and_lagrangeMultiplierSet_subset_of_isBasicIndexSetWrt
    (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) {I J : Finset (Fin l)}
    (hIJ : IsBasicIndexSetWrt A b I J) :
    solSet X f A b I = solSet X f A b J ∧
      lagrangeMultiplierSet X f A b I ⊆ lagrangeMultiplierSet X f A b J := by
  refine ⟨(optVal_and_feasibleSet_and_solSet_eq_of_isBasicIndexSetWrt X f hIJ).2.2, ?_⟩
  intro y hy; obtain ⟨_, x, hx⟩ := mem_lagrangeMultiplierSet_iff.mp hy
  exact (mem_saddlePointSet_iff_mem_solSet_and_lagrangeMultiplierSet.mp
    (saddlePointSet_subset_of_isBasicIndexSetWrt X f hIJ hx)).2

/-- If $I$ is a basic index set, then $W^*_I \subseteq W^*$. -/
theorem saddlePointSet_subset_full_of_isBasicIndexSet (X : Set (PrimalSpace m n))
    (f : PrimalSpace m n → ℝ) {I : Finset (Fin l)} (hI : IsBasicIndexSet A b I) :
    saddlePointSet X f A b I ⊆ fullSaddlePointSet X f A b :=
  saddlePointSet_subset_of_isBasicIndexSetWrt X f hI

/-- If $I$ is a basic index set, then $D^*_I = D^*$ and $Y^*_I \subseteq Y^*$. -/
theorem solSet_eq_and_lagrangeMultiplierSet_subset_of_isBasicIndexSet
    (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ) {I : Finset (Fin l)}
    (hI : IsBasicIndexSet A b I) :
    solSet X f A b I = fullSolSet X f A b ∧
      lagrangeMultiplierSet X f A b I ⊆ fullLagrangeMultiplierSet X f A b :=
  solSet_eq_and_lagrangeMultiplierSet_subset_of_isBasicIndexSetWrt X f hI

/-- Any point in $F^* \cap F_I$ pairs with $0$ to form a saddle point in $W^*_I$. -/
theorem mem_saddlePointSet_zero_of_mem_unconstrainedSolSet_inter {I : Finset (Fin l)}
    {x : PrimalSpace m n} (hx : x ∈ unconstrainedSolSet X f ∩ affineSet A b I) :
    (WithLp.toLp 2 (x, (0 : DualSpace l n)) : PrimalDualSpace m l n) ∈
      saddlePointSet X f A b I := by
  rw [mem_saddlePointSet_iff, isSaddlePointFor_iff_submatCLM_eq_and_le]
  refine ⟨hx.1.1, (dualSubspace n I).zero_mem, hx.2, fun z hz ↦ ?_⟩
  rw [lagrangian_def, lagrangian_def]
  simp only [inner_zero_left, add_zero]
  exact hx.1.2 hz

/-- If $F^* \cap F_I$ is nonempty, then $F^* \cap F_I = D^*_I$ and $0 \in Y^*_I$. -/
theorem inter_eq_solSet_and_zero_mem_lagrangeMultiplierSet {I : Finset (Fin l)}
    (hne : (unconstrainedSolSet X f ∩ affineSet A b I).Nonempty) :
    unconstrainedSolSet X f ∩ affineSet A b I = solSet X f A b I ∧
      (0 : DualSpace l n) ∈ lagrangeMultiplierSet X f A b I := by
  refine ⟨(unconstrainedOptVal_eq_and_inter_eq_solSet hne).2, ?_⟩
  obtain ⟨x, hx⟩ := hne
  exact (mem_saddlePointSet_iff_mem_solSet_and_lagrangeMultiplierSet.mp
    (mem_saddlePointSet_zero_of_mem_unconstrainedSolSet_inter hx)).2

end ProblemSets

/-! ### Basic-index saddle-point transfer and Slater existence -/

section Existence

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}

/-- If $F_I$ is nonempty and $I$ is a basic index set, then every dual vector $y$ admits a
multiplier $\hat{y} \in Y_I$ with $A^\top \hat{y} = A^\top y$. -/
theorem exists_mem_dualSubspace_adjoint_eq_of_isBasicIndexSet {I : Finset (Fin l)}
    (haff : (affineSet A b I).Nonempty) (hI : IsBasicIndexSet A b I) (y : DualSpace l n) :
    ∃ yHat ∈ dualSubspace n I, (matCLM A).adjoint yHat = (matCLM A).adjoint y := by
  obtain ⟨x₀, hx₀⟩ := haff
  have hx₀_full : matCLM A x₀ = b := (isBasicIndexSet_iff.mp hI) x₀ hx₀
  let P : DualSpace l n →L[ℝ] DualSpace l n := (dualSubspace n I).starProjection
  let S : PrimalSpace m n →L[ℝ] DualSpace l n := P ∘L matCLM A
  have hker : LinearMap.ker S.toLinearMap ≤ LinearMap.ker (matCLM A).toLinearMap := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    change P (matCLM A z) = 0 at hz
    have hsub0 : submatCLM A I z = 0 := norm_eq_zero.mp (by
      rw [← norm_starProjection_matCLM_eq_norm_submatCLM, hz, norm_zero])
    have hx₀z : submatCLM A I (x₀ + z) = subvec b I := by
      rw [map_add, mem_affineSet_iff.mp hx₀, hsub0, add_zero]
    have hfull := (isBasicIndexSet_iff.mp hI) (x₀ + z) hx₀z
    rw [map_add, hx₀_full] at hfull; exact add_eq_left.mp hfull
  have horth : ((matCLM A).toLinearMap).kerᗮ ≤ (S.toLinearMap).kerᗮ :=
    Submodule.orthogonal_le hker
  rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker] at horth
  obtain ⟨u, hu⟩ := horth (LinearMap.mem_range_self _ y)
  have hP_adj : ContinuousLinearMap.adjoint P = P :=
    (isSelfAdjoint_starProjection (dualSubspace n I)).adjoint_eq
  refine ⟨P u, (dualSubspace n I).starProjection_apply_mem u, ?_⟩
  have hS_adj : S.toLinearMap.adjoint = ((matCLM A).adjoint ∘L P).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.adjoint_comp, hP_adj]
  rw [hS_adj, ContinuousLinearMap.adjoint_toLinearMap] at hu; exact hu

/-- Basic-index saddle-point transfer: if $I$ is a basic index set and $W^*$ is nonempty, then
$W^*_I$ is nonempty. -/
theorem saddlePointSet_nonempty_of_isBasicIndexSet {I : Finset (Fin l)}
    (hI : IsBasicIndexSet A b I) (hw : (fullSaddlePointSet X f A b).Nonempty) :
    (saddlePointSet X f A b I).Nonempty := by
  obtain ⟨w, hw_mem⟩ := hw
  obtain ⟨hx, _, hfull, hmin⟩ := isSaddlePointFor_iff_submatCLM_eq_and_le.mp hw_mem
  have hx_full : matCLM A w.ofLp.1 = b := by simpa [submatCLM_eq_subvec_matCLM] using hfull
  have hx_aff : w.ofLp.1 ∈ affineSet A b I := by
    rw [mem_affineSet_iff, submatCLM_eq_subvec_matCLM, hx_full]
  obtain ⟨yHat, hyHat_mem, hyHat_adj⟩ :=
    exists_mem_dualSubspace_adjoint_eq_of_isBasicIndexSet ⟨w.ofLp.1, hx_aff⟩ hI w.ofLp.2
  refine ⟨WithLp.toLp 2 (w.ofLp.1, yHat), ?_⟩
  rw [mem_saddlePointSet_iff, isSaddlePointFor_iff_submatCLM_eq_and_le]
  refine ⟨hx, hyHat_mem, hx_aff, fun x hxX ↦ ?_⟩
  have hinner_eq : ⟪yHat, matCLM A x - b⟫_ℝ = ⟪w.ofLp.2, matCLM A x - b⟫_ℝ := by
    rw [← hx_full, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left (matCLM A), hyHat_adj,
      ContinuousLinearMap.adjoint_inner_left]
  have h1 := hmin x hxX
  have h0_yHat : ⟪yHat, matCLM A w.ofLp.1 - b⟫_ℝ = 0 := by rw [hx_full, sub_self, inner_zero_right]
  have h0_y : ⟪w.ofLp.2, matCLM A w.ofLp.1 - b⟫_ℝ = 0 := by rw [hx_full, sub_self, inner_zero_right]
  change f w.ofLp.1 + ⟪yHat, matCLM A w.ofLp.1 - b⟫_ℝ ≤ f x + ⟪yHat, matCLM A x - b⟫_ℝ
  rw [h0_yHat, hinner_eq]
  change f w.ofLp.1 + ⟪w.ofLp.2, matCLM A w.ofLp.1 - b⟫_ℝ ≤
    f x + ⟪w.ofLp.2, matCLM A x - b⟫_ℝ at h1
  linarith

/-- Under `AssumptionA1`, `AssumptionA2`, and the interior Slater condition
$(\mathrm{int}(X) \cap F_L) \neq \varnothing$, the full saddle-point set $W^*$ is nonempty. -/
theorem fullSaddlePointSet_nonempty_of_interior (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hslater : (interior X ∩ fullAffineSet A b).Nonempty) :
    (fullSaddlePointSet X f A b).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := hA1.fullSolSet_nonempty
  obtain ⟨xBar, hxBar_int, hxBar_aff⟩ := hslater
  have hxBar_mat : matCLM A xBar = b := mem_fullAffineSet_iff.mp hxBar_aff
  have hf_cont : Continuous f := hA2.continuous
  let W : Submodule ℝ (DualSpace l n) := LinearMap.range (matCLM A).toLinearMap
  let L : PrimalSpace m n →ₗ[ℝ] W := (matCLM A).toLinearMap.rangeRestrict
  obtain ⟨R, hLR⟩ := LinearMap.exists_rightInverse_of_surjective L
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict _))
  have hR_cont : Continuous R := R.continuous_of_finiteDimensional
  have hLR_apply : ∀ w : W, L (R w) = w := fun w ↦ LinearMap.congr_fun hLR w
  let U : Set (ℝ × W) :=
    {p | ∃ x ∈ interior X, f x - f xStar < p.1 ∧ L (x - xBar) = p.2}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t₀, w₀⟩ ⟨x₀, hx₀_int, hx₀_lt, hx₀_L⟩
    let g : ℝ × W → PrimalSpace m n := fun p ↦ x₀ + R (p.2 - w₀)
    have hg_cont : Continuous g :=
      continuous_const.add (hR_cont.comp (continuous_snd.sub continuous_const))
    let V₁ : Set (ℝ × W) := g ⁻¹' interior X
    let V₂ : Set (ℝ × W) := {p | f (g p) - f xStar < p.1}
    have hg₀ : g (t₀, w₀) = x₀ := by simp [g]
    have hp₀_mem : (t₀, w₀) ∈ V₁ ∩ V₂ :=
      ⟨by simpa [V₁, hg₀] using hx₀_int, by simpa [V₂, hg₀] using hx₀_lt⟩
    refine Filter.mem_of_superset (((isOpen_interior.preimage hg_cont).inter
      (isOpen_lt ((hf_cont.comp hg_cont).sub continuous_const) continuous_fst)).mem_nhds
        hp₀_mem) ?_
    rintro ⟨t, w⟩ ⟨hx_int, hx_lt⟩
    refine ⟨g (t, w), hx_int, hx_lt, ?_⟩
    change L (x₀ + R (w - w₀) - xBar) = w
    have hsub : x₀ + R (w - w₀) - xBar = (x₀ - xBar) + R (w - w₀) := by abel
    rw [hsub, map_add, hx₀_L, hLR_apply]; abel
  have hU_conv : Convex ℝ U := by
    rintro ⟨t₁, w₁⟩ ⟨x₁, hx₁_int, hx₁_lt, hx₁_L⟩ ⟨t₂, w₂⟩ ⟨x₂, hx₂_int, hx₂_lt, hx₂_L⟩
      a₁ a₂ ha₁ ha₂ ha_sum
    refine ⟨a₁ • x₁ + a₂ • x₂, hA1.convex.interior hx₁_int hx₂_int ha₁ ha₂ ha_sum, ?_, ?_⟩
    · have hf_conv := hA2.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha₁ ha₂ ha_sum
      simp only [smul_eq_mul] at hf_conv
      change f (a₁ • x₁ + a₂ • x₂) - f xStar < a₁ * t₁ + a₂ * t₂
      have hcomb : a₁ * (f x₁ - f xStar) + a₂ * (f x₂ - f xStar) < a₁ * t₁ + a₂ * t₂ := by
        rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
        · have : a₂ = 1 := by linarith
          subst this; linarith
        · have h1 := mul_lt_mul_of_pos_left hx₁_lt ha₁_pos
          have h2 := mul_le_mul_of_nonneg_left hx₂_lt.le ha₂
          linarith
      have hsub_eq : a₁ * f x₁ + a₂ * f x₂ - f xStar =
          a₁ * (f x₁ - f xStar) + a₂ * (f x₂ - f xStar) := by
        linear_combination (f xStar) * ha_sum
      linarith
    · have hx_sub : a₁ • x₁ + a₂ • x₂ - xBar = a₁ • (x₁ - xBar) + a₂ • (x₂ - xBar) := by
        calc
          a₁ • x₁ + a₂ • x₂ - xBar = a₁ • x₁ + a₂ • x₂ - (a₁ + a₂) • xBar := by
            rw [ha_sum, one_smul]
          _ = a₁ • (x₁ - xBar) + a₂ • (x₂ - xBar) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hx_sub, map_add, map_smul, map_smul, hx₁_L, hx₂_L]; rfl
  have hzero_notMem : (0 : ℝ × W) ∉ U := by
    rintro ⟨x, hx_int, hx_lt, hx_L⟩
    rw [Prod.fst_zero] at hx_lt; rw [Prod.snd_zero] at hx_L
    have hmat_sub : matCLM A (x - xBar) = 0 := by
      simpa [L] using congr_arg (Subtype.val : W → DualSpace l n) hx_L
    have hx_mat : matCLM A x = b := by
      rw [map_sub, hxBar_mat, sub_eq_zero] at hmat_sub; exact hmat_sub
    have hmin : f xStar ≤ f x :=
      hxStar.2 (mem_fullFeasibleSet_iff.mpr ⟨interior_subset hx_int, hx_mat⟩)
    linarith
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hU_conv hU_open hzero_notMem
  have hφ_pos : ∀ p ∈ U, 0 < φ p := fun p hp ↦ by simpa using hφ p hp
  let α : ℝ := φ (1, 0)
  let ψ : W →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inr ℝ ℝ W)
  have hφ_split : ∀ (t : ℝ) (w : W), φ (t, w) = t * α + ψ w := fun t w ↦ by
    have hpair : (t, w) = t • (1, (0 : W)) + (0, w) := by ext <;> simp
    conv_lhs => rw [hpair, map_add, map_smul, smul_eq_mul]
    rfl
  let tBar : ℝ := max 1 (f xBar - f xStar + 1)
  have htBar_pos : 0 < tBar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hα_pos : 0 < α := by
    have hpos := hφ_pos (tBar, 0)
      ⟨xBar, hxBar_int, lt_of_lt_of_le (lt_add_one _) (le_max_right _ _), by simp⟩
    rw [hφ_split, map_zero, add_zero] at hpos; exact pos_of_mul_pos_right hpos htBar_pos.le
  let yW : W := (InnerProductSpace.toDual ℝ W).symm ψ
  let yStar : DualSpace l n := α⁻¹ • (yW : DualSpace l n)
  have hyStar_inner : ∀ x : PrimalSpace m n, ⟪yStar, matCLM A (x - xBar)⟫_ℝ =
      α⁻¹ * ψ (L (x - xBar)) := fun x ↦ by
    change ⟪α⁻¹ • (yW : DualSpace l n), (L (x - xBar) : DualSpace l n)⟫_ℝ = _
    rw [real_inner_smul_left]
    change α⁻¹ * ⟪yW, L (x - xBar)⟫_ℝ = α⁻¹ * ψ (L (x - xBar))
    rw [InnerProductSpace.toDual_symm_apply]
  have hint_le : ∀ x ∈ interior X,
      lagrangian f A b xStar yStar ≤ lagrangian f A b x yStar := by
    intro x hx_int
    have hnonneg : 0 ≤ (f x - f xStar) * α + ψ (L (x - xBar)) := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hpos := hφ_pos (f x - f xStar + ε / α, L (x - xBar))
        ⟨x, hx_int, lt_add_of_pos_right _ (div_pos hε hα_pos), rfl⟩
      rw [hφ_split] at hpos
      have heq : (f x - f xStar + ε / α) * α + ψ (L (x - xBar)) =
          (f x - f xStar) * α + ψ (L (x - xBar)) + ε := by
        rw [add_mul, div_mul_cancel₀ _ hα_pos.ne']; ring
      linarith
    have hdiv : 0 ≤ f x - f xStar + α⁻¹ * ψ (L (x - xBar)) := by
      have hmul := mul_nonneg (inv_nonneg.mpr hα_pos.le) hnonneg
      have heq : α⁻¹ * ((f x - f xStar) * α + ψ (L (x - xBar))) =
          f x - f xStar + α⁻¹ * ψ (L (x - xBar)) := by
        rw [mul_add, mul_left_comm, inv_mul_cancel₀ hα_pos.ne', mul_one]
      rwa [heq] at hmul
    have hxStar_mat : matCLM A xStar = b := (mem_fullFeasibleSet_iff.mp hxStar.1).2
    rw [lagrangian_def, lagrangian_def, hxStar_mat, sub_self, inner_zero_right, add_zero,
      ← hxBar_mat, ← map_sub, hyStar_inner]
    linarith
  let S : Set (PrimalSpace m n) :=
    {x | lagrangian f A b xStar yStar ≤ lagrangian f A b x yStar}
  have hS_closed : IsClosed S := isClosed_le continuous_const <| by
    simp only [lagrangian_def]
    exact hf_cont.add (continuous_const.inner ((matCLM A).continuous.sub continuous_const))
  have hX_sub_S : X ⊆ S := by
    have hint_sub : interior X ⊆ S := hint_le
    have hcl := closure_minimal hint_sub hS_closed
    rw [hA1.convex.closure_interior_eq_closure_of_nonempty_interior ⟨xBar, hxBar_int⟩] at hcl
    exact subset_closure.trans hcl
  refine ⟨WithLp.toLp 2 (xStar, yStar), ?_⟩
  rw [mem_fullSaddlePointSet_iff, isSaddlePointFor_iff_submatCLM_eq_and_le]
  have hxStar_sub : submatCLM A Finset.univ xStar = subvec b Finset.univ := by
    simpa [submatCLM_eq_subvec_matCLM] using (mem_fullFeasibleSet_iff.mp hxStar.1).2
  exact ⟨hxStar.1.1, by simp, hxStar_sub, fun x hxX ↦ hX_sub_S hxX⟩

/-- When $X = \mathbb{R}^{mn}$ under `AssumptionA1` and `AssumptionA2`, the full saddle-point set
$W^*$ is nonempty. -/
theorem fullSaddlePointSet_nonempty_of_eq_univ (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hX : X = Set.univ) : (fullSaddlePointSet X f A b).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := hA1.fullFeasibleSet_nonempty
  exact fullSaddlePointSet_nonempty_of_interior hA1 hA2
    ⟨xStar, by simp [hX], mem_fullAffineSet_iff.mpr (mem_fullFeasibleSet_iff.mp hxStar).2⟩

end Existence

/-! ### Stepsize condition -/

section Stepsize

variable {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ}

/-- Stepsize condition ensuring $\lambda \in [\tau, \sqrt{1 - \tau} / (\sqrt{2} \|A_I\|)]$
without dividing by zero when $A_I = 0$. -/
def StepsizeCond (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (I : Finset (Fin l))
    (τ lam : ℝ) : Prop :=
  τ ≤ lam ∧ Real.sqrt 2 * ‖submatCLM A I‖ * lam ≤ Real.sqrt (1 - τ)

/-- Definition of `StepsizeCond`. -/
theorem stepsizeCond_def (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (I : Finset (Fin l))
    (τ lam : ℝ) :
    StepsizeCond A I τ lam ↔
      τ ≤ lam ∧ Real.sqrt 2 * ‖submatCLM A I‖ * lam ≤ Real.sqrt (1 - τ) := Iff.rfl

/-- Characterization of `StepsizeCond`. -/
@[simp, grind =]
theorem stepsizeCond_iff {I : Finset (Fin l)} {τ lam : ℝ} :
    StepsizeCond A I τ lam ↔
      τ ≤ lam ∧ Real.sqrt 2 * ‖submatCLM A I‖ * lam ≤ Real.sqrt (1 - τ) := Iff.rfl

/-- A stepsize satisfying `StepsizeCond` with $0 < \tau$ is positive. -/
theorem StepsizeCond.pos {I : Finset (Fin l)} {τ lam : ℝ} (hτ : 0 < τ)
    (h : StepsizeCond A I τ lam) : 0 < lam := lt_of_lt_of_le hτ h.1

/-- Quadratic operator-norm inequality implied by `StepsizeCond`. -/
theorem StepsizeCond.two_mul_sq_norm_le {I : Finset (Fin l)} {τ lam : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (h : StepsizeCond A I τ lam) (z : PrimalSpace m n) :
    2 * lam ^ 2 * ‖submatCLM A I z‖ ^ 2 ≤ (1 - τ) * ‖z‖ ^ 2 := by
  have hlam : 0 ≤ lam := hτ0.trans h.1
  have hsq : 2 * lam ^ 2 * ‖submatCLM A I‖ ^ 2 ≤ 1 - τ := by
    have h1 := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr h.2
    rw [Real.sq_sqrt (sub_nonneg.mpr hτ1)] at h1
    have h2 : (Real.sqrt 2 * ‖submatCLM A I‖ * lam) ^ 2 = 2 * lam ^ 2 * ‖submatCLM A I‖ ^ 2 := by
      calc
        (Real.sqrt 2 * ‖submatCLM A I‖ * lam) ^ 2 =
            Real.sqrt 2 ^ 2 * lam ^ 2 * ‖submatCLM A I‖ ^ 2 := by ring
        _ = 2 * lam ^ 2 * ‖submatCLM A I‖ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    rwa [h2] at h1
  have hop : ‖submatCLM A I z‖ ^ 2 ≤ (‖submatCLM A I‖ * ‖z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ((submatCLM A I).le_opNorm z)
  calc
    2 * lam ^ 2 * ‖submatCLM A I z‖ ^ 2 ≤
        2 * lam ^ 2 * (‖submatCLM A I‖ * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left hop (by positivity)
    _ = (2 * lam ^ 2 * ‖submatCLM A I‖ ^ 2) * ‖z‖ ^ 2 := by ring
    _ ≤ (1 - τ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- When `‖submatCLM A I‖ > 0`, `StepsizeCond` is equivalent to membership in the closed
stepsize interval. -/
theorem stepsizeCond_iff_mem_Icc {I : Finset (Fin l)} {τ lam : ℝ} (hA : 0 < ‖submatCLM A I‖) :
    StepsizeCond A I τ lam ↔
      lam ∈ Set.Icc τ (Real.sqrt (1 - τ) / (Real.sqrt 2 * ‖submatCLM A I‖)) := by
  have hden : 0 < Real.sqrt 2 * ‖submatCLM A I‖ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hA
  rw [stepsizeCond_iff, Set.mem_Icc, le_div_iff₀' hden]

/-- Membership in the closed stepsize interval implies `StepsizeCond`. -/
theorem stepsizeCond_of_mem_Icc {I : Finset (Fin l)} {τ lam : ℝ}
    (hmem : lam ∈ Set.Icc τ (Real.sqrt (1 - τ) / (Real.sqrt 2 * ‖submatCLM A I‖))) :
    StepsizeCond A I τ lam := by
  by_cases hA : ‖submatCLM A I‖ = 0
  · refine ⟨hmem.1, ?_⟩; rw [hA, mul_zero, zero_mul]; exact Real.sqrt_nonneg _
  · exact (stepsizeCond_iff_mem_Icc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA))).mpr hmem

/-- Monotonicity of the operator norm of `submatCLM A I` in the index set $I$. -/
theorem norm_submatCLM_le_of_subset (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    {I J : Finset (Fin l)} (hIJ : I ⊆ J) : ‖submatCLM A I‖ ≤ ‖submatCLM A J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  calc
    ‖submatCLM A I z‖ = ‖subvec (matCLM A z) I‖ := by rw [submatCLM_eq_subvec_matCLM]
    _ ≤ ‖subvec (matCLM A z) J‖ := norm_subvec_le_of_subset (matCLM A z) hIJ
    _ = ‖submatCLM A J z‖ := by rw [submatCLM_eq_subvec_matCLM]
    _ ≤ ‖submatCLM A J‖ * ‖z‖ := (submatCLM A J).le_opNorm z

/-- Operator norm of any row submatrix is bounded by the full matrix operator norm. -/
theorem norm_submatCLM_le_norm_matCLM (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ)
    (I : Finset (Fin l)) : ‖submatCLM A I‖ ≤ ‖matCLM A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  rw [← norm_starProjection_matCLM_eq_norm_submatCLM]
  exact ((dualSubspace n I).norm_starProjection_apply_le (matCLM A z)).trans
    ((matCLM A).le_opNorm z)

/-- `StepsizeCond` transfers to subsets when $\lambda \ge 0$. -/
theorem StepsizeCond.of_subset {I J : Finset (Fin l)} {τ lam : ℝ} (hIJ : I ⊆ J) (hlam : 0 ≤ lam)
    (h : StepsizeCond A J τ lam) : StepsizeCond A I τ lam := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  have hnorm : ‖submatCLM A I‖ ≤ ‖submatCLM A J‖ := norm_submatCLM_le_of_subset A hIJ
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  gcongr

/-- `StepsizeCond` for the full matrix implies `StepsizeCond` for every submatrix when
$\lambda \ge 0$. -/
theorem StepsizeCond.of_univ {I : Finset (Fin l)} {τ lam : ℝ} (hlam : 0 ≤ lam)
    (h : StepsizeCond A Finset.univ τ lam) : StepsizeCond A I τ lam :=
  h.of_subset (Finset.subset_univ I) hlam

end Stepsize

end Papers.arxiv_2201_00334

end

end

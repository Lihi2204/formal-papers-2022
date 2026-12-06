module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundara Rajan Srinivasavaradhan, Pavlos
   Nikolopoulos, Christina Fragouli, Suhas Diggavi, "Improving Group Testing via Gradient
   Descent", arXiv:2201.12325 (v1), https://arxiv.org/abs/2201.12325. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2201_12325.LowerBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gradient Computation, Projected Gradient Descent, and Prefix–Suffix Algorithm

This module formalizes Section 4, Appendix D,
Appendix E, and Appendix F of
Srinivasavaradhan, Nikolopoulos, Fragouli, and Diggavi, *"Improving Group Testing via Gradient
Descent"* (`arXiv:2201.12325v1`), under standard Lean axioms, together with an unconditional
division-free $O(TN)$ prefix–suffix algorithm and formal source-discrepancy counterexamples:

1. **Intermediate arrays for the objective**: Defines `intermH`,
   `intermG`, and `intermF`, proves `closedFormObj_eq_sum_intermF` unconditionally, proves the
   multiplicative identity `intermG_mul_eq_intermH`, and proves the guarded division formula
   `intermG_eq_div_intermH` under `1 - Q t i * p i ≠ 0`.
2. **Exact gradient and smoothness (Eq. (16), `main.tex:567–580`)**:
   Defines `gradEntry`, `gradMatrix`, and the Fréchet derivative linear functional `gradLinearMap`
   on `τ → ι → ℝ`, and proves total Fréchet differentiability (`hasFDerivAt_closedFormObj`),
   $C^\infty$-smoothness (`contDiff_closedFormObj`), and 1D coordinate partial derivatives directly
   on `Matrix τ ι ℝ` (`hasDerivAt_closedFormObj_single`, `hasDerivAt_closedFormObj_coord`).
3. **Factorized gradient arrays**: Defines `intermFMat`, `intermHCol`,
   and `intermJ`, establishes `intermFMat_mul_eq_intermHCol` and the guarded division formula
   `intermFMat_eq_div_intermHCol`, and proves `gradEntry_eq_factorized` under
   `1 - Q l m * p m ≠ 0`.
4. **Section 4 algorithms**: Formalizes the mean prior `meanPrior`,
   the constant-column-weight (CCW) test count `ccwColWeight`, entrywise and matrix unit-box
   projections `clampUnitVal` and `clampUnitBox` with Euclidean projection optimality, projected
   gradient descent `pgdStep` / `pgdIterate` with $[0, 1]^{T \times N}$ invariance, and the exact
   stochastic re-initialization identity `stochasticReinitExpectation_eq_closedFormObj`.
5. **Unconditional division-free $O(TN)$ prefix–suffix algorithm**: Implements `prefixProd`,
   `suffixProd`, `leftExcludedSum`, and `rightExcludedSum` with $O(1)$-step recurrences, and
   proves `gradEntryFast_eq_gradEntry` unconditionally for all real `p` and `Q`.
6. **Source-discrepancy witnesses and non-vacuity**: Formalizes three explicit counterexamples
   exhibiting division-by-zero singularities in Appendices D and F (including a strictly interior
   prior example with `∀ t i, 1 - Q t i * p i ≠ 0`), alongside a concrete `Fin 2 × Fin 3` witness.

## Main declarations

- `Papers.arxiv_2201_12325.intermH`, `Papers.arxiv_2201_12325.intermG`,
  `Papers.arxiv_2201_12325.intermF`, `Papers.arxiv_2201_12325.closedFormObj_eq_sum_intermF`,
  `Papers.arxiv_2201_12325.intermG_mul_eq_intermH`,
  `Papers.arxiv_2201_12325.intermG_eq_div_intermH`.
- `Papers.arxiv_2201_12325.gradEntry`, `Papers.arxiv_2201_12325.gradMatrix`,
  `Papers.arxiv_2201_12325.gradLinearMap`,
  `Papers.arxiv_2201_12325.hasFDerivAt_closedFormObj`,
  `Papers.arxiv_2201_12325.contDiff_closedFormObj`,
  `Papers.arxiv_2201_12325.hasDerivAt_closedFormObj_single`,
  `Papers.arxiv_2201_12325.hasDerivAt_closedFormObj_coord`.
- `Papers.arxiv_2201_12325.intermFMat`, `Papers.arxiv_2201_12325.intermHCol`,
  `Papers.arxiv_2201_12325.intermJ`, `Papers.arxiv_2201_12325.intermFMat_mul_eq_intermHCol`,
  `Papers.arxiv_2201_12325.intermFMat_eq_div_intermHCol`,
  `Papers.arxiv_2201_12325.gradEntry_eq_factorized`.
- `Papers.arxiv_2201_12325.meanPrior`, `Papers.arxiv_2201_12325.ccwColWeight`,
  `Papers.arxiv_2201_12325.clampUnitVal`, `Papers.arxiv_2201_12325.clampUnitBox`,
  `Papers.arxiv_2201_12325.pgdStep`, `Papers.arxiv_2201_12325.pgdIterate`,
  `Papers.arxiv_2201_12325.stochasticReinitExpectation_eq_closedFormObj`.
- `Papers.arxiv_2201_12325.prefixProd`, `Papers.arxiv_2201_12325.suffixProd`,
  `Papers.arxiv_2201_12325.leftExcludedSum`, `Papers.arxiv_2201_12325.rightExcludedSum`,
  `Papers.arxiv_2201_12325.gradEntryFast`, `Papers.arxiv_2201_12325.gradEntryFast_eq_gradEntry`.
- `Papers.arxiv_2201_12325.exists_appD_division_singularity`,
  `Papers.arxiv_2201_12325.exists_appF_grad_division_singularity`,
  `Papers.arxiv_2201_12325.exists_appF_fmat_division_singularity`,
  `Papers.arxiv_2201_12325.exists_pgd_gradient_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.12325v1`):

- Appendix D (`main.tex:557–565`): `intermH`, `intermG`, `intermF`,
  `closedFormObj_eq_sum_intermF`, `intermG_mul_eq_intermH`, `intermG_eq_div_intermH`.
- Appendix E (Eq. (16), `main.tex:567–580`): `gradEntry`, `gradMatrix`,
  `gradLinearMap`, `hasFDerivAt_closedFormObj`, `contDiff_closedFormObj`,
  `hasDerivAt_closedFormObj_single`, `hasDerivAt_closedFormObj_coord`.
- Appendix F (`main.tex:581–598`): `intermFMat`, `intermHCol`, `intermJ`,
  `intermHCol_eq_intermF`, `intermFMat_mul_eq_intermHCol`, `intermFMat_eq_div_intermHCol`,
  `gradEntry_eq_factorized`.
- Section 4 (`main.tex:400–446`; note that `Algorithm 1` is inside `\iffalse...\fi` in
  `main.tex` and excluded): `meanPrior`, `ccwColWeight`, `clampUnitVal`, `clampUnitBox`, `pgdStep`,
  `pgdIterate`, `stochasticReinitExpectation_eq_closedFormObj`.

## Formalization Notes

- Appendix D (`main.tex:565`, `arXiv:2201.12325v1`): The division step
  `G[t, i] = H[t] / (1 - Q_{ti} p_i)` fails when `1 - Q_{ti} p_i = 0` (which occurs inside
  $[0, 1]^N \times [0, 1]^{T \times N}$ when `Q_{ti} = 1` and `p_i = 1`), yielding `0 / 0` while
  `G[t, i]` can be `1` (`exists_appD_division_singularity`).
- Appendix F (`main.tex:590–594`, `arXiv:2201.12325v1`): The rewritten gradient formula
  divides by `1 - Q_{lm} p_m`, which vanishes on the boundary `Q_{lm} = p_m = 1` while the true
  partial derivative can equal `1` (`exists_appF_grad_division_singularity`).
- Appendix F (`main.tex:597`, `arXiv:2201.12325v1`): Even for strictly interior priors
  `p ∈ (0, 1)^N` where `1 - Q_{ti} p_i ≠ 0` everywhere, the factor `1 - Q_{li} G[l, i]` can
  vanish (giving `H[i] / (1 - Q_{li} G[l, i]) = 0 / 0` when `F[l, i] = 5 / 8`), which also
  corrupts other entries `(l, m)` (`m ≠ i`) when substituted into `J[l]`
  (`exists_appF_fmat_division_singularity`).
-/

public section

namespace Papers.arxiv_2201_12325

open MeasureTheory Finset Set PaperLib
open scoped BigOperators unitInterval

/-! ### Appendix D: Intermediate Arrays for `closedFormObj` -/

section AppendixD

variable {τ ι : Type*}

/-- Intermediate row product $H[t] = \prod_j (1 - Q_{tj} p_j)$. -/
@[expose, nolint defsWithUnderscore]
def intermH [Fintype ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) (t : τ) : ℝ :=
  ∏ j : ι, (1 - Q t j * p j)

/-- Functional unfolding formula for `intermH`. -/
theorem intermH_def [Fintype ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    intermH p Q = fun t ↦ ∏ j : ι, (1 - Q t j * p j) := rfl

/-- Pointwise evaluation formula for `intermH`. -/
@[simp, grind =]
theorem intermH_apply [Fintype ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) (t : τ) :
    intermH p Q t = ∏ j : ι, (1 - Q t j * p j) := rfl

/-- Leave-one-out row product $G[t, i] = \prod_{j \neq i} (1 - Q_{tj} p_j)$. -/
@[expose, nolint defsWithUnderscore]
def intermG [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) (t : τ) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j)

/-- Functional unfolding formula for `intermG`. -/
theorem intermG_def [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) (t : τ) :
    intermG p Q t = fun i ↦ ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j) := rfl

/-- Pointwise evaluation formula for `intermG`. -/
@[simp, grind =]
theorem intermG_apply [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ)
    (t : τ) (i : ι) :
    intermG p Q t i = ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j) := rfl

/-- Column product $F[i] = \prod_t (1 - Q_{ti} G[t, i])$. -/
@[expose, nolint defsWithUnderscore]
def intermF [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ)
    (i : ι) : ℝ :=
  ∏ t : τ, (1 - Q t i * intermG p Q t i)

/-- Functional unfolding formula for `intermF`. -/
theorem intermF_def [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    intermF p Q = fun i ↦ ∏ t : τ, (1 - Q t i * intermG p Q t i) := rfl

/-- Pointwise evaluation formula for `intermF`. -/
@[simp, grind =]
theorem intermF_apply [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ)
    (i : ι) :
    intermF p Q i = ∏ t : τ, (1 - Q t i * intermG p Q t i) := rfl

/-- Unconditional decomposition of `closedFormObj` in terms of `intermF`. -/
theorem closedFormObj_eq_sum_intermF [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    closedFormObj p Q = ∑ i : ι, (1 - p i) * intermF p Q i := rfl

/-- Unconditional multiplicative relation between `intermG` and `intermH`. -/
theorem intermG_mul_eq_intermH [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (t : τ) (i : ι) :
    intermG p Q t i * (1 - Q t i * p i) = intermH p Q t := by
  rw [intermG_apply, intermH_apply, mul_comm,
    Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - Q t j * p j) (Finset.mem_univ i)]

/-- Guarded division formula recovering `intermG` from `intermH` when $1 - Q_{ti} p_i \neq 0$. -/
theorem intermG_eq_div_intermH [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (t : τ) (i : ι) (h : 1 - Q t i * p i ≠ 0) :
    intermG p Q t i = intermH p Q t / (1 - Q t i * p i) := by
  rw [← intermG_mul_eq_intermH p Q t i, mul_div_cancel_right₀ _ h]

end AppendixD

/-! ### Appendix E: Exact Gradient, Fréchet Derivative, and Smoothness -/

section AppendixE

variable {τ ι : Type*}

/-- Entry $(l, m)$ of the gradient of `closedFormObj p` at $Q$. -/
@[expose, nolint defsWithUnderscore]
def gradEntry [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) : ℝ :=
  (∑ i ∈ Finset.univ.erase m,
    (1 - p i) *
      (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
      ∏ t ∈ Finset.univ.erase l,
        (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))) +
  (1 - p m) * (-(∏ j ∈ Finset.univ.erase m, (1 - Q l j * p j))) *
    ∏ t ∈ Finset.univ.erase l,
      (1 - Q t m * ∏ j ∈ Finset.univ.erase m, (1 - Q t j * p j))

/-- Functional unfolding formula for `gradEntry`. -/
theorem gradEntry_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    gradEntry p Q = fun l m ↦
      (∑ i ∈ Finset.univ.erase m,
        (1 - p i) *
          (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
          ∏ t ∈ Finset.univ.erase l,
            (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))) +
      (1 - p m) * (-(∏ j ∈ Finset.univ.erase m, (1 - Q l j * p j))) *
        ∏ t ∈ Finset.univ.erase l,
          (1 - Q t m * ∏ j ∈ Finset.univ.erase m, (1 - Q t j * p j)) := rfl

/-- Pointwise evaluation formula for `gradEntry`. -/
@[simp, grind =]
theorem gradEntry_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) :
    gradEntry p Q l m =
      (∑ i ∈ Finset.univ.erase m,
        (1 - p i) *
          (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
          ∏ t ∈ Finset.univ.erase l,
            (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))) +
      (1 - p m) * (-(∏ j ∈ Finset.univ.erase m, (1 - Q l j * p j))) *
        ∏ t ∈ Finset.univ.erase l,
          (1 - Q t m * ∏ j ∈ Finset.univ.erase m, (1 - Q t j * p j)) := rfl

/-- Matrix of partial derivatives of `closedFormObj p` at $Q$. -/
@[expose, nolint defsWithUnderscore]
def gradMatrix [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) : Matrix τ ι ℝ :=
  Matrix.of (gradEntry p Q)

/-- Functional unfolding formula for `gradMatrix`. -/
theorem gradMatrix_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    gradMatrix p Q = Matrix.of (gradEntry p Q) := rfl

/-- Entrywise evaluation formula for `gradMatrix`. -/
@[simp, grind =]
theorem gradMatrix_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) :
    gradMatrix p Q l m = gradEntry p Q l m := rfl

/-- Continuous linear functional representing the Fréchet derivative of `closedFormObj p` at $Q$
on the normed space `τ → ι → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def gradLinearMap [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) : (τ → ι → ℝ) →L[ℝ] ℝ :=
  ∑ l : τ, ∑ m : ι, gradEntry p Q l m •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ι → ℝ) l))

/-- Functional unfolding formula for `gradLinearMap`. -/
theorem gradLinearMap_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    gradLinearMap p Q =
      ∑ l : τ, ∑ m : ι, gradEntry p Q l m •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) m).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ι → ℝ) l)) := rfl

/-- Evaluation formula for `gradLinearMap`. -/
@[simp, grind =]
theorem gradLinearMap_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (H : τ → ι → ℝ) :
    gradLinearMap p Q H = ∑ l : τ, ∑ m : ι, H l m * gradEntry p Q l m := by
  simp [gradLinearMap, mul_comm]

private def coordCLM (t : τ) (i : ι) : (τ → ι → ℝ) →L[ℝ] ℝ where
  toFun X := X t i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (continuous_apply t)

@[simp]
private lemma coordCLM_apply (t : τ) (i : ι) (H : τ → ι → ℝ) :
    coordCLM t i H = H t i := rfl

private lemma sum_sum_erase_comm [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ) :
    ∑ i : ι, ∑ m ∈ Finset.univ.erase i, f i m =
      ∑ m : ι, ∑ i ∈ Finset.univ.erase m, f i m := by
  have h1 : ∀ i : ι, ∑ m ∈ Finset.univ.erase i, f i m =
      ∑ m : ι, if i ≠ m then f i m else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m _ ↦ rfl
    ext m
    simp [ne_comm]
  have h2 : ∀ m : ι, ∑ i ∈ Finset.univ.erase m, f i m =
      ∑ i : ι, if i ≠ m then f i m else 0 := by
    intro m
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]

private lemma hasFDerivAt_leaveOneOutFactor [Finite τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : τ → ι → ℝ) (t : τ) (i : ι) :
    HasFDerivAt
      (fun X : τ → ι → ℝ ↦ 1 - X t i * ∏ j ∈ Finset.univ.erase i, (1 - X t j * p j))
      (-(Q t i • ∑ m ∈ Finset.univ.erase i,
          (∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q t j * p j)) • (-(p m • coordCLM t m)) +
        (∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j)) • coordCLM t i))
      Q := by
  have := Fintype.ofFinite τ
  have hterm : ∀ j ∈ Finset.univ.erase i,
      HasFDerivAt (fun X : τ → ι → ℝ ↦ 1 - X t j * p j) (-(p j • coordCLM t j)) Q :=
    fun j _ ↦ ((coordCLM t j).hasFDerivAt.mul_const (p j)).const_sub 1
  have hprod := HasFDerivAt.finsetProd hterm
  exact ((coordCLM t i).hasFDerivAt.fun_mul hprod).const_sub 1

/-- Total Fréchet derivative of `closedFormObj p` on `τ → ι → ℝ`. -/
theorem hasFDerivAt_closedFormObj [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : τ → ι → ℝ) :
    HasFDerivAt (fun X : τ → ι → ℝ ↦ closedFormObj p (Matrix.of X))
      (gradLinearMap p (Matrix.of Q)) Q := by
  have hitem : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt
        (fun X : τ → ι → ℝ ↦
          (1 - p i) * ∏ t : τ, (1 - X t i * ∏ j ∈ Finset.univ.erase i, (1 - X t j * p j)))
        ((1 - p i) • ∑ l : τ,
          (∏ t ∈ Finset.univ.erase l, (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))) •
            (-(Q l i • ∑ m ∈ Finset.univ.erase i,
                (∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) •
                  (-(p m • coordCLM l m)) +
              (∏ j ∈ Finset.univ.erase i, (1 - Q l j * p j)) • coordCLM l i)))
        Q := fun i _ ↦
    (HasFDerivAt.finsetProd fun t _ ↦ hasFDerivAt_leaveOneOutFactor p Q t i).const_mul (1 - p i)
  refine (HasFDerivAt.fun_sum hitem).congr_fderiv ?_
  ext H
  simp only [FunLike.coe_sum, FunLike.coe_smul, neg_apply, add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, coordCLM_apply, gradLinearMap_apply, gradEntry_apply,
    Matrix.of_apply]
  let A : τ → ι → ℝ := fun l i ↦
    ∏ t ∈ Finset.univ.erase l, (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))
  let B : τ → ι → ι → ℝ := fun l i m ↦
    H l m * ((1 - p i) * (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
      A l i)
  let C : τ → ι → ℝ := fun l m ↦
    H l m * ((1 - p m) * (-(∏ j ∈ Finset.univ.erase m, (1 - Q l j * p j))) * A l m)
  have h1 :
      (∑ i : ι, (1 - p i) * ∑ l : τ, A l i *
        -(Q l i * ∑ m ∈ Finset.univ.erase i,
            (∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) * -(p m * H l m) +
          (∏ j ∈ Finset.univ.erase i, (1 - Q l j * p j)) * H l i)) =
        (∑ l : τ, ∑ i : ι, ∑ m ∈ Finset.univ.erase i, B l i m) +
          ∑ l : τ, ∑ m : ι, C l m := by
    have hswap :
        (∑ i : ι, (1 - p i) * ∑ l : τ, A l i *
          -(Q l i * ∑ m ∈ Finset.univ.erase i,
              (∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) * -(p m * H l m) +
            (∏ j ∈ Finset.univ.erase i, (1 - Q l j * p j)) * H l i)) =
          ∑ l : τ, ∑ i : ι, ((∑ m ∈ Finset.univ.erase i, B l i m) + C l i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [B, C]
      rw [neg_add, mul_add, mul_add, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      · ring
    rw [hswap]
    simp_rw [Finset.sum_add_distrib]
  rw [h1]
  have hcomm :
      (∑ l : τ, ∑ i : ι, ∑ m ∈ Finset.univ.erase i, B l i m) =
        ∑ l : τ, ∑ m : ι, ∑ i ∈ Finset.univ.erase m, B l i m := by
    refine Finset.sum_congr rfl fun l _ ↦ sum_sum_erase_comm (B l)
  rw [hcomm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [B, C, A, Finset.mul_sum, mul_add]

/-- $C^\infty$-smoothness of `closedFormObj p` on `τ → ι → ℝ`. -/
theorem contDiff_closedFormObj [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ContDiff ℝ ⊤ (fun Q : τ → ι → ℝ ↦ closedFormObj p (Matrix.of Q)) := by
  simp only [closedFormObj_apply, Matrix.of_apply]
  refine ContDiff.sum fun i _ ↦ ContDiff.mul contDiff_const (contDiff_prod fun t _ ↦ ?_)
  refine contDiff_const.sub ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) t i).mul ?_)
  exact contDiff_prod fun j _ ↦ contDiff_const.sub
    ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) t j).mul contDiff_const)

private lemma hasDerivAt_ray [Finite τ] [Finite ι] [DecidableEq τ] [DecidableEq ι]
    (Q : Matrix τ ι ℝ) (l : τ) (m : ι) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (fun t i ↦ (Q + x • Matrix.single l m (1 : ℝ)) t i))
      (fun t i ↦ Matrix.single l m (1 : ℝ) t i) x₀ := by
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite ι
  have h : HasDerivAt
      (fun x : ℝ ↦ (fun t i ↦ Q t i) + x • fun t i ↦ Matrix.single l m (1 : ℝ) t i)
      (0 + (1 : ℝ) • fun t i ↦ Matrix.single l m (1 : ℝ) t i) x₀ :=
    (hasDerivAt_const x₀ (fun t i ↦ Q t i)).fun_add
      ((hasDerivAt_id x₀).smul_const (fun t i ↦ Matrix.single l m (1 : ℝ) t i))
  have hfun :
      (fun x : ℝ ↦ (fun t i ↦ Q t i) + x • fun t i ↦ Matrix.single l m (1 : ℝ) t i) =
        fun x : ℝ ↦ (fun t i ↦ (Q + x • Matrix.single l m (1 : ℝ)) t i) := by
    ext x t i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [hfun, zero_add, one_smul] at h
  exact h

/-- One-dimensional derivative of `closedFormObj p` along a single-entry perturbation ray
`Q + x • Matrix.single l m 1` at an arbitrary `x₀ : ℝ`. -/
theorem hasDerivAt_closedFormObj_single_at [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ closedFormObj p (Q + x • Matrix.single l m 1))
      (gradEntry p (Q + x₀ • Matrix.single l m 1) l m) x₀ := by
  have hcomp := ((hasFDerivAt_closedFormObj p
    (fun t i ↦ (Q + x₀ • Matrix.single l m (1 : ℝ)) t i)).comp x₀
      (hasDerivAt_ray Q l m x₀).hasFDerivAt).hasDerivAt
  have hval :
      ((gradLinearMap p (Matrix.of fun t i ↦ (Q + x₀ • Matrix.single l m (1 : ℝ)) t i)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (fun t i ↦ Matrix.single l m (1 : ℝ) t i))) 1 =
        gradEntry p (Q + x₀ • Matrix.single l m 1) l m := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, gradLinearMap_apply]
    have hmat : (Matrix.of fun t i ↦ (Q + x₀ • Matrix.single l m (1 : ℝ)) t i) =
        Q + x₀ • Matrix.single l m (1 : ℝ) := by ext t i; rfl
    rw [hmat]
    have hrow : ∀ t ≠ l,
        (∑ i : ι, Matrix.single l m (1 : ℝ) t i *
          gradEntry p (Q + x₀ • Matrix.single l m 1) t i) = 0 := by
      intro t ht
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.single_apply_of_row_ne ht.symm, zero_mul]
    rw [Finset.sum_eq_single l (fun t _ ht ↦ hrow t ht) (by simp)]
    refine (Finset.sum_eq_single m (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · rw [Matrix.single_apply_of_col_ne _ _ hi.symm, zero_mul]
    · rw [Matrix.single_apply_same, one_mul]
  rw [hval] at hcomp
  have hfun :
      (fun x : ℝ ↦ closedFormObj p (Q + x • Matrix.single l m 1)) =
        (fun X : τ → ι → ℝ ↦ closedFormObj p (Matrix.of X)) ∘
          (fun x : ℝ ↦ (fun t i ↦ (Q + x • Matrix.single l m (1 : ℝ)) t i)) := by
    ext x
    rfl
  rw [hfun]
  exact hcomp

/-- One-dimensional derivative of `closedFormObj p` along `Q + x • Matrix.single l m 1` at `0`. -/
theorem hasDerivAt_closedFormObj_single [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) :
    HasDerivAt (fun x : ℝ ↦ closedFormObj p (Q + x • Matrix.single l m 1))
      (gradEntry p Q l m) 0 := by
  simpa using hasDerivAt_closedFormObj_single_at p Q l m 0

/-- Partial derivative of `closedFormObj p` with respect to coordinate `(l, m)` at an arbitrary
entry value `x₀ : ℝ`. -/
theorem hasDerivAt_closedFormObj_coord_at [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) (x₀ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ closedFormObj p (Matrix.of fun t i ↦ if t = l ∧ i = m then x else Q t i))
      (gradEntry p (Matrix.of fun t i ↦ if t = l ∧ i = m then x₀ else Q t i) l m) x₀ := by
  let Q₀ : Matrix τ ι ℝ := Matrix.of fun t i ↦ if t = l ∧ i = m then 0 else Q t i
  have hsingle := hasDerivAt_closedFormObj_single_at p Q₀ l m x₀
  have hfun :
      (fun x : ℝ ↦ closedFormObj p (Q₀ + x • Matrix.single l m 1)) =
        fun x : ℝ ↦ closedFormObj p (Matrix.of fun t i ↦ if t = l ∧ i = m then x else Q t i) := by
    ext x
    congr 1
    ext t i
    by_cases hti : t = l ∧ i = m
    · rcases hti with ⟨rfl, rfl⟩
      simp [Q₀]
    · have hne : ¬(l = t ∧ m = i) := fun h ↦ hti ⟨h.1.symm, h.2.symm⟩
      simp [Q₀, hti, Matrix.single_apply_of_ne l m x t i hne]
  have hmat :
      Q₀ + x₀ • Matrix.single l m 1 = Matrix.of fun t i ↦ if t = l ∧ i = m then x₀ else Q t i := by
    ext t i
    by_cases hti : t = l ∧ i = m
    · rcases hti with ⟨rfl, rfl⟩
      simp [Q₀]
    · have hne : ¬(l = t ∧ m = i) := fun h ↦ hti ⟨h.1.symm, h.2.symm⟩
      simp [Q₀, hti, Matrix.single_apply_of_ne l m x₀ t i hne]
  rw [hfun, hmat] at hsingle
  exact hsingle

/-- Partial derivative of `closedFormObj p` with respect to coordinate `(l, m)` at `Q l m`. -/
theorem hasDerivAt_closedFormObj_coord [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) :
    HasDerivAt
      (fun x : ℝ ↦ closedFormObj p (Matrix.of fun t i ↦ if t = l ∧ i = m then x else Q t i))
      (gradEntry p Q l m) (Q l m) := by
  have h := hasDerivAt_closedFormObj_coord_at p Q l m (Q l m)
  have hmat : (Matrix.of fun t i ↦ if t = l ∧ i = m then Q l m else Q t i) = Q := by
    ext t i
    dsimp only [Matrix.of_apply]
    split_ifs with hti
    · rw [hti.1, hti.2]
    · rfl
  rwa [hmat] at h

end AppendixE

/-! ### Appendix F: Factorized Gradient Intermediate Arrays -/

section AppendixF

variable {τ ι : Type*}

/-- Leave-one-test-out column product $F[l, i] = \prod_{t \neq l} (1 - Q_{ti} G[t, i])$. -/
@[expose, nolint defsWithUnderscore]
def intermFMat [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (i : ι) : ℝ :=
  ∏ t ∈ Finset.univ.erase l, (1 - Q t i * intermG p Q t i)

/-- Functional unfolding formula for `intermFMat`. -/
theorem intermFMat_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) :
    intermFMat p Q l = fun i ↦ ∏ t ∈ Finset.univ.erase l, (1 - Q t i * intermG p Q t i) := rfl

/-- Pointwise evaluation formula for `intermFMat`. -/
@[simp, grind =]
theorem intermFMat_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (i : ι) :
    intermFMat p Q l i = ∏ t ∈ Finset.univ.erase l, (1 - Q t i * intermG p Q t i) := rfl

/-- Full column product $H[i] = \prod_t (1 - Q_{ti} G[t, i])$. -/
@[expose, nolint defsWithUnderscore]
def intermHCol [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (i : ι) : ℝ :=
  ∏ t : τ, (1 - Q t i * intermG p Q t i)

/-- Functional unfolding formula for `intermHCol`. -/
theorem intermHCol_def [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    intermHCol p Q = fun i ↦ ∏ t : τ, (1 - Q t i * intermG p Q t i) := rfl

/-- Pointwise evaluation formula for `intermHCol`. -/
@[simp, grind =]
theorem intermHCol_apply [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (i : ι) :
    intermHCol p Q i = ∏ t : τ, (1 - Q t i * intermG p Q t i) := rfl

/-- Syntactic coincidence of `intermHCol` and `intermF`. -/
theorem intermHCol_eq_intermF [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (i : ι) :
    intermHCol p Q i = intermF p Q i := rfl

/-- Row aggregation array $J[l] = \sum_i (1 - p_i) Q_{li} G[l, i] F[l, i]$. -/
@[expose, nolint defsWithUnderscore]
def intermJ [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) : ℝ :=
  ∑ i : ι, (1 - p i) * Q l i * intermG p Q l i * intermFMat p Q l i

/-- Functional unfolding formula for `intermJ`. -/
theorem intermJ_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    intermJ p Q = fun l ↦ ∑ i : ι, (1 - p i) * Q l i * intermG p Q l i * intermFMat p Q l i := rfl

/-- Pointwise evaluation formula for `intermJ`. -/
@[simp, grind =]
theorem intermJ_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) :
    intermJ p Q l = ∑ i : ι, (1 - p i) * Q l i * intermG p Q l i * intermFMat p Q l i := rfl

/-- Unconditional multiplicative relation between `intermFMat` and `intermHCol`. -/
theorem intermFMat_mul_eq_intermHCol [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (i : ι) :
    intermFMat p Q l i * (1 - Q l i * intermG p Q l i) = intermHCol p Q i := by
  rw [intermFMat_apply, intermHCol_apply, mul_comm,
    Finset.mul_prod_erase Finset.univ (fun t ↦ 1 - Q t i * intermG p Q t i) (Finset.mem_univ l)]

/-- Guarded division formula recovering `intermFMat` from `intermHCol` when
$1 - Q_{li} G[l, i] \neq 0$. -/
theorem intermFMat_eq_div_intermHCol [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (i : ι) (h : 1 - Q l i * intermG p Q l i ≠ 0) :
    intermFMat p Q l i = intermHCol p Q i / (1 - Q l i * intermG p Q l i) := by
  rw [← intermFMat_mul_eq_intermHCol p Q l i, mul_div_cancel_right₀ _ h]

/-- Guarded factorized gradient identity when $1 - Q_{lm} p_m \neq 0$. -/
theorem gradEntry_eq_factorized [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) (l : τ) (m : ι) (h : 1 - Q l m * p m ≠ 0) :
    gradEntry p Q l m =
      (p m / (1 - Q l m * p m)) * intermJ p Q l -
        (1 - p m) * intermG p Q l m * intermFMat p Q l m * (1 / (1 - Q l m * p m)) := by
  have hsum :
      (∑ i ∈ Finset.univ.erase m,
        (1 - p i) *
          (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
          ∏ t ∈ Finset.univ.erase l,
            (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))) =
        (p m / (1 - Q l m * p m)) *
          (intermJ p Q l - (1 - p m) * Q l m * intermG p Q l m * intermFMat p Q l m) := by
    rw [intermJ_apply, ← Finset.sum_erase_eq_sub (Finset.mem_univ m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : m ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ m⟩
    have hprod :
        intermG p Q l i =
          (1 - Q l m * p m) * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j) := by
      rw [intermG_apply,
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ 1 - Q l j * p j) him]
    have hdiv :
        ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j) =
          intermG p Q l i / (1 - Q l m * p m) := by
      rw [hprod, mul_div_cancel_left₀ _ h]
    change (1 - p i) * (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
        intermFMat p Q l i =
      p m / (1 - Q l m * p m) * ((1 - p i) * Q l i * intermG p Q l i * intermFMat p Q l i)
    rw [hdiv]
    ring
  rw [gradEntry_apply]
  change (∑ i ∈ Finset.univ.erase m,
        (1 - p i) *
          (Q l i * p m * ∏ j ∈ (Finset.univ.erase i).erase m, (1 - Q l j * p j)) *
          ∏ t ∈ Finset.univ.erase l,
            (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))) +
      (1 - p m) * (-intermG p Q l m) * intermFMat p Q l m = _
  rw [hsum]
  have h' : 1 - p m * Q l m ≠ 0 := by simpa [mul_comm] using h
  simp only [mul_comm (Q l m) (p m)]
  field_simp [h']
  ring

end AppendixF

/-! ### Section 4: Baseline Weights, Box Projection, PGD, and Stochastic Re-Initialization -/

section Section4

variable {τ ι : Type*}

/-- Mean prior probability $p_{\mathrm{mean}} = \frac{1}{N} \sum_{i} p_i$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanPrior [Fintype ι] (p : ι → ℝ) : ℝ :=
  (∑ i : ι, p i) / (Fintype.card ι : ℝ)

/-- Functional unfolding formula for `meanPrior`. -/
theorem meanPrior_def [Fintype ι] :
    meanPrior (ι := ι) = fun p ↦ (∑ i : ι, p i) / (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation formula for `meanPrior`. -/
@[simp, grind =]
theorem meanPrior_apply [Fintype ι] (p : ι → ℝ) :
    meanPrior p = (∑ i : ι, p i) / (Fintype.card ι : ℝ) := rfl

/-- When the population is nonempty and $p \in [0, 1]^N$, the mean prior lies in $[0, 1]$. -/
theorem meanPrior_mem_Icc [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : UnitCommitment.IsUnitBoxVec p) :
    meanPrior p ∈ Set.Icc (0 : ℝ) 1 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hp i).1) hcard.le, ?_⟩
  refine (div_le_one₀ hcard).mpr ?_
  calc
    ∑ i : ι, p i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hp i).2
    _ = Fintype.card ι := by simp

/-- When the population is nonempty, $p \ge 0$, and at least one $p_i > 0$, the mean prior is
strictly positive. -/
theorem meanPrior_pos [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hpos : ∃ i, 0 < p i) :
    0 < meanPrior p := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ i : ι, p i := by
    obtain ⟨i, hi⟩ := hpos
    exact Finset.sum_pos' (fun j _ ↦ hp j) ⟨i, Finset.mem_univ i, hi⟩
  exact div_pos hsum hcard

/-- Constant-column-weight (CCW) per-column test count $\frac{0.69 T}{N p_{\mathrm{mean}}}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ccwColWeight [Fintype ι] (T : ℝ) (p : ι → ℝ) : ℝ :=
  (0.69 * T) / ((Fintype.card ι : ℝ) * meanPrior p)

/-- Functional unfolding formula for `ccwColWeight`. -/
theorem ccwColWeight_def [Fintype ι] (T : ℝ) :
    ccwColWeight (ι := ι) T = fun p ↦ (0.69 * T) / ((Fintype.card ι : ℝ) * meanPrior p) := rfl

/-- Pointwise evaluation formula for `ccwColWeight`. -/
@[simp, grind =]
theorem ccwColWeight_apply [Fintype ι] (T : ℝ) (p : ι → ℝ) :
    ccwColWeight T p = (0.69 * T) / ((Fintype.card ι : ℝ) * meanPrior p) := rfl

/-- For nonempty index sets ($|ι| \neq 0$), `ccwColWeight T p` simplifies to
$0.69 T / \sum_i p_i$. -/
theorem ccwColWeight_eq_div_sum [Fintype ι] (hcard : Fintype.card ι ≠ 0) (T : ℝ) (p : ι → ℝ) :
    ccwColWeight T p = (0.69 * T) / (∑ i : ι, p i) := by
  have hcard' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  rw [ccwColWeight_apply, meanPrior_apply, mul_div_cancel₀ _ hcard']

/-- Scalar projection onto $[0, 1]$, clamping negative values to `0` and values above `1` to `1`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def clampUnitVal (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- Functional unfolding formula for `clampUnitVal`. -/
theorem clampUnitVal_def : clampUnitVal = fun x : ℝ ↦ max 0 (min 1 x) := rfl

/-- Pointwise evaluation formula for `clampUnitVal`. -/
@[simp, grind =]
theorem clampUnitVal_apply (x : ℝ) : clampUnitVal x = max 0 (min 1 x) := rfl

/-- The clamped scalar `clampUnitVal x` always lies in $[0, 1]$. -/
theorem clampUnitVal_mem_Icc (x : ℝ) : clampUnitVal x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

/-- `clampUnitVal` acts as the identity on $[0, 1]$. -/
theorem clampUnitVal_eq_self_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnitVal x = x := by
  rw [clampUnitVal_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- `clampUnitVal` clamps nonpositive inputs to `0`. -/
theorem clampUnitVal_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : clampUnitVal x = 0 := by
  rw [clampUnitVal_apply, max_eq_left (le_trans (min_le_right 1 x) hx)]

/-- `clampUnitVal` clamps inputs at least `1` to `1`. -/
theorem clampUnitVal_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnitVal x = 1 := by
  rw [clampUnitVal_apply, min_eq_left hx, max_eq_right zero_le_one]

/-- Euclidean projection optimality of `clampUnitVal` onto $[0, 1]$: for every $y \in [0, 1]$,
$|x - \mathrm{clamp}(x)| \le |x - y|$. -/
theorem abs_sub_clampUnitVal_le (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x - clampUnitVal x| ≤ |x - y| := by
  rcases le_total x 0 with hx0 | hx0
  · rw [clampUnitVal_eq_zero_of_le_zero hx0, sub_zero, abs_of_nonpos hx0,
      abs_of_nonpos (sub_nonpos.mpr (le_trans hx0 hy.1))]
    linarith [hy.1]
  · rcases le_total x 1 with hx1 | hx1
    · rw [clampUnitVal_eq_self_of_mem_Icc ⟨hx0, hx1⟩, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [clampUnitVal_eq_one_of_one_le hx1, abs_of_nonneg (sub_nonneg.mpr hx1),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hy.2 hx1))]
      linarith [hy.2]

/-- Entrywise matrix projection onto $[0, 1]^{T \times N}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clampUnitBox (Q : Matrix τ ι ℝ) : Matrix τ ι ℝ :=
  Matrix.of fun t i ↦ clampUnitVal (Q t i)

/-- Functional unfolding formula for `clampUnitBox`. -/
theorem clampUnitBox_def :
    clampUnitBox (τ := τ) (ι := ι) = fun Q ↦ Matrix.of fun t i ↦ clampUnitVal (Q t i) := rfl

/-- Entrywise evaluation formula for `clampUnitBox`. -/
@[simp, grind =]
theorem clampUnitBox_apply (Q : Matrix τ ι ℝ) (t : τ) (i : ι) :
    clampUnitBox Q t i = clampUnitVal (Q t i) := rfl

/-- Every clamped matrix `clampUnitBox Q` lies in the unit box $[0, 1]^{T \times N}$. -/
theorem isUnitBoxMatrix_clampUnitBox (Q : Matrix τ ι ℝ) :
    UnitCommitment.IsUnitBoxMatrix (clampUnitBox Q) :=
  fun t i ↦ clampUnitVal_mem_Icc (Q t i)

/-- `clampUnitBox` fixes every matrix already in $[0, 1]^{T \times N}$. -/
theorem clampUnitBox_eq_self_of_isUnitBoxMatrix {Q : Matrix τ ι ℝ}
    (hQ : UnitCommitment.IsUnitBoxMatrix Q) :
    clampUnitBox Q = Q := by
  ext t i
  exact clampUnitVal_eq_self_of_mem_Icc (hQ t i)

/-- Entrywise projection optimality of `clampUnitBox` onto $[0, 1]^{T \times N}$. -/
theorem abs_sub_clampUnitBox_le (Q : Matrix τ ι ℝ) {Y : Matrix τ ι ℝ}
    (hY : UnitCommitment.IsUnitBoxMatrix Y) (t : τ) (i : ι) :
    |Q t i - clampUnitBox Q t i| ≤ |Q t i - Y t i| :=
  abs_sub_clampUnitVal_le (Q t i) (hY t i)

/-- Frobenius-norm squared projection optimality of `clampUnitBox` onto $[0, 1]^{T \times N}$. -/
theorem sq_sub_clampUnitBox_le [Fintype τ] [Fintype ι] (Q : Matrix τ ι ℝ) {Y : Matrix τ ι ℝ}
    (hY : UnitCommitment.IsUnitBoxMatrix Y) :
    ∑ t : τ, ∑ i : ι, (Q t i - clampUnitBox Q t i) ^ 2 ≤
      ∑ t : τ, ∑ i : ι, (Q t i - Y t i) ^ 2 :=
  Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
    sq_le_sq.mpr (abs_sub_clampUnitBox_le Q hY t i)

/-- One step of projected gradient descent on `closedFormObj p` with step size $\varepsilon$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pgdStep [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) (Q : Matrix τ ι ℝ) : Matrix τ ι ℝ :=
  clampUnitBox (Q - ε • gradMatrix p Q)

/-- Functional unfolding formula for `pgdStep`. -/
theorem pgdStep_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) :
    pgdStep (τ := τ) p ε = fun Q ↦ clampUnitBox (Q - ε • gradMatrix p Q) := rfl

/-- Entrywise evaluation formula for `pgdStep`. -/
@[simp, grind =]
theorem pgdStep_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) (Q : Matrix τ ι ℝ) (t : τ) (i : ι) :
    pgdStep p ε Q t i = clampUnitVal (Q t i - ε * gradEntry p Q t i) := rfl

/-- Every `pgdStep` iterate lies in the unit box $[0, 1]^{T \times N}$. -/
theorem isUnitBoxMatrix_pgdStep [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) (Q : Matrix τ ι ℝ) :
    UnitCommitment.IsUnitBoxMatrix (pgdStep p ε Q) :=
  isUnitBoxMatrix_clampUnitBox _

/-- Sequence of iterates produced by projected gradient descent starting from $Q_0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pgdIterate [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) (Q₀ : Matrix τ ι ℝ) : ℕ → Matrix τ ι ℝ
  | 0 => Q₀
  | l + 1 => pgdStep p ε (pgdIterate p ε Q₀ l)

/-- Zero-step evaluation of `pgdIterate`. -/
@[simp]
theorem pgdIterate_zero [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) (Q₀ : Matrix τ ι ℝ) :
    pgdIterate p ε Q₀ 0 = Q₀ := rfl

/-- Successor-step recurrence for `pgdIterate`. -/
@[simp]
theorem pgdIterate_succ [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) (Q₀ : Matrix τ ι ℝ) (l : ℕ) :
    pgdIterate p ε Q₀ (l + 1) = pgdStep p ε (pgdIterate p ε Q₀ l) := rfl

/-- Every iterate of `pgdIterate` starting in $[0, 1]^{T \times N}$ remains in
$[0, 1]^{T \times N}$. -/
theorem isUnitBoxMatrix_pgdIterate [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (ε : ℝ) {Q₀ : Matrix τ ι ℝ} (hQ₀ : UnitCommitment.IsUnitBoxMatrix Q₀) :
    ∀ l : ℕ, UnitCommitment.IsUnitBoxMatrix (pgdIterate p ε Q₀ l)
  | 0 => hQ₀
  | _ + 1 => isUnitBoxMatrix_pgdStep p ε _

/-- Stochastic re-initialization expectation identity: for any $Q \in [0, 1]^{T \times N}$, the
expected objective of a random binary testing matrix $G \sim Q$ equals `closedFormObj p Q`. -/
theorem stochasticReinitExpectation_eq_closedFormObj [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {Q : Matrix τ ι ℝ} (hQ : UnitCommitment.IsUnitBoxMatrix Q) :
    ∫ G : τ × ι → Bool, closedFormObj p (boolMatToRealMat (Function.curry G))
        ∂(ProbabilityTheory.bernoulliProdMeasure
          fun k : τ × ι ↦ ⟨Q k.1 k.2, (hQ k.1 k.2).1, (hQ k.1 k.2).2⟩) =
      closedFormObj p Q := by
  classical
  simp_rw [closedFormObj_eq_errorsLB p]
  rw [← errorsLBRelObj_eq_integral_of_isUnitBoxMatrix p hQ, errorsLBRelObj_eq_closedFormObj,
    closedFormObj_eq_errorsLB]

end Section4

/-! ### Unconditional Division-Free $O(TN)$ Prefix–Suffix Algorithm -/

section PrefixSuffixAlgorithm

/-- Strict prefix product $\prod_{j < k} a_j$. -/
@[expose, nolint defsWithUnderscore]
def prefixProd {n : ℕ} (a : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.filter (· < k), a j

/-- Functional unfolding formula for `prefixProd`. -/
theorem prefixProd_def {n : ℕ} (a : Fin n → ℝ) :
    prefixProd a = fun k ↦ ∏ j ∈ Finset.univ.filter (· < k), a j := rfl

/-- Pointwise evaluation formula for `prefixProd`. -/
@[simp, grind =]
theorem prefixProd_apply {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    prefixProd a k = ∏ j ∈ Finset.univ.filter (· < k), a j := rfl

/-- Base case of `prefixProd` at index `0`. -/
theorem prefixProd_zero {n : ℕ} [NeZero n] (a : Fin n → ℝ) : prefixProd a 0 = 1 := by
  have hempty : Finset.univ.filter (· < (0 : Fin n)) = ∅ := by
    ext j
    simp
  rw [prefixProd_apply, hempty, Finset.prod_empty]

/-- Forward $O(1)$-step recurrence for `prefixProd`. -/
theorem prefixProd_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin n) :
    prefixProd a k.succ = prefixProd a k.castSucc * a k.castSucc := by
  have hset : Finset.univ.filter (· < k.succ) =
      insert k.castSucc (Finset.univ.filter (· < k.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : k.castSucc ∉ Finset.univ.filter (· < k.castSucc) := by simp
  rw [prefixProd_apply, hset, Finset.prod_insert hnot, prefixProd_apply, mul_comm]

/-- Strict suffix product $\prod_{k < j} a_j$. -/
@[expose, nolint defsWithUnderscore]
def suffixProd {n : ℕ} (a : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.filter (k < ·), a j

/-- Functional unfolding formula for `suffixProd`. -/
theorem suffixProd_def {n : ℕ} (a : Fin n → ℝ) :
    suffixProd a = fun k ↦ ∏ j ∈ Finset.univ.filter (k < ·), a j := rfl

/-- Pointwise evaluation formula for `suffixProd`. -/
@[simp, grind =]
theorem suffixProd_apply {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    suffixProd a k = ∏ j ∈ Finset.univ.filter (k < ·), a j := rfl

/-- Base case of `suffixProd` at the last index `Fin.last n`. -/
theorem suffixProd_last {n : ℕ} (a : Fin (n + 1) → ℝ) : suffixProd a (Fin.last n) = 1 := by
  have hempty : Finset.univ.filter (Fin.last n < ·) = ∅ := by
    ext j
    simp [Fin.not_lt.mpr (Fin.le_last j)]
  rw [suffixProd_apply, hempty, Finset.prod_empty]

/-- Backward $O(1)$-step recurrence for `suffixProd`. -/
theorem suffixProd_pred {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin n) :
    suffixProd a k.castSucc = a k.succ * suffixProd a k.succ := by
  have hset : Finset.univ.filter (k.castSucc < ·) =
      insert k.succ (Finset.univ.filter (k.succ < ·)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : k.succ ∉ Finset.univ.filter (k.succ < ·) := by simp
  rw [suffixProd_apply, hset, Finset.prod_insert hnot, suffixProd_apply]

private lemma filter_lt_disjoint_filter_gt {n : ℕ} (k : Fin n) :
    Disjoint (Finset.univ.filter (· < k)) (Finset.univ.filter (k < ·)) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
  exact absurd (hj1.trans hj2) (lt_irrefl j)

private lemma filter_lt_union_filter_gt {n : ℕ} (k : Fin n) :
    Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·) = Finset.univ.erase k := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    Finset.mem_erase, ne_iff_lt_or_gt]

/-- Unconditional leave-one-out product identity `prefixProd a k * suffixProd a k = ∏ j ≠ k, a j`.
-/
theorem prefixProd_mul_suffixProd_eq_prod_erase {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    prefixProd a k * suffixProd a k = ∏ j ∈ Finset.univ.erase k, a j := by
  rw [prefixProd_apply, suffixProd_apply, ← Finset.prod_union (filter_lt_disjoint_filter_gt k),
    filter_lt_union_filter_gt k]

/-- Division-free prefix–suffix computation of $G[t, i]$. -/
@[expose, nolint defsWithUnderscore]
def intermGPrefixSuffix {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (t : Fin T) (i : Fin N) : ℝ :=
  prefixProd (fun j ↦ 1 - Q t j * p j) i * suffixProd (fun j ↦ 1 - Q t j * p j) i

/-- Functional unfolding formula for `intermGPrefixSuffix`. -/
theorem intermGPrefixSuffix_def {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (t : Fin T) :
    intermGPrefixSuffix p Q t = fun i ↦
      prefixProd (fun j ↦ 1 - Q t j * p j) i * suffixProd (fun j ↦ 1 - Q t j * p j) i := rfl

/-- Pointwise evaluation formula for `intermGPrefixSuffix`. -/
@[simp, grind =]
theorem intermGPrefixSuffix_apply {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (t : Fin T) (i : Fin N) :
    intermGPrefixSuffix p Q t i =
      prefixProd (fun j ↦ 1 - Q t j * p j) i * suffixProd (fun j ↦ 1 - Q t j * p j) i := rfl

/-- Unconditional equivalence between `intermGPrefixSuffix` and `intermG`. -/
theorem intermGPrefixSuffix_eq_intermG {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (t : Fin T) (i : Fin N) :
    intermGPrefixSuffix p Q t i = intermG p Q t i :=
  prefixProd_mul_suffixProd_eq_prod_erase (fun j ↦ 1 - Q t j * p j) i

/-- Division-free prefix–suffix computation of $F[l, i]$. -/
@[expose, nolint defsWithUnderscore]
def intermFMatPrefixSuffix {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (l : Fin T) (i : Fin N) : ℝ :=
  prefixProd (fun t ↦ 1 - Q t i * intermGPrefixSuffix p Q t i) l *
    suffixProd (fun t ↦ 1 - Q t i * intermGPrefixSuffix p Q t i) l

/-- Functional unfolding formula for `intermFMatPrefixSuffix`. -/
theorem intermFMatPrefixSuffix_def {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (l : Fin T) :
    intermFMatPrefixSuffix p Q l = fun i ↦
      prefixProd (fun t ↦ 1 - Q t i * intermGPrefixSuffix p Q t i) l *
        suffixProd (fun t ↦ 1 - Q t i * intermGPrefixSuffix p Q t i) l := rfl

/-- Pointwise evaluation formula for `intermFMatPrefixSuffix`. -/
@[simp, grind =]
theorem intermFMatPrefixSuffix_apply {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (l : Fin T) (i : Fin N) :
    intermFMatPrefixSuffix p Q l i =
      prefixProd (fun t ↦ 1 - Q t i * intermGPrefixSuffix p Q t i) l *
        suffixProd (fun t ↦ 1 - Q t i * intermGPrefixSuffix p Q t i) l := rfl

/-- Unconditional equivalence between `intermFMatPrefixSuffix` and `intermFMat`. -/
theorem intermFMatPrefixSuffix_eq_intermFMat {T N : ℕ} (p : Fin N → ℝ)
    (Q : Matrix (Fin T) (Fin N) ℝ) (l : Fin T) (i : Fin N) :
    intermFMatPrefixSuffix p Q l i = intermFMat p Q l i := by
  simp only [intermFMatPrefixSuffix_apply, intermGPrefixSuffix_eq_intermG,
    prefixProd_mul_suffixProd_eq_prod_erase, intermFMat_apply]

/-- Left leave-one-out sum $\sum_{i < m} c_i \prod_{j < m, j \neq i} a_j$. -/
@[expose, nolint defsWithUnderscore]
def leftExcludedSum {n : ℕ} (a c : Fin n → ℝ) (m : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < m), c i * ∏ j ∈ (Finset.univ.filter (· < m)).erase i, a j

/-- Functional unfolding formula for `leftExcludedSum`. -/
theorem leftExcludedSum_def {n : ℕ} (a c : Fin n → ℝ) :
    leftExcludedSum a c = fun m ↦
      ∑ i ∈ Finset.univ.filter (· < m),
        c i * ∏ j ∈ (Finset.univ.filter (· < m)).erase i, a j := rfl

/-- Pointwise evaluation formula for `leftExcludedSum`. -/
@[simp, grind =]
theorem leftExcludedSum_apply {n : ℕ} (a c : Fin n → ℝ) (m : Fin n) :
    leftExcludedSum a c m =
      ∑ i ∈ Finset.univ.filter (· < m),
        c i * ∏ j ∈ (Finset.univ.filter (· < m)).erase i, a j := rfl

/-- Base case of `leftExcludedSum` at index `0`. -/
theorem leftExcludedSum_zero {n : ℕ} [NeZero n] (a c : Fin n → ℝ) :
    leftExcludedSum a c 0 = 0 := by
  have hempty : Finset.univ.filter (· < (0 : Fin n)) = ∅ := by
    ext j
    simp
  rw [leftExcludedSum_apply, hempty, Finset.sum_empty]

/-- Forward $O(1)$-step recurrence for `leftExcludedSum`. -/
theorem leftExcludedSum_succ {n : ℕ} (a c : Fin (n + 1) → ℝ) (k : Fin n) :
    leftExcludedSum a c k.succ =
      leftExcludedSum a c k.castSucc * a k.castSucc + c k.castSucc * prefixProd a k.castSucc := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (· < k.castSucc)
  have hset : Finset.univ.filter (· < k.succ) = insert k.castSucc S := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : k.castSucc ∉ S := by simp [S]
  rw [leftExcludedSum_apply, hset, Finset.sum_insert hnot, Finset.erase_insert hnot]
  have hrest :
      (∑ i ∈ S, c i * ∏ j ∈ (insert k.castSucc S).erase i, a j) =
        leftExcludedSum a c k.castSucc * a k.castSucc := by
    rw [leftExcludedSum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : k.castSucc ≠ i := fun h ↦ hnot (h ▸ hi)
    have hnot_erase : k.castSucc ∉ S.erase i := fun h ↦ hnot (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot_erase]
    ring
  rw [hrest, prefixProd_apply, add_comm]

/-- Right leave-one-out sum $\sum_{m < i} c_i \prod_{m < j, j \neq i} a_j$. -/
@[expose, nolint defsWithUnderscore]
def rightExcludedSum {n : ℕ} (a c : Fin n → ℝ) (m : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (m < ·), c i * ∏ j ∈ (Finset.univ.filter (m < ·)).erase i, a j

/-- Functional unfolding formula for `rightExcludedSum`. -/
theorem rightExcludedSum_def {n : ℕ} (a c : Fin n → ℝ) :
    rightExcludedSum a c = fun m ↦
      ∑ i ∈ Finset.univ.filter (m < ·),
        c i * ∏ j ∈ (Finset.univ.filter (m < ·)).erase i, a j := rfl

/-- Pointwise evaluation formula for `rightExcludedSum`. -/
@[simp, grind =]
theorem rightExcludedSum_apply {n : ℕ} (a c : Fin n → ℝ) (m : Fin n) :
    rightExcludedSum a c m =
      ∑ i ∈ Finset.univ.filter (m < ·),
        c i * ∏ j ∈ (Finset.univ.filter (m < ·)).erase i, a j := rfl

/-- Base case of `rightExcludedSum` at the last index `Fin.last n`. -/
theorem rightExcludedSum_last {n : ℕ} (a c : Fin (n + 1) → ℝ) :
    rightExcludedSum a c (Fin.last n) = 0 := by
  have hempty : Finset.univ.filter (Fin.last n < ·) = ∅ := by
    ext j
    simp [Fin.not_lt.mpr (Fin.le_last j)]
  rw [rightExcludedSum_apply, hempty, Finset.sum_empty]

/-- Backward $O(1)$-step recurrence for `rightExcludedSum`. -/
theorem rightExcludedSum_pred {n : ℕ} (a c : Fin (n + 1) → ℝ) (k : Fin n) :
    rightExcludedSum a c k.castSucc =
      a k.succ * rightExcludedSum a c k.succ + c k.succ * suffixProd a k.succ := by
  let T : Finset (Fin (n + 1)) := Finset.univ.filter (k.succ < ·)
  have hset : Finset.univ.filter (k.castSucc < ·) = insert k.succ T := by
    ext j
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : k.succ ∉ T := by simp [T]
  rw [rightExcludedSum_apply, hset, Finset.sum_insert hnot, Finset.erase_insert hnot]
  have hrest :
      (∑ i ∈ T, c i * ∏ j ∈ (insert k.succ T).erase i, a j) =
        a k.succ * rightExcludedSum a c k.succ := by
    rw [rightExcludedSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : k.succ ≠ i := fun h ↦ hnot (h ▸ hi)
    have hnot_erase : k.succ ∉ T.erase i := fun h ↦ hnot (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot_erase]
    ring
  rw [hrest, suffixProd_apply, add_comm]

/-- Unconditional prefix–suffix leave-two-out sum identity: combines `leftExcludedSum` and
`rightExcludedSum` to recover $\sum_{i \neq m} c_i \prod_{j \notin \{i, m\}} a_j$ without division.
-/
theorem prefixSuffixExcludedSum_eq_sum_erase {n : ℕ} (a c : Fin n → ℝ) (m : Fin n) :
    leftExcludedSum a c m * suffixProd a m + prefixProd a m * rightExcludedSum a c m =
      ∑ i ∈ Finset.univ.erase m, c i * ∏ j ∈ (Finset.univ.erase i).erase m, a j := by
  let L : Finset (Fin n) := Finset.univ.filter (· < m)
  let R : Finset (Fin n) := Finset.univ.filter (m < ·)
  have hdisj : Disjoint L R := filter_lt_disjoint_filter_gt m
  have hunion : L ∪ R = Finset.univ.erase m := filter_lt_union_filter_gt m
  rw [← hunion, Finset.sum_union hdisj]
  have hL :
      leftExcludedSum a c m * suffixProd a m =
        ∑ i ∈ L, c i * ∏ j ∈ (Finset.univ.erase i).erase m, a j := by
    rw [leftExcludedSum_apply, suffixProd_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiR : i ∉ R := Finset.disjoint_left.mp hdisj hi
    have hdisj_i : Disjoint (L.erase i) R := hdisj.mono_left (Finset.erase_subset i L)
    have herase : (L.erase i) ∪ R = (Finset.univ.erase i).erase m := by
      rw [Finset.erase_right_comm, ← hunion, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem hiR]
    rw [mul_assoc, ← Finset.prod_union hdisj_i, herase]
  have hR :
      prefixProd a m * rightExcludedSum a c m =
        ∑ i ∈ R, c i * ∏ j ∈ (Finset.univ.erase i).erase m, a j := by
    rw [prefixProd_apply, rightExcludedSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiL : i ∉ L := Finset.disjoint_right.mp hdisj hi
    have hdisj_i : Disjoint L (R.erase i) := hdisj.mono_right (Finset.erase_subset i R)
    have herase : L ∪ (R.erase i) = (Finset.univ.erase i).erase m := by
      rw [Finset.erase_right_comm, ← hunion, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem hiL]
    rw [mul_left_comm, ← Finset.prod_union hdisj_i, herase]
  rw [hL, hR]

/-- Unconditional division-free $O(TN)$ entry computation for `gradEntry` using prefix and suffix
products and excluded sums. -/
@[expose, nolint defsWithUnderscore]
def gradEntryFast {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (l : Fin T) (m : Fin N) : ℝ :=
  let a : Fin N → ℝ := fun j ↦ 1 - Q l j * p j
  let c : Fin N → ℝ := fun i ↦ (1 - p i) * Q l i * intermFMatPrefixSuffix p Q l i
  p m * (leftExcludedSum a c m * suffixProd a m + prefixProd a m * rightExcludedSum a c m) -
    (1 - p m) * intermGPrefixSuffix p Q l m * intermFMatPrefixSuffix p Q l m

/-- Functional unfolding formula for `gradEntryFast`. -/
theorem gradEntryFast_def {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ) :
    gradEntryFast p Q = fun l m ↦
      let a : Fin N → ℝ := fun j ↦ 1 - Q l j * p j
      let c : Fin N → ℝ := fun i ↦ (1 - p i) * Q l i * intermFMatPrefixSuffix p Q l i
      p m * (leftExcludedSum a c m * suffixProd a m + prefixProd a m * rightExcludedSum a c m) -
        (1 - p m) * intermGPrefixSuffix p Q l m * intermFMatPrefixSuffix p Q l m := rfl

/-- Pointwise evaluation formula for `gradEntryFast`. -/
@[simp, grind =]
theorem gradEntryFast_apply {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (l : Fin T) (m : Fin N) :
    gradEntryFast p Q l m =
      let a : Fin N → ℝ := fun j ↦ 1 - Q l j * p j
      let c : Fin N → ℝ := fun i ↦ (1 - p i) * Q l i * intermFMatPrefixSuffix p Q l i
      p m * (leftExcludedSum a c m * suffixProd a m + prefixProd a m * rightExcludedSum a c m) -
        (1 - p m) * intermGPrefixSuffix p Q l m * intermFMatPrefixSuffix p Q l m := rfl

/-- Unconditional correctness of the division-free prefix–suffix gradient algorithm for all real
vectors $p$ and real matrices $Q$. -/
theorem gradEntryFast_eq_gradEntry {T N : ℕ} (p : Fin N → ℝ) (Q : Matrix (Fin T) (Fin N) ℝ)
    (l : Fin T) (m : Fin N) :
    gradEntryFast p Q l m = gradEntry p Q l m := by
  dsimp only [gradEntryFast]
  rw [prefixSuffixExcludedSum_eq_sum_erase, intermGPrefixSuffix_eq_intermG,
    intermFMatPrefixSuffix_eq_intermFMat, gradEntry_apply, Finset.mul_sum, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intermFMatPrefixSuffix_eq_intermFMat, intermFMat_apply]
    simp only [intermG_apply]
    ring
  · rw [intermG_apply, intermFMat_apply]
    simp only [intermG_apply]
    ring

end PrefixSuffixAlgorithm

/-! ### Source Discrepancy Counterexamples and Non-Vacuity Witness -/

section DiscrepancyAndWitnesses

/-- Counterexample for the division step `G[t, i] = H[t] / (1 - Q_{ti} p_i)` in the objective
computation: on $T = 1$, $N = 2$ with $p = (0, 1)$ and $Q = (1, 1)$, the denominator
$1 - Q_{01} p_1$ vanishes ($0 / 0 = 0 \neq 1 = G[0, 1]$). -/
theorem exists_appD_division_singularity :
    ∃ (p : Fin 2 → ℝ) (Q : Matrix (Fin 1) (Fin 2) ℝ),
      UnitCommitment.IsUnitBoxVec p ∧
      UnitCommitment.IsUnitBoxMatrix Q ∧
      1 - Q 0 1 * p 1 = 0 ∧
      intermH p Q 0 = 0 ∧
      intermG p Q 0 1 = 1 ∧
      intermH p Q 0 / (1 - Q 0 1 * p 1) ≠ intermG p Q 0 1 := by
  let p : Fin 2 → ℝ := ![0, 1]
  let Q : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  have hp : UnitCommitment.IsUnitBoxVec p := by
    intro i; fin_cases i <;> simp [p]
  have hQ : UnitCommitment.IsUnitBoxMatrix Q := by
    intro t i; fin_cases t; fin_cases i <;> simp [Q]
  have hden : 1 - Q 0 1 * p 1 = 0 := by simp [Q, p]
  have hH : intermH p Q 0 = 0 := by
    rw [intermH_apply, Fin.prod_univ_two]
    simp [Q, p]
  have hG : intermG p Q 0 1 = 1 := by
    have he : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
    rw [intermG_apply, he, Finset.prod_singleton]
    simp [Q, p]
  refine ⟨p, Q, hp, hQ, hden, hH, hG, ?_⟩
  rw [hH, hden, hG]
  norm_num

/-- Counterexample for the factorized gradient formula at the boundary: on $T = 1$, $N = 2$ with
$p = (0, 1)$ and $Q = (1, 1)$, $1 - Q_{01} p_1 = 0$, the factorized division expression evaluates
to $0$, whereas `gradEntry p Q 0 1 = 1`. -/
theorem exists_appF_grad_division_singularity :
    ∃ (p : Fin 2 → ℝ) (Q : Matrix (Fin 1) (Fin 2) ℝ),
      UnitCommitment.IsUnitBoxVec p ∧
      UnitCommitment.IsUnitBoxMatrix Q ∧
      1 - Q 0 1 * p 1 = 0 ∧
      gradEntry p Q 0 1 = 1 ∧
      (p 1 / (1 - Q 0 1 * p 1)) * intermJ p Q 0 -
        (1 - p 1) * intermG p Q 0 1 * intermFMat p Q 0 1 * (1 / (1 - Q 0 1 * p 1)) ≠
          gradEntry p Q 0 1 := by
  let p : Fin 2 → ℝ := ![0, 1]
  let Q : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  have hp : UnitCommitment.IsUnitBoxVec p := by
    intro i; fin_cases i <;> simp [p]
  have hQ : UnitCommitment.IsUnitBoxMatrix Q := by
    intro t i; fin_cases t; fin_cases i <;> simp [Q]
  have hden : 1 - Q 0 1 * p 1 = 0 := by simp [Q, p]
  have hgrad : gradEntry p Q 0 1 = 1 := by
    have he1 : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
    have he01 : ((Finset.univ.erase (0 : Fin 2)).erase 1) = (∅ : Finset (Fin 2)) := by decide
    have ht0 : (Finset.univ.erase (0 : Fin 1)) = (∅ : Finset (Fin 1)) := by decide
    rw [gradEntry_apply, he1, Finset.sum_singleton, he01, ht0]
    simp [Q, p]
  refine ⟨p, Q, hp, hQ, hden, hgrad, ?_⟩
  rw [hden, hgrad]
  norm_num

/-- Counterexample for the division step `F[l, i] = H[i] / (1 - Q_{li} G[l, i])` under strictly
interior priors $p \in (0, 1)^N$: on $T = 2$, $N = 2$ with $p = (1/3, 1/2)$ and
$Q = \begin{pmatrix} 1 & 0 \\ 1/2 & 1/2 \end{pmatrix}$, `1 - Q t i * p i ≠ 0` everywhere, yet
$1 - Q_{00} G[0, 0] = 0$ makes `H[0] / (1 - Q_{00} G[0, 0]) = 0 ≠ 5 / 8 = F[0, 0]` and corrupts
the `(0, 1)` gradient entry to `-7 / 36 ≠ 1 / 72`. -/
theorem exists_appF_fmat_division_singularity :
    ∃ (p : Fin 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1) ∧
      UnitCommitment.IsUnitBoxMatrix Q ∧
      (∀ t i, 1 - Q t i * p i ≠ 0) ∧
      1 - Q 0 0 * intermG p Q 0 0 = 0 ∧
      intermHCol p Q 0 = 0 ∧
      intermFMat p Q 0 0 = 5 / 8 ∧
      intermHCol p Q 0 / (1 - Q 0 0 * intermG p Q 0 0) ≠ intermFMat p Q 0 0 ∧
      (let fDiv : Fin 2 → Fin 2 → ℝ :=
         fun l i ↦ intermHCol p Q i / (1 - Q l i * intermG p Q l i)
       let jDiv : Fin 2 → ℝ :=
         fun l ↦ ∑ i : Fin 2, (1 - p i) * Q l i * intermG p Q l i * fDiv l i
       (p 1 / (1 - Q 0 1 * p 1)) * jDiv 0 -
         (1 - p 1) * intermG p Q 0 1 * fDiv 0 1 * (1 / (1 - Q 0 1 * p 1)) = -7 / 36) ∧
      gradEntry p Q 0 1 = 1 / 72 ∧
      (let fDiv : Fin 2 → Fin 2 → ℝ :=
         fun l i ↦ intermHCol p Q i / (1 - Q l i * intermG p Q l i)
       let jDiv : Fin 2 → ℝ :=
         fun l ↦ ∑ i : Fin 2, (1 - p i) * Q l i * intermG p Q l i * fDiv l i
       (p 1 / (1 - Q 0 1 * p 1)) * jDiv 0 -
         (1 - p 1) * intermG p Q 0 1 * fDiv 0 1 * (1 / (1 - Q 0 1 * p 1)) ≠
           gradEntry p Q 0 1) := by
  let p : Fin 2 → ℝ := ![1 / 3, 1 / 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1 / 2, 1 / 2]]
  have hp : ∀ i : Fin 2, p i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num [p]
  have hQ : UnitCommitment.IsUnitBoxMatrix Q := by
    intro t i; fin_cases t <;> fin_cases i <;> simp [Q] <;> norm_num
  have hqp : ∀ t i, 1 - Q t i * p i ≠ 0 := by
    intro t i; fin_cases t <;> fin_cases i <;> simp [Q, p] <;> norm_num
  have he0 : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
  have ht0 : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  have hG00 : intermG p Q 0 0 = 1 := by
    rw [intermG_apply, he0, Finset.prod_singleton]; simp [Q, p]
  have hG10 : intermG p Q 1 0 = 3 / 4 := by
    rw [intermG_apply, he0, Finset.prod_singleton]; simp [Q, p]; norm_num
  have hG01 : intermG p Q 0 1 = 2 / 3 := by
    rw [intermG_apply, he1, Finset.prod_singleton]; simp [Q, p]; norm_num
  have hG11 : intermG p Q 1 1 = 5 / 6 := by
    rw [intermG_apply, he1, Finset.prod_singleton]; simp [Q, p]; norm_num
  have hden00 : 1 - Q 0 0 * intermG p Q 0 0 = 0 := by rw [hG00]; simp [Q]
  have hH0 : intermHCol p Q 0 = 0 := by
    rw [intermHCol_apply, Fin.prod_univ_two, hG00, hG10]; simp [Q]
  have hH1 : intermHCol p Q 1 = 7 / 12 := by
    rw [intermHCol_apply, Fin.prod_univ_two, hG01, hG11]; simp [Q]; norm_num
  have hF00 : intermFMat p Q 0 0 = 5 / 8 := by
    rw [intermFMat_apply, ht0, Finset.prod_singleton, hG10]; simp [Q]; norm_num
  have hF01 : intermFMat p Q 0 1 = 7 / 12 := by
    rw [intermFMat_apply, ht0, Finset.prod_singleton, hG11]; simp [Q]; norm_num
  have hfDivVal :
      (let fDiv : Fin 2 → Fin 2 → ℝ :=
         fun l i ↦ intermHCol p Q i / (1 - Q l i * intermG p Q l i)
       let jDiv : Fin 2 → ℝ :=
         fun l ↦ ∑ i : Fin 2, (1 - p i) * Q l i * intermG p Q l i * fDiv l i
       (p 1 / (1 - Q 0 1 * p 1)) * jDiv 0 -
         (1 - p 1) * intermG p Q 0 1 * fDiv 0 1 * (1 / (1 - Q 0 1 * p 1)) = -7 / 36) := by
    dsimp only
    rw [Fin.sum_univ_two, hH0, hH1, hG00, hG01]
    simp [Q, p]
    norm_num
  have hgrad01 : gradEntry p Q 0 1 = 1 / 72 := by
    rw [gradEntry_eq_factorized p Q 0 1 (hqp 0 1), intermJ_apply, Fin.sum_univ_two,
      hG00, hG01, hF00, hF01]
    simp [Q, p]
    norm_num
  refine ⟨p, Q, hp, hQ, hqp, hden00, hH0, hF00, ?_, hfDivVal, hgrad01, ?_⟩
  · rw [hH0, hden00, hF00]; norm_num
  · dsimp only
    dsimp only at hfDivVal
    rw [hfDivVal, hgrad01]
    norm_num

/-- Concrete non-vacuity witness on `Fin 2 × Fin 3` with strictly interior heterogeneous priors
$p = (1/4, 1/2, 3/4)$ and interior-box matrix `Matrix.of ![![1/2, 1/2, 0], ![0, 1/2, 1/2]]`,
exhibiting positive `closedFormObj`, nonzero `gradMatrix`, `HasDerivAt`, PGD box invariance,
division-free fast-gradient agreement, and the stochastic re-initialization expectation identity.
-/
theorem exists_pgd_gradient_nonvacuity_witness :
    ∃ (pU : Fin 3 → unitInterval) (Q : Matrix (Fin 2) (Fin 3) ℝ) (ε : ℝ),
      let p : Fin 3 → ℝ := fun i ↦ (pU i : ℝ)
      (∀ i : Fin 3, p i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Function.Injective pU ∧
      0 < ε ∧
      ∃ hQ : UnitCommitment.IsUnitBoxMatrix Q,
        0 < closedFormObj p Q ∧
        gradMatrix p Q 0 0 ≠ 0 ∧
        HasDerivAt (fun x : ℝ ↦ closedFormObj p (Q + x • Matrix.single 0 0 1))
          (gradMatrix p Q 0 0) 0 ∧
        UnitCommitment.IsUnitBoxMatrix (pgdStep p ε Q) ∧
        gradEntryFast p Q 0 0 = gradEntry p Q 0 0 ∧
        ∫ G : Fin 2 × Fin 3 → Bool, closedFormObj p (boolMatToRealMat (Function.curry G))
            ∂(ProbabilityTheory.bernoulliProdMeasure
              fun k : Fin 2 × Fin 3 ↦ ⟨Q k.1 k.2, (hQ k.1 k.2).1, (hQ k.1 k.2).2⟩) =
          closedFormObj p Q := by
  let pU : Fin 3 → unitInterval :=
    ![⟨1 / 4, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨3 / 4, by norm_num, by norm_num⟩]
  let p : Fin 3 → ℝ := fun i ↦ (pU i : ℝ)
  let Q : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2]]
  have hp_int : ∀ i : Fin 3, p i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [p, pU] <;> norm_num
  have hp_inj : Function.Injective pU := by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [pU] at hij' <;> norm_num at hij' <;> rfl
  have hQ : UnitCommitment.IsUnitBoxMatrix Q := by
    intro t i; fin_cases t <;> fin_cases i <;> simp [Q] <;> norm_num
  have he0 : (Finset.univ.erase (0 : Fin 3)) = ({1, 2} : Finset (Fin 3)) := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)) = ({0, 2} : Finset (Fin 3)) := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3)) = ({0, 1} : Finset (Fin 3)) := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hobj_pos : 0 < closedFormObj p Q := by
    rw [closedFormObj_apply, Fin.sum_univ_three]
    simp only [Fin.prod_univ_two, he0, he1, he2, Finset.prod_insert h12, Finset.prod_insert h02,
      Finset.prod_insert h01, Finset.prod_singleton, Q, p, pU]
    norm_num
  have hgrad_ne : gradMatrix p Q 0 0 ≠ 0 := by
    have ht0 : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
    simp only [gradMatrix_apply, gradEntry_apply, he0, Finset.sum_insert h12, Finset.sum_singleton,
      he1, he2, ht0, Finset.prod_insert h12, Finset.prod_insert h02, Finset.prod_insert h01,
      Finset.prod_singleton, Q, p, pU]
    norm_num
  refine ⟨pU, Q, 1, hp_int, hp_inj, zero_lt_one, hQ, hobj_pos, hgrad_ne, ?_,
    isUnitBoxMatrix_pgdStep p 1 Q, gradEntryFast_eq_gradEntry p Q 0 0,
    stochasticReinitExpectation_eq_closedFormObj p hQ⟩
  simpa [gradMatrix_apply] using hasDerivAt_closedFormObj_single p Q 0 0

end DiscrepancyAndWitnesses

end Papers.arxiv_2201_12325

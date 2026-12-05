module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Empirical Objectives, Binary Diagonal Masks, and Local Synthetic Sequences

This module formalizes the empirical non-convex optimization objective, binary diagonal
over-writing and partial-read matrices, $S$-weighted diagonal quadratic forms, and the single-worker
local synthetic write/read sequences of Mohamad, Alamri, and Bouchachia (`arXiv:2210.02882v1`,
Sections 1 and 3.2).

## Main declarations

- `Papers.arxiv_2210_02882.empiricalObj`: empirical average loss
  $f(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$.
- `Papers.arxiv_2210_02882.meanGradNormSq`: mean squared stochastic gradient norm
  $q(x) = \frac{1}{n} \sum_{i=1}^n \|\nabla f_i(x)\|^2$.
- `Papers.arxiv_2210_02882.IsBinaryDiag`: binary $\{0,1\}$ diagonal matrices representing
  per-coordinate lock-free over-writing ($S$) and partial shared-memory reads ($P$).
- `Papers.arxiv_2210_02882.diagQuadForm`: diagonal quadratic form $\sum_k S_{k,k} x_k^2$.
- `Papers.arxiv_2210_02882.localWriteFieldSeq`, `Papers.arxiv_2210_02882.localReadFieldSeq`,
  `Papers.arxiv_2210_02882.localWriteSeq`, `Papers.arxiv_2210_02882.localReadSeq`:
  local synthetic write and shared-memory read sequences on a multi-core worker for general
  vector-field updates and component gradients.

## Source correspondence

- `DPSGD_main.tex`, Eq. `\label{intro_1}` (lines 125–131): `empiricalObj`, `gradient_empiricalObj`.
- `DPSGD_main.tex`, line 310 and Section 6, line 607: `meanGradNormSq`,
  `empirical_grad_variance_eq`, `empirical_grad_variance_le_sq`.
- `DPSGD_main.tex`, Table `\label{tab001sym}` and Eqs. `\label{equ_ne_1}`,
  `\label{equ_2_2}` (lines 198, 250–276): `IsBinaryDiag`, `localWriteFieldSeq`,
  `localReadFieldSeq`, `localWriteSeq`, `localReadSeq`.
- `DPSGD_main.tex`, Eq. `\label{proof_3}` (lines 632–635): `neg_inner_posDefDiag_le`.

## Formalization Notes

- In `DPSGD_main.tex`, line 269 (Eq. `\label{equ_ne_3}`), the informal single-worker display omits
  the step-size factor $-\eta$, which is supplied immediately below in Eq. `\label{equ_2_2}`
  (line 274). Our `localReadSeq` follows Eq. `\label{equ_2_2}`.
- In `DPSGD_main.tex`, line 310, the inline variance formula writes $V^2 - \|\nabla f(x)\|$
  without the exponent $2$; `empirical_grad_variance_eq` records the exact identity
  $\frac{1}{n}\sum_i \|\nabla f_i(x) - \nabla f(x)\|^2 = q(x) - \|\nabla f(x)\|^2 \le V^2$.
- In `DPSGD_main.tex`, line 634 (Eq. `\label{proof_3}`), pulling $\alpha$ out of the negative
  term $-\|a - g\|_S^2$ is invalid for anisotropic $S \succ 0$ (see
  `README.md#formalization-notes`);
  `neg_inner_posDefDiag_le` proves the sharp bound using $\alpha \le S_{k,k} \le 1$.
-/

public section

namespace Papers.arxiv_2210_02882

open Matrix
open scoped RealInnerProductSpace

/-! ### Empirical objective and mean squared gradient norm -/

section EmpiricalObjective

variable {d n : ℕ}

/-- Empirical average objective $f(x) = \frac{1}{n}\sum_{i=0}^{n-1} f_i(x)$ on $\mathbb{R}^d$. -/
noncomputable def empiricalObj
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, fComp i x

theorem empiricalObj_def
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalObj fComp = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, fComp i x := by
  rfl

@[simp]
theorem empiricalObj_apply
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalObj fComp x = (n : ℝ)⁻¹ * ∑ i : Fin n, fComp i x := by
  rfl

/-- Mean squared component gradient norm
$q(x) = \frac{1}{n}\sum_{i=0}^{n-1} \|\nabla f_i(x)\|^2$. -/
noncomputable def meanGradNormSq
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x‖ ^ 2

theorem meanGradNormSq_def
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    meanGradNormSq fComp = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x‖ ^ 2 := by
  rfl

@[simp]
theorem meanGradNormSq_apply
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanGradNormSq fComp x = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x‖ ^ 2 := by
  rfl

theorem meanGradNormSq_nonneg
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ meanGradNormSq fComp x := by
  rw [meanGradNormSq_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma hasFDerivAt_finset_sum
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (s : Finset (Fin n))
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fComp i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, fComp i y)
      (innerSL ℝ (∑ i ∈ s, gradient (fComp i) x)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (0 : ℝ) x
  | @insert a s has ih =>
    have ha : HasFDerivAt (fComp a) (innerSL ℝ (gradient (fComp a) x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp (hdiff a (Finset.mem_insert_self a s)).hasGradientAt
    have hs : HasFDerivAt (fun y ↦ ∑ i ∈ s, fComp i y)
        (innerSL ℝ (∑ i ∈ s, gradient (fComp i) x)) x :=
      ih fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)
    have hadd : HasFDerivAt (fun y ↦ fComp a y + ∑ i ∈ s, fComp i y)
        (innerSL ℝ (gradient (fComp a) x) + innerSL ℝ (∑ i ∈ s, gradient (fComp i) x)) x :=
      ha.fun_add hs
    simp_rw [Finset.sum_insert has]
    rw [map_add]
    exact hadd

/-- The gradient of the empirical objective equals the average of the component gradients. -/
theorem gradient_empiricalObj
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fComp i) x) :
    gradient (empiricalObj fComp) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, fComp i y)
      (innerSL ℝ (∑ i : Fin n, gradient (fComp i) x)) x :=
    hasFDerivAt_finset_sum Finset.univ fun i _ ↦ hdiff i
  have hsmul : HasFDerivAt (empiricalObj fComp)
      (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x)) x := by
    rw [empiricalObj_def, map_smul]
    exact hsum.const_mul (n : ℝ)⁻¹
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsmul).gradient

/-- Exact bias-variance decomposition of the uniform empirical gradient variance:
$\frac{1}{n}\sum_i \|\nabla f_i(x) - \nabla f(x)\|^2 = q(x) - \|\nabla f(x)\|^2$. -/
theorem empirical_grad_variance_eq
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin d))
    (hunb : gradient f x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x - gradient f x‖ ^ 2 =
      meanGradNormSq fComp x - ‖gradient f x‖ ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_eq : ∑ i : Fin n, gradient (fComp i) x = (n : ℝ) • gradient f x := by
    rw [hunb, smul_smul, mul_inv_cancel₀ hnR, one_smul]
  have hexp : ∀ i : Fin n,
      ‖gradient (fComp i) x - gradient f x‖ ^ 2 =
        ‖gradient (fComp i) x‖ ^ 2 - 2 * ⟪gradient (fComp i) x, gradient f x⟫ +
          ‖gradient f x‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, hsum_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [meanGradNormSq_apply]
  field_simp [hnR]
  ring

/-- Uniform gradient bound $\|\nabla f_i(x)\| \le V$ implies variance bound $\le V^2$. -/
theorem empirical_grad_variance_le_sq
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : ℝ}
    (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin d))
    (hunb : gradient f x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x)
    (hV : ∀ i : Fin n, ‖gradient (fComp i) x‖ ≤ V)
    (hV0 : 0 ≤ V) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x - gradient f x‖ ^ 2 ≤ V ^ 2 := by
  rw [empirical_grad_variance_eq hn x hunb]
  have hq : meanGradNormSq fComp x ≤ V ^ 2 := by
    rw [meanGradNormSq_apply]
    have hle : ∑ i : Fin n, ‖gradient (fComp i) x‖ ^ 2 ≤ ∑ _i : Fin n, V ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        sq_le_sq' (by linarith [norm_nonneg (gradient (fComp i) x)]) (hV i)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fComp i) x‖ ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, V ^ 2 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnR.le)
      _ = V ^ 2 := by
        simp [Finset.sum_const, hnR.ne']
  linarith [sq_nonneg ‖gradient f x‖]

end EmpiricalObjective

/-! ### Binary diagonal matrices and positive-definite diagonal inner-product bounds -/

section BinaryDiag

variable {d : ℕ}

/-- A matrix $A \in \mathbb{R}^{d \times d}$ is binary diagonal if it is diagonal and each
diagonal entry lies in $\{0, 1\}$. -/
def IsBinaryDiag (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A.IsDiag ∧ ∀ k : Fin d, A k k = 0 ∨ A k k = 1

theorem isBinaryDiag_def (A : Matrix (Fin d) (Fin d) ℝ) :
    IsBinaryDiag A = (A.IsDiag ∧ ∀ k : Fin d, A k k = 0 ∨ A k k = 1) := by
  rfl

@[simp]
theorem isBinaryDiag_iff {A : Matrix (Fin d) (Fin d) ℝ} :
    IsBinaryDiag A ↔ A.IsDiag ∧ ∀ k : Fin d, A k k = 0 ∨ A k k = 1 := by
  rfl

theorem isBinaryDiag_one : IsBinaryDiag (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨isDiag_one, fun k ↦ Or.inr (one_apply_eq k)⟩

theorem isBinaryDiag_zero : IsBinaryDiag (0 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨isDiag_zero, fun _ ↦ Or.inl rfl⟩

theorem IsBinaryDiag.entry_nonneg {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsBinaryDiag A) (k l : Fin d) : 0 ≤ A k l := by
  by_cases hkl : k = l
  · subst hkl
    rcases hA.2 k with h0 | h1 <;> linarith
  · rw [hA.1 hkl]

theorem IsBinaryDiag.diag_le_one {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsBinaryDiag A) (k : Fin d) : A k k ≤ 1 := by
  rcases hA.2 k with h0 | h1 <;> linarith

theorem IsBinaryDiag.diag_sq_eq {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsBinaryDiag A) (k : Fin d) : (A k k) ^ 2 = A k k := by
  rcases hA.2 k with h0 | h1
  · simp [h0]
  · simp [h1]

theorem toEuclideanLin_apply_of_isDiag {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsDiag) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (Matrix.toEuclideanLin A x).ofLp k = A k k * x.ofLp k := by
  change (A *ᵥ x.ofLp) k = A k k * x.ofLp k
  rw [mulVec, dotProduct, Finset.sum_eq_single k]
  · intro j _ hjk
    rw [hA (Ne.symm hjk), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Applying a binary diagonal matrix on $\mathbb{R}^d$ never increases the Euclidean norm. -/
theorem IsBinaryDiag.norm_toEuclideanLin_le {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsBinaryDiag A) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [toEuclideanLin_apply_of_isDiag hA.1, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, mul_pow, hA.diag_sq_eq]
    rcases hA.2 k with h0 | h1
    · simp [h0, sq_nonneg]
    · simp [h1]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

/-- Squared $S$-weighted seminorm $\langle x, S x\rangle = \sum_k S_{k,k} x_k^2$
for diagonal $S$. -/
def diagQuadForm (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, S k k * (x.ofLp k) ^ 2

theorem diagQuadForm_def (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagQuadForm S x = ∑ k : Fin d, S k k * (x.ofLp k) ^ 2 := by
  rfl

@[simp]
theorem diagQuadForm_apply (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagQuadForm S x = ∑ k : Fin d, S k k * (x.ofLp k) ^ 2 := by
  rfl

theorem diagQuadForm_nonneg {S : Matrix (Fin d) (Fin d) ℝ}
    (hS0 : ∀ k : Fin d, 0 ≤ S k k) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagQuadForm S x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hS0 k) (sq_nonneg _)

theorem norm_toEuclideanLin_sq_le_diagQuadForm {S : Matrix (Fin d) (Fin d) ℝ}
    (hSd : S.IsDiag) (hS0 : ∀ k : Fin d, 0 ≤ S k k) (hS1 : ∀ k : Fin d, S k k ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin S x‖ ^ 2 ≤ diagQuadForm S x := by
  rw [EuclideanSpace.norm_sq_eq, diagQuadForm_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [toEuclideanLin_apply_of_isDiag hSd, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsk : (S k k) ^ 2 ≤ S k k := by
    nlinarith [hS0 k, hS1 k]
  exact mul_le_mul_of_nonneg_right hsk (sq_nonneg _)

theorem mul_norm_sq_le_diagQuadForm {S : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hSα : ∀ k : Fin d, α ≤ S k k) (x : EuclideanSpace ℝ (Fin d)) :
    α * ‖x‖ ^ 2 ≤ diagQuadForm S x := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, diagQuadForm_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hSα k) (sq_nonneg _)

/-- Sharp polarization bound for diagonal $S$ with $\alpha \le S_{k,k} \le 1$:
$-\langle a, S g\rangle \le -\frac{\alpha}{2}\|a\|^2 - \frac{1}{2}\langle g, S g\rangle +
\frac{1}{2}\|a - g\|^2$. -/
theorem neg_inner_posDefDiag_le {S : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hSd : S.IsDiag) (hSα : ∀ k : Fin d, α ≤ S k k) (hS1 : ∀ k : Fin d, S k k ≤ 1)
    (a g : EuclideanSpace ℝ (Fin d)) :
    -⟪a, Matrix.toEuclideanLin S g⟫ ≤
      -(α / 2) * ‖a‖ ^ 2 - (1 / 2) * diagQuadForm S g + (1 / 2) * ‖a - g‖ ^ 2 := by
  have hinner : ⟪a, Matrix.toEuclideanLin S g⟫ =
      ∑ k : Fin d, S k k * (a.ofLp k * g.ofLp k) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toEuclideanLin_apply_of_isDiag hSd]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, diagQuadForm_apply]
  have hcoord : ∀ k : Fin d,
      -(S k k * (a.ofLp k * g.ofLp k)) ≤
        -(α / 2) * ‖a.ofLp k‖ ^ 2 - (1 / 2) * (S k k * (g.ofLp k) ^ 2) +
          (1 / 2) * ‖(a - g).ofLp k‖ ^ 2 := fun k ↦ by
    have hsub : (a - g).ofLp k = a.ofLp k - g.ofLp k := rfl
    rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hpol : -2 * (S k k * (a.ofLp k * g.ofLp k)) =
        -(S k k * (a.ofLp k) ^ 2) - S k k * (g.ofLp k) ^ 2 +
          S k k * (a.ofLp k - g.ofLp k) ^ 2 := by ring
    have ha_le : α * (a.ofLp k) ^ 2 ≤ S k k * (a.ofLp k) ^ 2 :=
      mul_le_mul_of_nonneg_right (hSα k) (sq_nonneg _)
    have hdiff_le : S k k * (a.ofLp k - g.ofLp k) ^ 2 ≤ (a.ofLp k - g.ofLp k) ^ 2 := by
      nlinarith [hS1 k, sq_nonneg (a.ofLp k - g.ofLp k)]
    linarith
  calc
    -(∑ k : Fin d, S k k * (a.ofLp k * g.ofLp k))
        = ∑ k : Fin d, -(S k k * (a.ofLp k * g.ofLp k)) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ k : Fin d, (-(α / 2) * ‖a.ofLp k‖ ^ 2 - (1 / 2) * (S k k * (g.ofLp k) ^ 2) +
          (1 / 2) * ‖(a - g).ofLp k‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = -(α / 2) * ∑ k : Fin d, ‖a.ofLp k‖ ^ 2 -
          (1 / 2) * ∑ k : Fin d, S k k * (g.ofLp k) ^ 2 +
          (1 / 2) * ∑ k : Fin d, ‖(a - g).ofLp k‖ ^ 2 := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end BinaryDiag

/-! ### Single-worker local synthetic write and read sequences -/

section LocalSyntheticProcess

variable {d n : ℕ}

private noncomputable def localFieldStage
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin d))
  | 0 => (fun _ ↦ u₀, fun _ ↦ u₀)
  | b + 1 =>
    let prev := localFieldStage gradField η a P S idx u₀ b
    let ab := min (a b) b
    let uh := prev.1 ab -
      η • ∑ j ∈ Finset.Ico ab b,
        Matrix.toEuclideanLin (P b (j - ab)) (gradField (idx j) (prev.2 j))
    let unext := prev.1 b -
      η • Matrix.toEuclideanLin (S b) (gradField (idx b) uh)
    (Function.update prev.1 (b + 1) unext, Function.update prev.2 b uh)

private lemma localFieldStage_fst_stable
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {k b : ℕ}, k ≤ b →
      (localFieldStage gradField η a P S idx u₀ b).1 k =
        (localFieldStage gradField η a P S idx u₀ k).1 k := by
  intro k b hkb
  induction b with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkb
    rfl
  | succ b ih =>
    rcases Nat.of_le_succ hkb with hle | rfl
    · have hstep : (localFieldStage gradField η a P S idx u₀ (b + 1)).1 k =
          (localFieldStage gradField η a P S idx u₀ b).1 k := by
        dsimp only [localFieldStage]
        exact Function.update_of_ne (by omega) _ _
      rw [hstep, ih hle]
    · rfl

private lemma localFieldStage_snd_stable
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {j b : ℕ}, j < b →
      (localFieldStage gradField η a P S idx u₀ b).2 j =
        (localFieldStage gradField η a P S idx u₀ (j + 1)).2 j := by
  intro j b hjb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjb with hlt | rfl
    · have hstep : (localFieldStage gradField η a P S idx u₀ (b + 1)).2 j =
          (localFieldStage gradField η a P S idx u₀ b).2 j := by
        dsimp only [localFieldStage]
        exact Function.update_of_ne (by omega) _ _
      rw [hstep, ih hlt]
    · rfl

/-- Local synthetic write sequence $u_b$ of a multi-core worker driven by an update vector
field `gradField`. -/
noncomputable def localWriteFieldSeq
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (localFieldStage gradField η a P S idx u₀ b).1 b

/-- Local synthetic shared-memory read sequence $\hat u_b$ driven by an update vector field
`gradField`. -/
noncomputable def localReadFieldSeq
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (localFieldStage gradField η a P S idx u₀ (b + 1)).2 b

@[simp]
theorem localWriteFieldSeq_zero
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    localWriteFieldSeq gradField η a P S idx u₀ 0 = u₀ := by
  rfl

@[simp]
theorem localReadFieldSeq_zero
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    localReadFieldSeq gradField η a P S idx u₀ 0 = u₀ := by
  simp [localReadFieldSeq, localFieldStage]

/-- Iterative local synthetic write equation for general update vector fields. -/
theorem localWriteFieldSeq_succ
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localWriteFieldSeq gradField η a P S idx u₀ (b + 1) =
      localWriteFieldSeq gradField η a P S idx u₀ b -
        η • Matrix.toEuclideanLin (S b)
          (gradField (idx b) (localReadFieldSeq gradField η a P S idx u₀ b)) := by
  simp [localWriteFieldSeq, localReadFieldSeq, localFieldStage]

/-- Closed-form sum for the local synthetic write sequence with general update vector fields. -/
theorem localWriteFieldSeq_eq_sub_sum
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localWriteFieldSeq gradField η a P S idx u₀ b =
      u₀ - ∑ j ∈ Finset.range b,
        η • Matrix.toEuclideanLin (S j)
          (gradField (idx j) (localReadFieldSeq gradField η a P S idx u₀ j)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [localWriteFieldSeq_succ, ih, Finset.sum_range_succ, sub_sub]

/-- Local shared-memory read equation for general update vector fields. -/
theorem localReadFieldSeq_eq
    (gradField : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) {a : ℕ → ℕ}
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) {b : ℕ} (hab : a b ≤ b) :
    localReadFieldSeq gradField η a P S idx u₀ b =
      localWriteFieldSeq gradField η a P S idx u₀ (a b) -
        η • ∑ j ∈ Finset.Ico (a b) b,
          Matrix.toEuclideanLin (P b (j - a b))
            (gradField (idx j) (localReadFieldSeq gradField η a P S idx u₀ j)) := by
  have hunf : localReadFieldSeq gradField η a P S idx u₀ b =
      (localFieldStage gradField η a P S idx u₀ b).1 (min (a b) b) -
        η • ∑ j ∈ Finset.Ico (min (a b) b) b,
          Matrix.toEuclideanLin (P b (j - min (a b) b))
            (gradField (idx j) ((localFieldStage gradField η a P S idx u₀ b).2 j)) := by
    dsimp only [localReadFieldSeq, localFieldStage]
    rw [Function.update_self]
  rw [hunf, Nat.min_eq_left hab, localFieldStage_fst_stable gradField η a P S idx u₀ hab]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjb : j < b := (Finset.mem_Ico.mp hj).2
  rw [localFieldStage_snd_stable gradField η a P S idx u₀ hjb]
  rfl

private lemma localFieldStage_congr
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localFieldStage gradField₁ η a P S idx u₀ b =
      localFieldStage gradField₂ η a P S idx u₀ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp only [localFieldStage]
    rw [ih]
    simp only [h]

theorem localWriteFieldSeq_congr
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localWriteFieldSeq gradField₁ η a P S idx u₀ b =
      localWriteFieldSeq gradField₂ η a P S idx u₀ b := by
  dsimp only [localWriteFieldSeq]
  rw [localFieldStage_congr h]

theorem localReadFieldSeq_congr
    {gradField₁ gradField₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i x, gradField₁ i x = gradField₂ i x)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localReadFieldSeq gradField₁ η a P S idx u₀ b =
      localReadFieldSeq gradField₂ η a P S idx u₀ b := by
  dsimp only [localReadFieldSeq]
  rw [localFieldStage_congr h]

/-- Local synthetic write sequence $u_b$ of a multi-core worker (`DPSGD_main.tex`, Eqs. 1–2). -/
noncomputable def localWriteSeq
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) : EuclideanSpace ℝ (Fin d) :=
  localWriteFieldSeq (fun i ↦ gradient (fComp i)) η a P S idx u₀ b

/-- Local synthetic shared-memory read sequence $\hat u_b$ (`DPSGD_main.tex`, Eq. 5). -/
noncomputable def localReadSeq
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) : EuclideanSpace ℝ (Fin d) :=
  localReadFieldSeq (fun i ↦ gradient (fComp i)) η a P S idx u₀ b

theorem localWriteSeq_eq_localWriteFieldSeq
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localWriteSeq fComp η a P S idx u₀ b =
      localWriteFieldSeq (fun i ↦ gradient (fComp i)) η a P S idx u₀ b := by
  rfl

theorem localReadSeq_eq_localReadFieldSeq
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localReadSeq fComp η a P S idx u₀ b =
      localReadFieldSeq (fun i ↦ gradient (fComp i)) η a P S idx u₀ b := by
  rfl

@[simp]
theorem localWriteSeq_zero
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    localWriteSeq fComp η a P S idx u₀ 0 = u₀ := by
  rfl

@[simp]
theorem localReadSeq_zero
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    localReadSeq fComp η a P S idx u₀ 0 = u₀ :=
  localReadFieldSeq_zero (fun i ↦ gradient (fComp i)) η a P S idx u₀

/-- Iterative local synthetic write equation (`DPSGD_main.tex`, Eq. `\label{equ_ne_2}`). -/
theorem localWriteSeq_succ
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localWriteSeq fComp η a P S idx u₀ (b + 1) =
      localWriteSeq fComp η a P S idx u₀ b -
        η • Matrix.toEuclideanLin (S b)
          (gradient (fComp (idx b)) (localReadSeq fComp η a P S idx u₀ b)) :=
  localWriteFieldSeq_succ (fun i ↦ gradient (fComp i)) η a P S idx u₀ b

/-- Closed-form sum for the local synthetic write sequence
(`DPSGD_main.tex`, Eq. `\label{equ_ne_1}`). -/
theorem localWriteSeq_eq_sub_sum
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (a : ℕ → ℕ)
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    localWriteSeq fComp η a P S idx u₀ b =
      u₀ - ∑ j ∈ Finset.range b,
        η • Matrix.toEuclideanLin (S j)
          (gradient (fComp (idx j)) (localReadSeq fComp η a P S idx u₀ j)) :=
  localWriteFieldSeq_eq_sub_sum (fun i ↦ gradient (fComp i)) η a P S idx u₀ b

/-- Local shared-memory read equation (`DPSGD_main.tex`, Eq. `\label{equ_2_2}`). -/
theorem localReadSeq_eq
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) {a : ℕ → ℕ}
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) {b : ℕ} (hab : a b ≤ b) :
    localReadSeq fComp η a P S idx u₀ b =
      localWriteSeq fComp η a P S idx u₀ (a b) -
        η • ∑ j ∈ Finset.Ico (a b) b,
          Matrix.toEuclideanLin (P b (j - a b))
            (gradient (fComp (idx j)) (localReadSeq fComp η a P S idx u₀ j)) :=
  localReadFieldSeq_eq (fun i ↦ gradient (fComp i)) η P S idx u₀ hab

end LocalSyntheticProcess

end Papers.arxiv_2210_02882

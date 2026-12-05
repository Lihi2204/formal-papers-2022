module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.MatrixCalculus
public import Mathlib.LinearAlgebra.Matrix.Diagonal

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrix Polynomials and Composition Derivative Identities

This module formalizes under standard Lean axioms the multi-index combinatorics, first- and
second-order directional derivatives of matrix powers and finite matrix polynomials, explicit
gradient and three-sum Hessian formulas for compositions of scalar functions with matrix
polynomials, and the algebraic trace-adjoint derivation of the second-order chain rule identity on
both $\mathbb{R}^{n \times n}$ and the symmetric matrix subspace $\mathcal{S}^{n \times n}$.

## Main declarations

- `Papers.arxiv_2209_01229.powDerivIdx1`, `Papers.arxiv_2209_01229.powDerivIdx2Sq`,
  `Papers.arxiv_2209_01229.powDerivIdx2Mix`, `Papers.arxiv_2209_01229.powHessIdx3`:
  addition-indexed multi-index `Finset`s avoiding truncated natural-number subtraction, together
  with `@[simp, grind =]` membership characterizations (`mem_powDerivIdx1`, `mem_powDerivIdx2Sq`,
  `mem_powDerivIdx2Mix`, `mem_powHessIdx3`).
- `Papers.arxiv_2209_01229.matDirDeriv_pow`, `Papers.arxiv_2209_01229.vecDirDeriv2_pow`,
  `Papers.arxiv_2209_01229.symmMatPow`, `Papers.arxiv_2209_01229.matDirDeriv_symmMatPow`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_symmMatPow`: first- and second-order directional
  derivatives of matrix powers $X \mapsto X^m$ on $\mathbb{R}^{n \times n}$ and
  $\mathcal{S}^{n \times n}$, plus explicit $m = 1, 2, 3$ base cases (`matDirDeriv_pow_one`,
  `vecDirDeriv2_pow_one`, `matDirDeriv_pow_two`, `vecDirDeriv2_pow_two`, `matDirDeriv_pow_three`,
  `vecDirDeriv2_pow_three`).
- `Papers.arxiv_2209_01229.matPoly`, `Papers.arxiv_2209_01229.contDiff_matPoly`,
  `Papers.arxiv_2209_01229.matDirDeriv_matPoly`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_matPoly`, `Papers.arxiv_2209_01229.symmMatPoly`,
  `Papers.arxiv_2209_01229.contDiff_symmMatPoly`,
  `Papers.arxiv_2209_01229.coe_matDirDeriv_symmMatPoly`,
  `Papers.arxiv_2209_01229.coe_vecDirDeriv2_symmMatPoly`,
  `Papers.arxiv_2209_01229.matPoly_orthogonal_diagonal`: finite matrix polynomials
  $G(X) = \sum_{i=0}^{d} a_i X^i$, smoothness, directional derivatives, and orthogonal spectral
  diagonalization compatibility.
- `Papers.arxiv_2209_01229.ambientMatGrad_comp_matPoly`,
  `Papers.arxiv_2209_01229.matGrad_comp_symmMatPoly`,
  `Papers.arxiv_2209_01229.ambientMatHessian_comp_matPoly`,
  `Papers.arxiv_2209_01229.matHessian_comp_symmMatPoly`: gradient and three-sum Hessian formulas
  for $F \circ G$ when $G$ is a finite matrix polynomial.
- `Papers.arxiv_2209_01229.inner_ambientMatHessian_comp_matPoly_eq`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_comp_matPoly`,
  `Papers.arxiv_2209_01229.inner_matHessian_comp_symmMatPoly_eq`,
  `Papers.arxiv_2209_01229.matDirDeriv2_comp_symmMatPoly`: algebraic trace-adjoint proof of the
  second-order chain rule identity for compositions with finite matrix polynomials.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):

- Appendix B (`\label{sec:Appendix_C}`, `\eqref{eqn:mat_poly}`, lines 939–950): `matPoly`,
  `symmMatPoly`, `matPoly_diagonal`, `matPoly_orthogonal_conj`, `matPoly_orthogonal_diagonal`.
- Appendix B Lemma 9 (`\label{lem:1}`, `\eqref{eqn:lem3_eq1}`, `\eqref{eqn:lem3_eq2}`, base cases
  lines 968–970): `powDerivIdx1`, `powDerivIdx2Sq`, `powDerivIdx2Mix`, `matDirDeriv_pow`,
  `vecDirDeriv2_pow`, `matDirDeriv_pow_one`, `vecDirDeriv2_pow_one`, `matDirDeriv_pow_two`,
  `vecDirDeriv2_pow_two`, `matDirDeriv_pow_three`, `vecDirDeriv2_pow_three`, `symmMatPow`,
  `matDirDeriv_symmMatPow`, `vecDirDeriv2_symmMatPow`.
- Appendix B Corollary 10 (`\label{thm:cor1}`, lines 1004–1012): `matDirDeriv_matPoly`,
  `vecDirDeriv2_matPoly`, `coe_matDirDeriv_symmMatPoly`, `matDirDeriv_symmMatPoly`,
  `coe_vecDirDeriv2_symmMatPoly`, `vecDirDeriv2_symmMatPoly`.
- Appendix B Lemma 11 (`\label{lem:grad}`, lines 1015–1029): `ambientMatGrad_comp_matPoly`,
  `matGrad_comp_symmMatPoly`, `ambientMatGrad_comp_matPoly_two`, `matGrad_comp_symmMatPoly_two`.
- Appendix B Lemma 12 (`\label{lem:hess}`, `\eqref{eqn:hess_fcircg_1}`, lines 1031–1061):
  `powHessIdx3`, `ambientMatHessian_comp_matPoly`, `matHessian_comp_symmMatPoly`,
  `ambientMatHessian_comp_matPoly_two`, `matHessian_comp_symmMatPoly_two`.
- Appendix B algebraic proof of Theorem 8 (`\label{thm:CR_a}`, `\eqref{eqn:main_eq}`,
  `\eqref{eqn:rhs_term1}`, `\eqref{eqn:2ndRHSinterm}`, `\eqref{eqn:term2_RHS_final}`,
  lines 1065–1105): `inner_ambientMatHessian_comp_matPoly_eq`, `vecDirDeriv2_comp_matPoly`,
  `inner_matHessian_comp_symmMatPoly_eq`, `matDirDeriv2_comp_symmMatPoly`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Papers.arxiv_2209_01229

/-! ### Multi-Index Finsets Without Truncated Subtraction -/

/-- Multi-index pairs $(\ell_1, \ell_2) \in \mathbb{N}^2$ satisfying $\ell_1 + \ell_2 + 1 = m$. -/
def powDerivIdx1 (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 + 1 = m)

/-- Unfolding identity for `powDerivIdx1`. -/
theorem powDerivIdx1_def (m : ℕ) :
    powDerivIdx1 m = (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 + 1 = m) := rfl

/-- Membership characterization for `powDerivIdx1`. -/
@[simp, grind =]
theorem mem_powDerivIdx1 {m : ℕ} {p : ℕ × ℕ} : p ∈ powDerivIdx1 m ↔ p.1 + p.2 + 1 = m := by
  simp only [powDerivIdx1_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- At $m = 0$, `powDerivIdx1 0` is empty. -/
@[simp, grind =]
theorem powDerivIdx1_zero : powDerivIdx1 0 = ∅ := by ext p; simp

/-- At $m = 1$, `powDerivIdx1 1 = {(0, 0)}`. -/
theorem powDerivIdx1_one : powDerivIdx1 1 = {(0, 0)} := by
  ext ⟨a, b⟩; simp only [mem_powDerivIdx1, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- At $m = 2$, `powDerivIdx1 2 = {(0, 1), (1, 0)}`. -/
theorem powDerivIdx1_two : powDerivIdx1 2 = {(0, 1), (1, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_powDerivIdx1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- At $m = 3$, `powDerivIdx1 3 = {(0, 2), (1, 1), (2, 0)}`. -/
theorem powDerivIdx1_three : powDerivIdx1 3 = {(0, 2), (1, 1), (2, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_powDerivIdx1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Multi-index pairs $(\ell_1, \ell_2) \in \mathbb{N}^2$ satisfying $\ell_1 + \ell_2 + 2 = m$. -/
def powDerivIdx2Sq (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 + 2 = m)

/-- Unfolding identity for `powDerivIdx2Sq`. -/
theorem powDerivIdx2Sq_def (m : ℕ) :
    powDerivIdx2Sq m = (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 + 2 = m) := rfl

/-- Membership characterization for `powDerivIdx2Sq`. -/
@[simp, grind =]
theorem mem_powDerivIdx2Sq {m : ℕ} {p : ℕ × ℕ} : p ∈ powDerivIdx2Sq m ↔ p.1 + p.2 + 2 = m := by
  simp only [powDerivIdx2Sq_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- At $m = 0$, `powDerivIdx2Sq 0` is empty. -/
@[simp, grind =]
theorem powDerivIdx2Sq_zero : powDerivIdx2Sq 0 = ∅ := by ext p; simp

/-- At $m = 1$, `powDerivIdx2Sq 1` is empty. -/
@[simp, grind =]
theorem powDerivIdx2Sq_one : powDerivIdx2Sq 1 = ∅ := by ext p; simp

/-- At $m = 2$, `powDerivIdx2Sq 2 = {(0, 0)}`. -/
theorem powDerivIdx2Sq_two : powDerivIdx2Sq 2 = {(0, 0)} := by
  ext ⟨a, b⟩; simp only [mem_powDerivIdx2Sq, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- At $m = 3$, `powDerivIdx2Sq 3 = {(0, 1), (1, 0)}`. -/
theorem powDerivIdx2Sq_three : powDerivIdx2Sq 3 = {(0, 1), (1, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_powDerivIdx2Sq, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Multi-index triples $(\ell_1, \ell_2, \ell_3)$ satisfying
$\ell_1 + \ell_2 + \ell_3 + 3 = m$. -/
def powDerivIdx2Mix (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 + 3 = m)

/-- Unfolding identity for `powDerivIdx2Mix`. -/
theorem powDerivIdx2Mix_def (m : ℕ) :
    powDerivIdx2Mix m = (Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 + 3 = m) := rfl

/-- Membership characterization for `powDerivIdx2Mix`. -/
@[simp, grind =]
theorem mem_powDerivIdx2Mix {m : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ powDerivIdx2Mix m ↔ t.1 + t.2.1 + t.2.2 + 3 = m := by
  simp only [powDerivIdx2Mix_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- At $m = 0$, `powDerivIdx2Mix 0` is empty. -/
@[simp, grind =]
theorem powDerivIdx2Mix_zero : powDerivIdx2Mix 0 = ∅ := by ext t; simp

/-- At $m = 1$, `powDerivIdx2Mix 1` is empty. -/
@[simp, grind =]
theorem powDerivIdx2Mix_one : powDerivIdx2Mix 1 = ∅ := by ext t; simp

/-- At $m = 2$, `powDerivIdx2Mix 2` is empty. -/
@[simp, grind =]
theorem powDerivIdx2Mix_two : powDerivIdx2Mix 2 = ∅ := by ext t; simp

/-- At $m = 3$, `powDerivIdx2Mix 3 = {(0, 0, 0)}`. -/
theorem powDerivIdx2Mix_three : powDerivIdx2Mix 3 = {(0, 0, 0)} := by
  ext ⟨a, b, c⟩; simp only [mem_powDerivIdx2Mix, Finset.mem_singleton, Prod.mk.injEq]; omega

/-- Multi-index triples $(\ell_1, \ell_2, \ell_3)$ satisfying
$\ell_1 + \ell_2 + \ell_3 + 2 = m$. -/
def powHessIdx3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 + 2 = m)

/-- Unfolding identity for `powHessIdx3`. -/
theorem powHessIdx3_def (m : ℕ) :
    powHessIdx3 m = (Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 + 2 = m) := rfl

/-- Membership characterization for `powHessIdx3`. -/
@[simp, grind =]
theorem mem_powHessIdx3 {m : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ powHessIdx3 m ↔ t.1 + t.2.1 + t.2.2 + 2 = m := by
  simp only [powHessIdx3_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- At $m = 0$, `powHessIdx3 0` is empty. -/
@[simp, grind =]
theorem powHessIdx3_zero : powHessIdx3 0 = ∅ := by ext t; simp

/-- At $m = 1$, `powHessIdx3 1` is empty. -/
@[simp, grind =]
theorem powHessIdx3_one : powHessIdx3 1 = ∅ := by ext t; simp

/-- At $m = 2$, `powHessIdx3 2 = {(0, 0, 0)}`. -/
theorem powHessIdx3_two : powHessIdx3 2 = {(0, 0, 0)} := by
  ext ⟨a, b, c⟩; simp only [mem_powHessIdx3, Finset.mem_singleton, Prod.mk.injEq]; omega

private theorem sum_powDerivIdx1_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ powDerivIdx1 (m + 1), f p = f (0, m) + ∑ p ∈ powDerivIdx1 m, f (p.1 + 1, p.2) := by
  rw [← Finset.add_sum_erase _ _ (by simp : (0, m) ∈ powDerivIdx1 (m + 1))]; congr 1
  refine Finset.sum_nbij' (fun p ↦ (p.1 - 1, p.2)) (fun q ↦ (q.1 + 1, q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx1] at hp ⊢
    omega
  · rintro ⟨a, b⟩ hq; simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx1] at hq ⊢
    omega
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx1] at hp
    have ha : a - 1 + 1 = a := by omega
    simp [ha]
  · intro _ _; simp
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx1] at hp
    have ha : a - 1 + 1 = a := by omega
    simp [ha]

private theorem sum_powDerivIdx2Sq_succ_succ {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : ℕ × ℕ → M) :
    ∑ p ∈ powDerivIdx2Sq (r + 2), f p =
      f (0, r) + ∑ p ∈ powDerivIdx2Sq (r + 1), f (p.1 + 1, p.2) := by
  rw [← Finset.add_sum_erase _ _ (by simp : (0, r) ∈ powDerivIdx2Sq (r + 2))]; congr 1
  refine Finset.sum_nbij' (fun p ↦ (p.1 - 1, p.2)) (fun q ↦ (q.1 + 1, q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx2Sq] at hp ⊢; omega
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx2Sq] at hq ⊢; omega
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx2Sq] at hp
    have ha : a - 1 + 1 = a := by omega
    simp [ha]
  · intro _ _; simp
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, mem_powDerivIdx2Sq] at hp
    have ha : a - 1 + 1 = a := by omega
    simp [ha]

private theorem sum_powDerivIdx2Mix_succ_succ {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : ℕ × ℕ × ℕ → M) :
    ∑ t ∈ powDerivIdx2Mix (r + 2), f t =
      (∑ p ∈ powDerivIdx1 r, f (0, p.1, p.2)) +
        ∑ t ∈ powDerivIdx2Mix (r + 1), f (t.1 + 1, t.2.1, t.2.2) := by
  rw [← Finset.sum_filter_add_sum_filter_not (powDerivIdx2Mix (r + 2)) (fun t ↦ t.1 = 0)]; congr 1
  · refine Finset.sum_nbij' (fun t ↦ (t.2.1, t.2.2)) (fun p ↦ (0, p.1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, mem_powDerivIdx2Mix] at ht; rw [mem_powDerivIdx1]; omega
    · intro p hp; rw [mem_powDerivIdx1] at hp; rw [Finset.mem_filter, mem_powDerivIdx2Mix]
      exact ⟨by dsimp; omega, rfl⟩
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; rcases ht with ⟨_, rfl⟩; rfl
    · intro _ _; simp
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; rcases ht with ⟨_, rfl⟩; rfl
  · refine Finset.sum_nbij' (fun t ↦ (t.1 - 1, t.2.1, t.2.2))
        (fun s ↦ (s.1 + 1, s.2.1, s.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, mem_powDerivIdx2Mix] at ht; rw [mem_powDerivIdx2Mix]
      dsimp; omega
    · intro s hs; rw [mem_powDerivIdx2Mix] at hs; rw [Finset.mem_filter, mem_powDerivIdx2Mix]
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; dsimp at ht ⊢
      have ha : a - 1 + 1 = a := by omega
      simp [ha]
    · rintro ⟨a, b, c⟩ _; simp
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; dsimp at ht ⊢
      have ha : a - 1 + 1 = a := by omega
      rw [ha]

private theorem sum_powDerivIdx1_left_eq_powHessIdx3 {M : Type*} [AddCommMonoid M] (i : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ p ∈ powDerivIdx1 i, ∑ q ∈ powDerivIdx1 p.1, f q.1 q.2 p.2) =
      ∑ t ∈ powHessIdx3 i, f t.1 t.2.1 t.2.2 := by
  rw [← Finset.sum_sigma (powDerivIdx1 i) (fun p ↦ powDerivIdx1 p.1)
    (fun s ↦ f s.2.1 s.2.2 s.1.2)]
  refine Finset.sum_nbij' (fun s ↦ (s.2.1, s.2.2, s.1.2))
      (fun t ↦ ⟨(t.1 + t.2.1 + 1, t.2.2), (t.1, t.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_sigma, mem_powDerivIdx1, mem_powDerivIdx1] at hs
    rw [mem_powHessIdx3]; dsimp; omega
  · intro t ht; rw [mem_powHessIdx3] at ht
    rw [Finset.mem_sigma, mem_powDerivIdx1, mem_powDerivIdx1]; dsimp; omega
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hs; rw [Finset.mem_sigma, mem_powDerivIdx1, mem_powDerivIdx1] at hs
    dsimp at hs ⊢; rcases hs with ⟨_, rfl⟩; rfl
  · rintro ⟨a, b, c⟩ _; rfl
  · intro _ _; rfl

private theorem sum_powDerivIdx1_right_eq_powHessIdx3 {M : Type*} [AddCommMonoid M] (i : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ p ∈ powDerivIdx1 i, ∑ q ∈ powDerivIdx1 p.2, f p.1 q.1 q.2) =
      ∑ t ∈ powHessIdx3 i, f t.1 t.2.1 t.2.2 := by
  rw [← Finset.sum_sigma (powDerivIdx1 i) (fun p ↦ powDerivIdx1 p.2)
    (fun s ↦ f s.1.1 s.2.1 s.2.2)]
  refine Finset.sum_nbij' (fun s ↦ (s.1.1, s.2.1, s.2.2))
      (fun t ↦ ⟨(t.1, t.2.1 + t.2.2 + 1), (t.2.1, t.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_sigma, mem_powDerivIdx1, mem_powDerivIdx1] at hs
    rw [mem_powHessIdx3]; dsimp; omega
  · intro t ht; rw [mem_powHessIdx3] at ht
    rw [Finset.mem_sigma, mem_powDerivIdx1, mem_powDerivIdx1]; dsimp; omega
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hs; rw [Finset.mem_sigma, mem_powDerivIdx1, mem_powDerivIdx1] at hs
    dsimp at hs ⊢; rcases hs with ⟨_, rfl⟩; rfl
  · rintro ⟨a, b, c⟩ _; rfl
  · intro _ _; rfl

private theorem sum_powHessIdx3_eq_sq_add_mix_left {M : Type*} [AddCommMonoid M] (i : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    ∑ t ∈ powHessIdx3 i, f t.1 t.2.1 t.2.2 =
      (∑ p ∈ powDerivIdx2Sq i, f 0 p.1 p.2) +
        (∑ s ∈ powDerivIdx2Mix i, f (s.2.1 + 1) s.1 s.2.2) := by
  rw [← Finset.sum_filter_add_sum_filter_not (powHessIdx3 i) (fun t ↦ t.1 = 0)]; congr 1
  · refine Finset.sum_nbij' (fun t ↦ (t.2.1, t.2.2)) (fun p ↦ (0, p.1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, mem_powHessIdx3] at ht; rw [mem_powDerivIdx2Sq]; omega
    · intro p hp; rw [mem_powDerivIdx2Sq] at hp; rw [Finset.mem_filter, mem_powHessIdx3]
      exact ⟨by dsimp; omega, rfl⟩
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; rcases ht with ⟨_, rfl⟩; rfl
    · intro _ _; simp
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; rcases ht with ⟨_, rfl⟩; rfl
  · refine Finset.sum_nbij' (fun t ↦ (t.2.1, t.1 - 1, t.2.2))
        (fun s ↦ (s.2.1 + 1, s.1, s.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, mem_powHessIdx3] at ht; rw [mem_powDerivIdx2Mix]
      dsimp; omega
    · intro s hs; rw [mem_powDerivIdx2Mix] at hs; rw [Finset.mem_filter, mem_powHessIdx3]
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; dsimp at ht ⊢
      have ha : a - 1 + 1 = a := by omega
      simp [ha]
    · rintro ⟨a, b, c⟩ _; simp
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; dsimp at ht ⊢
      have ha : a - 1 + 1 = a := by omega
      rw [ha]

private theorem sum_powHessIdx3_eq_sq_add_mix_right {M : Type*} [AddCommMonoid M] (i : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    ∑ t ∈ powHessIdx3 i, f t.1 t.2.1 t.2.2 =
      (∑ p ∈ powDerivIdx2Sq i, f p.1 p.2 0) +
        (∑ s ∈ powDerivIdx2Mix i, f s.1 s.2.2 (s.2.1 + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (powHessIdx3 i) (fun t ↦ t.2.2 = 0)]; congr 1
  · refine Finset.sum_nbij' (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, 0)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, mem_powHessIdx3] at ht; rw [mem_powDerivIdx2Sq]; omega
    · intro p hp; rw [mem_powDerivIdx2Sq] at hp; rw [Finset.mem_filter, mem_powHessIdx3]
      exact ⟨by dsimp; omega, rfl⟩
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; rcases ht with ⟨_, rfl⟩; rfl
    · intro _ _; simp
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; rcases ht with ⟨_, rfl⟩; rfl
  · refine Finset.sum_nbij' (fun t ↦ (t.1, t.2.2 - 1, t.2.1))
        (fun s ↦ (s.1, s.2.2, s.2.1 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, mem_powHessIdx3] at ht; rw [mem_powDerivIdx2Mix]
      dsimp; omega
    · intro s hs; rw [mem_powDerivIdx2Mix] at hs; rw [Finset.mem_filter, mem_powHessIdx3]
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; dsimp at ht ⊢
      have hc : c - 1 + 1 = c := by omega
      simp [hc]
    · rintro ⟨a, b, c⟩ _; simp
    · rintro ⟨a, b, c⟩ ht; rw [Finset.mem_filter] at ht; dsimp at ht ⊢
      have hc : c - 1 + 1 = c := by omega
      rw [hc]

/-! ### Directional Derivatives of Matrix Powers -/

private theorem hasDerivAt_line_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X H : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ X + s • H) H t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const H).const_add X

private theorem hasDerivAt_comp_line_zero {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F'} {X : E} (hf : DifferentiableAt ℝ f X) (H : E) :
    HasDerivAt (fun t : ℝ ↦ f (X + t • H)) (fderiv ℝ f X H) 0 := by
  have hf0 : HasFDerivAt f (fderiv ℝ f X) (X + (0 : ℝ) • H) := by simpa using hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 (hasDerivAt_line_add X H 0)

private theorem coe_matDirDeriv_submodule {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {G : V → V} {G_amb : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hcoe : ∀ Y : V, (G Y : Matrix (Fin n) (Fin n) ℝ) = G_amb Y)
    {X : V} (hG : DifferentiableAt ℝ G X) (H : V) :
    ((matDirDeriv G X H : V) : Matrix (Fin n) (Fin n) ℝ) =
      matDirDeriv G_amb (X : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ) := by
  have hd : HasDerivAt (fun t : ℝ ↦ G (X + t • H)) (matDirDeriv G X H) 0 := by
    rw [matDirDeriv_eq_fderiv hG]; exact hasDerivAt_comp_line_zero hG H
  have hd_amb := V.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd
  have hfn : (V.subtypeL ∘ fun t : ℝ ↦ G (X + t • H)) =
      fun t : ℝ ↦ G_amb ((X : Matrix (Fin n) (Fin n) ℝ) + t • (H : Matrix (Fin n) (Fin n) ℝ)) := by
    ext t; simp [Function.comp_apply, hcoe]
  rw [hfn] at hd_amb
  exact ((matDirDeriv_def _ _ _).trans hd_amb.deriv).symm

private theorem coe_vecDirDeriv2_submodule {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {G : V → V} {G_amb : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hcoe : ∀ Y : V, (G Y : Matrix (Fin n) (Fin n) ℝ) = G_amb Y)
    (hG : ContDiff ℝ 2 G) (X H : V) :
    ((vecDirDeriv2 G X H : V) : Matrix (Fin n) (Fin n) ℝ) =
      vecDirDeriv2 G_amb (X : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ) := by
  let g : ℝ → V := fun t ↦ matDirDeriv G (X + t • H) H
  have hg_eq : g = fun t : ℝ ↦ fderiv ℝ G (X + t • H) H :=
    funext fun t ↦ matDirDeriv_eq_fderiv ((hG.differentiable (by decide)) (X + t • H)) H
  have hg_smooth : ContDiff ℝ 1 g := by
    rw [hg_eq]
    have hDG : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
    have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ X + t • H) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (hDG.comp hlin).clm_apply contDiff_const
  have hd : HasDerivAt g (vecDirDeriv2 G X H) 0 := by
    rw [vecDirDeriv2_eq_deriv_matDirDeriv]
    exact (hg_smooth.differentiable one_ne_zero 0).hasDerivAt
  have hd_amb := V.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd
  have hfn : V.subtypeL ∘ g = fun t : ℝ ↦
      matDirDeriv G_amb
        ((X : Matrix (Fin n) (Fin n) ℝ) + t • (H : Matrix (Fin n) (Fin n) ℝ))
        (H : Matrix (Fin n) (Fin n) ℝ) :=
    funext fun t ↦ coe_matDirDeriv_submodule hcoe ((hG.differentiable (by decide)) (X + t • H)) H
  rw [hfn] at hd_amb
  exact ((vecDirDeriv2_eq_deriv_matDirDeriv _ _ _).trans hd_amb.deriv).symm

private theorem hasDerivAt_matrix_pow {n : ℕ} (m : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (X + s • H) ^ m)
      (∑ p ∈ powDerivIdx1 m, (X + t • H) ^ p.1 * H * (X + t • H) ^ p.2) t := by
  induction m with
  | zero =>
    rw [powDerivIdx1_zero, Finset.sum_empty]
    simpa [pow_zero] using hasDerivAt_const t (1 : Matrix (Fin n) (Fin n) ℝ)
  | succ m ih =>
    have hprod := (hasDerivAt_line_add X H t).mul ih
    have hfun : (fun s : ℝ ↦ (X + s • H) ^ (m + 1)) =
        (fun s : ℝ ↦ (X + s • H) * (X + s • H) ^ m) := funext fun s ↦ pow_succ' (X + s • H) m
    rw [hfun]; refine hprod.congr_deriv ?_
    rw [sum_powDerivIdx1_succ, pow_zero, one_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [pow_succ', Matrix.mul_assoc]

/-- First directional derivative of $G(X) = X^m$ on $\mathbb{R}^{n \times n}$:
$D(X^m)(X)[H] = \sum_{\ell_1 + \ell_2 + 1 = m} X^{\ell_1} H X^{\ell_2}$. -/
theorem matDirDeriv_pow {n : ℕ} (m : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ m) X H =
      ∑ p ∈ powDerivIdx1 m, X ^ p.1 * H * X ^ p.2 := by
  simpa [matDirDeriv_def] using (hasDerivAt_matrix_pow m X H 0).deriv

/-- Second directional derivative of $G(X) = X^m$ on $\mathbb{R}^{n \times n}$:
$\frac{1}{2} D^2(X^m)(X)[H, H] = \sum_{\ell_1 + \ell_2 + 2 = m} X^{\ell_1} H^2 X^{\ell_2}
+ \sum_{\ell_1 + \ell_2 + \ell_3 + 3 = m} X^{\ell_1} H X^{\ell_2 + 1} H X^{\ell_3}$. -/
theorem vecDirDeriv2_pow {n : ℕ} (m : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ m) X H =
      (∑ p ∈ powDerivIdx2Sq m, X ^ p.1 * H ^ 2 * X ^ p.2) +
        (∑ t ∈ powDerivIdx2Mix m, X ^ t.1 * H * X ^ (t.2.1 + 1) * H * X ^ t.2.2) := by
  induction m with
  | zero =>
    simp [vecDirDeriv2_def, iteratedDeriv_succ, deriv_const]
  | succ m ih =>
    let g : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun k t ↦ matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ k) (X + t • H) H
    have hg_eq : ∀ k t, g k t = ∑ p ∈ powDerivIdx1 k,
        (X + t • H) ^ p.1 * H * (X + t • H) ^ p.2 := fun k t ↦ matDirDeriv_pow k (X + t • H) H
    have hg0_eq : ∀ k, g k 0 = ∑ p ∈ powDerivIdx1 k, X ^ p.1 * H * X ^ p.2 := fun k ↦ by
      simpa only [zero_smul, add_zero] using hg_eq k 0
    have hg_smooth : ContDiff ℝ 2 (g m) := by
      have hfn : g m = fun t : ℝ ↦ ∑ p ∈ powDerivIdx1 m,
          (X + t • H) ^ p.1 * H * (X + t • H) ^ p.2 := funext (hg_eq m)
      rw [hfn]; refine ContDiff.sum fun p _ ↦ ?_
      have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ X + t • H) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      exact ((hlin.pow p.1).mul contDiff_const).mul (hlin.pow p.2)
    have hgm_deriv : HasDerivAt (g m)
        (vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ m) X H) 0 := by
      rw [vecDirDeriv2_eq_deriv_matDirDeriv]
      exact (hg_smooth.differentiable (by decide) 0).hasDerivAt
    have hg_succ : g (m + 1) = fun t ↦ H * (X + t • H) ^ m + (X + t • H) * g m t := by
      funext t
      rw [hg_eq (m + 1), sum_powDerivIdx1_succ, pow_zero, one_mul, hg_eq m, Finset.mul_sum]
      exact congrArg (H * (X + t • H) ^ m + ·)
        (Finset.sum_congr rfl fun p _ ↦ by simp only [pow_succ', Matrix.mul_assoc])
    have hd1 : HasDerivAt (fun t : ℝ ↦ H * (X + t • H) ^ m) (H * g m 0) 0 :=
      ((hasDerivAt_matrix_pow m X H 0).const_mul H).congr_deriv (by simp [hg0_eq m])
    have hd2 : HasDerivAt (fun t : ℝ ↦ (X + t • H) * g m t)
        (H * g m 0 + X * vecDirDeriv2 (fun Y ↦ Y ^ m) X H) 0 :=
      ((hasDerivAt_line_add X H 0).mul hgm_deriv).congr_deriv (by simp)
    have hd12 : deriv (g (m + 1)) 0 =
        H * g m 0 + (H * g m 0 + X * vecDirDeriv2 (fun Y ↦ Y ^ m) X H) := by
      rw [hg_succ]; exact (hd1.add hd2).deriv
    have hv2 : vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ (m + 1)) X H =
        (2 : ℝ) • (H * g m 0) + X * vecDirDeriv2 (fun Y ↦ Y ^ m) X H := by
      rw [vecDirDeriv2_eq_deriv_matDirDeriv]
      exact hd12.trans (by rw [two_smul, add_assoc])
    have hrec : (1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ (m + 1)) X H =
        H * g m 0 + X * ((1 / 2 : ℝ) • vecDirDeriv2 (fun Y ↦ Y ^ m) X H) := by
      rw [hv2, smul_add, smul_smul, mul_smul_comm]; norm_num
    rw [hrec, ih, hg0_eq m]
    cases m with
    | zero => simp
    | succ r =>
      rw [sum_powDerivIdx1_succ, sum_powDerivIdx2Sq_succ_succ, sum_powDerivIdx2Mix_succ_succ]
      simp only [pow_zero, one_mul, mul_add, Finset.mul_sum, sq]
      have hsq : ∀ p : ℕ × ℕ,
          X * (X ^ p.1 * (H * H) * X ^ p.2) = X ^ (p.1 + 1) * (H * H) * X ^ p.2 :=
        fun p ↦ by rw [pow_succ' X p.1]; simp only [Matrix.mul_assoc]
      have hmix1 : ∀ p : ℕ × ℕ,
          H * (X ^ (p.1 + 1) * H * X ^ p.2) = H * X ^ (p.1 + 1) * H * X ^ p.2 :=
        fun p ↦ by simp only [Matrix.mul_assoc]
      have hmix2 : ∀ t : ℕ × ℕ × ℕ,
          X * (X ^ t.1 * H * X ^ (t.2.1 + 1) * H * X ^ t.2.2) =
            X ^ (t.1 + 1) * H * X ^ (t.2.1 + 1) * H * X ^ t.2.2 :=
        fun t ↦ by rw [pow_succ' X t.1]; simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl fun p _ ↦ hmix1 p, Finset.sum_congr rfl fun p _ ↦ hsq p,
        Finset.sum_congr rfl fun t _ ↦ hmix2 t, ← Matrix.mul_assoc H H (X ^ r)]
      abel

/-- At $m = 0$, $D(X^0)(X)[H] = 0$. -/
@[grind =]
theorem matDirDeriv_pow_zero {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 0) X H = 0 := by
  rw [matDirDeriv_pow]; simp

/-- At $m = 0$, $\frac{1}{2} D^2(X^0)(X)[H, H] = 0$. -/
@[grind =]
theorem vecDirDeriv2_pow_zero {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 0) X H = 0 := by
  rw [vecDirDeriv2_pow]; simp

/-- Base case $m = 1$: $D(X^1)(X)[H] = H$. -/
theorem matDirDeriv_pow_one {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 1) X H = H := by
  rw [matDirDeriv_pow, powDerivIdx1_one, Finset.sum_singleton]
  simp

/-- Base case $m = 1$: $\frac{1}{2} D^2(X^1)(X)[H, H] = 0$. -/
theorem vecDirDeriv2_pow_one {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 1) X H = 0 := by
  rw [vecDirDeriv2_pow]; simp

/-- Base case $m = 2$: $D(X^2)(X)[H] = X H + H X$. -/
theorem matDirDeriv_pow_two {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 2) X H = X * H + H * X := by
  rw [matDirDeriv_pow, powDerivIdx1_two, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [pow_zero, pow_one, one_mul, mul_one]
  exact add_comm (H * X) (X * H)

/-- Base case $m = 2$: $\frac{1}{2} D^2(X^2)(X)[H, H] = H^2$. -/
theorem vecDirDeriv2_pow_two {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 2) X H = H ^ 2 := by
  rw [vecDirDeriv2_pow, powDerivIdx2Sq_two, powDerivIdx2Mix_two, Finset.sum_singleton,
    Finset.sum_empty]
  simp

/-- Base case $m = 3$: $D(X^3)(X)[H] = X^2 H + X H X + H X^2$. -/
theorem matDirDeriv_pow_three {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 3) X H =
      X ^ 2 * H + X * H * X + H * X ^ 2 := by
  rw [matDirDeriv_pow, powDerivIdx1_three, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [pow_zero, pow_one, one_mul, mul_one]
  abel

/-- Base case $m = 3$: $\frac{1}{2} D^2(X^3)(X)[H, H] = H^2 X + H X H + X H^2$. -/
theorem vecDirDeriv2_pow_three {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ 3) X H =
      H ^ 2 * X + H * X * H + X * H ^ 2 := by
  rw [vecDirDeriv2_pow, powDerivIdx2Sq_three, powDerivIdx2Mix_three,
    Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_singleton]
  dsimp only
  simp only [zero_add, pow_zero, pow_one, one_mul, mul_one]
  abel

/-- Symmetric matrix power map $X \mapsto X^m$ on `symmSubmodule n`. -/
def symmMatPow {n : ℕ} (m : ℕ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨(X : Matrix (Fin n) (Fin n) ℝ) ^ m, by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_pow,
      (mem_symmSubmodule_iff.mp X.2).eq]⟩

/-- Unfolding identity for `symmMatPow`. -/
theorem symmMatPow_def {n : ℕ} (m : ℕ) (X : symmSubmodule n) :
    (symmMatPow m X : Matrix (Fin n) (Fin n) ℝ) = (X : Matrix (Fin n) (Fin n) ℝ) ^ m := rfl

/-- Ambient coercion of `symmMatPow`. -/
@[simp, grind =]
theorem coe_symmMatPow {n : ℕ} (m : ℕ) (X : symmSubmodule n) :
    (symmMatPow m X : Matrix (Fin n) (Fin n) ℝ) = (X : Matrix (Fin n) (Fin n) ℝ) ^ m := rfl

/-- `symmMatPow m` is smooth ($C^k$ for every $k$). -/
theorem contDiff_symmMatPow {n : ℕ} (m : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (symmMatPow (n := n) m) := by
  have heq : symmMatPow (n := n) m =
      (symmSubmodule n).orthogonalProjectionOnto ∘
        (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ m) ∘ (symmSubmodule n).subtypeL := by
    ext X : 1; apply Subtype.ext
    rw [Function.comp_apply, Function.comp_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.starProjection_eq_self_iff.mpr (symmMatPow m X).2).symm
  rw [heq]
  exact (symmSubmodule n).orthogonalProjectionOnto.contDiff.comp
    ((contDiff_id.pow m).comp (symmSubmodule n).subtypeL.contDiff)

/-- Ambient coercion of the directional derivative of `symmMatPow m` agrees with the ambient
matrix power directional derivative. -/
theorem coe_matDirDeriv_symmMatPow {n : ℕ} (m : ℕ) (X H : symmSubmodule n) :
    ((matDirDeriv (symmMatPow m) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      matDirDeriv (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ m)
        (X : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :=
  coe_matDirDeriv_submodule (coe_symmMatPow m)
    (((contDiff_symmMatPow m (k := 1)).differentiable one_ne_zero) X) H

/-- First directional derivative of $X \mapsto X^m$ on `symmSubmodule n`. -/
theorem matDirDeriv_symmMatPow {n : ℕ} (m : ℕ) (X H : symmSubmodule n) :
    ((matDirDeriv (symmMatPow m) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      ∑ p ∈ powDerivIdx1 m,
        (X : Matrix (Fin n) (Fin n) ℝ) ^ p.1 * (H : Matrix (Fin n) (Fin n) ℝ) *
          (X : Matrix (Fin n) (Fin n) ℝ) ^ p.2 := by
  rw [coe_matDirDeriv_symmMatPow, matDirDeriv_pow]

/-- Ambient coercion of the second directional derivative of `symmMatPow m` agrees with the
ambient matrix power second directional derivative. -/
theorem coe_vecDirDeriv2_symmMatPow {n : ℕ} (m : ℕ) (X H : symmSubmodule n) :
    ((vecDirDeriv2 (symmMatPow m) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ m)
        (X : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :=
  coe_vecDirDeriv2_submodule (coe_symmMatPow m) (contDiff_symmMatPow m) X H

/-- Second directional derivative of $X \mapsto X^m$ on `symmSubmodule n`. -/
theorem vecDirDeriv2_symmMatPow {n : ℕ} (m : ℕ) (X H : symmSubmodule n) :
    (((1 / 2 : ℝ) • vecDirDeriv2 (symmMatPow m) X H : symmSubmodule n) :
        Matrix (Fin n) (Fin n) ℝ) =
      (∑ p ∈ powDerivIdx2Sq m,
        (X : Matrix (Fin n) (Fin n) ℝ) ^ p.1 * (H : Matrix (Fin n) (Fin n) ℝ) ^ 2 *
          (X : Matrix (Fin n) (Fin n) ℝ) ^ p.2) +
      (∑ t ∈ powDerivIdx2Mix m,
        (X : Matrix (Fin n) (Fin n) ℝ) ^ t.1 * (H : Matrix (Fin n) (Fin n) ℝ) *
          (X : Matrix (Fin n) (Fin n) ℝ) ^ (t.2.1 + 1) * (H : Matrix (Fin n) (Fin n) ℝ) *
            (X : Matrix (Fin n) (Fin n) ℝ) ^ t.2.2) := by
  rw [Submodule.coe_smul, coe_vecDirDeriv2_symmMatPow, vecDirDeriv2_pow]

/-! ### Finite Matrix Polynomials and Their Directional Derivatives -/

/-- Finite matrix polynomial $G(X) = \sum_{i=0}^{d} a_i X^i$ on $\mathbb{R}^{n \times n}$. -/
def matPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i ∈ Finset.range (d + 1), a i • X ^ i

/-- Unfolding identity for `matPoly`. -/
theorem matPoly_def {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    matPoly a d X = ∑ i ∈ Finset.range (d + 1), a i • X ^ i := rfl

/-- Degree-$0$ matrix polynomial: $G(X) = a_0 I$. -/
@[simp, grind =]
theorem matPoly_zero {n : ℕ} (a : ℕ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    matPoly a 0 X = a 0 • 1 := by
  simp [matPoly_def]

/-- Degree-step recurrence $G_{d+1}(X) = G_d(X) + a_{d+1} X^{d+1}$ for `matPoly`. -/
theorem matPoly_succ {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    matPoly a (d + 1) X = matPoly a d X + a (d + 1) • X ^ (d + 1) := by
  rw [matPoly_def, Finset.sum_range_succ, ← matPoly_def]

/-- Degree-$1$ matrix polynomial: $G(X) = a_0 I + a_1 X$. -/
theorem matPoly_one {n : ℕ} (a : ℕ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    matPoly a 1 X = a 0 • 1 + a 1 • X := by
  rw [matPoly_succ, matPoly_zero, pow_one]

/-- Degree-$2$ matrix polynomial: $G(X) = a_0 I + a_1 X + a_2 X^2$. -/
theorem matPoly_two {n : ℕ} (a : ℕ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    matPoly a 2 X = a 0 • 1 + a 1 • X + a 2 • X ^ 2 := by
  rw [matPoly_succ, matPoly_one]

/-- Transpose compatibility `(matPoly a d X)ᵀ = matPoly a d Xᵀ`. -/
theorem transpose_matPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (matPoly a d X)ᵀ = matPoly a d Xᵀ := by
  simp [matPoly_def, Matrix.transpose_sum, Matrix.transpose_pow]

/-- Evaluation of `matPoly a d` on a diagonal matrix acts entrywise by the scalar polynomial
$x \mapsto \sum_{i=0}^{d} a_i x^i$. -/
theorem matPoly_diagonal {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (lam : Fin n → ℝ) :
    matPoly a d (Matrix.diagonal lam) =
      Matrix.diagonal (fun j ↦ ∑ i ∈ Finset.range (d + 1), a i * lam j ^ i) := by
  ext j k
  simp only [matPoly_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_pow,
    Matrix.diagonal_apply, Pi.pow_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Orthogonal conjugation equivariance of `matPoly a d` when $Q^\top Q = I$. -/
theorem matPoly_orthogonal_conj {n : ℕ} (a : ℕ → ℝ) (d : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    matPoly a d (Q * A * Qᵀ) = Q * matPoly a d A * Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hpow : ∀ i : ℕ, (Q * A * Qᵀ) ^ i = Q * A ^ i * Qᵀ := by
    intro i; induction i with
    | zero => simp [hQ']
    | succ i ih =>
      calc
        (Q * A * Qᵀ) ^ (i + 1) = (Q * A ^ i * Qᵀ) * (Q * A * Qᵀ) := by rw [pow_succ, ih]
        _ = Q * A ^ i * (Qᵀ * Q) * A * Qᵀ := by simp [Matrix.mul_assoc]
        _ = Q * A ^ (i + 1) * Qᵀ := by rw [hQ, mul_one]; simp only [pow_succ, Matrix.mul_assoc]
  rw [matPoly_def, matPoly_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpow i]
  simp

/-- Spectral evaluation of `matPoly a d` on an orthogonally diagonalized matrix
$Q\,\mathrm{Diag}(\lambda)\,Q^\top$ with $Q^\top Q = I$. -/
theorem matPoly_orthogonal_diagonal {n : ℕ} (a : ℕ → ℝ) (d : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (lam : Fin n → ℝ) :
    matPoly a d (Q * Matrix.diagonal lam * Qᵀ) =
      Q * Matrix.diagonal (fun j ↦ ∑ i ∈ Finset.range (d + 1), a i * lam j ^ i) * Qᵀ := by
  rw [matPoly_orthogonal_conj a d hQ, matPoly_diagonal]

/-- `matPoly a d` is smooth ($C^k$ for every $k$). -/
theorem contDiff_matPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (matPoly (n := n) a d) := by
  have hfn : matPoly (n := n) a d =
      fun X : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i ∈ Finset.range (d + 1), a i • X ^ i :=
    funext (matPoly_def a d)
  rw [hfn]
  exact ContDiff.sum fun i _ ↦
    ((contDiff_id (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℝ)).pow i).const_smul (a i)

/-- First directional derivative of a finite matrix polynomial $G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem matDirDeriv_matPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (matPoly a d) X H =
      ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i, a i • (X ^ p.1 * H * X ^ p.2) := by
  have hfn : (fun t : ℝ ↦ matPoly a d (X + t • H)) =
      ∑ i ∈ Finset.range (d + 1), fun t : ℝ ↦ a i • (X + t • H) ^ i := by
    ext t; simp [matPoly_def, Finset.sum_apply]
  have hd_term : ∀ i : ℕ, HasDerivAt (fun t : ℝ ↦ a i • (X + t • H) ^ i)
      (a i • ∑ p ∈ powDerivIdx1 i, X ^ p.1 * H * X ^ p.2) 0 := fun i ↦
    ((hasDerivAt_matrix_pow i X H 0).const_smul (a i)).congr_deriv (by simp)
  have hd_sum : HasDerivAt (fun t : ℝ ↦ matPoly a d (X + t • H))
      (∑ i ∈ Finset.range (d + 1), a i • ∑ p ∈ powDerivIdx1 i, X ^ p.1 * H * X ^ p.2) 0 := by
    rw [hfn]; exact HasDerivAt.sum fun i _ ↦ hd_term i
  rw [matDirDeriv_def, hd_sum.deriv, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d)]
  have hIco : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [powDerivIdx1_zero, Finset.sum_empty, smul_zero, zero_add, hIco]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.smul_sum

/-- Second directional derivative of a finite matrix polynomial $G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem vecDirDeriv2_matPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (matPoly a d) X H =
      ∑ i ∈ Finset.Icc 2 d, a i •
        ((∑ p ∈ powDerivIdx2Sq i, X ^ p.1 * H ^ 2 * X ^ p.2) +
          (∑ t ∈ powDerivIdx2Mix i, X ^ t.1 * H * X ^ (t.2.1 + 1) * H * X ^ t.2.2)) := by
  have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ X + t • H) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hind : ∀ m : ℕ,
      iteratedDeriv 2 (fun t : ℝ ↦ ∑ i ∈ Finset.range m, a i • (X + t • H) ^ i) 0 =
        ∑ i ∈ Finset.range m, a i • iteratedDeriv 2 (fun t : ℝ ↦ (X + t • H) ^ i) 0 := by
    intro m; induction m with
    | zero => simp [iteratedDeriv_succ]
    | succ m ih =>
      have hf1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ ∑ i ∈ Finset.range m, a i • (X + t • H) ^ i) 0 :=
        ((ContDiff.sum fun i _ ↦ (hlin.pow i).const_smul (a i))).contDiffAt
      have hf2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ a m • (X + t • H) ^ m) 0 :=
        ((hlin.pow m).const_smul (a m)).contDiffAt
      have hfun : (fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1), a i • (X + t • H) ^ i) =
          (fun t : ℝ ↦ (∑ i ∈ Finset.range m, a i • (X + t • H) ^ i) +
            a m • (X + t • H) ^ m) := funext fun _ ↦ Finset.sum_range_succ _ m
      rw [hfun, ← iteratedDerivWithin_univ,
        iteratedDerivWithin_fun_add (Set.mem_univ 0) uniqueDiffOn_univ
          hf1.contDiffWithinAt hf2.contDiffWithinAt,
        iteratedDerivWithin_univ, iteratedDerivWithin_univ, ih,
        iteratedDerivWithin_univ.symm, iteratedDerivWithin_fun_const_smul_field,
        iteratedDerivWithin_univ, Finset.sum_range_succ]
  rw [vecDirDeriv2_def]
  change (1 / 2 : ℝ) •
    iteratedDeriv 2 (fun t : ℝ ↦ ∑ i ∈ Finset.range (d + 1), a i • (X + t • H) ^ i) 0 = _
  rw [hind (d + 1), Finset.smul_sum]
  have hrewrite : ∀ i : ℕ,
      (1 / 2 : ℝ) • (a i • iteratedDeriv 2 (fun t : ℝ ↦ (X + t • H) ^ i) 0) =
        a i • ((∑ p ∈ powDerivIdx2Sq i, X ^ p.1 * H ^ 2 * X ^ p.2) +
          (∑ t ∈ powDerivIdx2Mix i, X ^ t.1 * H * X ^ (t.2.1 + 1) * H * X ^ t.2.2)) := by
    intro i
    rw [smul_comm]
    change a i • ((1 / 2 : ℝ) • vecDirDeriv2 (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ Y ^ i) X H) = _
    rw [vecDirDeriv2_pow]
  simp_rw [hrewrite]
  have hsub : Finset.Icc 2 d ⊆ Finset.range (d + 1) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  refine (Finset.sum_subset hsub ?_).symm
  intro i hi hni
  rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hni
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

/-- Explicit first directional derivative for a quadratic matrix polynomial
$G(X) = a_0 I + a_1 X + a_2 X^2$: $DG(X)[H] = a_1 H + a_2 (X H + H X)$. -/
theorem matDirDeriv_matPoly_two {n : ℕ} (a : ℕ → ℝ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    matDirDeriv (matPoly a 2) X H = a 1 • H + a 2 • (X * H + H * X) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [matDirDeriv_matPoly, hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
    powDerivIdx1_one, powDerivIdx1_two, Finset.sum_singleton, Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [pow_zero, pow_one, one_mul, mul_one, ← smul_add]
  rw [add_comm (H * X) (X * H)]

/-- Explicit second directional derivative for a quadratic matrix polynomial
$G(X) = a_0 I + a_1 X + a_2 X^2$: $\frac{1}{2} D^2 G(X)[H, H] = a_2 H^2$. -/
theorem vecDirDeriv2_matPoly_two {n : ℕ} (a : ℕ → ℝ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • vecDirDeriv2 (matPoly a 2) X H = a 2 • H ^ 2 := by
  have hIcc : Finset.Icc 2 2 = {2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [vecDirDeriv2_matPoly, hIcc, Finset.sum_singleton, powDerivIdx2Sq_two, powDerivIdx2Mix_two,
    Finset.sum_singleton, Finset.sum_empty]
  simp

/-- Symmetric matrix polynomial $G(X) = \sum_{i=0}^{d} a_i X^i$ on `symmSubmodule n`. -/
def symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨matPoly a d X, by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, transpose_matPoly,
      (mem_symmSubmodule_iff.mp X.2).eq]⟩

/-- Unfolding identity for `symmMatPoly`. -/
theorem symmMatPoly_def {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : symmSubmodule n) :
    (symmMatPoly a d X : Matrix (Fin n) (Fin n) ℝ) = matPoly a d X := rfl

/-- Ambient coercion of `symmMatPoly`. -/
@[simp, grind =]
theorem coe_symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X : symmSubmodule n) :
    (symmMatPoly a d X : Matrix (Fin n) (Fin n) ℝ) = matPoly a d X := rfl

/-- `symmMatPoly a d` is smooth ($C^k$ for every $k$). -/
theorem contDiff_symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (symmMatPoly (n := n) a d) := by
  have heq : symmMatPoly (n := n) a d =
      (symmSubmodule n).orthogonalProjectionOnto ∘ matPoly (n := n) a d ∘
        (symmSubmodule n).subtypeL := by
    ext X : 1; apply Subtype.ext
    rw [Function.comp_apply, Function.comp_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.starProjection_eq_self_iff.mpr (symmMatPoly a d X).2).symm
  rw [heq]
  exact (symmSubmodule n).orthogonalProjectionOnto.contDiff.comp
    ((contDiff_matPoly a d).comp (symmSubmodule n).subtypeL.contDiff)

/-- Directional derivative of `symmMatPoly a d` agrees with `matDirDeriv (matPoly a d)` in ambient
coordinates. -/
theorem coe_matDirDeriv_symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    ((matDirDeriv (symmMatPoly a d) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      matDirDeriv (matPoly a d) (X : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :=
  coe_matDirDeriv_submodule (coe_symmMatPoly a d)
    (((contDiff_symmMatPoly a d (k := 1)).differentiable one_ne_zero) X) H

/-- Multi-index sum formula for the first directional derivative of `symmMatPoly a d`. -/
theorem matDirDeriv_symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    ((matDirDeriv (symmMatPoly a d) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • ((X : Matrix (Fin n) (Fin n) ℝ) ^ p.1 * (H : Matrix (Fin n) (Fin n) ℝ) *
          (X : Matrix (Fin n) (Fin n) ℝ) ^ p.2) := by
  rw [coe_matDirDeriv_symmMatPoly, matDirDeriv_matPoly]

/-- Second directional derivative of `symmMatPoly a d` agrees with `vecDirDeriv2 (matPoly a d)` in
ambient coordinates. -/
theorem coe_vecDirDeriv2_symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    ((vecDirDeriv2 (symmMatPoly a d) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      vecDirDeriv2 (matPoly a d) (X : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :=
  coe_vecDirDeriv2_submodule (coe_symmMatPoly a d) (contDiff_symmMatPoly a d) X H

/-- Multi-index sum formula for the second directional derivative of `symmMatPoly a d`. -/
theorem vecDirDeriv2_symmMatPoly {n : ℕ} (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    (((1 / 2 : ℝ) • vecDirDeriv2 (symmMatPoly a d) X H : symmSubmodule n) :
        Matrix (Fin n) (Fin n) ℝ) =
      ∑ i ∈ Finset.Icc 2 d, a i •
        ((∑ p ∈ powDerivIdx2Sq i,
            (X : Matrix (Fin n) (Fin n) ℝ) ^ p.1 * (H : Matrix (Fin n) (Fin n) ℝ) ^ 2 *
              (X : Matrix (Fin n) (Fin n) ℝ) ^ p.2) +
          (∑ t ∈ powDerivIdx2Mix i,
            (X : Matrix (Fin n) (Fin n) ℝ) ^ t.1 * (H : Matrix (Fin n) (Fin n) ℝ) *
              (X : Matrix (Fin n) (Fin n) ℝ) ^ (t.2.1 + 1) * (H : Matrix (Fin n) (Fin n) ℝ) *
                (X : Matrix (Fin n) (Fin n) ℝ) ^ t.2.2)) := by
  rw [Submodule.coe_smul, coe_vecDirDeriv2_symmMatPoly, vecDirDeriv2_matPoly]

/-! ### Gradient and Hessian of Compositions with Matrix Polynomials -/

/-- Matrix gradient of $F \circ G$ on $\mathbb{R}^{n \times n}$ for a finite matrix polynomial
$G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem ambientMatGrad_comp_matPoly {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (a : ℕ → ℝ) (d : ℕ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hF : DifferentiableAt ℝ F (matPoly a d X)) :
    ambientMatGrad (F ∘ matPoly a d) X =
      ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • ((X ^ p.1)ᵀ * ambientMatGrad F (matPoly a d X) * (X ^ p.2)ᵀ) := by
  have hG : DifferentiableAt ℝ (matPoly a d) X :=
    ((contDiff_matPoly a d (k := 1)).differentiable one_ne_zero) X
  refine ext_inner_right ℝ fun H ↦ ?_
  rw [← matDirDeriv_eq_inner_ambientMatGrad (hF.comp X hG),
    matDirDeriv_comp_normed hF hG, matDirDeriv_eq_inner_ambientMatGrad hF, matDirDeriv_matPoly]
  simp_rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_left, frobenius_inner_mul_left_right]

private theorem isSymm_sum_powDerivIdx1 {n : ℕ} {X M : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (hM : M.IsSymm) (i : ℕ) :
    (∑ p ∈ powDerivIdx1 i, (X ^ p.1)ᵀ * M * (X ^ p.2)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_powDerivIdx1] at hp ⊢; dsimp; omega
  · intro p hp; rw [mem_powDerivIdx1] at hp ⊢; dsimp; omega
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _; simp [Matrix.transpose_mul, Matrix.transpose_pow, hX.eq, hM.eq, Matrix.mul_assoc]

/-- Symmetric specialization of the matrix gradient formula for $F \circ G$ on `symmSubmodule n`. -/
theorem matGrad_comp_symmMatPoly {n : ℕ} {F : symmSubmodule n → ℝ}
    (a : ℕ → ℝ) (d : ℕ) {X : symmSubmodule n}
    (hF : DifferentiableAt ℝ F (symmMatPoly a d X)) :
    (matGrad (F ∘ symmMatPoly a d) X : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • (((X : Matrix (Fin n) (Fin n) ℝ) ^ p.1)ᵀ *
          (matGrad F (symmMatPoly a d X) : Matrix (Fin n) (Fin n) ℝ) *
            ((X : Matrix (Fin n) (Fin n) ℝ) ^ p.2)ᵀ) := by
  let GF : symmSubmodule n := matGrad F (symmMatPoly a d X)
  have hXsymm : (X : Matrix (Fin n) (Fin n) ℝ).IsSymm := mem_symmSubmodule_iff.mp X.2
  have hGFsymm : (GF : Matrix (Fin n) (Fin n) ℝ).IsSymm := mem_symmSubmodule_iff.mp GF.2
  let S_amb : Matrix (Fin n) (Fin n) ℝ :=
    ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
      a i • (((X : Matrix (Fin n) (Fin n) ℝ) ^ p.1)ᵀ *
        (GF : Matrix (Fin n) (Fin n) ℝ) * ((X : Matrix (Fin n) (Fin n) ℝ) ^ p.2)ᵀ)
  have hS_mem : S_amb ∈ symmSubmodule n := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← Finset.smul_sum]
    exact Submodule.smul_mem _ (a i)
      (mem_symmSubmodule_iff.mpr (isSymm_sum_powDerivIdx1 hXsymm hGFsymm i))
  have hG : DifferentiableAt ℝ (symmMatPoly a d) X :=
    ((contDiff_symmMatPoly a d (k := 1)).differentiable one_ne_zero) X
  suffices matGrad (F ∘ symmMatPoly a d) X = ⟨S_amb, hS_mem⟩ from congrArg Subtype.val this
  refine ext_inner_right ℝ fun H ↦ ?_
  rw [← matDirDeriv_eq_inner_matGrad (hF.comp X hG), matDirDeriv_comp hF hG,
    matDirDeriv_eq_inner_matGrad hF, Submodule.coe_inner, Submodule.coe_inner]
  change ⟪(GF : Matrix (Fin n) (Fin n) ℝ),
      ((matDirDeriv (symmMatPoly a d) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ =
    ⟪S_amb, (H : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ
  rw [coe_matDirDeriv_symmMatPoly, matDirDeriv_matPoly]
  dsimp only [S_amb]
  simp_rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_left, frobenius_inner_mul_left_right]

/-- Explicit ambient gradient formula for composition with a quadratic matrix polynomial
$G(X) = a_0 I + a_1 X + a_2 X^2$. -/
theorem ambientMatGrad_comp_matPoly_two {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (a : ℕ → ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hF : DifferentiableAt ℝ F (matPoly a 2 X)) :
    ambientMatGrad (F ∘ matPoly a 2) X =
      a 1 • ambientMatGrad F (matPoly a 2 X) +
        a 2 • (ambientMatGrad F (matPoly a 2 X) * Xᵀ + Xᵀ * ambientMatGrad F (matPoly a 2 X)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [ambientMatGrad_comp_matPoly a 2 hF, hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
    powDerivIdx1_one, powDerivIdx1_two, Finset.sum_singleton, Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp [pow_zero, pow_one, ← smul_add]

/-- Explicit symmetric gradient formula for composition with a quadratic symmetric matrix
polynomial $G(X) = a_0 I + a_1 X + a_2 X^2$ on `symmSubmodule n`. -/
theorem matGrad_comp_symmMatPoly_two {n : ℕ} {F : symmSubmodule n → ℝ}
    (a : ℕ → ℝ) {X : symmSubmodule n}
    (hF : DifferentiableAt ℝ F (symmMatPoly a 2 X)) :
    (matGrad (F ∘ symmMatPoly a 2) X : Matrix (Fin n) (Fin n) ℝ) =
      a 1 • (matGrad F (symmMatPoly a 2 X) : Matrix (Fin n) (Fin n) ℝ) +
        a 2 • ((matGrad F (symmMatPoly a 2 X) : Matrix (Fin n) (Fin n) ℝ) *
            (X : Matrix (Fin n) (Fin n) ℝ) +
          (X : Matrix (Fin n) (Fin n) ℝ) *
            (matGrad F (symmMatPoly a 2 X) : Matrix (Fin n) (Fin n) ℝ)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hX : (X : Matrix (Fin n) (Fin n) ℝ)ᵀ = (X : Matrix (Fin n) (Fin n) ℝ) :=
    (mem_symmSubmodule_iff.mp X.2).eq
  rw [matGrad_comp_symmMatPoly a 2 hF, hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
    powDerivIdx1_one, powDerivIdx1_two, Finset.sum_singleton, Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp [pow_zero, pow_one, hX, ← smul_add]

private theorem contDiff_one_ambientMatGrad {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (ambientMatGrad F) := by
  have heq : ambientMatGrad F = gradient F := funext fun X ↦ ambientMatGrad_def F X
  rw [heq]
  let e := (InnerProductSpace.toDual ℝ (Matrix (Fin n) (Fin n) ℝ)).symm.toContinuousLinearEquiv
  exact e.contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))

private theorem hasDerivAt_transpose_pow_zero {n : ℕ} (m : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((X + t • H) ^ m)ᵀ)
      (∑ q ∈ powDerivIdx1 m, (X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ) 0 := by
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mkContinuous (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap 1
      fun A ↦ by simp
  refine (trCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_matrix_pow m X H 0)).congr_deriv ?_
  change (∑ q ∈ powDerivIdx1 m, (X + (0 : ℝ) • H) ^ q.1 * H * (X + (0 : ℝ) • H) ^ q.2)ᵀ = _
  simp only [zero_smul, add_zero, Matrix.transpose_sum, Matrix.transpose_mul]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro q hq; rw [mem_powDerivIdx1] at hq ⊢; dsimp; omega
  · intro q hq; rw [mem_powDerivIdx1] at hq ⊢; dsimp; omega
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _; simp [Matrix.mul_assoc]

private theorem deriv_poly_grad_sum_zero {n : ℕ} (a : ℕ → ℝ) (d : ℕ)
    (X H : Matrix (Fin n) (Fin n) ℝ) {g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {HF : Matrix (Fin n) (Fin n) ℝ} (hg : HasDerivAt g HF 0) :
    deriv (fun t : ℝ ↦ ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • (((X + t • H) ^ p.1)ᵀ * g t * ((X + t • H) ^ p.2)ᵀ)) 0 =
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * Hᵀ * (X ^ t.2.1)ᵀ * g 0 * (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * g 0 * (X ^ t.2.1)ᵀ * Hᵀ * (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • ((X ^ p.1)ᵀ * HF * (X ^ p.2)ᵀ)) := by
  have hd_term : ∀ i : ℕ, ∀ p : ℕ × ℕ,
      HasDerivAt (fun t : ℝ ↦ a i • (((X + t • H) ^ p.1)ᵀ * g t * ((X + t • H) ^ p.2)ᵀ))
        (a i • ((∑ q ∈ powDerivIdx1 p.1, (X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ) * g 0 * (X ^ p.2)ᵀ +
          (X ^ p.1)ᵀ * g 0 * (∑ q ∈ powDerivIdx1 p.2, (X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ) +
          (X ^ p.1)ᵀ * HF * (X ^ p.2)ᵀ)) 0 := by
    intro i p
    have hu := hasDerivAt_transpose_pow_zero p.1 X H
    have hw := hasDerivAt_transpose_pow_zero p.2 X H
    refine (((hu.mul hg).mul hw).const_smul (a i)).congr_deriv ?_
    change a i • ((((∑ q ∈ powDerivIdx1 p.1, (X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ) * g 0 +
        ((X + (0 : ℝ) • H) ^ p.1)ᵀ * HF) * ((X + (0 : ℝ) • H) ^ p.2)ᵀ) +
      (((X + (0 : ℝ) • H) ^ p.1)ᵀ * g 0) *
        (∑ q ∈ powDerivIdx1 p.2, (X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ)) = _
    simp only [zero_smul, add_zero, add_mul]
    congr 1; abel
  have hfn : (fun t : ℝ ↦ ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • (((X + t • H) ^ p.1)ᵀ * g t * ((X + t • H) ^ p.2)ᵀ)) =
      ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        fun t : ℝ ↦ a i • (((X + t • H) ^ p.1)ᵀ * g t * ((X + t • H) ^ p.2)ᵀ) := by
    ext t; simp [Finset.sum_apply]
  have hd_all := HasDerivAt.sum (u := Finset.Icc 1 d) fun i _ ↦
    HasDerivAt.sum (u := powDerivIdx1 i) fun p _ ↦ hd_term i p
  rw [hfn, hd_all.deriv]
  simp only [smul_add, Finset.sum_add_distrib]
  have hsub : Finset.Icc 2 d ⊆ Finset.Icc 1 d := Finset.Icc_subset_Icc_left one_le_two
  congr 1; congr 1
  · rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans ∑ p ∈ powDerivIdx1 i, ∑ q ∈ powDerivIdx1 p.1,
          a i • ((X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ * g 0 * (X ^ p.2)ᵀ)
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [Finset.sum_mul, Finset.smul_sum, Matrix.mul_assoc]
      · exact sum_powDerivIdx1_left_eq_powHessIdx3 i
          (fun l₁ l₂ l₃ ↦ a i • ((X ^ l₁)ᵀ * Hᵀ * (X ^ l₂)ᵀ * g 0 * (X ^ l₃)ᵀ))
    · intro i hi hni; rw [Finset.mem_Icc] at hi hni; obtain rfl : i = 1 := by omega
      rw [powDerivIdx1_one, Finset.sum_singleton]; simp
  · rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans ∑ p ∈ powDerivIdx1 i, ∑ q ∈ powDerivIdx1 p.2,
          a i • ((X ^ p.1)ᵀ * g 0 * (X ^ q.1)ᵀ * Hᵀ * (X ^ q.2)ᵀ)
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [Finset.mul_sum, Finset.smul_sum, Matrix.mul_assoc]
      · exact sum_powDerivIdx1_right_eq_powHessIdx3 i
          (fun l₁ l₂ l₃ ↦ a i • ((X ^ l₁)ᵀ * g 0 * (X ^ l₂)ᵀ * Hᵀ * (X ^ l₃)ᵀ))
    · intro i hi hni; rw [Finset.mem_Icc] at hi hni; obtain rfl : i = 1 := by omega
      rw [powDerivIdx1_one, Finset.sum_singleton]; simp

/-- Three-sum formula for the ambient Hessian $\nabla^2(F \circ G)(X)[H]$ on
$\mathbb{R}^{n \times n}$ when $F \in C^2(\mathbb{R}^{n \times n})$ and
$G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem ambientMatHessian_comp_matPoly {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (d : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    ambientMatHessian (F ∘ matPoly a d) X H =
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * Hᵀ * (X ^ t.2.1)ᵀ * ambientMatGrad F (matPoly a d X) *
          (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * ambientMatGrad F (matPoly a d X) * (X ^ t.2.1)ᵀ * Hᵀ *
          (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • ((X ^ p.1)ᵀ *
          ambientMatHessian F (matPoly a d X) (matDirDeriv (matPoly a d) X H) *
            (X ^ p.2)ᵀ)) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by decide)
  have hgrad_eq : (fun t : ℝ ↦ ambientMatGrad (F ∘ matPoly a d) (X + t • H)) =
      fun t : ℝ ↦ ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • (((X + t • H) ^ p.1)ᵀ * ambientMatGrad F (matPoly a d (X + t • H)) *
          ((X + t • H) ^ p.2)ᵀ) :=
    funext fun t ↦ ambientMatGrad_comp_matPoly a d (hF_diff (matPoly a d (X + t • H)))
  have hGF_diff : DifferentiableAt ℝ (ambientMatGrad F) (matPoly a d X) :=
    ((contDiff_one_ambientMatGrad hF).differentiable one_ne_zero) (matPoly a d X)
  have hpoly_diff : DifferentiableAt ℝ (matPoly a d) X :=
    ((contDiff_matPoly a d (k := 1)).differentiable one_ne_zero) X
  have hd_mid : HasDerivAt (fun t : ℝ ↦ ambientMatGrad F (matPoly a d (X + t • H)))
      (ambientMatHessian F (matPoly a d X) (matDirDeriv (matPoly a d) X H)) 0 := by
    rw [ambientMatHessian_eq_fderiv hGF_diff]
    have hd_inner : HasDerivAt (fun t : ℝ ↦ matPoly a d (X + t • H))
        (matDirDeriv (matPoly a d) X H) 0 := by
      rw [matDirDeriv_eq_fderiv hpoly_diff]; exact hasDerivAt_comp_line_zero hpoly_diff H
    have hGF0 : HasFDerivAt (ambientMatGrad F)
        (fderiv ℝ (ambientMatGrad F) (matPoly a d X)) (matPoly a d (X + (0 : ℝ) • H)) := by
      simpa using hGF_diff.hasFDerivAt
    exact hGF0.comp_hasDerivAt 0 hd_inner
  rw [ambientMatHessian_def, hgrad_eq, deriv_poly_grad_sum_zero a d X H hd_mid]
  simp

/-- Symmetric specialization of the three-sum Hessian formula on `symmSubmodule n` for
$F \in C^2(\mathcal{S}^{n \times n})$ and $G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem matHessian_comp_symmMatPoly {n : ℕ} {F : symmSubmodule n → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    (matHessian (F ∘ symmMatPoly a d) X H : Matrix (Fin n) (Fin n) ℝ) =
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • (((X : Matrix (Fin n) (Fin n) ℝ) ^ t.1)ᵀ * (H : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          ((X : Matrix (Fin n) (Fin n) ℝ) ^ t.2.1)ᵀ *
            (matGrad F (symmMatPoly a d X) : Matrix (Fin n) (Fin n) ℝ) *
              ((X : Matrix (Fin n) (Fin n) ℝ) ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • (((X : Matrix (Fin n) (Fin n) ℝ) ^ t.1)ᵀ *
          (matGrad F (symmMatPoly a d X) : Matrix (Fin n) (Fin n) ℝ) *
            ((X : Matrix (Fin n) (Fin n) ℝ) ^ t.2.1)ᵀ * (H : Matrix (Fin n) (Fin n) ℝ)ᵀ *
              ((X : Matrix (Fin n) (Fin n) ℝ) ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • (((X : Matrix (Fin n) (Fin n) ℝ) ^ p.1)ᵀ *
          (matHessian F (symmMatPoly a d X) (matDirDeriv (symmMatPoly a d) X H) :
            Matrix (Fin n) (Fin n) ℝ) *
              ((X : Matrix (Fin n) (Fin n) ℝ) ^ p.2)ᵀ)) := by
  have hFG : ContDiff ℝ 2 (F ∘ symmMatPoly a d) := hF.comp (contDiff_symmMatPoly a d)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ matGrad (F ∘ symmMatPoly a d) (X + t • H))
      (matHessian (F ∘ symmMatPoly a d) X H) 0 := by
    rw [matHessian_eq_fderiv_of_contDiff hFG]
    exact hasDerivAt_comp_line_zero (differentiableAt_matGrad_of_contDiff hFG X) H
  have hcoe_hess : (matHessian (F ∘ symmMatPoly a d) X H : Matrix (Fin n) (Fin n) ℝ) =
      deriv (fun t : ℝ ↦ (matGrad (F ∘ symmMatPoly a d) (X + t • H) :
        Matrix (Fin n) (Fin n) ℝ)) 0 :=
    (((symmSubmodule n).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd_sub).deriv).symm
  have hF_diff : Differentiable ℝ F := hF.differentiable (by decide)
  have hgrad_eq :
      (fun t : ℝ ↦ (matGrad (F ∘ symmMatPoly a d) (X + t • H) : Matrix (Fin n) (Fin n) ℝ)) =
        fun t : ℝ ↦ ∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
          a i • ((((X : Matrix (Fin n) (Fin n) ℝ) + t • (H : Matrix (Fin n) (Fin n) ℝ)) ^ p.1)ᵀ *
            (matGrad F (symmMatPoly a d (X + t • H)) : Matrix (Fin n) (Fin n) ℝ) *
              (((X : Matrix (Fin n) (Fin n) ℝ) + t • (H : Matrix (Fin n) (Fin n) ℝ)) ^ p.2)ᵀ) :=
    funext fun t ↦ matGrad_comp_symmMatPoly a d (hF_diff (symmMatPoly a d (X + t • H)))
  have hGF_diff : DifferentiableAt ℝ (matGrad F) (symmMatPoly a d X) :=
    differentiableAt_matGrad_of_contDiff hF (symmMatPoly a d X)
  have hpoly_diff : DifferentiableAt ℝ (symmMatPoly a d) X :=
    ((contDiff_symmMatPoly a d (k := 1)).differentiable one_ne_zero) X
  have hd_mid_sub : HasDerivAt (fun t : ℝ ↦ matGrad F (symmMatPoly a d (X + t • H)))
      (matHessian F (symmMatPoly a d X) (matDirDeriv (symmMatPoly a d) X H)) 0 := by
    rw [matHessian_eq_fderiv_of_contDiff hF]
    have hd_inner : HasDerivAt (fun t : ℝ ↦ symmMatPoly a d (X + t • H))
        (matDirDeriv (symmMatPoly a d) X H) 0 := by
      rw [matDirDeriv_eq_fderiv hpoly_diff]; exact hasDerivAt_comp_line_zero hpoly_diff H
    have hGF0 : HasFDerivAt (matGrad F)
        (fderiv ℝ (matGrad F) (symmMatPoly a d X)) (symmMatPoly a d (X + (0 : ℝ) • H)) := by
      simpa using hGF_diff.hasFDerivAt
    exact hGF0.comp_hasDerivAt 0 hd_inner
  have hd_mid : HasDerivAt
      (fun t : ℝ ↦ (matGrad F (symmMatPoly a d (X + t • H)) : Matrix (Fin n) (Fin n) ℝ))
      (matHessian F (symmMatPoly a d X) (matDirDeriv (symmMatPoly a d) X H) :
        Matrix (Fin n) (Fin n) ℝ) 0 :=
    (symmSubmodule n).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd_mid_sub
  rw [hcoe_hess, hgrad_eq, deriv_poly_grad_sum_zero a d (X : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) hd_mid]
  simp

/-- Explicit ambient Hessian formula for composition with a quadratic matrix polynomial
$G(X) = a_0 I + a_1 X + a_2 X^2$. -/
theorem ambientMatHessian_comp_matPoly_two {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    ambientMatHessian (F ∘ matPoly a 2) X H =
      a 2 • (Hᵀ * ambientMatGrad F (matPoly a 2 X) + ambientMatGrad F (matPoly a 2 X) * Hᵀ) +
        (a 1 • ambientMatHessian F (matPoly a 2 X) (matDirDeriv (matPoly a 2) X H) +
          a 2 • (ambientMatHessian F (matPoly a 2 X) (matDirDeriv (matPoly a 2) X H) * Xᵀ +
            Xᵀ * ambientMatHessian F (matPoly a 2 X) (matDirDeriv (matPoly a 2) X H))) := by
  have hIcc1 : Finset.Icc 1 2 = {1, 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hIcc2 : Finset.Icc 2 2 = {2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [ambientMatHessian_comp_matPoly hF a 2 X H]
  simp_rw [hIcc1, hIcc2, Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, powHessIdx3_two, powDerivIdx1_one, powDerivIdx1_two,
    Finset.sum_insert (by simp : ((0, 1) : ℕ × ℕ) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton]
  simp only [pow_zero, pow_one, Matrix.transpose_one, one_mul, mul_one, ← smul_add]

/-- Explicit symmetric Hessian formula for composition with a quadratic symmetric matrix polynomial
$G(X) = a_0 I + a_1 X + a_2 X^2$ on `symmSubmodule n`. -/
theorem matHessian_comp_symmMatPoly_two {n : ℕ} {F : symmSubmodule n → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (X H : symmSubmodule n) :
    (matHessian (F ∘ symmMatPoly a 2) X H : Matrix (Fin n) (Fin n) ℝ) =
      a 2 • ((H : Matrix (Fin n) (Fin n) ℝ) *
          (matGrad F (symmMatPoly a 2 X) : Matrix (Fin n) (Fin n) ℝ) +
        (matGrad F (symmMatPoly a 2 X) : Matrix (Fin n) (Fin n) ℝ) *
          (H : Matrix (Fin n) (Fin n) ℝ)) +
        (a 1 • (matHessian F (symmMatPoly a 2 X) (matDirDeriv (symmMatPoly a 2) X H) :
            Matrix (Fin n) (Fin n) ℝ) +
          a 2 • ((matHessian F (symmMatPoly a 2 X) (matDirDeriv (symmMatPoly a 2) X H) :
              Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) +
            (X : Matrix (Fin n) (Fin n) ℝ) *
              (matHessian F (symmMatPoly a 2 X) (matDirDeriv (symmMatPoly a 2) X H) :
                Matrix (Fin n) (Fin n) ℝ))) := by
  have hIcc1 : Finset.Icc 1 2 = {1, 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hIcc2 : Finset.Icc 2 2 = {2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  have hX : (X : Matrix (Fin n) (Fin n) ℝ)ᵀ = (X : Matrix (Fin n) (Fin n) ℝ) :=
    (mem_symmSubmodule_iff.mp X.2).eq
  have hH : (H : Matrix (Fin n) (Fin n) ℝ)ᵀ = (H : Matrix (Fin n) (Fin n) ℝ) :=
    (mem_symmSubmodule_iff.mp H.2).eq
  rw [matHessian_comp_symmMatPoly hF a 2 X H]
  simp_rw [hIcc1, hIcc2, Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, powHessIdx3_two, powDerivIdx1_one, powDerivIdx1_two,
    Finset.sum_insert (by simp : ((0, 1) : ℕ × ℕ) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton]
  simp only [pow_zero, pow_one, Matrix.transpose_one, one_mul, mul_one, hX, hH, ← smul_add]

/-! ### Algebraic Chain-Rule Contraction Identity for Matrix Polynomials -/

private theorem frobenius_inner_pow_mul_sq_left {n : ℕ}
    (A X H : Matrix (Fin n) (Fin n) ℝ) (l₁ l₂ : ℕ) :
    ⟪A, X ^ l₁ * H ^ 2 * X ^ l₂⟫_ℝ = ⟪Hᵀ * (X ^ l₁)ᵀ * A * (X ^ l₂)ᵀ, H⟫_ℝ := by
  have hmul : X ^ l₁ * H ^ 2 * X ^ l₂ = (X ^ l₁ * H) * H * X ^ l₂ := by
    simp [sq, Matrix.mul_assoc]
  rw [hmul, frobenius_inner_mul_left_right, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem frobenius_inner_pow_mul_sq_right {n : ℕ}
    (A X H : Matrix (Fin n) (Fin n) ℝ) (l₁ l₂ : ℕ) :
    ⟪A, X ^ l₁ * H ^ 2 * X ^ l₂⟫_ℝ = ⟪(X ^ l₁)ᵀ * A * (X ^ l₂)ᵀ * Hᵀ, H⟫_ℝ := by
  have hmul : X ^ l₁ * H ^ 2 * X ^ l₂ = X ^ l₁ * H * (H * X ^ l₂) := by
    simp [sq, Matrix.mul_assoc]
  rw [hmul, frobenius_inner_mul_left_right, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem frobenius_inner_pow_mul_mix_left {n : ℕ}
    (A X H : Matrix (Fin n) (Fin n) ℝ) (l₁ l₂ l₃ : ℕ) :
    ⟪A, X ^ l₁ * H * X ^ l₂ * H * X ^ l₃⟫_ℝ =
      ⟪(X ^ l₂)ᵀ * Hᵀ * (X ^ l₁)ᵀ * A * (X ^ l₃)ᵀ, H⟫_ℝ := by
  rw [frobenius_inner_mul_left_right]
  have htr : (X ^ l₁ * H * X ^ l₂)ᵀ = (X ^ l₂)ᵀ * Hᵀ * (X ^ l₁)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr]

private theorem frobenius_inner_pow_mul_mix_right {n : ℕ}
    (A X H : Matrix (Fin n) (Fin n) ℝ) (l₁ l₂ l₃ : ℕ) :
    ⟪A, X ^ l₁ * H * X ^ l₂ * H * X ^ l₃⟫_ℝ =
      ⟪(X ^ l₁)ᵀ * A * (X ^ l₃)ᵀ * Hᵀ * (X ^ l₂)ᵀ, H⟫_ℝ := by
  have hmul : X ^ l₁ * H * X ^ l₂ * H * X ^ l₃ = X ^ l₁ * H * (X ^ l₂ * H * X ^ l₃) := by
    simp [Matrix.mul_assoc]
  rw [hmul, frobenius_inner_mul_left_right]
  have htr : (X ^ l₂ * H * X ^ l₃)ᵀ = (X ^ l₃)ᵀ * Hᵀ * (X ^ l₂)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.mul_assoc]

private theorem inner_three_sum_eq {n : ℕ} (a : ℕ → ℝ) (d : ℕ)
    (X H A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪(∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * Hᵀ * (X ^ t.2.1)ᵀ * A * (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * A * (X ^ t.2.1)ᵀ * Hᵀ * (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • ((X ^ p.1)ᵀ * B * (X ^ p.2)ᵀ)), H⟫_ℝ =
      ⟪B, matDirDeriv (matPoly a d) X H⟫_ℝ + ⟪A, vecDirDeriv2 (matPoly a d) X H⟫_ℝ := by
  let S₁ : ℝ := ⟪∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
      a i • ((X ^ t.1)ᵀ * Hᵀ * (X ^ t.2.1)ᵀ * A * (X ^ t.2.2)ᵀ), H⟫_ℝ
  let S₂ : ℝ := ⟪∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
      a i • ((X ^ t.1)ᵀ * A * (X ^ t.2.1)ᵀ * Hᵀ * (X ^ t.2.2)ᵀ), H⟫_ℝ
  let S₃ : ℝ := ⟪∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
      a i • ((X ^ p.1)ᵀ * B * (X ^ p.2)ᵀ), H⟫_ℝ
  have hlhs : ⟪(∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * Hᵀ * (X ^ t.2.1)ᵀ * A * (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 2 d, ∑ t ∈ powHessIdx3 i,
        a i • ((X ^ t.1)ᵀ * A * (X ^ t.2.1)ᵀ * Hᵀ * (X ^ t.2.2)ᵀ)) +
      (∑ i ∈ Finset.Icc 1 d, ∑ p ∈ powDerivIdx1 i,
        a i • ((X ^ p.1)ᵀ * B * (X ^ p.2)ᵀ)), H⟫_ℝ = S₁ + S₂ + S₃ := by
    rw [inner_add_left, inner_add_left]
  have hB : ⟪B, matDirDeriv (matPoly a d) X H⟫_ℝ = S₃ := by
    dsimp only [S₃]
    rw [matDirDeriv_matPoly]
    simp_rw [inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_left, frobenius_inner_mul_left_right]
  let M : Matrix (Fin n) (Fin n) ℝ :=
    ∑ i ∈ Finset.Icc 2 d, a i •
      ((∑ p ∈ powDerivIdx2Sq i, X ^ p.1 * H ^ 2 * X ^ p.2) +
        (∑ s ∈ powDerivIdx2Mix i, X ^ s.1 * H * X ^ (s.2.1 + 1) * H * X ^ s.2.2))
  have hv2 : vecDirDeriv2 (matPoly a d) X H = M + M := by
    have hhalf : (1 / 2 : ℝ) • vecDirDeriv2 (matPoly a d) X H = M := vecDirDeriv2_matPoly a d X H
    calc
      vecDirDeriv2 (matPoly a d) X H =
          (2 : ℝ) • ((1 / 2 : ℝ) • vecDirDeriv2 (matPoly a d) X H) := by
        rw [smul_smul]; norm_num
      _ = (2 : ℝ) • M := by rw [hhalf]
      _ = M + M := two_smul ℝ M
  have hAM1 : ⟪A, M⟫_ℝ = S₁ := by
    dsimp only [M, S₁]
    simp_rw [inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_add_right, inner_sum, inner_sum,
      sum_powHessIdx3_eq_sq_add_mix_left i (fun l₁ l₂ l₃ ↦
        ⟪a i • ((X ^ l₁)ᵀ * Hᵀ * (X ^ l₂)ᵀ * A * (X ^ l₃)ᵀ), H⟫_ℝ),
      mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [real_inner_smul_left, frobenius_inner_pow_mul_sq_left, pow_zero, Matrix.transpose_one,
        one_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, frobenius_inner_pow_mul_mix_left]
  have hAM2 : ⟪A, M⟫_ℝ = S₂ := by
    dsimp only [M, S₂]
    simp_rw [inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_add_right, inner_sum, inner_sum,
      sum_powHessIdx3_eq_sq_add_mix_right i (fun l₁ l₂ l₃ ↦
        ⟪a i • ((X ^ l₁)ᵀ * A * (X ^ l₂)ᵀ * Hᵀ * (X ^ l₃)ᵀ), H⟫_ℝ),
      mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [real_inner_smul_left, frobenius_inner_pow_mul_sq_right, pow_zero, Matrix.transpose_one,
        mul_one]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, frobenius_inner_pow_mul_mix_right]
  have hMM : ⟪A, M + M⟫_ℝ = S₁ + S₂ := by
    rw [inner_add_right]
    exact congrArg₂ (· + ·) hAM1 hAM2
  rw [hlhs, hB, hv2, hMM]
  ring

/-- Algebraic contraction identity on $\mathbb{R}^{n \times n}$ for
$F \in C^2(\mathbb{R}^{n \times n})$ and $G(X) = \sum_{i=0}^{d} a_i X^i$:
$\langle \nabla^2(F \circ G)(X)[H], H \rangle =
\langle \nabla^2 F(G(X))[DG(X)[H]], DG(X)[H] \rangle +
\langle \nabla F(G(X)), D^2 G(X)[H, H] \rangle$. -/
theorem inner_ambientMatHessian_comp_matPoly_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (d : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    ⟪ambientMatHessian (F ∘ matPoly a d) X H, H⟫_ℝ =
      ⟪ambientMatHessian F (matPoly a d X) (matDirDeriv (matPoly a d) X H),
        matDirDeriv (matPoly a d) X H⟫_ℝ +
      ⟪ambientMatGrad F (matPoly a d X), vecDirDeriv2 (matPoly a d) X H⟫_ℝ := by
  rw [ambientMatHessian_comp_matPoly hF a d X H, inner_three_sum_eq]

private theorem inner_ambientMatHessian_self_eq_vecDirDeriv2 {n : ℕ}
    {h : Matrix (Fin n) (Fin n) ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (X H : Matrix (Fin n) (Fin n) ℝ) :
    ⟪ambientMatHessian h X H, H⟫_ℝ = vecDirDeriv2 h X H := by
  have hh_diff : Differentiable ℝ h := hh.differentiable (by decide)
  have hg_diff : DifferentiableAt ℝ (ambientMatGrad h) X :=
    ((contDiff_one_ambientMatGrad hh).differentiable one_ne_zero) X
  have hd_grad : HasDerivAt (fun t : ℝ ↦ ambientMatGrad h (X + t • H))
      (ambientMatHessian h X H) 0 := by
    rw [ambientMatHessian_eq_fderiv hg_diff]
    exact hasDerivAt_comp_line_zero hg_diff H
  have hd_inner : HasDerivAt (fun t : ℝ ↦ ⟪ambientMatGrad h (X + t • H), H⟫_ℝ)
      ⟪ambientMatHessian h X H, H⟫_ℝ 0 := by
    have hd := (innerSL ℝ H).hasFDerivAt.comp_hasDerivAt 0 hd_grad
    have hfn : (innerSL ℝ H ∘ fun t : ℝ ↦ ambientMatGrad h (X + t • H)) =
        fun t : ℝ ↦ ⟪ambientMatGrad h (X + t • H), H⟫_ℝ := by
      ext t; simp [Function.comp_apply, real_inner_comm H]
    rw [hfn, innerSL_apply_apply, ← real_inner_comm H] at hd
    exact hd
  have hdd : (fun t : ℝ ↦ matDirDeriv h (X + t • H) H) =
      fun t : ℝ ↦ ⟪ambientMatGrad h (X + t • H), H⟫_ℝ :=
    funext fun t ↦ matDirDeriv_eq_inner_ambientMatGrad (hh_diff (X + t • H)) H
  rw [vecDirDeriv2_eq_deriv_matDirDeriv, hdd, hd_inner.deriv]

/-- Second-order directional derivative identity on $\mathbb{R}^{n \times n}$ for
$F \in C^2(\mathbb{R}^{n \times n})$ composed with $G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem vecDirDeriv2_comp_matPoly {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (d : ℕ) (X H : Matrix (Fin n) (Fin n) ℝ) :
    vecDirDeriv2 (F ∘ matPoly a d) X H =
      ⟪ambientMatHessian F (matPoly a d X) (matDirDeriv (matPoly a d) X H),
        matDirDeriv (matPoly a d) X H⟫_ℝ +
      matDirDeriv F (matPoly a d X) (vecDirDeriv2 (matPoly a d) X H) := by
  have hFG : ContDiff ℝ 2 (F ∘ matPoly a d) := hF.comp (contDiff_matPoly a d)
  rw [← inner_ambientMatHessian_self_eq_vecDirDeriv2 hFG,
    inner_ambientMatHessian_comp_matPoly_eq hF,
    matDirDeriv_eq_inner_ambientMatGrad ((hF.differentiable (by decide)) (matPoly a d X))]

/-- Algebraic contraction identity on `symmSubmodule n` for $F \in C^2(\mathcal{S}^{n \times n})$
and $G(X) = \sum_{i=0}^{d} a_i X^i$:
$\langle \nabla^2(F \circ G)(X)[H], H \rangle =
\langle \nabla^2 F(G(X))[DG(X)[H]], DG(X)[H] \rangle +
\langle \nabla F(G(X)), D^2 G(X)[H, H] \rangle$. -/
theorem inner_matHessian_comp_symmMatPoly_eq {n : ℕ} {F : symmSubmodule n → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    ⟪matHessian (F ∘ symmMatPoly a d) X H, H⟫_ℝ =
      ⟪matHessian F (symmMatPoly a d X) (matDirDeriv (symmMatPoly a d) X H),
        matDirDeriv (symmMatPoly a d) X H⟫_ℝ +
      ⟪matGrad F (symmMatPoly a d X), vecDirDeriv2 (symmMatPoly a d) X H⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_inner,
    matHessian_comp_symmMatPoly hF a d X H, coe_matDirDeriv_symmMatPoly,
    coe_vecDirDeriv2_symmMatPoly, inner_three_sum_eq]

/-- Second-order directional derivative identity on `symmSubmodule n` for
$F \in C^2(\mathcal{S}^{n \times n})$ composed with $G(X) = \sum_{i=0}^{d} a_i X^i$. -/
theorem matDirDeriv2_comp_symmMatPoly {n : ℕ} {F : symmSubmodule n → ℝ}
    (hF : ContDiff ℝ 2 F) (a : ℕ → ℝ) (d : ℕ) (X H : symmSubmodule n) :
    matDirDeriv2 (F ∘ symmMatPoly a d) X H H =
      matDirDeriv2 F (symmMatPoly a d X)
        (matDirDeriv (symmMatPoly a d) X H) (matDirDeriv (symmMatPoly a d) X H) +
      matDirDeriv F (symmMatPoly a d X) (vecDirDeriv2 (symmMatPoly a d) X H) := by
  rw [matDirDeriv2_def, matDirDeriv2_def,
    matDirDeriv_eq_inner_matGrad ((hF.differentiable (by decide)) (symmMatPoly a d X)),
    inner_matHessian_comp_symmMatPoly_eq hF]

end Papers.arxiv_2209_01229

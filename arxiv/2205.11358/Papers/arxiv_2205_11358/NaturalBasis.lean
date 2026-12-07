module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Schwertner, F. N. C. Sobral, "On
   complexity constants of linear and quadratic models for derivative-free trust-region
   algorithms", arXiv:2205.11358, https://arxiv.org/abs/2205.11358. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Natural Monomial Basis, Model Matrices, and Quadratic-Model Bridges

This module sets up the canonical finite-dimensional polynomial and matrix representations used
throughout the formalization of Schwertner and Sobral (`arXiv:2205.11358`):

1. Upper-triangular quadratic index `QuadIdx n` and the quadratic basis dimension
   `quadDim n = (n ^ 2 + 3 * n) / 2`.
2. Natural bases `natLinearVec`, `natQuadVec`, `natShiftedQuadVec`, and `natFullVec` on
   `EuclideanSpace ℝ (Fin n)`, together with `Module.Basis` constructions for
   `TauCeti.polynomialsDegLE (Fin n) 1` and `TauCeti.polynomialsDegLE (Fin n) 2`.
3. Identification between natural-basis expansions `evalFull` and `Optimization.quadraticModel`,
   giving exact formulas for `gradient` and `Optimization.gradHessian` and the Frobenius bound
   `‖Optimization.gradHessian m x‖ ≤ √2 * ‖WithLp.toLp 2 αQ‖`.
4. Sample interpolation matrices `sampleMatrix`, `sampleLinearMatrix`, `sampleQuadMatrix`,
   determined step matrices `linearStepMatrix`, `scaledLinearStepMatrix`, `quadStepMatrix`,
   `scaledQuadStepMatrix`, and underdetermined step matrices `subdetStepMatrix` and
   `scaledSubdetStepMatrix`.

## Main declarations

- `QuadIdx`, `quadDim`, `card_quadIdx`, `quadEquiv`
- `natLinearVec`, `natQuadVec`, `natShiftedQuadVec`, `natFullVec`
- `natLinearBasis`, `natFullBasis`, `symMatOfQuadCoeff`, `evalFull`
- `evalFull_eq_quadraticModel`, `gradHessian_evalFull`, `norm_gradHessian_evalFull_le`
- `exists_evalFull_eq_of_mem_polynomialsDegLE_two`
- `sampleMatrix`, `linearStepMatrix`, `scaledLinearStepMatrix`, `quadStepMatrix`,
  `scaledQuadStepMatrix`, `subdetStepMatrix`, `scaledSubdetStepMatrix`

## Source correspondence

- `arxiv_paper.tex` (`arXiv:2205.11358v2`):
  - Section 1 (`\label{sec:introduction}`, L104): dimension `q = dim(\mathcal{P}_n^a(\R)) - 1`.
  - Section 2 (`\label{sec:determined}`, L109–153): `\eqref{eq_def_matriz_linear}`
    (`linearStepMatrix`), `\eqref{eq_def_matriz_linear_escala}` (`scaledLinearStepMatrix`),
    `\eqref{def_matriz_quadratica}` (`quadStepMatrix`),
    `\eqref{eq_def_matriz_quadratica_escala}` (`scaledQuadStepMatrix`).
  - Section 3 (`\label{sec:underdetermined}`, L211–260): `\eqref{def_matriz_M_subdeterminada}`
    (`sampleMatrix`), `\eqref{def_matriz_quad_sub}` (`subdetStepMatrix`),
    `\eqref{def_matriz_quad_sub_escalonada}` (`scaledSubdetStepMatrix`), and L290–293
    (`natLinearVec`, `natQuadVec`, `natFullVec`).

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial TauCeti
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2205_11358

section QuadraticIndices

/-- Index type for the quadratic natural basis monomials $\frac{1}{2} x_i^2$ ($i = j$) and
$x_i x_j$ ($i < j$) in $n$ variables. -/
abbrev QuadIdx (n : ℕ) : Type := { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Dimension $q = \dim(\mathcal{P}_n^2(\mathbb{R})) - 1 = (n^2 + 3n) / 2$ of the non-constant
quadratic polynomial subspace in $n$ variables. -/
def quadDim (n : ℕ) : ℕ := (n ^ 2 + 3 * n) / 2

theorem quadDim_def (n : ℕ) : quadDim n = (n ^ 2 + 3 * n) / 2 := rfl

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) :=
  Even.two_dvd (Nat.even_mul_succ_self n)

private lemma two_dvd_sq_add_three_mul (n : ℕ) : 2 ∣ n ^ 2 + 3 * n := by
  have hpow : n ^ 2 + 3 * n = n * (n + 1) + 2 * n := by ring
  rw [hpow]
  exact dvd_add (two_dvd_mul_succ n) ⟨n, rfl⟩

private lemma two_mul_sum_range_add_one (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma two_mul_quadDim (n : ℕ) : 2 * quadDim n = n ^ 2 + 3 * n := by
  rw [quadDim_def]
  exact Nat.mul_div_cancel' (two_dvd_sq_add_three_mul n)

/-- Exact cardinality of `QuadIdx n`: `n * (n + 1) / 2`. -/
theorem card_quadIdx (n : ℕ) : Fintype.card (QuadIdx n) = n * (n + 1) / 2 := by
  have hbij : (Finset.univ : Finset (QuadIdx n)).card =
      (Finset.univ.sigma fun j : Fin n ↦ Finset.Iic j).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1.2, p.1.1⟩)
      (fun p _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mpr p.2⟩)
      (fun a₁ _ a₂ _ h ↦ ?_) (fun ⟨j, i⟩ h ↦ ?_)
    · cases a₁ with | mk p₁ hp₁ => cases a₂ with | mk p₂ hp₂ =>
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h2, h1⟩ := h
      have h1' : p₁.1 = p₂.1 := by simpa using eq_of_heq h1
      exact Subtype.ext (Prod.ext h1' h2)
    · have hij : i ≤ j := Finset.mem_Iic.mp (Finset.mem_sigma.mp h).2
      exact ⟨⟨(i, j), hij⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.card_univ] at hbij
  rw [hbij, Finset.card_sigma]
  have hsum : (∑ j : Fin n, (Finset.Iic j).card) = ∑ j : Fin n, ((j : ℕ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.card_Iic]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun m ↦ m + 1)]
  have h2 : (2 : ℕ) * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := two_mul_sum_range_add_one n
  rw [← h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- `n + Fintype.card (QuadIdx n) = quadDim n`. -/
theorem card_sum_quadIdx (n : ℕ) : n + Fintype.card (QuadIdx n) = quadDim n := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, card_quadIdx, Nat.mul_div_cancel' (two_dvd_mul_succ n), two_mul_quadDim]
  ring

/-- `1 + quadDim n = (2 + n).choose n`, matching `Module.finrank ℝ (polynomialsDegLE (Fin n) 2)`.
-/
theorem one_add_quadDim_eq_choose (n : ℕ) : 1 + quadDim n = (2 + n).choose n := by
  have hch : (2 + n).choose n = (n + 2) * (n + 1) / 2 := by
    rw [add_comm 2 n, Nat.choose_symm_add, Nat.choose_two_right,
      show n + 2 - 1 = n + 1 from rfl]
  have hdiv2 : 2 ∣ (n + 2) * (n + 1) := by
    rw [mul_comm]
    exact two_dvd_mul_succ (n + 1)
  rw [hch]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, mul_one, two_mul_quadDim, Nat.mul_div_cancel' hdiv2]
  ring

/-- Canonical equivalence between `Fin (quadDim n)` and `Fin n ⊕ QuadIdx n`. -/
def quadEquiv (n : ℕ) : Fin (quadDim n) ≃ Fin n ⊕ QuadIdx n :=
  (Fintype.equivFinOfCardEq (by simp [card_sum_quadIdx])).symm

end QuadraticIndices

section NaturalBasisPolynomials

/-- Natural basis polynomials for $\mathcal{P}_n^1(\mathbb{R})$: constant $1$ and $x_i$. -/
def natLinearPoly (n : ℕ) : Fin 1 ⊕ Fin n → MvPolynomial (Fin n) ℝ
  | Sum.inl _ => 1
  | Sum.inr i => X i

@[simp]
lemma natLinearPoly_inl (n : ℕ) (k : Fin 1) :
    natLinearPoly n (Sum.inl k) = 1 := rfl

@[simp]
lemma natLinearPoly_inr (n : ℕ) (i : Fin n) :
    natLinearPoly n (Sum.inr i) = X i := rfl

/-- Natural basis polynomials for the quadratic block $\overline{\phi}_Q$: $\frac{1}{2} x_i^2$ on
the diagonal and $x_i x_j$ off-diagonal ($i < j$). -/
def natQuadPoly (n : ℕ) (p : QuadIdx n) : MvPolynomial (Fin n) ℝ :=
  if p.1.1 = p.1.2 then C (1 / 2 : ℝ) * X p.1.1 * X p.1.2 else X p.1.1 * X p.1.2

lemma natQuadPoly_def (n : ℕ) (p : QuadIdx n) :
    natQuadPoly n p =
      if p.1.1 = p.1.2 then C (1 / 2 : ℝ) * X p.1.1 * X p.1.2 else X p.1.1 * X p.1.2 := rfl

/-- Full natural basis polynomials $\overline{\phi} = (\overline{\phi}_L, \overline{\phi}_Q)$ for
$\mathcal{P}_n^2(\mathbb{R})$. -/
def natFullPoly (n : ℕ) : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → MvPolynomial (Fin n) ℝ
  | Sum.inl k => natLinearPoly n k
  | Sum.inr p => natQuadPoly n p

@[simp]
lemma natFullPoly_inl (n : ℕ) (k : Fin 1 ⊕ Fin n) :
    natFullPoly n (Sum.inl k) = natLinearPoly n k := rfl

@[simp]
lemma natFullPoly_inr (n : ℕ) (p : QuadIdx n) :
    natFullPoly n (Sum.inr p) = natQuadPoly n p := rfl

/-- Evaluation vector $\overline{\phi}_L(x) \in \mathbb{R}^{n+1}$ at `x : EuclideanSpace ℝ (Fin n)`.
-/
def natLinearVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin 1 ⊕ Fin n → ℝ
  | Sum.inl _ => 1
  | Sum.inr i => x i

@[simp, grind =]
lemma natLinearVec_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin 1) :
    natLinearVec n x (Sum.inl k) = 1 := rfl

@[simp, grind =]
lemma natLinearVec_inr (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    natLinearVec n x (Sum.inr i) = x i := rfl

/-- Evaluation vector $\overline{\phi}_Q(x)$ at `x : EuclideanSpace ℝ (Fin n)`. -/
def natQuadVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (p : QuadIdx n) : ℝ :=
  if p.1.1 = p.1.2 then (1 / 2 : ℝ) * x p.1.1 * x p.1.2 else x p.1.1 * x p.1.2

lemma natQuadVec_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (p : QuadIdx n) :
    natQuadVec n x p =
      if p.1.1 = p.1.2 then (1 / 2 : ℝ) * x p.1.1 * x p.1.2 else x p.1.1 * x p.1.2 := rfl

/-- Evaluation vector $\overline{\varphi}(x) \in \mathbb{R}^q$ of non-constant monomials at `x`. -/
def natShiftedQuadVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin (quadDim n) → ℝ :=
  fun k ↦ match quadEquiv n k with
    | Sum.inl i => x i
    | Sum.inr p => natQuadVec n x p

lemma natShiftedQuadVec_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    natShiftedQuadVec n x = fun k ↦ match quadEquiv n k with
      | Sum.inl i => x i
      | Sum.inr p => natQuadVec n x p := rfl

/-- Full natural basis evaluation vector $\overline{\phi}(x) = (\overline{\phi}_L(x),
\overline{\phi}_Q(x))$ at `x : EuclideanSpace ℝ (Fin n)`. -/
def natFullVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ
  | Sum.inl k => natLinearVec n x k
  | Sum.inr p => natQuadVec n x p

@[simp, grind =]
lemma natFullVec_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin 1 ⊕ Fin n) :
    natFullVec n x (Sum.inl k) = natLinearVec n x k := rfl

@[simp, grind =]
lemma natFullVec_inr (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (p : QuadIdx n) :
    natFullVec n x (Sum.inr p) = natQuadVec n x p := rfl

lemma polynomialEvalₗ_natLinearPoly (n : ℕ) (k : Fin 1 ⊕ Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    polynomialEvalₗ (Fin n) (natLinearPoly n k) x = natLinearVec n x k := by
  cases k with
  | inl _ => simp [polynomialEvalₗ_apply]
  | inr i => simp [polynomialEvalₗ_apply]

lemma polynomialEvalₗ_natQuadPoly (n : ℕ) (p : QuadIdx n)
    (x : EuclideanSpace ℝ (Fin n)) :
    polynomialEvalₗ (Fin n) (natQuadPoly n p) x = natQuadVec n x p := by
  rw [natQuadPoly_def, natQuadVec_def]
  split_ifs <;> simp [polynomialEvalₗ_apply, mul_assoc]

lemma polynomialEvalₗ_natFullPoly (n : ℕ) (k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n)
    (x : EuclideanSpace ℝ (Fin n)) :
    polynomialEvalₗ (Fin n) (natFullPoly n k) x = natFullVec n x k := by
  cases k with
  | inl a => exact polynomialEvalₗ_natLinearPoly n a x
  | inr p => exact polynomialEvalₗ_natQuadPoly n p x

lemma natLinearPoly_mem_restrictTotalDegree (n : ℕ) (k : Fin 1 ⊕ Fin n) :
    natLinearPoly n k ∈ restrictTotalDegree (Fin n) ℝ 1 := by
  rw [mem_restrictTotalDegree]
  cases k with
  | inl _ => simp
  | inr i => simp [totalDegree_X]

lemma natQuadPoly_mem_restrictTotalDegree (n : ℕ) (p : QuadIdx n) :
    natQuadPoly n p ∈ restrictTotalDegree (Fin n) ℝ 2 := by
  rw [mem_restrictTotalDegree, natQuadPoly_def]
  split_ifs
  · calc (C (1 / 2 : ℝ) * X p.1.1 * X p.1.2).totalDegree
        ≤ (C (1 / 2 : ℝ) * X p.1.1).totalDegree +
            (X p.1.2 : MvPolynomial (Fin n) ℝ).totalDegree := totalDegree_mul _ _
      _ ≤ ((C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ).totalDegree +
            (X p.1.1 : MvPolynomial (Fin n) ℝ).totalDegree) + 1 :=
          add_le_add (totalDegree_mul _ _) (by simp [totalDegree_X])
      _ ≤ 0 + 1 + 1 := by simp [totalDegree_X]
      _ = 2 := by norm_num
  · calc (X p.1.1 * X p.1.2 : MvPolynomial (Fin n) ℝ).totalDegree
        ≤ (X p.1.1 : MvPolynomial (Fin n) ℝ).totalDegree +
            (X p.1.2 : MvPolynomial (Fin n) ℝ).totalDegree := totalDegree_mul _ _
      _ = 1 + 1 := by simp [totalDegree_X]
      _ = 2 := by norm_num

lemma natFullPoly_mem_restrictTotalDegree (n : ℕ) (k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n) :
    natFullPoly n k ∈ restrictTotalDegree (Fin n) ℝ 2 := by
  cases k with
  | inl a =>
    exact restrictTotalDegree_mono (Fin n) ℝ (by decide : 1 ≤ 2)
      (natLinearPoly_mem_restrictTotalDegree n a)
  | inr p => exact natQuadPoly_mem_restrictTotalDegree n p

lemma natLinearVec_mem_polynomialsDegLE (n : ℕ) (k : Fin 1 ⊕ Fin n) :
    (fun x ↦ natLinearVec n x k) ∈ polynomialsDegLE (Fin n) 1 := by
  refine (mem_polynomialsDegLE_iff (Fin n)).mpr ⟨natLinearPoly n k, ?_, ?_⟩
  · exact (mem_restrictTotalDegree _ _ _).mp (natLinearPoly_mem_restrictTotalDegree n k)
  · ext x; exact polynomialEvalₗ_natLinearPoly n k x

lemma natFullVec_mem_polynomialsDegLE (n : ℕ) (k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n) :
    (fun x ↦ natFullVec n x k) ∈ polynomialsDegLE (Fin n) 2 := by
  refine (mem_polynomialsDegLE_iff (Fin n)).mpr ⟨natFullPoly n k, ?_, ?_⟩
  · exact (mem_restrictTotalDegree _ _ _).mp (natFullPoly_mem_restrictTotalDegree n k)
  · ext x; exact polynomialEvalₗ_natFullPoly n k x

/-- Linear independence of `natFullVec` in `polynomialsDegLE (Fin n) 2`. -/
theorem linearIndependent_natFullVec (n : ℕ) :
    LinearIndependent ℝ (fun k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n ↦
      (⟨fun x ↦ natFullVec n x k, natFullVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have heval : ∀ x : EuclideanSpace ℝ (Fin n), ∑ k, g k * natFullVec n x k = 0 := by
    intro x
    have hcoe := congrArg
      (fun f : polynomialsDegLE (Fin n) 2 ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) x) hsum
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hcoe
  have h_const : g (Sum.inl (Sum.inl 0)) = 0 := by
    have h0 := heval 0
    have hsplit : ∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, g k * natFullVec n 0 k =
        g (Sum.inl (Sum.inl 0)) := by
      rw [Finset.sum_eq_single (Sum.inl (Sum.inl 0))]
      · simp
      · intro k _ hne
        rcases k with (a | i) | p
        · exact absurd (congrArg (fun x ↦ Sum.inl (Sum.inl x)) (Subsingleton.elim a 0)) hne
        · simp
        · simp [natQuadVec_def]
      · simp
    rw [hsplit] at h0
    exact h0
  have h_lin : ∀ i : Fin n, g (Sum.inl (Sum.inr i)) = 0 := by
    intro i
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hpos := heval ei
    have hneg := heval (-ei)
    have hquad_even : ∀ p : QuadIdx n, natQuadVec n (-ei) p = natQuadVec n ei p := by
      intro p
      simp [natQuadVec_def]
    have hsub : (∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n,
        (g k * natFullVec n ei k - g k * natFullVec n (-ei) k)) =
        2 * g (Sum.inl (Sum.inr i)) := by
      rw [Finset.sum_eq_single (Sum.inl (Sum.inr i))]
      · simp [ei, PiLp.neg_apply]; ring
      · intro k _ hne
        rcases k with (a | j) | p
        · simp
        · have hij : j ≠ i := fun h ↦ hne (congrArg (fun idx ↦ Sum.inl (Sum.inr idx)) h)
          simp [ei, PiLp.neg_apply, hij]
        · rw [natFullVec_inr, natFullVec_inr, hquad_even p, sub_self]
      · simp
    rw [Finset.sum_sub_distrib, hpos, hneg, sub_zero] at hsub
    linarith
  have h_diag : ∀ i : Fin n, g (Sum.inr ⟨(i, i), le_rfl⟩) = 0 := by
    intro i
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hval := heval ei
    have hsum_eq : ∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, g k * natFullVec n ei k =
        (1 / 2 : ℝ) * g (Sum.inr ⟨(i, i), le_rfl⟩) := by
      rw [Finset.sum_eq_single (Sum.inr ⟨(i, i), le_rfl⟩)]
      · simp [ei, natQuadVec_def]; ring
      · intro k _ hne
        rcases k with (a | j) | p
        · rw [natFullVec_inl, natLinearVec_inl, Subsingleton.elim a 0, h_const, zero_mul]
        · rw [natFullVec_inl, natLinearVec_inr, h_lin j, zero_mul]
        · rw [natFullVec_inr, natQuadVec_def]
          split_ifs with hd
          · have hpi : p.1.1 ≠ i := fun h1 ↦
              hne (congrArg Sum.inr (Subtype.ext (Prod.ext h1 (hd ▸ h1))))
            simp [ei, hpi]
          · have hzero : ei p.1.1 * ei p.1.2 = 0 := by
              by_cases h1 : p.1.1 = i
              · have h2 : p.1.2 ≠ i := fun h2 ↦ hd (h1.trans h2.symm)
                simp [ei, h2]
              · simp [ei, h1]
            rw [hzero, mul_zero]
      · simp
    rw [hsum_eq] at hval
    linarith
  have h_off : ∀ p : QuadIdx n, p.1.1 ≠ p.1.2 → g (Sum.inr p) = 0 := by
    intro p hne
    let eij : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single p.1.1 1 + EuclideanSpace.single p.1.2 1
    have hval := heval eij
    have hlt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2 hne
    have hsum_eq : ∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, g k * natFullVec n eij k =
        g (Sum.inr p) := by
      rw [Finset.sum_eq_single (Sum.inr p)]
      · have he1p : eij p.1.1 = 1 := by simp [eij, PiLp.add_apply, hne]
        have he2p : eij p.1.2 = 1 := by simp [eij, PiLp.add_apply, hne.symm]
        simp [natFullVec_inr, natQuadVec_def, hne, he1p, he2p]
      · intro k _ hk_ne
        rcases k with (a | j) | q
        · rw [natFullVec_inl, natLinearVec_inl, Subsingleton.elim a 0, h_const, zero_mul]
        · rw [natFullVec_inl, natLinearVec_inr, h_lin j, zero_mul]
        · rw [natFullVec_inr, natQuadVec_def]
          split_ifs with hq_diag
          · have hq_eq : q = ⟨(q.1.1, q.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hq_diag.symm)
            rw [hq_eq, h_diag q.1.1, zero_mul]
          · have hq_lt : q.1.1 < q.1.2 := lt_of_le_of_ne q.2 hq_diag
            have hq_ne : q.1 ≠ p.1 := fun h ↦ hk_ne (congrArg Sum.inr (Subtype.ext h))
            have h12 : ¬ ((q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) ∨ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hq_ne (Prod.ext h1 h2)
              · exact absurd (h1 ▸ h2 ▸ hlt) (lt_asymm hq_lt)
            have he1 : eij q.1.1 = if q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 then 1 else 0 := by
              simp only [eij, PiLp.add_apply]
              by_cases c1 : q.1.1 = p.1.1 <;> by_cases c2 : q.1.1 = p.1.2
              · exact absurd (c1.symm.trans c2) hne
              · simp [c1, hne]
              · simp [c2, hne.symm]
              · simp [c1, c2]
            have he2 : eij q.1.2 = if q.1.2 = p.1.1 ∨ q.1.2 = p.1.2 then 1 else 0 := by
              simp only [eij, PiLp.add_apply]
              by_cases c1 : q.1.2 = p.1.1 <;> by_cases c2 : q.1.2 = p.1.2
              · exact absurd (c1.symm.trans c2) hne
              · simp [c1, hne]
              · simp [c2, hne.symm]
              · simp [c1, c2]
            rw [he1, he2]
            by_cases ha : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2
            · by_cases hb : q.1.2 = p.1.1 ∨ q.1.2 = p.1.2
              · exfalso; apply h12
                rcases ha with ha | ha <;> rcases hb with hb | hb
                · exact absurd (ha.trans hb.symm) hq_diag
                · exact Or.inl ⟨ha, hb⟩
                · exact Or.inr ⟨ha, hb⟩
                · exact absurd (ha.trans hb.symm) hq_diag
              · simp [ha, hb]
            · simp [ha]
      · simp
    rw [hsum_eq] at hval
    exact hval
  intro k
  rcases k with (a | i) | p
  · rw [show a = 0 from Subsingleton.elim a 0]; exact h_const
  · exact h_lin i
  · by_cases hdiag : p.1.1 = p.1.2
    · have hp_eq : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hdiag.symm)
      rw [hp_eq]; exact h_diag p.1.1
    · exact h_off p hdiag

/-- Linear independence of `natLinearVec` in `polynomialsDegLE (Fin n) 1`. -/
theorem linearIndependent_natLinearVec (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin 1 ⊕ Fin n ↦
      (⟨fun x ↦ natLinearVec n x k, natLinearVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 1)) := by
  have hinj : LinearIndependent ℝ (fun k : Fin 1 ⊕ Fin n ↦
      (⟨fun x ↦ natFullVec n x (Sum.inl k),
        natFullVec_mem_polynomialsDegLE n (Sum.inl k)⟩ : polynomialsDegLE (Fin n) 2)) :=
    (linearIndependent_natFullVec n).comp Sum.inl Sum.inl_injective
  have hmono : polynomialsDegLE (Fin n) 1 ≤ polynomialsDegLE (Fin n) 2 :=
    polynomialsDegLE_mono (Fin n) (by decide : 1 ≤ 2)
  exact hinj.of_comp (Submodule.inclusion hmono)

/-- Natural basis of `TauCeti.polynomialsDegLE (Fin n) 1`. -/
def natLinearBasis (n : ℕ) :
    Module.Basis (Fin 1 ⊕ Fin n) ℝ (polynomialsDegLE (Fin n) 1) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun k : Fin 1 ⊕ Fin n ↦
      (⟨fun x ↦ natLinearVec n x k, natLinearVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 1))
    (linearIndependent_natLinearVec n)
    (by
      rw [finrank_polynomialsDegLE, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        add_comm 1 n, Nat.choose_succ_self_right, add_comm])

@[simp]
lemma coe_natLinearBasis_apply (n : ℕ) (k : Fin 1 ⊕ Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((natLinearBasis n k : polynomialsDegLE (Fin n) 1) : EuclideanSpace ℝ (Fin n) → ℝ) x =
      natLinearVec n x k := by
  change ((basisOfLinearIndependentOfCardEqFinrank'
    (fun k : Fin 1 ⊕ Fin n ↦
      (⟨fun x ↦ natLinearVec n x k, natLinearVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 1))
    (linearIndependent_natLinearVec n) _ k : polynomialsDegLE (Fin n) 1) :
    EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Natural basis of `TauCeti.polynomialsDegLE (Fin n) 2`. -/
def natFullBasis (n : ℕ) :
    Module.Basis ((Fin 1 ⊕ Fin n) ⊕ QuadIdx n) ℝ (polynomialsDegLE (Fin n) 2) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n ↦
      (⟨fun x ↦ natFullVec n x k, natFullVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 2))
    (linearIndependent_natFullVec n)
    (by
      rw [finrank_polynomialsDegLE, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, add_assoc, card_sum_quadIdx, one_add_quadDim_eq_choose])

@[simp]
lemma coe_natFullBasis_apply (n : ℕ) (k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((natFullBasis n k : polynomialsDegLE (Fin n) 2) : EuclideanSpace ℝ (Fin n) → ℝ) x =
      natFullVec n x k := by
  change ((basisOfLinearIndependentOfCardEqFinrank'
    (fun k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n ↦
      (⟨fun x ↦ natFullVec n x k, natFullVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 2))
    (linearIndependent_natFullVec n) _ k : polynomialsDegLE (Fin n) 2) :
    EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end NaturalBasisPolynomials

section QuadraticExpansion

/-- Symmetric $n \times n$ matrix corresponding to quadratic natural-basis coefficients `αQ`. -/
def symMatOfQuadCoeff {n : ℕ} (αQ : QuadIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i ≤ j then αQ ⟨(i, j), h⟩ else αQ ⟨(j, i), (not_le.mp h).le⟩

lemma symMatOfQuadCoeff_apply_le {n : ℕ} (αQ : QuadIdx n → ℝ) {i j : Fin n} (h : i ≤ j) :
    symMatOfQuadCoeff αQ i j = αQ ⟨(i, j), h⟩ := by
  simp [symMatOfQuadCoeff, h]

lemma symMatOfQuadCoeff_isSymm {n : ℕ} (αQ : QuadIdx n → ℝ) :
    (symMatOfQuadCoeff αQ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symMatOfQuadCoeff, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij.le, not_le.mpr hij]
  · simp
  · simp [hij.le, not_le.mpr hij]

@[simp]
lemma symMatOfQuadCoeff_zero (n : ℕ) : symMatOfQuadCoeff (0 : QuadIdx n → ℝ) = 0 := by
  ext i j
  simp [symMatOfQuadCoeff]

lemma symMatOfQuadCoeff_add {n : ℕ} (α β : QuadIdx n → ℝ) :
    symMatOfQuadCoeff (α + β) = symMatOfQuadCoeff α + symMatOfQuadCoeff β := by
  ext i j
  simp only [symMatOfQuadCoeff, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> rfl

lemma symMatOfQuadCoeff_smul {n : ℕ} (c : ℝ) (α : QuadIdx n → ℝ) :
    symMatOfQuadCoeff (c • α) = c • symMatOfQuadCoeff α := by
  ext i j
  simp only [symMatOfQuadCoeff, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- Evaluation of a quadratic polynomial given its linear coefficients `αL` and quadratic
coefficients `αQ` in the natural basis $\overline{\phi}$. -/
def evalFull {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin 1 ⊕ Fin n, αL k * natLinearVec n x k +
    ∑ p : QuadIdx n, αQ p * natQuadVec n x p

lemma evalFull_def {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalFull αL αQ x =
      ∑ k : Fin 1 ⊕ Fin n, αL k * natLinearVec n x k +
        ∑ p : QuadIdx n, αQ p * natQuadVec n x p := rfl

lemma evalFull_mem_polynomialsDegLE {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) :
    evalFull αL αQ ∈ polynomialsDegLE (Fin n) 2 := by
  have h1 : ((∑ k : Fin 1 ⊕ Fin n,
      αL k • (⟨fun x ↦ natLinearVec n x k, natLinearVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 1) : polynomialsDegLE (Fin n) 1) :
      EuclideanSpace ℝ (Fin n) → ℝ) ∈ polynomialsDegLE (Fin n) 1 :=
    Submodule.coe_mem _
  have h1' : (fun x ↦ ∑ k : Fin 1 ⊕ Fin n, αL k * natLinearVec n x k) ∈
      polynomialsDegLE (Fin n) 2 := by
    refine polynomialsDegLE_mono (Fin n) (by decide : 1 ≤ 2) ?_
    convert h1 using 1
    ext x
    simp
  have h2 : (fun x ↦ ∑ p : QuadIdx n, αQ p * natQuadVec n x p) ∈ polynomialsDegLE (Fin n) 2 := by
    have hs : ((∑ p : QuadIdx n,
        αQ p • (⟨fun x ↦ natFullVec n x (Sum.inr p),
          natFullVec_mem_polynomialsDegLE n (Sum.inr p)⟩ : polynomialsDegLE (Fin n) 2) :
        polynomialsDegLE (Fin n) 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) ∈ polynomialsDegLE (Fin n) 2 := Submodule.coe_mem _
    convert hs using 1
    ext x
    simp
  exact Submodule.add_mem _ h1' h2

lemma evalFull_zero_quad_mem_polynomialsDegLE_one {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) :
    evalFull αL 0 ∈ polynomialsDegLE (Fin n) 1 := by
  have hs : ((∑ k : Fin 1 ⊕ Fin n,
      αL k • (⟨fun x ↦ natLinearVec n x k, natLinearVec_mem_polynomialsDegLE n k⟩ :
        polynomialsDegLE (Fin n) 1) : polynomialsDegLE (Fin n) 1) :
      EuclideanSpace ℝ (Fin n) → ℝ) ∈ polynomialsDegLE (Fin n) 1 :=
    Submodule.coe_mem _
  convert hs using 1
  ext x
  simp [evalFull_def]

private lemma sum_quadIdx_eq {n : ℕ} (g : QuadIdx n → ℝ) :
    ∑ p : QuadIdx n, g p =
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i, if h : i ≤ j then g ⟨(i, j), h⟩ else 0 := by
  have hbij : ∑ p : QuadIdx n, g p =
      ∑ p ∈ (Finset.univ.sigma fun i : Fin n ↦ Finset.Ici i),
        if h : p.1 ≤ p.2 then g ⟨(p.1, p.2), h⟩ else 0 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1, p.1.2⟩)
      (fun p _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ici.mpr p.2⟩)
      (fun a₁ _ a₂ _ h ↦ ?_) (fun ⟨i, j⟩ h ↦ ?_) (fun p _ ↦ by simp [p.2])
    · cases a₁ with | mk p₁ hp₁ => cases a₂ with | mk p₂ hp₂ =>
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : p₁.2 = p₂.2 := by simpa using eq_of_heq h2
      exact Subtype.ext (Prod.ext h1 h2')
    · have hij : i ≤ j := Finset.mem_Ici.mp (Finset.mem_sigma.mp h).2
      exact ⟨⟨(i, j), hij⟩, Finset.mem_univ _, rfl⟩
  rw [hbij, Finset.sum_sigma]

private lemma sum_Ici_split {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.Ici i, f j = f i + ∑ j ∈ Finset.univ.filter (i < ·), f j := by
  have hpart : Finset.Ici i = insert i (Finset.univ.filter (i < ·)) := by
    ext j
    simp [Finset.mem_Ici, le_iff_eq_or_lt, eq_comm]
  rw [hpart, Finset.sum_insert (by simp)]

private lemma sum_symm_eq_diag_add_two_upper {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ i : Fin n, f i i + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hpart : ∀ i j : Fin n, f i j =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hij, not_lt.mpr hij.le]
    · simp
    · simp [hij.ne', not_lt.mpr hij.le, hij]
  calc ∑ i : Fin n, ∑ j : Fin n, f i j
      = ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
            (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpart i j
    _ = ∑ i : Fin n, f i i +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j +
        ∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_filter]
    _ = ∑ i : Fin n, f i i +
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
        have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
            ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (j < ·), f j i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · rw [hsym i j]
          · rfl
        rw [hswap]; ring

private lemma sum_quadIdx_eq_half_inner {n : ℕ} (αQ : QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ p : QuadIdx n, αQ p * natQuadVec n x p =
      (1 / 2 : ℝ) * ⟪x, (symMatOfQuadCoeff αQ).toEuclideanLin x⟫_ℝ := by
  have hquad_inner : ⟪x, (symMatOfQuadCoeff αQ).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, symMatOfQuadCoeff αQ i j * (x i * x j) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((symMatOfQuadCoeff αQ).toEuclideanLin x i) * x i = _
    have hmul : (symMatOfQuadCoeff αQ).toEuclideanLin x i =
        ∑ j : Fin n, symMatOfQuadCoeff αQ i j * x j := rfl
    rw [hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsym_f : ∀ i j : Fin n,
      symMatOfQuadCoeff αQ i j * (x i * x j) =
        symMatOfQuadCoeff αQ j i * (x j * x i) := by
    intro i j
    have hsym := congrFun (congrFun (symMatOfQuadCoeff_isSymm αQ) i) j
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym, mul_comm (x i) (x j)]
  have hdiag_off := sum_symm_eq_diag_add_two_upper
    (fun i j ↦ symMatOfQuadCoeff αQ i j * (x i * x j)) hsym_f
  rw [hquad_inner, hdiag_off, sum_quadIdx_eq (fun p ↦ αQ p * natQuadVec n x p)]
  have hterm : ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
      (if h : i ≤ j then αQ ⟨(i, j), h⟩ * natQuadVec n x ⟨(i, j), h⟩ else 0) =
      ∑ i : Fin n, ((1 / 2 : ℝ) * symMatOfQuadCoeff αQ i i * (x i * x i) +
        ∑ j ∈ Finset.univ.filter (i < ·), symMatOfQuadCoeff αQ i j * (x i * x j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_Ici_split _ i]
    congr 1
    · simp [natQuadVec_def, symMatOfQuadCoeff_apply_le]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      simp [hij.le, hij.ne, natQuadVec_def, symMatOfQuadCoeff_apply_le]
  rw [hterm, Finset.sum_add_distrib]
  have hhalf : (∑ i : Fin n, (1 / 2 : ℝ) * symMatOfQuadCoeff αQ i i * (x i * x i)) =
      (1 / 2 : ℝ) * ∑ i : Fin n, symMatOfQuadCoeff αQ i i * (x i * x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hhalf]
  ring

/-- Identification of natural-basis expansion `evalFull` with `Optimization.quadraticModel`
centered at `0`. -/
theorem evalFull_eq_quadraticModel {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) :
    evalFull αL αQ =
      Optimization.quadraticModel (αL (Sum.inl 0))
        (WithLp.toLp 2 (fun i ↦ αL (Sum.inr i)))
        (symMatOfQuadCoeff αQ).toEuclideanLin.toContinuousLinearMap 0 := by
  ext x
  rw [evalFull_def, Optimization.quadraticModel_def, sub_zero, sum_quadIdx_eq_half_inner]
  have hlin : ∑ k : Fin 1 ⊕ Fin n, αL k * natLinearVec n x k =
      αL (Sum.inl 0) + ⟪WithLp.toLp 2 (fun i ↦ αL (Sum.inr i)), x⟫_ℝ := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [natLinearVec_inl, mul_one, natLinearVec_inr, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_comm (x _)]
  rw [hlin]
  simp only [LinearMap.coe_toContinuousLinearMap']

/-- Symmetry of `(symMatOfQuadCoeff αQ).toEuclideanLin` as a linear map on `EuclideanSpace`. -/
lemma isSymmetric_symMatOfQuadCoeff {n : ℕ} (αQ : QuadIdx n → ℝ) :
    ((symMatOfQuadCoeff αQ).toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  change ⟪(symMatOfQuadCoeff αQ).toEuclideanLin u, v⟫_ℝ =
    ⟪u, (symMatOfQuadCoeff αQ).toEuclideanLin v⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin n, v i * ∑ j : Fin n, symMatOfQuadCoeff αQ i j * u j) =
    ∑ i : Fin n, (∑ j : Fin n, symMatOfQuadCoeff αQ i j * v j) * u i
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := congrFun (congrFun (symMatOfQuadCoeff_isSymm αQ) j) i
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]
  ring

/-- Gradient of `evalFull αL αQ` at `x`: `g + H x`. -/
theorem gradient_evalFull {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (evalFull αL αQ) x =
      WithLp.toLp 2 (fun i ↦ αL (Sum.inr i)) + (symMatOfQuadCoeff αQ).toEuclideanLin x := by
  rw [evalFull_eq_quadraticModel,
    Optimization.gradient_quadraticModel _ _ (isSymmetric_symMatOfQuadCoeff αQ) 0 x, sub_zero]
  rfl

/-- Hessian operator `Optimization.gradHessian` of `evalFull αL αQ` at `x` equals
`(symMatOfQuadCoeff αQ).toEuclideanLin.toContinuousLinearMap`. -/
theorem gradHessian_evalFull {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.gradHessian (evalFull αL αQ) x =
      (symMatOfQuadCoeff αQ).toEuclideanLin.toContinuousLinearMap := by
  rw [evalFull_eq_quadraticModel,
    Optimization.gradHessian_quadraticModel _ _ (isSymmetric_symMatOfQuadCoeff αQ) 0 x]

/-- Frobenius-to-coefficient operator norm bound:
`‖Optimization.gradHessian (evalFull αL αQ) x‖ ≤ √2 * ‖WithLp.toLp 2 αQ‖`. -/
theorem norm_gradHessian_evalFull_le {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Optimization.gradHessian (evalFull αL αQ) x‖ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 αQ‖ := by
  rw [gradHessian_evalFull]
  refine (Matrix.l2_opNorm_le_sqrt_sum_sq_entries (symMatOfQuadCoeff αQ)).trans ?_
  have hsym_sq : ∀ i j : Fin n,
      symMatOfQuadCoeff αQ i j ^ 2 = symMatOfQuadCoeff αQ j i ^ 2 := by
    intro i j
    have hsym := congrFun (congrFun (symMatOfQuadCoeff_isSymm αQ) i) j
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym]
  have hdiag_off := sum_symm_eq_diag_add_two_upper
    (fun i j ↦ symMatOfQuadCoeff αQ i j ^ 2) hsym_sq
  have hquad_eq : ∑ p : QuadIdx n, αQ p ^ 2 =
      ∑ i : Fin n, symMatOfQuadCoeff αQ i i ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), symMatOfQuadCoeff αQ i j ^ 2 := by
    rw [sum_quadIdx_eq (fun p ↦ αQ p ^ 2)]
    have hterm : ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (if h : i ≤ j then αQ ⟨(i, j), h⟩ ^ 2 else 0) =
        ∑ i : Fin n, (symMatOfQuadCoeff αQ i i ^ 2 +
          ∑ j ∈ Finset.univ.filter (i < ·), symMatOfQuadCoeff αQ i j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_Ici_split _ i]
      congr 1
      · simp [symMatOfQuadCoeff_apply_le]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        simp [hij.le, symMatOfQuadCoeff_apply_le]
    rw [hterm, Finset.sum_add_distrib]
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, symMatOfQuadCoeff αQ i j ^ 2 ≤
      2 * ∑ p : QuadIdx n, αQ p ^ 2 := by
    rw [hdiag_off, hquad_eq]
    have hnonneg : 0 ≤ ∑ i : Fin n, symMatOfQuadCoeff αQ i i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  calc Real.sqrt (∑ i : Fin n, ∑ j : Fin n, symMatOfQuadCoeff αQ i j ^ 2)
      ≤ Real.sqrt (2 * ∑ p : QuadIdx n, αQ p ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt 2 * Real.sqrt (∑ p : QuadIdx n, αQ p ^ 2) :=
        Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * ‖WithLp.toLp 2 αQ‖ := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, sq_abs]

/-- Representation of any element of `polynomialsDegLE (Fin n) 2` in the natural basis
`evalFull αL αQ`. -/
theorem exists_evalFull_eq_of_mem_polynomialsDegLE_two {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : m ∈ polynomialsDegLE (Fin n) 2) :
    ∃ (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ), m = evalFull αL αQ := by
  let pm : polynomialsDegLE (Fin n) 2 := ⟨m, hm⟩
  let c := (natFullBasis n).repr pm
  refine ⟨fun k ↦ c (Sum.inl k), fun p ↦ c (Sum.inr p), ?_⟩
  have hsum : ∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, c k • natFullBasis n k = pm :=
    (natFullBasis n).sum_repr pm
  ext x
  have hval := congrArg (fun f : polynomialsDegLE (Fin n) 2 ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) x)
    hsum.symm
  change m x = _ at hval
  rw [Submodule.coe_sum, Finset.sum_apply] at hval
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, coe_natFullBasis_apply] at hval
  rw [hval, evalFull_def, Fintype.sum_sum_type]
  simp [natFullVec]

/-- Representation of any element of `polynomialsDegLE (Fin n) 1` in the linear natural basis
`evalFull αL 0`. -/
theorem exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : m ∈ polynomialsDegLE (Fin n) 1) :
    ∃ αL : Fin 1 ⊕ Fin n → ℝ, m = evalFull αL 0 := by
  let pm : polynomialsDegLE (Fin n) 1 := ⟨m, hm⟩
  let c := (natLinearBasis n).repr pm
  refine ⟨c, ?_⟩
  have hsum : ∑ k : Fin 1 ⊕ Fin n, c k • natLinearBasis n k = pm :=
    (natLinearBasis n).sum_repr pm
  ext x
  have hval := congrArg (fun f : polynomialsDegLE (Fin n) 1 ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) x)
    hsum.symm
  change m x = _ at hval
  rw [Submodule.coe_sum, Finset.sum_apply] at hval
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, coe_natLinearBasis_apply] at hval
  rw [hval, evalFull_def]
  simp

/-- `Optimization.gradHessian` vanishes identically for polynomials of degree $\le 1$. -/
theorem gradHessian_eq_zero_of_mem_polynomialsDegLE_one {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : m ∈ polynomialsDegLE (Fin n) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.gradHessian m x = 0 := by
  obtain ⟨αL, rfl⟩ := exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one hm
  rw [gradHessian_evalFull, symMatOfQuadCoeff_zero, map_zero, map_zero]

/-- Constant-gradient property for `m ∈ polynomialsDegLE (Fin n) 1`. -/
theorem gradient_eq_of_mem_polynomialsDegLE_one {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : m ∈ polynomialsDegLE (Fin n) 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∇ m x = ∇ m y := by
  obtain ⟨αL, rfl⟩ := exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one hm
  simp [gradient_evalFull]

/-- Recentering identity for `evalFull αL αQ` around `y₀`:
`m x = m y₀ + ⟪∇ m y₀, x - y₀⟫ + (1 / 2) * ⟪x - y₀, H (x - y₀)⟫`. -/
theorem evalFull_sub_eq {n : ℕ} (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ)
    (y₀ x : EuclideanSpace ℝ (Fin n)) :
    evalFull αL αQ x - evalFull αL αQ y₀ =
      ⟪∇ (evalFull αL αQ) y₀, x - y₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - y₀, (symMatOfQuadCoeff αQ).toEuclideanLin (x - y₀)⟫_ℝ := by
  have hq := Optimization.quadraticModel_diff_eq (αL (Sum.inl 0))
    (WithLp.toLp 2 (fun i ↦ αL (Sum.inr i))) (isSymmetric_symMatOfQuadCoeff αQ) 0 x y₀
  rw [← evalFull_eq_quadraticModel] at hq
  simpa only [sub_zero, ← gradient_evalFull, LinearMap.coe_toContinuousLinearMap'] using hq

end QuadraticExpansion

section MonomialNormBounds

/-- Norm-squared bound on the quadratic basis vector:
`‖WithLp.toLp 2 (natQuadVec n z)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 4`. -/
theorem norm_sq_natQuadVec_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (natQuadVec n z)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_quadIdx_eq (fun p ↦ natQuadVec n z p ^ 2)]
  have hterm : ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
      (if h : i ≤ j then natQuadVec n z ⟨(i, j), h⟩ ^ 2 else 0) =
      ∑ i : Fin n, ((1 / 4 : ℝ) * (z i ^ 2) ^ 2 +
        ∑ j ∈ Finset.univ.filter (i < ·), z i ^ 2 * z j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_Ici_split _ i]
    congr 1
    · simp [natQuadVec_def]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      simp [hij.le, hij.ne, natQuadVec_def]; ring
  rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm_sq : ‖z‖ ^ 4 = (∑ i : Fin n, z i ^ 2) ^ 2 := by
    have hsq : ‖z‖ ^ 2 = ∑ i : Fin n, z i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hsq]
  have hsq_sum : (∑ i : Fin n, z i ^ 2) ^ 2 =
      ∑ i : Fin n, (z i ^ 2) ^ 2 +
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), z i ^ 2 * z j ^ 2 := by
    calc (∑ i : Fin n, z i ^ 2) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, z i ^ 2 * z j ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin n, (z i ^ 2) ^ 2 +
          2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), z i ^ 2 * z j ^ 2 := by
          rw [sum_symm_eq_diag_add_two_upper (fun i j ↦ z i ^ 2 * z j ^ 2)
            (fun _ _ ↦ mul_comm _ _)]
          simp_rw [← sq]
  rw [hnorm_sq, hsq_sum]
  have hnonneg : 0 ≤ ∑ i : Fin n, (z i ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Norm-squared bound on the shifted quadratic basis vector $\overline{\varphi}(z)$:
`‖WithLp.toLp 2 (natShiftedQuadVec n z)‖ ^ 2 ≤ ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 4`. -/
theorem norm_sq_natShiftedQuadVec_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (natShiftedQuadVec n z)‖ ^ 2 ≤ ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum_eq : ∑ k : Fin (quadDim n), natShiftedQuadVec n z k ^ 2 =
      ∑ i : Fin n, z i ^ 2 + ∑ p : QuadIdx n, natQuadVec n z p ^ 2 := by
    have heq : (∑ k : Fin (quadDim n), natShiftedQuadVec n z k ^ 2) =
        ∑ u : Fin n ⊕ QuadIdx n,
          (match u with | Sum.inl i => z i ^ 2 | Sum.inr p => natQuadVec n z p ^ 2) := by
      refine Fintype.sum_equiv (quadEquiv n) _ _ fun k ↦ ?_
      dsimp only [natShiftedQuadVec]
      cases quadEquiv n k <;> rfl
    rw [heq, Fintype.sum_sum_type]
  rw [hsum_eq]
  have hlin : ∑ i : Fin n, z i ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hquad := norm_sq_natQuadVec_le z
  rw [EuclideanSpace.norm_sq_eq] at hquad
  simp only [Real.norm_eq_abs, sq_abs] at hquad
  linarith

end MonomialNormBounds

section ModelMatrices

/-- General sample evaluation matrix $\mathbf{M}(\phi, \mathcal{Y})$ with entries
`M i k = φ k (y i)`. -/
def sampleMatrix {n p : ℕ} {ι : Type*} (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin (p + 1)) ι ℝ :=
  Matrix.of fun i k ↦ φ k (y i)

@[simp, grind =]
lemma sampleMatrix_apply {n p : ℕ} {ι : Type*} (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin (p + 1)) (k : ι) :
    sampleMatrix φ y i k = φ k (y i) := rfl

/-- Linear natural-basis evaluation matrix $\mathbf{M}(\overline{\phi}_L, \mathcal{Y}) \in
\mathbb{R}^{(p+1) \times (n+1)}$. -/
def sampleLinearMatrix {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (p + 1)) (Fin 1 ⊕ Fin n) ℝ :=
  sampleMatrix (fun k x ↦ natLinearVec n x k) y

@[simp, grind =]
lemma sampleLinearMatrix_apply {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (i : Fin (p + 1)) (k : Fin 1 ⊕ Fin n) :
    sampleLinearMatrix y i k = natLinearVec n (y i) k := rfl

/-- Quadratic natural-basis evaluation matrix $\mathbf{M}(\overline{\phi}_Q, \mathcal{Y}) \in
\mathbb{R}^{(p+1) \times \binom{n+1}{2}}$. -/
def sampleQuadMatrix {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (p + 1)) (QuadIdx n) ℝ :=
  sampleMatrix (fun k x ↦ natQuadVec n x k) y

@[simp, grind =]
lemma sampleQuadMatrix_apply {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (i : Fin (p + 1)) (k : QuadIdx n) :
    sampleQuadMatrix y i k = natQuadVec n (y i) k := rfl

/-- Underdetermined step matrix $\mathbf{L}_s \in \mathbb{R}^{p \times n}$ with rows
$(y^i - y^0)^T$ for $i = 1, \dots, p$. -/
def subdetStepMatrix {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (y (Fin.succ i) - y 0) j

@[simp, grind =]
lemma subdetStepMatrix_apply {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (i : Fin p) (j : Fin n) :
    subdetStepMatrix y i j = y (Fin.succ i) j - y 0 j := rfl

/-- Scaled underdetermined step matrix $\hat{\mathbf{L}}_s = \delta^{-1} \mathbf{L}_s$. -/
def scaledSubdetStepMatrix {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Matrix (Fin p) (Fin n) ℝ :=
  δ⁻¹ • subdetStepMatrix y

lemma scaledSubdetStepMatrix_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) :
    scaledSubdetStepMatrix y δ = δ⁻¹ • subdetStepMatrix y := rfl

@[simp, grind =]
lemma scaledSubdetStepMatrix_apply {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (i : Fin p) (j : Fin n) :
    scaledSubdetStepMatrix y δ i j = δ⁻¹ * (y (Fin.succ i) j - y 0 j) := rfl

/-- Determined linear step matrix $\mathbf{L}_L \in \mathbb{R}^{n \times n}$. -/
def linearStepMatrix {n : ℕ} (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  subdetStepMatrix y

lemma linearStepMatrix_def {n : ℕ} (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    linearStepMatrix y = subdetStepMatrix y := rfl

/-- Scaled determined linear step matrix $\hat{\mathbf{L}}_L = \delta^{-1} \mathbf{L}_L$. -/
def scaledLinearStepMatrix {n : ℕ} (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  scaledSubdetStepMatrix y δ

lemma scaledLinearStepMatrix_def {n : ℕ} (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    scaledLinearStepMatrix y δ = scaledSubdetStepMatrix y δ := rfl

/-- Determined quadratic step matrix $\mathbf{L}_Q \in \mathbb{R}^{q \times q}$ with rows
$\overline{\varphi}(y^i - y^0)^T$ for $i = 1, \dots, q$. -/
def quadStepMatrix {n : ℕ} (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (quadDim n)) (Fin (quadDim n)) ℝ :=
  Matrix.of fun i k ↦ natShiftedQuadVec n (y (Fin.succ i) - y 0) k

@[simp, grind =]
lemma quadStepMatrix_apply {n : ℕ} (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n))
    (i k : Fin (quadDim n)) :
    quadStepMatrix y i k = natShiftedQuadVec n (y (Fin.succ i) - y 0) k := rfl

/-- Diagonal scaling matrix $\mathrm{diag}(\delta^{-1} I_n, \delta^{-2} I_{q-n})$ on
`Fin (quadDim n)`. -/
def quadInvScaleDiag (n : ℕ) (δ : ℝ) : Matrix (Fin (quadDim n)) (Fin (quadDim n)) ℝ :=
  Matrix.diagonal fun k ↦ match quadEquiv n k with
    | Sum.inl _ => δ⁻¹
    | Sum.inr _ => (δ ^ 2)⁻¹

/-- Scaled determined quadratic step matrix
$\hat{\mathbf{L}}_Q = \mathbf{L}_Q \mathrm{diag}(\mathbf{D}_L^{-1}, \mathbf{D}_Q^{-1})$. -/
def scaledQuadStepMatrix {n : ℕ} (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Matrix (Fin (quadDim n)) (Fin (quadDim n)) ℝ :=
  quadStepMatrix y * quadInvScaleDiag n δ

lemma scaledQuadStepMatrix_def {n : ℕ} (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) :
    scaledQuadStepMatrix y δ = quadStepMatrix y * quadInvScaleDiag n δ := rfl

/-- Scaling identity: $\hat{\mathbf{L}}_Q(\mathcal{Y}, \delta) = \mathbf{L}_Q(\hat{\mathcal{Y}})$
where $\hat{y}^i = \delta^{-1}(y^i - y^0)$. -/
theorem scaledQuadStepMatrix_eq_quadStepMatrix_scaled {n : ℕ}
    (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    scaledQuadStepMatrix y δ = quadStepMatrix (fun i ↦ δ⁻¹ • (y i - y 0)) := by
  ext i k
  simp only [scaledQuadStepMatrix_def, quadInvScaleDiag, Matrix.mul_diagonal, quadStepMatrix_apply,
    natShiftedQuadVec_def]
  have hsub : δ⁻¹ • (y (Fin.succ i) - y 0) - δ⁻¹ • (y 0 - y 0) = δ⁻¹ • (y (Fin.succ i) - y 0) := by
    simp
  rw [hsub]
  cases hk : quadEquiv n k with
  | inl j => simp [mul_comm]
  | inr p =>
    simp only [natQuadVec_def, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring

lemma isUnit_quadStepMatrix_iff_scaled {n : ℕ}
    (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) :
    IsUnit (quadStepMatrix y) ↔ IsUnit (scaledQuadStepMatrix y δ) := by
  have hdet_unit : IsUnit (quadInvScaleDiag n δ).det := by
    rw [quadInvScaleDiag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    cases quadEquiv n k with
    | inl _ => exact inv_ne_zero hδ
    | inr _ => exact inv_ne_zero (pow_ne_zero 2 hδ)
  have hdiag_unit : IsUnit (quadInvScaleDiag n δ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
  rw [scaledQuadStepMatrix_def]
  constructor
  · intro h; exact h.mul hdiag_unit
  · intro h
    have hinv : quadStepMatrix y = (quadStepMatrix y * quadInvScaleDiag n δ) *
        (quadInvScaleDiag n δ)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.mul_one]
    rw [hinv]
    exact h.mul ((Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_nonsing_inv]; exact hdet_unit.ringInverse))

lemma scaledLinearStepMatrix_eq_linearStepMatrix_scaled {n : ℕ}
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    scaledLinearStepMatrix y δ = linearStepMatrix (fun i ↦ δ⁻¹ • (y i - y 0)) := by
  ext i j
  simp [scaledLinearStepMatrix_def, linearStepMatrix_def, scaledSubdetStepMatrix_apply,
    subdetStepMatrix_apply, mul_sub]

lemma scaledSubdetStepMatrix_eq_subdetStepMatrix_scaled {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    scaledSubdetStepMatrix y δ = subdetStepMatrix (fun i ↦ δ⁻¹ • (y i - y 0)) := by
  ext i j
  simp [scaledSubdetStepMatrix_apply, subdetStepMatrix_apply, mul_sub]

/-- Elementary block matrix $\mathbf{E}^{-1} = \begin{pmatrix} 1 & 0 \\ e & I_p \end{pmatrix}$. -/
def elemShiftInvMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then 1 else 0

/-- Elementary block matrix $\mathbf{E} = \begin{pmatrix} 1 & 0 \\ -e & I_p \end{pmatrix}$. -/
def elemShiftMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0

private lemma zero_ne_succ_fin {p : ℕ} (x : Fin p) : (0 : Fin (p + 1)) ≠ x.succ :=
  (Fin.succ_ne_zero x).symm

lemma elemShiftMatrix_mul_inv (p : ℕ) :
    elemShiftMatrix p * elemShiftInvMatrix p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [elemShiftMatrix, elemShiftInvMatrix, zero_ne_succ_fin]
  · simp [elemShiftMatrix, elemShiftInvMatrix, zero_ne_succ_fin]
  · simp [elemShiftMatrix, elemShiftInvMatrix, Fin.succ_ne_zero, Fin.succ_inj]
  · simp [elemShiftMatrix, elemShiftInvMatrix, Fin.succ_ne_zero, zero_ne_succ_fin, Fin.succ_inj]

lemma elemShiftInvMatrix_mul (p : ℕ) :
    elemShiftInvMatrix p * elemShiftMatrix p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [elemShiftInvMatrix, elemShiftMatrix, zero_ne_succ_fin]
  · simp [elemShiftInvMatrix, elemShiftMatrix, zero_ne_succ_fin]
  · simp [elemShiftInvMatrix, elemShiftMatrix, Fin.succ_ne_zero, Fin.succ_inj]
  · simp [elemShiftInvMatrix, elemShiftMatrix, Fin.succ_ne_zero, zero_ne_succ_fin, Fin.succ_inj]

lemma isUnit_elemShiftMatrix (p : ℕ) : IsUnit (elemShiftMatrix p) :=
  ⟨⟨elemShiftMatrix p, elemShiftInvMatrix p, elemShiftMatrix_mul_inv p, elemShiftInvMatrix_mul p⟩,
    rfl⟩

lemma isUnit_elemShiftInvMatrix (p : ℕ) : IsUnit (elemShiftInvMatrix p) :=
  ⟨⟨elemShiftInvMatrix p, elemShiftMatrix p, elemShiftInvMatrix_mul p, elemShiftMatrix_mul_inv p⟩,
    rfl⟩

/-- Block matrix `[[1, (y 0)ᵀ], [0, L_s]]` factoring the linear sample evaluation matrix. -/
def shiftedLinearStepBlock {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (p + 1)) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.of fun i k ↦
    Fin.cases
      (fun _ ↦ match k with | Sum.inl _ => 1 | Sum.inr j => y 0 j)
      (fun i' _ ↦ match k with | Sum.inl _ => 0 | Sum.inr j => subdetStepMatrix y i' j)
      i ()

/-- Block factorization $\mathbf{M}(\overline{\phi}_L, \mathcal{Y}) = \mathbf{E}^{-1}
\begin{pmatrix} 1 & (y^0)^T \\ 0 & \mathbf{L}_s \end{pmatrix}$. -/
theorem sampleLinearMatrix_eq_elemShiftInv_mul {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    sampleLinearMatrix y = elemShiftInvMatrix p * shiftedLinearStepBlock y := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ, sampleLinearMatrix_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · cases k with
    | inl _ => simp [elemShiftInvMatrix, shiftedLinearStepBlock, zero_ne_succ_fin]
    | inr j => simp [elemShiftInvMatrix, shiftedLinearStepBlock, zero_ne_succ_fin]
  · cases k with
    | inl _ => simp [elemShiftInvMatrix, shiftedLinearStepBlock, Fin.succ_ne_zero, Fin.succ_inj]
    | inr j =>
      simp [elemShiftInvMatrix, shiftedLinearStepBlock, subdetStepMatrix_apply,
        Fin.succ_ne_zero, Fin.succ_inj]

/-- Scaled product identity $\mathbf{E} \cdot \mathbf{M}(\overline{\phi}_L, \mathcal{Y}) =
\begin{pmatrix} 1 & (y^0)^T \\ 0 & \mathbf{L}_s \end{pmatrix}$. -/
theorem elemShiftMatrix_mul_sampleLinearMatrix {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    elemShiftMatrix p * sampleLinearMatrix y = shiftedLinearStepBlock y := by
  rw [sampleLinearMatrix_eq_elemShiftInv_mul, ← Matrix.mul_assoc, elemShiftMatrix_mul_inv,
    Matrix.one_mul]

/-- Explicit formula for `(elemShiftInvMatrix p)ᵀ *ᵥ v`:
its `0`-th entry is `∑ j, v j` and its `(Fin.succ i)`-th entry is `v (Fin.succ i)`. -/
theorem elemShiftInvMatrix_transpose_mulVec {p : ℕ} (v : Fin (p + 1) → ℝ) :
    (elemShiftInvMatrix p)ᵀ *ᵥ v = Fin.cases (∑ j : Fin (p + 1), v j) (fun i ↦ v i.succ) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp [elemShiftInvMatrix]
  · rw [Fin.sum_univ_succ]
    simp [elemShiftInvMatrix, Fin.succ_ne_zero, zero_ne_succ_fin, Fin.succ_inj]

end ModelMatrices

end Papers.arxiv_2205_11358

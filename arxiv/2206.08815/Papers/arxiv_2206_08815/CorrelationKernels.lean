module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.Ensembles

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Orthogonal Kernel $K_N$ and Skew-Orthogonal Polynomials and Pre-Kernels

This module formalizes under standard Lean axioms the determinantal correlation kernel $K_N$
and the skew-orthogonal polynomials $q_m$, skew-norms $s_k$, coefficients $a_k$, and skew
pre-kernels $G_N$ and $\kappa_N$ for rotationally invariant planar Coulomb gas ensembles:

- Complex ($\beta = 2$) planar kernel $K_N(z, w)$, Hermitian symmetry, reproducing identity
  $\int_{\mathbb{C}} K_N(z, u) K_N(u, w)\,dA(u) = K_N(z, w)$, and normalization
  $\int_{\mathbb{C}} K_N(z, z)\,dA(z) = N$;
- Planar monic skew-orthogonal polynomials $q_m(z)$, conjugation equivariance, monic
  unitriangularity (Vandermonde determinant equality), skew-norms $s_k = 2 h_{2k+1}$, and
  moment-ratio coefficients $a_m$ satisfying $a_m a_{m+1} = \frac{1}{2 h_{m+1}}$;
- Asymmetric pre-kernel $G_N(z, w)$ and its triangular double-sum representation, antisymmetric
  skew pre-kernel $\kappa_N(z, w) = G_N(z, w) - G_N(w, z)$, skew-orthogonality of $q_m$,
  normalization $\int_{\mathbb{C}} (\bar{w} - w) e^{-N g(|w|)} \kappa_N(w, \bar{w})\,dA(w) = N$,
  and reproducing kernel identity for $\kappa_N$.

## Main declarations

- `Papers.arxiv_2206_08815.planarKernel`, `Papers.arxiv_2206_08815.planarKernel_conj_symm`,
  `Papers.arxiv_2206_08815.integral_planarKernel_mul`,
  `Papers.arxiv_2206_08815.integral_planarKernel_diag`
- `Papers.arxiv_2206_08815.skewPoly`, `Papers.arxiv_2206_08815.conj_skewPoly`,
  `Papers.arxiv_2206_08815.det_skewPoly_eq_vandermonde`
- `Papers.arxiv_2206_08815.skewNorm`, `Papers.arxiv_2206_08815.skewCoeff`,
  `Papers.arxiv_2206_08815.skewCoeff_mul_succ`
- `Papers.arxiv_2206_08815.skewPreKernelG`,
  `Papers.arxiv_2206_08815.skewPreKernelG_eq_double_sum`,
  `Papers.arxiv_2206_08815.skewPreKernel`,
  `Papers.arxiv_2206_08815.integral_skewPoly_odd_even_skewInner`,
  `Papers.arxiv_2206_08815.integral_skewPreKernel_conj_diag`,
  `Papers.arxiv_2206_08815.integral_skewPreKernel_reproducing`

## Source correspondence

- `ABEv2.tex`, Section 2.1–2.2 (`\subsection{Correlation
  kernels}`, lines 875–964 and 1020–1028).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix Polynomial
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### 1. Planar orthogonal kernel $K_N$ -/

/-- Determinantal correlation kernel
$K_N(z, w) = e^{-\frac{N}{2}(g(|z|) + g(|w|))} \sum_{j=0}^{N-1} \frac{(z \bar{w})^j}{h_j}$
of the planar complex ($\beta = 2$) Coulomb gas ensemble. -/
def planarKernel (N : ℕ) (g : ℝ → EReal) (z w : ℂ) : ℂ :=
  ((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
    ∑ j ∈ Finset.range N, (z * starRingEnd ℂ w) ^ j / (planarMoment N g j : ℂ)

theorem planarKernel_def (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    planarKernel N g z w =
      ((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
        ∑ j ∈ Finset.range N, (z * starRingEnd ℂ w) ^ j / (planarMoment N g j : ℂ) := by rfl

/-- Hermitian symmetry $K_N(w, z) = \overline{K_N(z, w)}$ of the planar correlation kernel. -/
theorem planarKernel_conj_symm (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    planarKernel N g w z = starRingEnd ℂ (planarKernel N g z w) := by
  simp [planarKernel, mul_comm]

/-- Reproducing kernel identity $\int_{\mathbb{C}} K_N(z, u) K_N(u, w)\,dA(u) = K_N(z, w)$. -/
theorem integral_planarKernel_mul {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (z w : ℂ) :
    ∫ u, planarKernel N g z u * planarKernel N g u w ∂planarAreaMeasure =
      planarKernel N g z w := by
  have hfun (u : ℂ) : planarKernel N g z u * planarKernel N g u w =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
          (z ^ j / (planarMoment N g j : ℂ)) *
          ((starRingEnd ℂ w) ^ k / (planarMoment N g k : ℂ))) *
        (u ^ k * (starRingEnd ℂ u) ^ j * (boltzmannWeight N g u : ℂ)) := by
    have hprod :
        (((halfBoltzmannWeight N g z * halfBoltzmannWeight N g u : ℝ) : ℂ) *
          ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ)) =
        ((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
          (boltzmannWeight N g u : ℂ) := by
      rw [← mul_self_halfBoltzmannWeight N g u]; push_cast; ring
    simp only [planarKernel]
    calc
      (((halfBoltzmannWeight N g z * halfBoltzmannWeight N g u : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N, (z * starRingEnd ℂ u) ^ j / (planarMoment N g j : ℂ)) *
        (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N, (u * starRingEnd ℂ w) ^ k / (planarMoment N g k : ℂ))
        = (((halfBoltzmannWeight N g z * halfBoltzmannWeight N g u : ℝ) : ℂ) *
            ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ)) *
            ((∑ j ∈ Finset.range N, (z * starRingEnd ℂ u) ^ j / (planarMoment N g j : ℂ)) *
              ∑ k ∈ Finset.range N, (u * starRingEnd ℂ w) ^ k / (planarMoment N g k : ℂ)) := by ring
      _ = _ := by
        rw [hprod, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, mul_pow]; ring
  simp_rw [hfun]
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ ?_]
  · simp only [planarKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [integral_finsetSum _ fun k hk ↦ ?_]
    · simp_rw [integral_const_mul, integral_univ_pow_mul_conj_pow]
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        have hne : (planarMoment N g j : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (h.planarMoment_ne_zero hjN)
        rw [mul_pow]; field_simp [hne]
      · intro k _ hkj; simp [hkj]
      · intro hj_not; exact (hj_not hj).elim
    · have hkN : _ < N := Finset.mem_range.mp hk
      exact (h.integrable_pow_mul_conj_pow (by omega)).const_mul _
  · have hjN : j < N := Finset.mem_range.mp hj
    have hkN : k < N := Finset.mem_range.mp hk
    exact (h.integrable_pow_mul_conj_pow (by omega)).const_mul _

/-- Normalization $\int_{\mathbb{C}} K_N(z, z)\,dA(z) = N$ of the planar correlation kernel. -/
theorem integral_planarKernel_diag {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g) :
    ∫ z, planarKernel N g z z ∂planarAreaMeasure = (N : ℂ) := by
  have hfun (z : ℂ) : planarKernel N g z z =
      ∑ j ∈ Finset.range N, (1 / (planarMoment N g j : ℂ)) *
        (z ^ j * (starRingEnd ℂ z) ^ j * (boltzmannWeight N g z : ℂ)) := by
    simp only [planarKernel, mul_self_halfBoltzmannWeight, Finset.mul_sum, mul_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfun]
  rw [integral_finsetSum _ fun j hj ↦ ?_]
  · simp_rw [integral_const_mul, integral_univ_pow_mul_conj_pow, ite_true]
    have h1 : ∀ j ∈ Finset.range N,
        (1 / (planarMoment N g j : ℂ)) * (planarMoment N g j : ℂ) = 1 := fun j hj ↦
      one_div_mul_cancel (Complex.ofReal_ne_zero.mpr (h.planarMoment_ne_zero
        (Finset.mem_range.mp hj)))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hjN : j < N := Finset.mem_range.mp hj
    exact (h.integrable_pow_mul_conj_pow (by omega)).const_mul _

/-! ### 2. Skew-orthogonal polynomials, coefficients $a_m$, and skew pre-kernels -/

private def skewRatioProd (N : ℕ) (g : ℝ → EReal) (l m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m,
    planarMoment N g (2 * l + 2 * j + 2) / planarMoment N g (2 * l + 2 * j + 1)

private theorem skewRatioProd_zero (N : ℕ) (g : ℝ → EReal) (l : ℕ) :
    skewRatioProd N g l 0 = 1 := by simp [skewRatioProd]

private theorem skewRatioProd_succ_left (N : ℕ) (g : ℝ → EReal) (l d : ℕ) :
    skewRatioProd N g l (d + 1) =
      (planarMoment N g (2 * l + 2) / planarMoment N g (2 * l + 1)) *
        skewRatioProd N g (l + 1) d := by
  unfold skewRatioProd
  rw [Finset.prod_range_succ', mul_comm]
  simp only [mul_zero, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show 2 * l + 2 * (j + 1) + 2 = 2 * (l + 1) + 2 * j + 2 by omega,
    show 2 * l + 2 * (j + 1) + 1 = 2 * (l + 1) + 2 * j + 1 by omega]

/-- Planar monic skew-orthogonal polynomials $q_m(z)$ for a rotationally invariant potential:
$q_{2k+1}(z) = z^{2k+1}$ and
$q_{2k}(z) = z^{2k} + \sum_{l=0}^{k-1} z^{2l} \prod_{j=0}^{k-l-1} \frac{h_{2l+2j+2}}{h_{2l+2j+1}}$.
-/
def skewPoly (N : ℕ) (g : ℝ → EReal) (m : ℕ) (z : ℂ) : ℂ :=
  if m % 2 = 0 then
    let k := m / 2
    z ^ (2 * k) + ∑ l ∈ Finset.range k, z ^ (2 * l) *
      ∏ j ∈ Finset.range (k - l),
        (planarMoment N g (2 * l + 2 * j + 2) : ℂ) /
          (planarMoment N g (2 * l + 2 * j + 1) : ℂ)
  else z ^ m

theorem skewPoly_def (N : ℕ) (g : ℝ → EReal) (m : ℕ) (z : ℂ) :
    skewPoly N g m z =
      if m % 2 = 0 then
        let k := m / 2
        z ^ (2 * k) + ∑ l ∈ Finset.range k, z ^ (2 * l) *
          ∏ j ∈ Finset.range (k - l),
            (planarMoment N g (2 * l + 2 * j + 2) : ℂ) /
              (planarMoment N g (2 * l + 2 * j + 1) : ℂ)
      else z ^ m := by rfl

@[simp, grind =]
theorem skewPoly_two_mul_add_one (N : ℕ) (g : ℝ → EReal) (k : ℕ) (z : ℂ) :
    skewPoly N g (2 * k + 1) z = z ^ (2 * k + 1) := by simp [skewPoly]

@[simp, grind =]
theorem skewPoly_two_mul (N : ℕ) (g : ℝ → EReal) (k : ℕ) (z : ℂ) :
    skewPoly N g (2 * k) z =
      z ^ (2 * k) + ∑ l ∈ Finset.range k, z ^ (2 * l) *
        ∏ j ∈ Finset.range (k - l),
          (planarMoment N g (2 * l + 2 * j + 2) : ℂ) /
            (planarMoment N g (2 * l + 2 * j + 1) : ℂ) := by
  have hd : (2 * k) / 2 = k := by omega
  simp [skewPoly, hd]

private theorem skewPoly_two_mul_eq_sum_range_succ (N : ℕ) (g : ℝ → EReal) (k : ℕ) (z : ℂ) :
    skewPoly N g (2 * k) z =
      ∑ l ∈ Finset.range (k + 1), (skewRatioProd N g l (k - l) : ℂ) * z ^ (2 * l) := by
  rw [skewPoly_two_mul, Finset.sum_range_succ, Nat.sub_self, skewRatioProd_zero,
    Complex.ofReal_one, one_mul, add_comm]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  unfold skewRatioProd; push_cast; ring

/-- Complex conjugation equivariance $\overline{q_m(z)} = q_m(\bar{z})$ of `skewPoly`. -/
theorem conj_skewPoly (N : ℕ) (g : ℝ → EReal) (m : ℕ) (z : ℂ) :
    starRingEnd ℂ (skewPoly N g m z) = skewPoly N g m (starRingEnd ℂ z) := by
  by_cases hm : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩; simp [skewPoly_two_mul]
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩; simp

private def skewPolynomial (N : ℕ) (g : ℝ → EReal) (m : ℕ) : ℂ[X] :=
  if m % 2 = 0 then
    let k := m / 2
    X ^ (2 * k) + ∑ l ∈ Finset.range k, C (skewRatioProd N g l (k - l) : ℂ) * X ^ (2 * l)
  else X ^ m

private theorem eval_skewPolynomial (N : ℕ) (g : ℝ → EReal) (m : ℕ) (z : ℂ) :
    (skewPolynomial N g m).eval z = skewPoly N g m z := by
  by_cases hm : m % 2 = 0
  · simp only [skewPolynomial, skewPoly, hm, ite_true, eval_add, eval_pow, eval_X, eval_finsetSum,
      eval_mul, eval_C]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    unfold skewRatioProd; push_cast; ring
  · simp [skewPolynomial, skewPoly, hm]

private theorem monic_and_natDegree_skewPolynomial (N : ℕ) (g : ℝ → EReal) (m : ℕ) :
    (skewPolynomial N g m).Monic ∧ (skewPolynomial N g m).natDegree = m := by
  by_cases hm : m % 2 = 0
  · let k := m / 2
    have hmk : 2 * k = m := by omega
    rcases eq_or_ne k 0 with hk0 | hk0
    · have hm0 : m = 0 := by omega
      subst hm0; simp [skewPolynomial]
    · have hdeg : (∑ l ∈ Finset.range k,
          C (skewRatioProd N g l (k - l) : ℂ) * (X : ℂ[X]) ^ (2 * l)).degree <
          ((X : ℂ[X]) ^ (2 * k)).degree := by
        rw [degree_X_pow]
        have hle : (∑ l ∈ Finset.range k,
            C (skewRatioProd N g l (k - l) : ℂ) * (X : ℂ[X]) ^ (2 * l)).degree ≤
            ((2 * k - 1 : ℕ) : WithBot ℕ) := by
          refine (degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun l hl ↦ ?_)
          have hlk : l < k := Finset.mem_range.mp hl
          exact (degree_C_mul_X_pow_le _ _).trans
            (WithBot.coe_le_coe.mpr (by omega : 2 * l ≤ 2 * k - 1))
        exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (by omega : 2 * k - 1 < 2 * k))
      have hpoly : skewPolynomial N g m =
          X ^ (2 * k) + ∑ l ∈ Finset.range k,
            C (skewRatioProd N g l (k - l) : ℂ) * X ^ (2 * l) := by simp [skewPolynomial, hm, k]
      rw [hpoly]
      exact ⟨(monic_X_pow (2 * k)).add_of_left hdeg,
        by rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow, hmk]⟩
  · simp [skewPolynomial, hm]

/-- Monic unitriangularity of `skewPoly`: the evaluation matrix $[q_m(\zeta_r)]_{r, m < M}$ has the
same determinant as the Vandermonde matrix $[\zeta_r^m]_{r, m < M}$ (in particular for $M = 2N$). -/
theorem det_skewPoly_eq_vandermonde {M : ℕ} (N : ℕ) (g : ℝ → EReal) (ζ : Fin M → ℂ) :
    (Matrix.of fun r m : Fin M ↦ skewPoly N g m.1 (ζ r)).det = (Matrix.vandermonde ζ).det := by
  rw [show (Matrix.of fun r m : Fin M ↦ skewPoly N g m.1 (ζ r)) =
      Matrix.of fun r m : Fin M ↦ (skewPolynomial N g m.1).eval (ζ r) by
    ext r m; rw [of_apply, of_apply, eval_skewPolynomial]]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde ζ
    (fun m : Fin M ↦ skewPolynomial N g m.1)
    (fun m ↦ (monic_and_natDegree_skewPolynomial N g m.1).2)
    (fun m ↦ (monic_and_natDegree_skewPolynomial N g m.1).1)).symm

/-- Skew-orthogonal normalization constant $s_k = 2 h_{2k+1}$. -/
def skewNorm (N : ℕ) (g : ℝ → EReal) (k : ℕ) : ℝ := 2 * planarMoment N g (2 * k + 1)

theorem skewNorm_def (N : ℕ) (g : ℝ → EReal) (k : ℕ) :
    skewNorm N g k = 2 * planarMoment N g (2 * k + 1) := by rfl

/-- Auxiliary moment-ratio coefficients $a_m$ (`ABEv2.tex`, line 936):
$a_{2k+1} = \frac{1}{\sqrt{2}} \prod_{j=0}^k \frac{h_{2j}}{h_{2j+1}}$ and
$a_{2l} = \frac{1}{\sqrt{2}\, h_0} \prod_{j=0}^{l-1} \frac{h_{2j+1}}{h_{2j+2}}$. -/
def skewCoeff (N : ℕ) (g : ℝ → EReal) (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    let l := m / 2
    (1 / (Real.sqrt 2 * planarMoment N g 0)) *
      ∏ j ∈ Finset.range l, planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)
  else
    let k := m / 2
    (1 / Real.sqrt 2) *
      ∏ j ∈ Finset.range (k + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 1)

theorem skewCoeff_def (N : ℕ) (g : ℝ → EReal) (m : ℕ) :
    skewCoeff N g m =
      if m % 2 = 0 then
        let l := m / 2
        (1 / (Real.sqrt 2 * planarMoment N g 0)) *
          ∏ j ∈ Finset.range l, planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)
      else
        let k := m / 2
        (1 / Real.sqrt 2) *
          ∏ j ∈ Finset.range (k + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 1) := by
  rfl

@[simp, grind =]
theorem skewCoeff_two_mul (N : ℕ) (g : ℝ → EReal) (l : ℕ) :
    skewCoeff N g (2 * l) =
      (1 / (Real.sqrt 2 * planarMoment N g 0)) *
        ∏ j ∈ Finset.range l, planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2) := by
  have hd : (2 * l) / 2 = l := by omega
  simp [skewCoeff, hd]

@[simp, grind =]
theorem skewCoeff_two_mul_add_one (N : ℕ) (g : ℝ → EReal) (k : ℕ) :
    skewCoeff N g (2 * k + 1) =
      (1 / Real.sqrt 2) *
        ∏ j ∈ Finset.range (k + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 1) := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [skewCoeff, hd]

private theorem prod_moment_odd_base (N : ℕ) (g : ℝ → EReal) :
    ∀ l : ℕ, (∀ j ≤ 2 * l, 0 < planarMoment N g j) →
      (∏ j ∈ Finset.range (l + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 1)) =
        (planarMoment N g 0 / planarMoment N g (2 * l + 1)) *
          ∏ j ∈ Finset.range l, planarMoment N g (2 * j + 2) / planarMoment N g (2 * j + 1)
  | 0, _ => by simp
  | m + 1, hpos => by
      rw [Finset.prod_range_succ, prod_moment_odd_base N g m fun j hj ↦ hpos j (by omega),
        Finset.prod_range_succ]
      have hm1 : planarMoment N g (2 * m + 1) ≠ 0 := (hpos (2 * m + 1) (by omega)).ne'
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hidx]; field_simp [hm1]

private theorem prod_moment_even_base (N : ℕ) (g : ℝ → EReal) :
    ∀ k : ℕ, (∀ j ≤ 2 * k, 0 < planarMoment N g j) →
      (∏ j ∈ Finset.range (k + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 2)) =
        planarMoment N g 0 / planarMoment N g (2 * (k + 1))
  | 0, _ => by simp
  | r + 1, hpos => by
      rw [Finset.prod_range_succ, prod_moment_even_base N g r fun j hj ↦ hpos j (by omega)]
      have hne : planarMoment N g (2 * (r + 1)) ≠ 0 := (hpos (2 * (r + 1)) (by omega)).ne'
      have hidx : 2 * (r + 1 + 1) = 2 * (r + 1) + 2 := by omega
      rw [hidx]; field_simp [hne]

private theorem skewCoeff_odd_mul_even {N : ℕ} {g : ℝ → EReal} {k l : ℕ} (hlk : l ≤ k)
    (hpos : ∀ j ≤ 2 * l, 0 < planarMoment N g j) :
    skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) =
      (1 / (2 * planarMoment N g (2 * k + 1))) * skewRatioProd N g l (k - l) := by
  rw [skewCoeff_two_mul_add_one, skewCoeff_two_mul]
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
  rw [Nat.add_sub_cancel_left]
  have hsplit : ∀ d : ℕ, ∏ j ∈ Finset.range (l + d + 1),
      planarMoment N g (2 * j) / planarMoment N g (2 * j + 1) =
      (planarMoment N g 0 / planarMoment N g (2 * (l + d) + 1)) *
        (∏ j ∈ Finset.range l, planarMoment N g (2 * j + 2) / planarMoment N g (2 * j + 1)) *
        skewRatioProd N g l d := by
    intro d'
    induction d' with
    | zero => simpa [skewRatioProd_zero] using prod_moment_odd_base N g l hpos
    | succ d' ihd =>
      rw [show l + (d' + 1) + 1 = (l + d' + 1) + 1 by omega, Finset.prod_range_succ, ihd]
      unfold skewRatioProd
      rw [Finset.prod_range_succ]
      have ha : 2 * (l + d' + 1) = 2 * l + 2 * d' + 2 := by omega
      have hb : 2 * (l + d') + 1 = 2 * l + 2 * d' + 1 := by omega
      have hc : 2 * (l + (d' + 1)) + 1 = 2 * l + 2 * d' + 2 + 1 := by omega
      rw [ha, hb, hc]
      by_cases hne : planarMoment N g (2 * l + 2 * d' + 1) = 0
      · simp [hne]
      · field_simp [hne]
  rw [hsplit d]
  have hp_cancel :
      (∏ j ∈ Finset.range l, planarMoment N g (2 * j + 2) / planarMoment N g (2 * j + 1)) *
        (∏ j ∈ Finset.range l, planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)) =
      1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjlt : j < l := Finset.mem_range.mp hj
    have h1 : planarMoment N g (2 * j + 1) ≠ 0 := (hpos (2 * j + 1) (by omega)).ne'
    have h2 : planarMoment N g (2 * j + 2) ≠ 0 := (hpos (2 * j + 2) (by omega)).ne'
    field_simp [h1, h2]
  have h0ne : planarMoment N g 0 ≠ 0 := (hpos 0 (by omega)).ne'
  calc
    1 / Real.sqrt 2 *
        (planarMoment N g 0 / planarMoment N g (2 * (l + d) + 1) *
          (∏ j ∈ Finset.range l, planarMoment N g (2 * j + 2) / planarMoment N g (2 * j + 1)) *
          skewRatioProd N g l d) *
        (1 / (Real.sqrt 2 * planarMoment N g 0) *
          ∏ j ∈ Finset.range l, planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2))
      = (1 / (Real.sqrt 2 * Real.sqrt 2)) * (planarMoment N g 0 / planarMoment N g 0) *
          (1 / planarMoment N g (2 * (l + d) + 1)) *
          ((∏ j ∈ Finset.range l, planarMoment N g (2 * j + 2) / planarMoment N g (2 * j + 1)) *
            ∏ j ∈ Finset.range l, planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)) *
          skewRatioProd N g l d := by ring
    _ = 1 / (2 * planarMoment N g (2 * (l + d) + 1)) * skewRatioProd N g l d := by
        rw [hsqrt, div_self h0ne, hp_cancel]; ring

/-- Adjacent product identity $a_m a_{m+1} = \frac{1}{2 h_{m+1}}$ (`\eqref{ak ak+1 hk+1}`) when
$h_0, \dots, h_{m+1} > 0$. -/
theorem skewCoeff_mul_succ {N : ℕ} {g : ℝ → EReal} {m : ℕ}
    (hpos : ∀ j ≤ m + 1, 0 < planarMoment N g j) :
    skewCoeff N g m * skewCoeff N g (m + 1) = 1 / (2 * planarMoment N g (m + 1)) := by
  by_cases hm : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    rw [mul_comm, skewCoeff_odd_mul_even le_rfl (fun j hj ↦ hpos j (by omega)),
      Nat.sub_self, skewRatioProd_zero, mul_one]
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, skewCoeff_two_mul_add_one, skewCoeff_two_mul]
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hnum_den :
        (∏ j ∈ Finset.range (k + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 1)) *
          (∏ j ∈ Finset.range (k + 1),
            planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)) =
        planarMoment N g 0 / planarMoment N g (2 * (k + 1)) := by
      rw [← Finset.prod_mul_distrib]
      have hsimp : ∀ j ∈ Finset.range (k + 1),
          (planarMoment N g (2 * j) / planarMoment N g (2 * j + 1)) *
            (planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)) =
          planarMoment N g (2 * j) / planarMoment N g (2 * j + 2) := by
        intro j hj
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        have hne : planarMoment N g (2 * j + 1) ≠ 0 := (hpos (2 * j + 1) (by omega)).ne'
        field_simp [hne]
      rw [Finset.prod_congr rfl hsimp]
      exact prod_moment_even_base N g k fun j hj ↦ hpos j (by omega)
    have h0ne : planarMoment N g 0 ≠ 0 := (hpos 0 (by omega)).ne'
    calc
      1 / Real.sqrt 2 *
          (∏ j ∈ Finset.range (k + 1), planarMoment N g (2 * j) / planarMoment N g (2 * j + 1)) *
          (1 / (Real.sqrt 2 * planarMoment N g 0) *
            ∏ j ∈ Finset.range (k + 1),
              planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2))
        = (1 / (Real.sqrt 2 * Real.sqrt 2)) * (1 / planarMoment N g 0) *
            ((∏ j ∈ Finset.range (k + 1),
                planarMoment N g (2 * j) / planarMoment N g (2 * j + 1)) *
              ∏ j ∈ Finset.range (k + 1),
                planarMoment N g (2 * j + 1) / planarMoment N g (2 * j + 2)) := by ring
      _ = 1 / (2 * planarMoment N g (2 * (k + 1))) := by
          rw [hsqrt, hnum_den]; field_simp [h0ne]

/-- Asymmetric polynomial pre-kernel
$G_N(z, w) = \sum_{k=0}^{N-1} \frac{q_{2k+1}(z) q_{2k}(w)}{s_k}$ (`ABEv2.tex`, line 931). -/
def skewPreKernelG (N : ℕ) (g : ℝ → EReal) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N,
    skewPoly N g (2 * k + 1) z * skewPoly N g (2 * k) w / (skewNorm N g k : ℂ)

theorem skewPreKernelG_def (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    skewPreKernelG N g z w =
      ∑ k ∈ Finset.range N,
        skewPoly N g (2 * k + 1) z * skewPoly N g (2 * k) w / (skewNorm N g k : ℂ) := by rfl

theorem conj_skewPreKernelG (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    starRingEnd ℂ (skewPreKernelG N g z w) =
      skewPreKernelG N g (starRingEnd ℂ z) (starRingEnd ℂ w) := by
  simp only [skewPreKernelG, map_sum, map_div₀, map_mul, Complex.conj_ofReal, conj_skewPoly]

/-- Triangular double-sum representation
$G_N(z, w) = \sum_{0 \le l \le k < N} a_{2k+1} a_{2l} z^{2k+1} w^{2l}$ (`\eqref{G expression}`). -/
theorem skewPreKernelG_eq_double_sum {N : ℕ} {g : ℝ → EReal}
    (hpos : ∀ j < 2 * N, 0 < planarMoment N g j) (z w : ℂ) :
    skewPreKernelG N g z w =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
          z ^ (2 * k + 1) * w ^ (2 * l) := by
  rw [skewPreKernelG_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [skewPoly_two_mul_add_one, skewPoly_two_mul_eq_sum_range_succ, skewNorm_def,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [skewCoeff_odd_mul_even hlk (fun j hj ↦ hpos j (by omega))]; push_cast; ring

/-- Antisymmetric polynomial skew pre-kernel $\kappa_N(z, w) = G_N(z, w) - G_N(w, z)$. -/
def skewPreKernel (N : ℕ) (g : ℝ → EReal) (z w : ℂ) : ℂ :=
  skewPreKernelG N g z w - skewPreKernelG N g w z

theorem skewPreKernel_def (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    skewPreKernel N g z w = skewPreKernelG N g z w - skewPreKernelG N g w z := by rfl

@[simp, grind =]
theorem skewPreKernel_self (N : ℕ) (g : ℝ → EReal) (z : ℂ) : skewPreKernel N g z z = 0 := sub_self _

theorem skewPreKernel_skew_symm (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    skewPreKernel N g w z = -skewPreKernel N g z w := by simp [skewPreKernel]

theorem conj_skewPreKernel (N : ℕ) (g : ℝ → EReal) (z w : ℂ) :
    starRingEnd ℂ (skewPreKernel N g z w) =
      skewPreKernel N g (starRingEnd ℂ z) (starRingEnd ℂ w) := by
  simp [skewPreKernel, conj_skewPreKernelG]

private theorem integrable_sub_conj_mul_pow_conj_pow {N M : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N M g) {a b : ℕ} (hab : a + b + 2 < 2 * M) :
    Integrable
      (fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (w ^ a * (starRingEnd ℂ w) ^ b))
      planarAreaMeasure := by
  rw [show (fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (w ^ a * (starRingEnd ℂ w) ^ b)) =
      fun w : ℂ ↦
        (w ^ a * (starRingEnd ℂ w) ^ (b + 1) * (boltzmannWeight N g w : ℂ)) -
          (w ^ (a + 1) * (starRingEnd ℂ w) ^ b * (boltzmannWeight N g w : ℂ)) by
    ext w; simp only [pow_succ]; ring]
  exact (h.integrable_pow_mul_conj_pow (by omega)).sub (h.integrable_pow_mul_conj_pow (by omega))

private theorem integral_sub_conj_mul_pow_conj_pow {N M : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N M g) {a b : ℕ} (hab : a + b + 2 < 2 * M) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (w ^ a * (starRingEnd ℂ w) ^ b) ∂planarAreaMeasure =
      (if a = b + 1 then (planarMoment N g a : ℂ) else 0) -
        (if a + 1 = b then (planarMoment N g (a + 1) : ℂ) else 0) := by
  rw [show (fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (w ^ a * (starRingEnd ℂ w) ^ b)) =
      fun w : ℂ ↦
        (w ^ a * (starRingEnd ℂ w) ^ (b + 1) * (boltzmannWeight N g w : ℂ)) -
          (w ^ (a + 1) * (starRingEnd ℂ w) ^ b * (boltzmannWeight N g w : ℂ)) by
    ext w; simp only [pow_succ]; ring,
    integral_sub (h.integrable_pow_mul_conj_pow (by omega))
      (h.integrable_pow_mul_conj_pow (by omega)),
    integral_univ_pow_mul_conj_pow, integral_univ_pow_mul_conj_pow]

private theorem integrable_skewPoly_pair {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) {m n : ℕ} (hmn : m + n + 2 < 4 * N) :
    Integrable
      (fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPoly N g m w * skewPoly N g n (starRingEnd ℂ w)))
      planarAreaMeasure := by
  by_cases hm : m % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
    by_cases hn : n % 2 = 0
    · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
      have hfun (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * r) w * skewPoly N g (2 * s) (starRingEnd ℂ w)) =
          ∑ l₁ ∈ Finset.range (r + 1), ∑ l₂ ∈ Finset.range (s + 1),
            ((skewRatioProd N g l₁ (r - l₁) : ℂ) * (skewRatioProd N g l₂ (s - l₂) : ℂ)) *
              ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
                (w ^ (2 * l₁) * (starRingEnd ℂ w) ^ (2 * l₂))) := by
        rw [skewPoly_two_mul_eq_sum_range_succ, skewPoly_two_mul_eq_sum_range_succ,
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hfun]
      refine integrable_finsetSum _ fun l₁ hl₁ ↦ integrable_finsetSum _ fun l₂ hl₂ ↦ ?_
      have := Finset.mem_range.mp hl₁; have := Finset.mem_range.mp hl₂
      exact (integrable_sub_conj_mul_pow_conj_pow h (by omega)).const_mul _
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have hfun (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * r) w * skewPoly N g (2 * k + 1) (starRingEnd ℂ w)) =
          ∑ l ∈ Finset.range (r + 1), (skewRatioProd N g l (r - l) : ℂ) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k + 1))) := by
        rw [skewPoly_two_mul_eq_sum_range_succ, skewPoly_two_mul_add_one,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hfun]
      refine integrable_finsetSum _ fun l hl ↦ ?_
      have := Finset.mem_range.mp hl
      exact (integrable_sub_conj_mul_pow_conj_pow h (by omega)).const_mul _
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    by_cases hn : n % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
      have hfun (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * r) (starRingEnd ℂ w)) =
          ∑ l ∈ Finset.range (r + 1), (skewRatioProd N g l (r - l) : ℂ) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * l))) := by
        rw [skewPoly_two_mul_add_one, skewPoly_two_mul_eq_sum_range_succ,
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hfun]
      refine integrable_finsetSum _ fun l hl ↦ ?_
      have := Finset.mem_range.mp hl
      exact (integrable_sub_conj_mul_pow_conj_pow h (by omega)).const_mul _
    · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s + 1 := ⟨n / 2, by omega⟩
      simp only [skewPoly_two_mul_add_one]
      exact integrable_sub_conj_mul_pow_conj_pow h (by omega)

private theorem integral_skewPoly_odd_odd {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) {k s : ℕ} (hks : (2 * k + 1) + (2 * s + 1) + 2 < 4 * N) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * s + 1) (starRingEnd ℂ w))
      ∂planarAreaMeasure = 0 := by
  simp only [skewPoly_two_mul_add_one]
  rw [integral_sub_conj_mul_pow_conj_pow h (by omega)]
  split_ifs <;> first | omega | simp

private theorem integral_skewPoly_even_even {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) {r s : ℕ} (hr : r < N) (hs : s < N) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g (2 * r) w * skewPoly N g (2 * s) (starRingEnd ℂ w))
      ∂planarAreaMeasure = 0 := by
  have hfun (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g (2 * r) w * skewPoly N g (2 * s) (starRingEnd ℂ w)) =
      ∑ l₁ ∈ Finset.range (r + 1), ∑ l₂ ∈ Finset.range (s + 1),
        ((skewRatioProd N g l₁ (r - l₁) : ℂ) * (skewRatioProd N g l₂ (s - l₂) : ℂ)) *
          ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (w ^ (2 * l₁) * (starRingEnd ℂ w) ^ (2 * l₂))) := by
    rw [skewPoly_two_mul_eq_sum_range_succ, skewPoly_two_mul_eq_sum_range_succ,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfun]
  rw [integral_finsetSum _ fun l₁ hl₁ ↦ integrable_finsetSum _ fun l₂ hl₂ ↦ ?_]
  · refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
    have := Finset.mem_range.mp hl₁
    rw [integral_finsetSum _ fun l₂ hl₂ ↦ ?_]
    · refine Finset.sum_eq_zero fun l₂ hl₂ ↦ ?_
      have := Finset.mem_range.mp hl₂
      rw [integral_const_mul, integral_sub_conj_mul_pow_conj_pow h (by omega)]
      split_ifs <;> first | omega | simp
    · have := Finset.mem_range.mp hl₂
      exact (integrable_sub_conj_mul_pow_conj_pow h (by omega)).const_mul _
  · have := Finset.mem_range.mp hl₁; have := Finset.mem_range.mp hl₂
    exact (integrable_sub_conj_mul_pow_conj_pow h (by omega)).const_mul _

private theorem integral_skewPoly_odd_even {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) {k r : ℕ} (hk : k < N) (hr : r < N) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * r) (starRingEnd ℂ w))
      ∂planarAreaMeasure =
      if k = r then (planarMoment N g (2 * k + 1) : ℂ) else 0 := by
  have hfun (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * r) (starRingEnd ℂ w)) =
      ∑ l ∈ Finset.range (r + 1), (skewRatioProd N g l (r - l) : ℂ) *
        ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * l))) := by
    rw [skewPoly_two_mul_add_one, skewPoly_two_mul_eq_sum_range_succ,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfun]
  rw [integral_finsetSum _ fun l hl ↦ ?_]
  · have hterm : ∀ l ∈ Finset.range (r + 1),
        ∫ w : ℂ, (skewRatioProd N g l (r - l) : ℂ) *
          ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * l))) ∂planarAreaMeasure =
        (if l = k then (skewRatioProd N g k (r - k) : ℂ) * (planarMoment N g (2 * k + 1) : ℂ)
          else 0) -
        (if l = k + 1 then
          (skewRatioProd N g (k + 1) (r - (k + 1)) : ℂ) * (planarMoment N g (2 * k + 2) : ℂ)
          else 0) := by
      intro l hl
      have := Finset.mem_range.mp hl
      rw [integral_const_mul, integral_sub_conj_mul_pow_conj_pow h (by omega), mul_sub]
      congr 1
      · by_cases hlk : l = k
        · subst hlk; simp
        · split_ifs <;> first | omega | simp
      · by_cases hlk1 : l = k + 1
        · subst hlk1
          have heq : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
          simp [heq]
        · split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    rcases lt_trichotomy k r with hlt | rfl | hgt
    · have hk_mem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hk1_mem : k + 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      simp only [hk_mem, hk1_mem, ite_true, hlt.ne, ite_false]
      rw [show r - k = (r - (k + 1)) + 1 by omega, skewRatioProd_succ_left]
      have hpos : (planarMoment N g (2 * k + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (h.planarMoment_ne_zero (by omega))
      push_cast; field_simp [hpos]; ring
    · have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hk1_not : k + 1 ∉ Finset.range (k + 1) := by simp
      simp [hk_mem, hk1_not, skewRatioProd_zero]
    · have hk_not : k ∉ Finset.range (r + 1) := by simp; omega
      have hk1_not : k + 1 ∉ Finset.range (r + 1) := by simp; omega
      simp [hk_not, hk1_not, hgt.ne']
  · have := Finset.mem_range.mp hl
    exact (integrable_sub_conj_mul_pow_conj_pow h (by omega)).const_mul _

private theorem integral_skewPoly_swap {N : ℕ} {g : ℝ → EReal} (m n : ℕ) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g m (starRingEnd ℂ w) * skewPoly N g n w) ∂planarAreaMeasure =
      -∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPoly N g m w * skewPoly N g n (starRingEnd ℂ w)) ∂planarAreaMeasure := by
  rw [← integral_conj_planarAreaMeasure
    (fun w ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g m (starRingEnd ℂ w) * skewPoly N g n w)), ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [boltzmannWeight_conj]; ring)

/-- Skew-orthogonality of `skewPoly` with respect to $(\bar{w} - w) e^{-N g(|w|)}\,dA(w)$:
for $k, r < N$, the odd-even skew pairing equals $\delta_{k, r} s_k$. -/
theorem integral_skewPoly_odd_even_skewInner {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) {k r : ℕ} (hk : k < N) (hr : r < N) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * r) (starRingEnd ℂ w) -
        skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * r) w)
      ∂planarAreaMeasure =
      if k = r then (skewNorm N g k : ℂ) else 0 := by
  simp_rw [show ∀ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * r) (starRingEnd ℂ w) -
          skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * r) w) =
      (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * r) (starRingEnd ℂ w)) -
      (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * r) w) from fun _ ↦ by ring]
  have hint2 : Integrable
      (fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * r) w))
      planarAreaMeasure := by
    simp_rw [show ∀ w : ℂ, skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * r) w =
      skewPoly N g (2 * r) w * skewPoly N g (2 * k + 1) (starRingEnd ℂ w) from fun _ ↦ mul_comm _ _]
    exact integrable_skewPoly_pair h (by omega)
  rw [integral_sub (integrable_skewPoly_pair h (by omega)) hint2, integral_skewPoly_swap,
    sub_neg_eq_add, integral_skewPoly_odd_even h hk hr]
  split_ifs with hkr
  · rw [skewNorm_def]; push_cast; ring
  · simp

/-- Normalization identity $\int_{\mathbb{C}} (\bar{w} - w) e^{-N g(|w|)} \kappa_N(w, \bar{w})\,
dA(w) = N$ of the skew pre-kernel $\kappa_N$. -/
theorem integral_skewPreKernel_conj_diag {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      skewPreKernel N g w (starRingEnd ℂ w) ∂planarAreaMeasure = (N : ℂ) := by
  have hfun (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      skewPreKernel N g w (starRingEnd ℂ w) =
      ∑ k ∈ Finset.range N, (1 / (skewNorm N g k : ℂ)) *
        ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * k) (starRingEnd ℂ w) -
            skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * k) w)) := by
    simp only [skewPreKernel, skewPreKernelG, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfun]
  rw [integral_finsetSum _ fun k hk ↦ ?_]
  · simp_rw [integral_const_mul]
    have hterm : ∀ k ∈ Finset.range N,
        (1 / (skewNorm N g k : ℂ)) *
          ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * k) (starRingEnd ℂ w) -
              skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * k) w)
            ∂planarAreaMeasure = 1 := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      rw [integral_skewPoly_odd_even_skewInner h hkN hkN]
      simp only [ite_true]
      exact one_div_mul_cancel (Complex.ofReal_ne_zero.mpr
        (mul_pos zero_lt_two (h.planarMoment_pos (by omega))).ne')
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hkN : k < N := Finset.mem_range.mp hk
    refine Integrable.const_mul ?_ _
    simp_rw [show ∀ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * k) (starRingEnd ℂ w) -
            skewPoly N g (2 * k + 1) (starRingEnd ℂ w) * skewPoly N g (2 * k) w) =
        (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * k) (starRingEnd ℂ w)) -
        (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k) w * skewPoly N g (2 * k + 1) (starRingEnd ℂ w))
      from fun _ ↦ by ring]
    exact (integrable_skewPoly_pair h (by omega)).sub (integrable_skewPoly_pair h (by omega))

/-- Reproducing identity
$\int_{\mathbb{C}} (\bar{w} - w) e^{-N g(|w|)}
(\kappa_N(u, \bar{w}) \kappa_N(w, v) - \kappa_N(u, w) \kappa_N(\bar{w}, v))\,dA(w) = \kappa_N(u, v)$
of the skew pre-kernel $\kappa_N$. -/
theorem integral_skewPreKernel_reproducing {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (u v : ℂ) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPreKernel N g u (starRingEnd ℂ w) * skewPreKernel N g w v -
        skewPreKernel N g u w * skewPreKernel N g (starRingEnd ℂ w) v)
      ∂planarAreaMeasure =
      skewPreKernel N g u v := by
  let anti (m n : ℕ) (w : ℂ) : ℂ :=
    (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (skewPoly N g m w * skewPoly N g n (starRingEnd ℂ w) -
        skewPoly N g m (starRingEnd ℂ w) * skewPoly N g n w)
  let term (k k' : ℕ) (w : ℂ) : ℂ :=
    (1 / ((skewNorm N g k : ℂ) * (skewNorm N g k' : ℂ))) *
      ((skewPoly N g (2 * k + 1) u * skewPoly N g (2 * k') v) * anti (2 * k' + 1) (2 * k) w -
        (skewPoly N g (2 * k + 1) u * skewPoly N g (2 * k' + 1) v) * anti (2 * k') (2 * k) w -
        (skewPoly N g (2 * k) u * skewPoly N g (2 * k') v) * anti (2 * k' + 1) (2 * k + 1) w +
        (skewPoly N g (2 * k) u * skewPoly N g (2 * k' + 1) v) * anti (2 * k') (2 * k + 1) w)
  have hexpand (w : ℂ) :
      (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (skewPreKernel N g u (starRingEnd ℂ w) * skewPreKernel N g w v -
          skewPreKernel N g u w * skewPreKernel N g (starRingEnd ℂ w) v) =
      ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N, term k k' w := by
    simp only [skewPreKernel, skewPreKernelG, ← Finset.sum_sub_distrib]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ ↦ by dsimp only [term, anti]; ring
  have hint_anti {m n : ℕ} (hmn : m + n + 2 < 4 * N) : Integrable (anti m n) planarAreaMeasure := by
    rw [show anti m n = fun w : ℂ ↦
        (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g m w * skewPoly N g n (starRingEnd ℂ w)) -
        (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g n w * skewPoly N g m (starRingEnd ℂ w)) by ext w; dsimp [anti]; ring]
    exact (integrable_skewPoly_pair h hmn).sub (integrable_skewPoly_pair h (by omega))
  have hint_odd_odd_anti {k k' : ℕ} (hk : k < N) (hk' : k' < N) :
      Integrable (anti (2 * k' + 1) (2 * k + 1)) planarAreaMeasure ∧
        ∫ w, anti (2 * k' + 1) (2 * k + 1) w ∂planarAreaMeasure = 0 := by
    by_cases hkk' : k = k'
    · subst hkk'
      rw [show anti (2 * k + 1) (2 * k + 1) = fun _ ↦ 0 by ext w; dsimp [anti]; ring]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · refine ⟨hint_anti (by omega), ?_⟩
      simp_rw [show ∀ w, anti (2 * k' + 1) (2 * k + 1) w =
          (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (skewPoly N g (2 * k' + 1) w * skewPoly N g (2 * k + 1) (starRingEnd ℂ w)) -
          (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (skewPoly N g (2 * k + 1) w * skewPoly N g (2 * k' + 1) (starRingEnd ℂ w))
        from fun _ ↦ by dsimp [anti]; ring]
      rw [integral_sub (integrable_skewPoly_pair h (by omega))
        (integrable_skewPoly_pair h (by omega)),
        integral_skewPoly_odd_odd h (by omega), integral_skewPoly_odd_odd h (by omega), sub_zero]
  have hint_even_even_anti {k k' : ℕ} (hk : k < N) (hk' : k' < N) :
      ∫ w, anti (2 * k') (2 * k) w ∂planarAreaMeasure = 0 := by
    simp_rw [show ∀ w, anti (2 * k') (2 * k) w =
        (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k') w * skewPoly N g (2 * k) (starRingEnd ℂ w)) -
        (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPoly N g (2 * k) w * skewPoly N g (2 * k') (starRingEnd ℂ w))
      from fun _ ↦ by dsimp [anti]; ring]
    rw [integral_sub (integrable_skewPoly_pair h (by omega))
      (integrable_skewPoly_pair h (by omega)),
      integral_skewPoly_even_even h hk' hk, integral_skewPoly_even_even h hk hk', sub_zero]
  have hint_term {k k' : ℕ} (hk : k < N) (hk' : k' < N) :
      Integrable (term k k') planarAreaMeasure :=
    ((((hint_anti (by omega)).const_mul _).sub ((hint_anti (by omega)).const_mul _)).sub
      ((hint_odd_odd_anti hk hk').1.const_mul _)).add
      ((hint_anti (by omega)).const_mul _) |>.const_mul _
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun k' hk' ↦
    hint_term (Finset.mem_range.mp hk) (Finset.mem_range.mp hk')]
  simp only [skewPreKernel, skewPreKernelG, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [integral_finsetSum _ fun k' hk' ↦ hint_term hkN (Finset.mem_range.mp hk')]
  have heval : ∀ k' ∈ Finset.range N,
      ∫ w : ℂ, term k k' w ∂planarAreaMeasure =
        if k' = k then
          skewPoly N g (2 * k + 1) u * skewPoly N g (2 * k) v / (skewNorm N g k : ℂ) -
            skewPoly N g (2 * k + 1) v * skewPoly N g (2 * k) u / (skewNorm N g k : ℂ)
        else 0 := by
    intro k' hk'
    have hk'N : k' < N := Finset.mem_range.mp hk'
    let f1 : ℂ → ℂ := fun w ↦
      (skewPoly N g (2 * k + 1) u * skewPoly N g (2 * k') v) * anti (2 * k' + 1) (2 * k) w
    let f2 : ℂ → ℂ := fun w ↦
      (skewPoly N g (2 * k + 1) u * skewPoly N g (2 * k' + 1) v) * anti (2 * k') (2 * k) w
    let f3 : ℂ → ℂ := fun w ↦
      (skewPoly N g (2 * k) u * skewPoly N g (2 * k') v) * anti (2 * k' + 1) (2 * k + 1) w
    let f4 : ℂ → ℂ := fun w ↦
      (skewPoly N g (2 * k) u * skewPoly N g (2 * k' + 1) v) * anti (2 * k') (2 * k + 1) w
    have hf1 : Integrable f1 planarAreaMeasure := (hint_anti (by omega)).const_mul _
    have hf2 : Integrable f2 planarAreaMeasure := (hint_anti (by omega)).const_mul _
    have hf3 : Integrable f3 planarAreaMeasure := (hint_odd_odd_anti hkN hk'N).1.const_mul _
    have hf4 : Integrable f4 planarAreaMeasure := (hint_anti (by omega)).const_mul _
    change ∫ w, (1 / ((skewNorm N g k : ℂ) * (skewNorm N g k' : ℂ))) *
      (f1 w - f2 w - f3 w + f4 w) ∂planarAreaMeasure = _
    rw [integral_const_mul,
      integral_add (f := fun w ↦ f1 w - f2 w - f3 w) (g := f4) ((hf1.sub hf2).sub hf3) hf4,
      integral_sub (f := fun w ↦ f1 w - f2 w) (g := f3) (hf1.sub hf2) hf3,
      integral_sub hf1 hf2]
    dsimp only [f1, f2, f3, f4]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      show ∫ w, anti (2 * k' + 1) (2 * k) w ∂planarAreaMeasure = _ from
        integral_skewPoly_odd_even_skewInner h hk'N hkN,
      hint_even_even_anti hkN hk'N, (hint_odd_odd_anti hkN hk'N).2]
    have hswap4 : ∫ w, anti (2 * k') (2 * k + 1) w ∂planarAreaMeasure =
        -(if k = k' then (skewNorm N g k : ℂ) else 0) := by
      simp_rw [show ∀ w, anti (2 * k') (2 * k + 1) w = -anti (2 * k + 1) (2 * k') w
        from fun _ ↦ by dsimp [anti]; ring]
      rw [integral_neg]
      exact congrArg Neg.neg (integral_skewPoly_odd_even_skewInner h hkN hk'N)
    rw [hswap4]
    by_cases hkk' : k' = k
    · subst hkk'
      have hspos : 0 < skewNorm N g k' := mul_pos zero_lt_two (h.planarMoment_pos (by omega))
      have hsne : (skewNorm N g k' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
      simp only [ite_true]
      field_simp [hsne]; ring
    · have hk_ne : k ≠ k' := fun h ↦ hkk' h.symm
      simp [hkk', hk_ne]
  rw [Finset.sum_congr rfl heval, Finset.sum_ite_eq']
  simp [hk]

end Papers.arxiv_2206_08815

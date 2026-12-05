module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09575.SymmetricMOPS

import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Direct and Converse Quadratic Decomposition of Bivariate MOPS

Formalization of Section 4 of Branquinho, Foulquié Moreno, and Pérez
(`arXiv:2202.09575`): the four quadrant-transformed weight functions `W^{(i,j)}`, the Gram matrix
decomposition of an `xy`-symmetric bivariate monic orthogonal polynomial system, Theorem
 (inheritance of MOPS orthogonality by the four small systems
`\widehat{\mathbb{P}}_n^{(i,j)}`), and Theorem  (reconstruction of an
`xy`-symmetric bivariate MOPS from four Christoffel-related MOPS on the positive quadrant).

## Main declarations

* **Quadrant-transformed weights**: `quadWeight`, `quadWeight_def`, `quadWeight_zero_zero_apply`,
  `quadWeight_one_zero_apply`, `quadWeight_zero_one_apply`, `quadWeight_one_one_apply`,
  `quadWeight_one_zero_eq`, `quadWeight_zero_one_eq`, `quadWeight_one_one_eq`,
  `quadWeight_one_zero_eq_of_nonneg`, `quadWeight_zero_one_eq_of_nonneg`,
  `quadWeight_one_one_eq_of_nonneg`, `quadWeight_eq_pow_mul_zero_zero_of_nonneg`.
* **Big and small Gram matrices**: `bigPolyGram`, `bigPolyGram_def`, `bigPolyGram_apply`,
  `smallPolyGram`, `smallPolyGram_def`, `smallPolyGram_apply`, `symmMOPS_gram_zero_eq`,
  `symmMOPS_gram_even_succ_eq`, `symmMOPS_gram_odd_eq`,
  `extractParityMat_mul_bigPolyGram_mul_transpose`,
  `smallPolyGram_eq_extractParityMat_mul_bigPolyGram`.
* **Direct quadratic decomposition (Theorem )**:
  `direct_quadratic_decomposition`.
* **Converse quadratic decomposition (Theorem )**: `converseWeight`,
  `converseWeight_def`, `converseWeight_apply`, `isXYSymmetricWeight_converseWeight`,
  `reconstructBigPolyVec`, `reconstructBigPolyVec_def`, `reconstructBigPolyVec_apply`,
  `reconstructSymmPS`, `reconstructSymmPS_zero`, `reconstructSymmPS_even_succ`,
  `reconstructSymmPS_odd`, `reconstructSymmGram`, `reconstructSymmGram_zero`,
  `reconstructSymmGram_even_succ`, `reconstructSymmGram_odd`, `smallPolySys_reconstructSymmPS`,
  `isXYSymmetricMonicPS_reconstructSymmPS`, `converse_quadratic_decomposition`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`), Section :
* Theorem  (lines 465–561): definitions of $W^{(0,0)}$, $W^{(1,0)}$, $W^{(0,1)}$,
  and $W^{(1,1)}$ on $\Omega^*$, Gram matrix decompositions
  $\mathbf{S}_{2n} = \mathbf{P}_n^{(0,0)} + \mathbf{P}_{n-1}^{(1,1)}$ and
  $\mathbf{S}_{2n+1} = \mathbf{P}_n^{(1,0)} + \mathbf{P}_n^{(0,1)}$, and orthogonality of the
  four small polynomial systems $\{\widehat{\mathbb{P}}_n^{(i,j)}\}_{n \ge 0}$.
* Theorem  (lines 566–580): reconstruction of an $xy$-symmetric MOPS
  $\{\mathbb{S}_n\}_{n \ge 0}$ with respect to $W(x, y) = 4|x||y|\widehat{W}(x^2, y^2)$ on
  $\Omega = \{(x, y) \in \mathbb{R}^2 : (x^2, y^2) \in \Omega^*\}$ from four Christoffel-related
  MOPS $\{\widehat{\mathbb{P}}_n^{(i,j)}\}_{n \ge 0}$.

## Formalization Notes

* Section 4 (lines 521–526, 534–542, 553–556): in the proof of Theorem , the
  displayed Gram-matrix chain places an extra factor $\frac{1}{4}$ in front of
  $\int_{\Omega^*} \dots W^{(i,j)}(u, v)\,\mathrm{d}u\,\mathrm{d}v$ while omitting the factor
  $4$ from the four-quadrant change of variables
  $\int_\Omega g(x^2, y^2) W(x, y)\,\mathrm{d}x\,\mathrm{d}y =
  4 \int_{\Omega^*} g(u, v) W^{(0,0)}(u, v)\,\mathrm{d}u\,\mathrm{d}v$.
  With $W^{(0,0)}(u, v) = \frac{1}{4\sqrt{uv}} W(\sqrt{u}, \sqrt{v})$ as in lines 471–479, the
  exact Gram relation is
  $\widehat{\mathbf{P}}_n^{(i,j)} =
  \frac{1}{4}\,\mathrm{J}_n^{(i,j)}\,\mathbf{P}_n^{(i,j)}\,(\mathrm{J}_n^{(i,j)})^\top$.
-/

public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MeasureTheory MvPolynomial
open scoped Matrix

/-! ### 1. Quadrant-Transformed Weight Functions -/

section QuadrantWeights

/-- The four quadrant-transformed weight functions `W^{(i,j)}` on `quadImageDomain Ω`
(`Theorem `, lines 471–480). -/
@[expose] def quadWeight (W : ℝ × ℝ → ℝ) (i j : Fin 2) : ℝ × ℝ → ℝ :=
  match i.1, j.1 with
  | 0, 0 => fun z ↦ (1 / 4 : ℝ) * (1 / Real.sqrt (z.1 * z.2)) * W (Real.sqrt z.1, Real.sqrt z.2)
  | 1, 0 => fun z ↦ (1 / 4 : ℝ) * Real.sqrt (z.1 / z.2) * W (Real.sqrt z.1, Real.sqrt z.2)
  | 0, 1 => fun z ↦ (1 / 4 : ℝ) * Real.sqrt (z.2 / z.1) * W (Real.sqrt z.1, Real.sqrt z.2)
  | _, _ => fun z ↦ (1 / 4 : ℝ) * Real.sqrt (z.1 * z.2) * W (Real.sqrt z.1, Real.sqrt z.2)

theorem quadWeight_def (W : ℝ × ℝ → ℝ) (i j : Fin 2) : quadWeight W i j = match i.1, j.1 with
  | 0, 0 => fun z ↦ (1 / 4 : ℝ) * (1 / Real.sqrt (z.1 * z.2)) * W (Real.sqrt z.1, Real.sqrt z.2)
  | 1, 0 => fun z ↦ (1 / 4 : ℝ) * Real.sqrt (z.1 / z.2) * W (Real.sqrt z.1, Real.sqrt z.2)
  | 0, 1 => fun z ↦ (1 / 4 : ℝ) * Real.sqrt (z.2 / z.1) * W (Real.sqrt z.1, Real.sqrt z.2)
  | _, _ => fun z ↦ (1 / 4 : ℝ) * Real.sqrt (z.1 * z.2) * W (Real.sqrt z.1, Real.sqrt z.2) := rfl
@[simp, grind =] theorem quadWeight_zero_zero_apply (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    quadWeight W 0 0 z =
      (1 / 4 : ℝ) * (1 / Real.sqrt (z.1 * z.2)) * W (Real.sqrt z.1, Real.sqrt z.2) := rfl
@[simp, grind =] theorem quadWeight_one_zero_apply (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    quadWeight W 1 0 z =
      (1 / 4 : ℝ) * Real.sqrt (z.1 / z.2) * W (Real.sqrt z.1, Real.sqrt z.2) := rfl
@[simp, grind =] theorem quadWeight_zero_one_apply (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    quadWeight W 0 1 z =
      (1 / 4 : ℝ) * Real.sqrt (z.2 / z.1) * W (Real.sqrt z.1, Real.sqrt z.2) := rfl
@[simp, grind =] theorem quadWeight_one_one_apply (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    quadWeight W 1 1 z =
      (1 / 4 : ℝ) * Real.sqrt (z.1 * z.2) * W (Real.sqrt z.1, Real.sqrt z.2) := rfl

/-- On `{0 ≤ z.1 ∧ 0 ≤ z.2}`, `W^{(1,0)}(z) = z.1 * W^{(0,0)}(z)` (including along the axes). -/
theorem quadWeight_one_zero_eq_of_nonneg (W : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    quadWeight W 1 0 z = z.1 * quadWeight W 0 0 z := by
  simp only [quadWeight_one_zero_apply, quadWeight_zero_zero_apply]
  rcases eq_or_lt_of_le hz1 with hz1_eq | hz1_pos
  · simp [← hz1_eq]
  · rcases eq_or_lt_of_le hz2 with hz2_eq | hz2_pos
    · simp [← hz2_eq]
    · have hs1 : Real.sqrt z.1 ≠ 0 := (Real.sqrt_pos.2 hz1_pos).ne'
      have hs2 : Real.sqrt z.2 ≠ 0 := (Real.sqrt_pos.2 hz2_pos).ne'
      rw [Real.sqrt_div hz1, Real.sqrt_mul hz1]
      calc (1 / 4 : ℝ) * (Real.sqrt z.1 / Real.sqrt z.2) * W (Real.sqrt z.1, Real.sqrt z.2)
          = (Real.sqrt z.1 * Real.sqrt z.1) *
              ((1 / 4 : ℝ) * (1 / (Real.sqrt z.1 * Real.sqrt z.2)) *
                W (Real.sqrt z.1, Real.sqrt z.2)) := by
            field_simp [hs1, hs2]
        _ = z.1 * ((1 / 4 : ℝ) * (1 / (Real.sqrt z.1 * Real.sqrt z.2)) *
              W (Real.sqrt z.1, Real.sqrt z.2)) := by
            rw [Real.mul_self_sqrt hz1]

/-- On `{0 ≤ z.1 ∧ 0 ≤ z.2}`, `W^{(0,1)}(z) = z.2 * W^{(0,0)}(z)` (including along the axes). -/
theorem quadWeight_zero_one_eq_of_nonneg (W : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    quadWeight W 0 1 z = z.2 * quadWeight W 0 0 z := by
  simp only [quadWeight_zero_one_apply, quadWeight_zero_zero_apply]
  rcases eq_or_lt_of_le hz1 with hz1_eq | hz1_pos
  · simp [← hz1_eq]
  · rcases eq_or_lt_of_le hz2 with hz2_eq | hz2_pos
    · simp [← hz2_eq]
    · have hs1 : Real.sqrt z.1 ≠ 0 := (Real.sqrt_pos.2 hz1_pos).ne'
      have hs2 : Real.sqrt z.2 ≠ 0 := (Real.sqrt_pos.2 hz2_pos).ne'
      rw [Real.sqrt_div hz2, Real.sqrt_mul hz1]
      calc (1 / 4 : ℝ) * (Real.sqrt z.2 / Real.sqrt z.1) * W (Real.sqrt z.1, Real.sqrt z.2)
          = (Real.sqrt z.2 * Real.sqrt z.2) *
              ((1 / 4 : ℝ) * (1 / (Real.sqrt z.1 * Real.sqrt z.2)) *
                W (Real.sqrt z.1, Real.sqrt z.2)) := by
            field_simp [hs1, hs2]
        _ = z.2 * ((1 / 4 : ℝ) * (1 / (Real.sqrt z.1 * Real.sqrt z.2)) *
              W (Real.sqrt z.1, Real.sqrt z.2)) := by
            rw [Real.mul_self_sqrt hz2]

/-- On `{0 ≤ z.1 ∧ 0 ≤ z.2}`, `W^{(1,1)}(z) = z.1 * z.2 * W^{(0,0)}(z)`. -/
theorem quadWeight_one_one_eq_of_nonneg (W : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    quadWeight W 1 1 z = z.1 * z.2 * quadWeight W 0 0 z := by
  simp only [quadWeight_one_one_apply, quadWeight_zero_zero_apply]
  have hprod : 0 ≤ z.1 * z.2 := mul_nonneg hz1 hz2
  rcases eq_or_lt_of_le hprod with hp_eq | hp_pos
  · simp [← hp_eq]
  · have hs : Real.sqrt (z.1 * z.2) ≠ 0 := (Real.sqrt_pos.2 hp_pos).ne'
    calc (1 / 4 : ℝ) * Real.sqrt (z.1 * z.2) * W (Real.sqrt z.1, Real.sqrt z.2)
        = (Real.sqrt (z.1 * z.2) * Real.sqrt (z.1 * z.2)) *
            ((1 / 4 : ℝ) * (1 / Real.sqrt (z.1 * z.2)) *
              W (Real.sqrt z.1, Real.sqrt z.2)) := by
          field_simp [hs]
      _ = z.1 * z.2 * ((1 / 4 : ℝ) * (1 / Real.sqrt (z.1 * z.2)) *
            W (Real.sqrt z.1, Real.sqrt z.2)) := by
          rw [Real.mul_self_sqrt hprod]

/-- On `{0 < z.1 ∧ 0 < z.2}`, `W^{(1,0)}(z) = z.1 * W^{(0,0)}(z)`. -/
theorem quadWeight_one_zero_eq (W : ℝ × ℝ → ℝ) {z : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2) :
    quadWeight W 1 0 z = z.1 * quadWeight W 0 0 z :=
  quadWeight_one_zero_eq_of_nonneg W hz1.le hz2.le

/-- On `{0 < z.1 ∧ 0 < z.2}`, `W^{(0,1)}(z) = z.2 * W^{(0,0)}(z)`. -/
theorem quadWeight_zero_one_eq (W : ℝ × ℝ → ℝ) {z : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2) :
    quadWeight W 0 1 z = z.2 * quadWeight W 0 0 z :=
  quadWeight_zero_one_eq_of_nonneg W hz1.le hz2.le

/-- On `{0 < z.1 ∧ 0 < z.2}`, `W^{(1,1)}(z) = z.1 * z.2 * W^{(0,0)}(z)`. -/
theorem quadWeight_one_one_eq (W : ℝ × ℝ → ℝ) {z : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2) :
    quadWeight W 1 1 z = z.1 * z.2 * quadWeight W 0 0 z :=
  quadWeight_one_one_eq_of_nonneg W hz1.le hz2.le

/-- Unified Christoffel relation `W^{(i,j)}(z) = z.1^i * z.2^j * W^{(0,0)}(z)` for all
`i, j : Fin 2` and `0 ≤ z.1`, `0 ≤ z.2`. -/
theorem quadWeight_eq_pow_mul_zero_zero_of_nonneg (W : ℝ × ℝ → ℝ) (i j : Fin 2) {z : ℝ × ℝ}
    (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    quadWeight W i j z = z.1 ^ i.1 * z.2 ^ j.1 * quadWeight W 0 0 z := by
  fin_cases i <;> fin_cases j
  · simp
  · simpa using quadWeight_zero_one_eq_of_nonneg W hz1 hz2
  · simpa using quadWeight_one_zero_eq_of_nonneg W hz1 hz2
  · simpa using quadWeight_one_one_eq_of_nonneg W hz1 hz2
end QuadrantWeights

/-! ### 2. Big and Small Gram Matrices and Gram Decomposition -/

section BigAndSmallGrams

/-- The `(2n + 1 + i + j) × (2n + 1 + i + j)` big Gram matrix `\mathbf{P}_n^{(i,j)}`
(`Theorem `, lines 505–508). -/
@[expose] def bigPolyGram (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    Matrix (Fin (2 * n + 1 + i.1 + j.1)) (Fin (2 * n + 1 + i.1 + j.1)) ℝ :=
  Matrix.of fun r s ↦
    bivariateInner Ω (fun z ↦ z.1 ^ (2 * i.1) * z.2 ^ (2 * j.1) * W z)
      (quadSubst (bigPolyVec S i j n r)) (quadSubst (bigPolyVec S i j n s))

theorem bigPolyGram_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    bigPolyGram Ω W S i j n =
      Matrix.of fun r s ↦
        bivariateInner Ω (fun z ↦ z.1 ^ (2 * i.1) * z.2 ^ (2 * j.1) * W z)
          (quadSubst (bigPolyVec S i j n r)) (quadSubst (bigPolyVec S i j n s)) := rfl

@[simp, grind =] theorem bigPolyGram_apply (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) (r s : Fin (2 * n + 1 + i.1 + j.1)) :
    bigPolyGram Ω W S i j n r s =
      bivariateInner Ω (fun z ↦ z.1 ^ (2 * i.1) * z.2 ^ (2 * j.1) * W z)
        (quadSubst (bigPolyVec S i j n r)) (quadSubst (bigPolyVec S i j n s)) := rfl

/-- The `(n + 1) × (n + 1)` small Gram matrix `\widehat{\mathbf{P}}_n^{(i,j)}` on
`quadImageDomain Ω` with weight `quadWeight W i j`. -/
@[expose] def smallPolyGram (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bivariateGram (quadImageDomain Ω) (quadWeight W i j) (smallPolySys S i j n)
    (smallPolySys S i j n)

theorem smallPolyGram_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    smallPolyGram Ω W S i j n =
      bivariateGram (quadImageDomain Ω) (quadWeight W i j) (smallPolySys S i j n)
        (smallPolySys S i j n) := rfl

@[simp, grind =] theorem smallPolyGram_apply (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) (h₁ h₂ : Fin (n + 1)) :
    smallPolyGram Ω W S i j n h₁ h₂ =
      bivariateInner (quadImageDomain Ω) (quadWeight W i j)
        (smallPolySys S i j n h₁) (smallPolySys S i j n h₂) := rfl

private lemma bivariateInner_X_pow_quadSubst_eq
    (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (i j : Fin 2) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst p)
      (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q) =
    bivariateInner Ω (fun z ↦ z.1 ^ (2 * i.1) * z.2 ^ (2 * j.1) * W z)
      (quadSubst p) (quadSubst q) := by
  simp only [bivariateInner_def]
  congr 1
  ext z
  simp only [eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one]
  rw [show z.1 ^ (2 * i.1) = z.1 ^ i.1 * z.1 ^ i.1 by rw [← pow_add]; ring_nf,
    show z.2 ^ (2 * j.1) = z.2 ^ j.1 * z.2 ^ j.1 by rw [← pow_add]; ring_nf]
  ring

private lemma bivariateInner_eq_zero_of_isXYSymmetricWeight_of_x_parity_ne
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ}
    (hW : IsXYSymmetricWeight Ω W) {h₁ h₂ : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : IsXSymmetricPoly h₁ p) (hq : IsXSymmetricPoly h₂ q)
    (hpar : (h₁ + h₂) % 2 = 1) :
    bivariateInner Ω W p q = 0 := by
  rw [bivariateInner_def]
  refine integral_eq_zero_of_neg_fst hΩ_meas hW.1.1 fun x y hxy ↦ ?_
  have hmul := hp.mul hq (x, y)
  simp only [eval2Prod_mul] at hmul
  have hneg1 : (-1 : ℝ) ^ (h₁ + h₂) = -1 := by
    rcases Nat.even_or_odd (h₁ + h₂) with ⟨k, hk⟩ | ⟨k, hk⟩
    · omega
    · rw [hk, pow_add, pow_mul, pow_one]; norm_num
  rw [hmul, hneg1, hW.1.2 x y hxy]
  ring

/-- Degree-`0` Gram matrix identity `\mathbf{S}_0 = \mathbf{P}_0^{(0,0)}`. -/
theorem symmMOPS_gram_zero_eq {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) :
    G 0 = bigPolyGram Ω W S 0 0 0 := by
  have hsymm := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  rw [← hS.bivariateGram_eq 0, symmMOPS_zero_eq_bigPolyVec hsymm]
  ext r s
  simp [bivariateInner_def]

/-- Even-degree Gram matrix decomposition (, line 512):
`\mathbf{S}_{2(m+1)} = \mathbf{P}_{m+1}^{(0,0)} + \mathbf{P}_m^{(1,1)}`. -/
theorem symmMOPS_gram_even_succ_eq {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (m : ℕ) :
    G (2 * (m + 1)) = bigPolyGram Ω W S 0 0 (m + 1) + bigPolyGram Ω W S 1 1 m := by
  have hsymm := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  rw [← hS.bivariateGram_eq (2 * (m + 1))]
  ext r s
  rw [bivariateGram_apply, Matrix.add_apply, symmMOPS_even_succ_eq_bigPolyVec hsymm m]
  rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
  · have hr1 : bigPolyVec S 1 1 m r = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 1 m (by simp; omega)
    have hs1 : bigPolyVec S 1 1 m s = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 1 m (by simp; omega)
    simp [hr1, hs1]
  · have hr1 : bigPolyVec S 1 1 m r = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 1 m (by simp; omega)
    have hs0 : bigPolyVec S 0 0 (m + 1) s = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 0 (m + 1) (by simp; omega)
    simp only [Pi.add_apply, hr1, hs0, quadSubst_zero, mul_zero, add_zero, zero_add,
      bigPolyGram_apply, bivariateInner_zero_left, bivariateInner_zero_right]
    refine bivariateInner_eq_zero_of_isXYSymmetricWeight_of_x_parity_ne hΩ_meas hW
      (isXSymmetricPoly_quadSubst _)
      ((isXSymmetricPoly_X_zero.mul isXSymmetricPoly_X_one).mul (isXSymmetricPoly_quadSubst _))
      (by norm_num)
  · have hr0 : bigPolyVec S 0 0 (m + 1) r = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 0 (m + 1) (by simp; omega)
    have hs1 : bigPolyVec S 1 1 m s = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 1 m (by simp; omega)
    simp only [Pi.add_apply, hr0, hs1, quadSubst_zero, mul_zero, add_zero, zero_add,
      bigPolyGram_apply, bivariateInner_zero_left, bivariateInner_zero_right]
    refine bivariateInner_eq_zero_of_isXYSymmetricWeight_of_x_parity_ne hΩ_meas hW
      ((isXSymmetricPoly_X_zero.mul isXSymmetricPoly_X_one).mul (isXSymmetricPoly_quadSubst _))
      (isXSymmetricPoly_quadSubst _)
      (by norm_num)
  · have hr0 : bigPolyVec S 0 0 (m + 1) r = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 0 (m + 1) (by simp; omega)
    have hs0 : bigPolyVec S 0 0 (m + 1) s = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 0 (m + 1) (by simp; omega)
    simp only [Pi.add_apply, hr0, hs0, quadSubst_zero, zero_add, bigPolyGram_apply,
      bivariateInner_zero_left]
    simpa using bivariateInner_X_pow_quadSubst_eq Ω W 1 1
      (bigPolyVec S 1 1 m r) (bigPolyVec S 1 1 m s)

/-- Odd-degree Gram matrix decomposition (, line 547):
`\mathbf{S}_{2n+1} = \mathbf{P}_n^{(1,0)} + \mathbf{P}_n^{(0,1)}`. -/
theorem symmMOPS_gram_odd_eq {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (n : ℕ) :
    G (2 * n + 1) = bigPolyGram Ω W S 1 0 n + bigPolyGram Ω W S 0 1 n := by
  have hsymm := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  rw [← hS.bivariateGram_eq (2 * n + 1)]
  ext r s
  rw [bivariateGram_apply, Matrix.add_apply, symmMOPS_odd_eq_bigPolyVec hsymm n]
  rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
  · have hr01 : bigPolyVec S 0 1 n r = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 1 n (by simp; omega)
    have hs01 : bigPolyVec S 0 1 n s = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 1 n (by simp; omega)
    simp only [Pi.add_apply, hr01, hs01, quadSubst_zero, mul_zero, add_zero, bigPolyGram_apply,
      bivariateInner_zero_left]
    simpa using bivariateInner_X_pow_quadSubst_eq Ω W 1 0
      (bigPolyVec S 1 0 n r) (bigPolyVec S 1 0 n s)
  · have hr01 : bigPolyVec S 0 1 n r = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 1 n (by simp; omega)
    have hs10 : bigPolyVec S 1 0 n s = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 0 n (by simp; omega)
    simp only [Pi.add_apply, hr01, hs10, quadSubst_zero, mul_zero, add_zero, zero_add,
      bigPolyGram_apply, bivariateInner_zero_left, bivariateInner_zero_right]
    refine bivariateInner_eq_zero_of_isXYSymmetricWeight_of_x_parity_ne hΩ_meas hW
      (isXSymmetricPoly_X_zero.mul (isXSymmetricPoly_quadSubst _))
      (isXSymmetricPoly_X_one.mul (isXSymmetricPoly_quadSubst _))
      (by norm_num)
  · have hr10 : bigPolyVec S 1 0 n r = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 0 n (by simp; omega)
    have hs01 : bigPolyVec S 0 1 n s = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 1 n (by simp; omega)
    simp only [Pi.add_apply, hr10, hs01, quadSubst_zero, mul_zero, add_zero, zero_add,
      bigPolyGram_apply, bivariateInner_zero_left, bivariateInner_zero_right]
    refine bivariateInner_eq_zero_of_isXYSymmetricWeight_of_x_parity_ne hΩ_meas hW
      (isXSymmetricPoly_X_one.mul (isXSymmetricPoly_quadSubst _))
      (isXSymmetricPoly_X_zero.mul (isXSymmetricPoly_quadSubst _))
      (by norm_num)
  · have hr10 : bigPolyVec S 1 0 n r = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 0 n (by simp; omega)
    have hs10 : bigPolyVec S 1 0 n s = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 0 n (by simp; omega)
    simp only [Pi.add_apply, hr10, hs10, quadSubst_zero, mul_zero, zero_add, bigPolyGram_apply,
      bivariateInner_zero_left]
    simpa using bivariateInner_X_pow_quadSubst_eq Ω W 0 1
      (bigPolyVec S 0 1 n r) (bigPolyVec S 0 1 n s)

private lemma bivariateInner_quadWeight_eq_four_mul_inner_quadSubst
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ}
    (hW : IsXYSymmetricWeight Ω W) (i j : Fin 2) (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω (fun z ↦ z.1 ^ (2 * i.1) * z.2 ^ (2 * j.1) * W z)
      (quadSubst p) (quadSubst q) =
    4 * bivariateInner (quadImageDomain Ω) (quadWeight W i j) p q := by
  let f : ℝ × ℝ → ℝ := fun u ↦ eval2Prod p u * eval2Prod q u * (u.1 ^ i.1 * u.2 ^ j.1)
  have hlhs : bivariateInner Ω (fun z ↦ z.1 ^ (2 * i.1) * z.2 ^ (2 * j.1) * W z)
      (quadSubst p) (quadSubst q) = ∫ z in Ω, f (quadMap z) * W z := by
    rw [bivariateInner_def]
    congr 1
    ext z
    simp only [f, eval2Prod_quadSubst, quadMap_apply]
    rw [show z.1 ^ (2 * i.1) = (z.1 ^ 2) ^ i.1 by rw [← pow_mul],
      show z.2 ^ (2 * j.1) = (z.2 ^ 2) ^ j.1 by rw [← pow_mul]]
    ring
  rw [hlhs, integral_quadMap_eq_of_xySymmetric hΩ_meas ⟨hW.1.1, hW.2.1⟩
    (fun x y hxy ↦ ⟨hW.1.2 x y hxy, hW.2.2 x y hxy⟩) f, bivariateInner_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_quadImageDomain hΩ_meas) fun u hu ↦ ?_
  rw [quadWeight_eq_pow_mul_zero_zero_of_nonneg W i j hu.1 hu.2.1]
  simp only [f, quadWeight_zero_zero_apply, quadSqrtMap_apply]
  ring

/-- Extraction of `4 • smallPolyGram` from `bigPolyGram` by sandwiching with `extractParityMat`. -/
theorem extractParityMat_mul_bigPolyGram_mul_transpose
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ}
    (hW : IsXYSymmetricWeight Ω W)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    extractParityMat ℝ i j n * bigPolyGram Ω W S i j n * (extractParityMat ℝ i j n)ᵀ =
      (4 : ℝ) • smallPolyGram Ω W S i j n := by
  ext h₁ h₂
  rw [extractParityMat_mul_mul_transpose_apply, bigPolyGram_apply, bigPolyVec_apply_two_mul_add,
    bigPolyVec_apply_two_mul_add, Matrix.smul_apply, smul_eq_mul, smallPolyGram_apply]
  exact bivariateInner_quadWeight_eq_four_mul_inner_quadSubst hΩ_meas hW i j
    (smallPolySys S i j n h₁) (smallPolySys S i j n h₂)

/-- Small Gram matrix formula (`Theorem `, lines 526, 542, 556):
`\widehat{\mathbf{P}}_n^{(i,j)} =
\frac{1}{4}\,\mathrm{J}_n^{(i,j)}\,\mathbf{P}_n^{(i,j)}\,(\mathrm{J}_n^{(i,j)})^\top`. -/
theorem smallPolyGram_eq_extractParityMat_mul_bigPolyGram
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) {W : ℝ × ℝ → ℝ}
    (hW : IsXYSymmetricWeight Ω W)
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    smallPolyGram Ω W S i j n =
      (1 / 4 : ℝ) •
        (extractParityMat ℝ i j n * bigPolyGram Ω W S i j n * (extractParityMat ℝ i j n)ᵀ) := by
  rw [extractParityMat_mul_bigPolyGram_mul_transpose hΩ_meas hW, smul_smul]
  norm_num

end BigAndSmallGrams

/-! ### 3. Direct Quadratic Decomposition (Theorem ) -/

section DirectTheorem

private lemma integrableOn_quadWeight_of_isBivariateMonicOPS
    {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (i j : Fin 2)
    (p : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun q ↦ eval2Prod p q * quadWeight W i j q) (quadImageDomain Ω) := by
  let f : ℝ × ℝ → ℝ := fun u ↦ eval2Prod p u * (u.1 ^ i.1 * u.2 ^ j.1)
  have hcongr : IntegrableOn (fun q ↦ f q *
      ((1 / 4 : ℝ) * (1 / Real.sqrt (q.1 * q.2)) * W (quadSqrtMap q)))
      (quadImageDomain Ω) ↔
      IntegrableOn (fun q ↦ eval2Prod p q * quadWeight W i j q) (quadImageDomain Ω) := by
    refine integrableOn_congr_fun (fun u hu ↦ ?_) (measurableSet_quadImageDomain hΩ_meas)
    rw [quadWeight_eq_pow_mul_zero_zero_of_nonneg W i j hu.1 hu.2.1]
    simp only [f, quadWeight_zero_zero_apply, quadSqrtMap_apply]
    ring
  rw [← hcongr, ← quadMap_integrableOn_iff_of_xySymmetric hΩ_meas ⟨hW.1.1, hW.2.1⟩
    (fun x y hxy ↦ ⟨hW.1.2 x y hxy, hW.2.2 x y hxy⟩) f]
  have heq : (fun z : ℝ × ℝ ↦ f (quadMap z) * W z) =
      fun z ↦ eval2Prod (quadSubst p * X 0 ^ (2 * i.1) * X 1 ^ (2 * j.1)) z * W z := by
    ext z
    simp only [f, eval2Prod_quadSubst, eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero,
      eval2Prod_X_one, quadMap_apply]
    rw [show z.1 ^ (2 * i.1) = (z.1 ^ 2) ^ i.1 by rw [← pow_mul],
      show z.2 ^ (2 * j.1) = (z.2 ^ 2) ^ j.1 by rw [← pow_mul]]
    ring
  rw [heq]
  exact hS.integrableOn_eval_mul_weight (quadSubst p * X 0 ^ (2 * i.1) * X 1 ^ (2 * j.1))

private lemma dotProduct_bigPolyGram_mulVec_pos
    {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (i j : Fin 2) (n : ℕ)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    let w := (extractParityMat ℝ i j n)ᵀ *ᵥ v
    0 < star w ⬝ᵥ (bigPolyGram Ω W S i j n *ᵥ w) := by
  intro w
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    calc v = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (extractParityMat ℝ i j n * (extractParityMat ℝ i j n)ᵀ) *ᵥ v := by
          rw [extractParityMat_mul_transpose]
      _ = extractParityMat ℝ i j n *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  fin_cases i <;> fin_cases j
  · cases n with
    | zero =>
      change 0 < star w ⬝ᵥ (bigPolyGram Ω W S 0 0 0 *ᵥ w)
      rw [← symmMOPS_gram_zero_eq hS hΩ_meas hW]
      exact (hS.posDef 0).dotProduct_mulVec_pos hw
    | succ m =>
      change 0 < star w ⬝ᵥ (bigPolyGram Ω W S 0 0 (m + 1) *ᵥ w)
      have hother : bigPolyGram Ω W S 1 1 m *ᵥ w = 0 := by
        ext r
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
        · have hb : bigPolyVec S 1 1 m s = 0 :=
            bigPolyVec_apply_of_mod_ne S 1 1 m (by simp; omega)
          simp [hb]
        · have hws : w s = 0 := by
            simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              extractParityMat_apply]
            exact Finset.sum_eq_zero fun h _ ↦ by
              rw [ite_eq_right (fun heq ↦ by simp at heq; omega), zero_mul]
          rw [hws, mul_zero]
      have hgram := symmMOPS_gram_even_succ_eq hS hΩ_meas hW m
      have hmul := congrArg (· *ᵥ w) hgram
      rw [Matrix.add_mulVec, hother, add_zero] at hmul
      rw [← hmul]
      exact (hS.posDef (2 * (m + 1))).dotProduct_mulVec_pos hw
  · change 0 < star w ⬝ᵥ (bigPolyGram Ω W S 0 1 n *ᵥ w)
    have hother : bigPolyGram Ω W S 1 0 n *ᵥ w = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
      · have hws : w s = 0 := by
          simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            extractParityMat_apply]
          exact Finset.sum_eq_zero fun h _ ↦ by
            rw [ite_eq_right (fun heq ↦ by simp at heq; omega), zero_mul]
        rw [hws, mul_zero]
      · have hb : bigPolyVec S 1 0 n s = 0 :=
          bigPolyVec_apply_of_mod_ne S 1 0 n (by simp; omega)
        simp [hb]
    have hgram := symmMOPS_gram_odd_eq hS hΩ_meas hW n
    have hmul := congrArg (· *ᵥ w) hgram
    rw [Matrix.add_mulVec, hother, zero_add] at hmul
    rw [← hmul]
    exact (hS.posDef (2 * n + 1)).dotProduct_mulVec_pos hw
  · change 0 < star w ⬝ᵥ (bigPolyGram Ω W S 1 0 n *ᵥ w)
    have hother : bigPolyGram Ω W S 0 1 n *ᵥ w = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
      · have hb : bigPolyVec S 0 1 n s = 0 :=
          bigPolyVec_apply_of_mod_ne S 0 1 n (by simp; omega)
        simp [hb]
      · have hws : w s = 0 := by
          simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            extractParityMat_apply]
          exact Finset.sum_eq_zero fun h _ ↦ by
            rw [ite_eq_right (fun heq ↦ by simp at heq; omega), zero_mul]
        rw [hws, mul_zero]
    have hgram := symmMOPS_gram_odd_eq hS hΩ_meas hW n
    have hmul := congrArg (· *ᵥ w) hgram
    rw [Matrix.add_mulVec, hother, add_zero] at hmul
    rw [← hmul]
    exact (hS.posDef (2 * n + 1)).dotProduct_mulVec_pos hw
  · change 0 < star w ⬝ᵥ (bigPolyGram Ω W S 1 1 n *ᵥ w)
    have hother : bigPolyGram Ω W S 0 0 (n + 1) *ᵥ w = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one s.1 with hs | hs
      · have hws : w s = 0 := by
          simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            extractParityMat_apply]
          exact Finset.sum_eq_zero fun h _ ↦ by
            rw [ite_eq_right (fun heq ↦ by omega), zero_mul]
        rw [hws, mul_zero]
      · have hb : bigPolyVec S 0 0 (n + 1) s = 0 :=
          bigPolyVec_apply_of_mod_ne S 0 0 (n + 1) (by simp; omega)
        simp [hb]
    have hgram := symmMOPS_gram_even_succ_eq hS hΩ_meas hW n
    have hmul := congrArg (· *ᵥ w) hgram
    rw [Matrix.add_mulVec, hother, zero_add] at hmul
    rw [← hmul]
    exact (hS.posDef (2 * (n + 1))).dotProduct_mulVec_pos hw

private lemma X_pow_mul_quadSubst_smallPolySys_eq
    {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (i j : Fin 2) (n : ℕ) (h : Fin (n + 1)) :
    X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (smallPolySys S i j n h) =
      S (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩ := by
  have hsymm := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS hΩ_meas hW
  have hx := (hsymm.2 (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩).1
  have hy := (hsymm.2 (2 * n + i.1 + j.1) ⟨2 * h.1 + j.1, by omega⟩).2
  have hi : i.1 < 2 := i.2
  have hj : j.1 < 2 := j.2
  have hpar_x : ((2 * n + i.1 + j.1) - (2 * h.1 + j.1)) % 2 = i.1 := by omega
  have hpar_y : (2 * h.1 + j.1) % 2 = j.1 := by omega
  have hrep := eq_X_pow_mul_quadSubst_extractParityPoly_of_isXYSymmetric hx hy
  have hx_pow : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^
      (((2 * n + i.1 + j.1) - (2 * h.1 + j.1)) % 2) = X 0 ^ i.1 := by rw [hpar_x]
  have hy_pow : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^
      ((2 * h.1 + j.1) % 2) = X 1 ^ j.1 := by rw [hpar_y]
  have hi0 : (⟨((2 * n + i.1 + j.1) - (2 * h.1 + j.1)) % 2,
      Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = i := Fin.ext hpar_x
  have hj0 : (⟨(2 * h.1 + j.1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = j := Fin.ext hpar_y
  rw [hx_pow, hy_pow, hi0, hj0] at hrep
  exact hrep.symm

/-- **Theorem ** (`Quad_22_02_04.tex`, lines 465–561): if `S` is a bivariate
monic orthogonal polynomial system on a measurable domain `Ω` with respect to an `xy`-symmetric
weight `W`, then for each `i, j : Fin 2`, the extracted small polynomial system
`smallPolySys S i j` is a bivariate monic orthogonal polynomial system on `quadImageDomain Ω`
with respect to `quadWeight W i j` and Gram sequence `smallPolyGram Ω W S i j`. -/
theorem direct_quadratic_decomposition
    {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (i j : Fin 2) :
    IsBivariateMonicOPS (quadImageDomain Ω) (quadWeight W i j) (smallPolySys S i j)
      (smallPolyGram Ω W S i j) where
  monicPS := isBivariateMonicPS_smallPolySys hS.monicPS i j
  integrable m n a b := by
    have h := integrableOn_quadWeight_of_isBivariateMonicOPS hS hΩ_meas hW i j
      (smallPolySys S i j m a * smallPolySys S i j n b)
    simpa only [eval2Prod_mul] using h
  integrable_mul_x m n k a b := by
    have h := integrableOn_quadWeight_of_isBivariateMonicOPS hS hΩ_meas hW i j
      (X k * smallPolySys S i j m a * smallPolySys S i j n b)
    simpa only [eval2Prod_mul] using h
  posDef n := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext a b; simp [smallPolyGram_apply, bivariateInner_comm]) fun v hv ↦ ?_
    let J := extractParityMat ℝ i j n
    let w := Jᵀ *ᵥ v
    rw [smallPolyGram_eq_extractParityMat_mul_bigPolyGram hΩ_meas hW, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hquad : star v ⬝ᵥ ((J * bigPolyGram Ω W S i j n * Jᵀ) *ᵥ v) =
        star w ⬝ᵥ (bigPolyGram Ω W S i j n *ᵥ w) := by
      simp only [star_trivial, w]
      have hvJ : v ᵥ* J = Jᵀ *ᵥ v := by
        ext k
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hvJ]
    rw [hquad]
    exact mul_pos (by norm_num) (dotProduct_bigPolyGram_mulVec_pos hS hΩ_meas hW i j n hv)
  ortho := by
    refine ⟨fun _ ↦ rfl, fun m n hmn ↦ ?_⟩
    ext a b
    rw [bivariateGram_apply, Matrix.zero_apply]
    have hfour := bivariateInner_quadWeight_eq_four_mul_inner_quadSubst hΩ_meas hW i j
      (smallPolySys S i j m a) (smallPolySys S i j n b)
    rw [← bivariateInner_X_pow_quadSubst_eq,
      X_pow_mul_quadSubst_smallPolySys_eq hS hΩ_meas hW i j m a,
      X_pow_mul_quadSubst_smallPolySys_eq hS hΩ_meas hW i j n b,
      hS.bivariateInner_ne (by omega : 2 * m + i.1 + j.1 ≠ 2 * n + i.1 + j.1)] at hfour
    linarith

end DirectTheorem

/-! ### 4. Converse Quadratic Decomposition (Theorem ) -/

section ConverseTheorem

/-- Reconstructed `xy`-symmetric weight function `W(x, y) = 4 |x| |y| \widehat{W}(x^2, y^2)`
(`Theorem `, line 576). -/
@[expose] def converseWeight (What : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun z ↦ 4 * |z.1| * |z.2| * What (z.1 ^ 2, z.2 ^ 2)

theorem converseWeight_def (What : ℝ × ℝ → ℝ) :
    converseWeight What = fun z ↦ 4 * |z.1| * |z.2| * What (z.1 ^ 2, z.2 ^ 2) := rfl

@[simp, grind =] theorem converseWeight_apply (What : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    converseWeight What z = 4 * |z.1| * |z.2| * What (z.1 ^ 2, z.2 ^ 2) := rfl

/-- The reconstructed weight `converseWeight What` is `xy`-symmetric on
`quadPreimageDomain Ωstar`. -/
theorem isXYSymmetricWeight_converseWeight (Ωstar : Set (ℝ × ℝ)) (What : ℝ × ℝ → ℝ) :
    IsXYSymmetricWeight (quadPreimageDomain Ωstar) (converseWeight What) :=
  ⟨⟨(isXYSymmetricDomain_quadPreimageDomain Ωstar).1, fun x y _ ↦ by simp⟩,
   ⟨(isXYSymmetricDomain_quadPreimageDomain Ωstar).2, fun x y _ ↦ by simp⟩⟩

/-- Reconstructed big polynomial vector
`\mathbb{P}_n^{(i,j)} = (\mathrm{J}_n^{(i,j)})^\top \widehat{\mathbb{P}}_n^{(i,j)}`
(`Theorem `, line 573). -/
@[expose] def reconstructBigPolyVec
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) : Fin (2 * n + 1 + i.1 + j.1) → MvPolynomial (Fin 2) ℝ :=
  ((extractParityMat ℝ i j n).map C)ᵀ *ᵥ Phat i j n

theorem reconstructBigPolyVec_def
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) :
    reconstructBigPolyVec Phat i j n = ((extractParityMat ℝ i j n).map C)ᵀ *ᵥ Phat i j n := rfl

@[simp, grind =] theorem reconstructBigPolyVec_apply
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) (n : ℕ) (r : Fin (2 * n + 1 + i.1 + j.1)) :
    reconstructBigPolyVec Phat i j n r =
      if hr : r.1 % 2 = j.1 then Phat i j n ⟨r.1 / 2, by omega⟩ else 0 := by
  have htr : ((extractParityMat ℝ i j n).map (C (σ := Fin 2)))ᵀ =
      (extractParityMat (MvPolynomial (Fin 2) ℝ) i j n)ᵀ := by ext a b; simp
  rw [reconstructBigPolyVec_def, htr, transpose_extractParityMat_mulVec_apply]

private lemma reconstructBigPolyVec_congr
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) {a b : ℕ} (hab : a = b) (r : Fin (2 * b + 1 + i.1 + j.1)) :
    reconstructBigPolyVec Phat i j a (r.cast (by omega)) =
      reconstructBigPolyVec Phat i j b r := by
  subst hab; rfl

/-- Reconstructed `xy`-symmetric polynomial system `\{\mathbb{S}_n\}_{n \ge 0}` defined by
`\eqref{S-P-R1}` and `\eqref{S-P-R2}` (`Theorem `, line 573). -/
@[expose] def reconstructSymmPS
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (n : ℕ) : Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  if hn0 : n = 0 then
    fun r ↦ quadSubst (reconstructBigPolyVec Phat 0 0 0 (r.cast (by omega)))
  else if hpar : n % 2 = 0 then
    (fun r ↦ quadSubst (reconstructBigPolyVec Phat 0 0 (n / 2) (r.cast (by omega)))) +
      (fun r ↦ X 0 * X 1 *
        quadSubst (reconstructBigPolyVec Phat 1 1 (n / 2 - 1) (r.cast (by omega))))
  else
    (fun r ↦ X 0 * quadSubst (reconstructBigPolyVec Phat 1 0 (n / 2) (r.cast (by omega)))) +
      (fun r ↦ X 1 * quadSubst (reconstructBigPolyVec Phat 0 1 (n / 2) (r.cast (by omega))))

@[simp] theorem reconstructSymmPS_zero
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    reconstructSymmPS Phat 0 = fun r ↦ quadSubst (reconstructBigPolyVec Phat 0 0 0 r) := by
  simp [reconstructSymmPS]

theorem reconstructSymmPS_even_succ
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    reconstructSymmPS Phat (2 * (m + 1)) =
      (fun r ↦ quadSubst (reconstructBigPolyVec Phat 0 0 (m + 1) r)) +
        (fun r ↦ X 0 * X 1 * quadSubst (reconstructBigPolyVec Phat 1 1 m r)) := by
  have hne : 2 * (m + 1) ≠ 0 := by omega
  have hmod : (2 * (m + 1)) % 2 = 0 := by omega
  funext r
  simp only [reconstructSymmPS, hne, hmod, ↓reduceDIte, Pi.add_apply]
  rw [reconstructBigPolyVec_congr Phat 0 0 (by omega : 2 * (m + 1) / 2 = m + 1) r,
    reconstructBigPolyVec_congr Phat 1 1 (by omega : 2 * (m + 1) / 2 - 1 = m) r]

theorem reconstructSymmPS_odd
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    reconstructSymmPS Phat (2 * n + 1) =
      (fun r ↦ X 0 * quadSubst (reconstructBigPolyVec Phat 1 0 n r)) +
        (fun r ↦ X 1 * quadSubst (reconstructBigPolyVec Phat 0 1 n r)) := by
  have hne : 2 * n + 1 ≠ 0 := by omega
  have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
  funext r
  simp only [reconstructSymmPS, hne, hmod, ↓reduceDIte, Pi.add_apply]
  rw [reconstructBigPolyVec_congr Phat 1 0 (by omega : (2 * n + 1) / 2 = n) r,
    reconstructBigPolyVec_congr Phat 0 1 (by omega : (2 * n + 1) / 2 = n) r]

/-- Embedded big Gram matrix
`4 (\mathrm{J}_m^{(i,j)})^\top \widehat{\mathbf{P}}_m^{(i,j)} \mathrm{J}_m^{(i,j)}`. -/
@[expose] def embedBigGram
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin 2) (m : ℕ) :
    Matrix (Fin (2 * m + 1 + i.1 + j.1)) (Fin (2 * m + 1 + i.1 + j.1)) ℝ :=
  (4 : ℝ) • ((extractParityMat ℝ i j m)ᵀ * Ghat i j m * extractParityMat ℝ i j m)

theorem embedBigGram_def
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin 2) (m : ℕ) :
    embedBigGram Ghat i j m =
      (4 : ℝ) • ((extractParityMat ℝ i j m)ᵀ * Ghat i j m * extractParityMat ℝ i j m) := rfl

private lemma embedBigGram_congr
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin 2) {a b : ℕ} (hab : a = b) (r s : Fin (2 * b + 1 + i.1 + j.1)) :
    embedBigGram Ghat i j a (r.cast (by omega)) (s.cast (by omega)) =
      embedBigGram Ghat i j b r s := by
  subst hab; rfl

private lemma embedBigGram_apply
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin 2) (m : ℕ) (r s : Fin (2 * m + 1 + i.1 + j.1)) :
    embedBigGram Ghat i j m r s =
      if hr : r.1 % 2 = j.1 then
        if hs : s.1 % 2 = j.1 then
          4 * Ghat i j m ⟨r.1 / 2, by omega⟩ ⟨s.1 / 2, by omega⟩
        else 0
      else 0 := by
  have hr_lt : r.1 < 2 * m + 1 + i.1 + j.1 := r.2
  have hs_lt : s.1 < 2 * m + 1 + i.1 + j.1 := s.2
  have hi : i.1 < 2 := i.2
  have hj : j.1 < 2 := j.2
  simp only [embedBigGram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.transpose_apply, extractParityMat_apply]
  split_ifs with hr hs
  · rw [Finset.sum_eq_single ⟨r.1 / 2, by omega⟩]
    · have hr_eq : r.1 = 2 * (r.1 / 2) + j.1 := by omega
      dsimp only
      have hite1 : (if r.1 = 2 * (r.1 / 2) + j.1 then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
      rw [hite1, one_mul]
      rw [Finset.sum_eq_single ⟨s.1 / 2, by omega⟩]
      · have hs_eq : s.1 = 2 * (s.1 / 2) + j.1 := by omega
        dsimp only
        have hite2 : (if s.1 = 2 * (s.1 / 2) + j.1 then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
        rw [hite2, mul_one]
      · intro b _ hb
        have hne : s.1 ≠ 2 * b.1 + j.1 := fun h ↦ hb (Fin.ext (by dsimp; omega))
        simp [hne]
      · simp
    · intro a _ ha
      have hne : r.1 ≠ 2 * a.1 + j.1 := fun h ↦ ha (Fin.ext (by dsimp; omega))
      simp [hne]
    · simp
  · rw [Finset.sum_eq_zero fun a _ ↦ ?_, mul_zero]
    by_cases ha : r.1 = 2 * a.1 + j.1
    · simp only [ha, ↓reduceIte, one_mul]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [ite_eq_right (fun h ↦ by omega), mul_zero]
    · simp [ha]
  · rw [Finset.sum_eq_zero fun a _ ↦ ?_, mul_zero]
    rw [ite_eq_right (fun h ↦ by omega), zero_mul]

/-- Reconstructed Gram matrix sequence for `reconstructSymmPS Phat` on
`quadPreimageDomain Ωstar` with respect to `converseWeight What`. -/
@[expose] def reconstructSymmGram
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  if hn0 : n = 0 then
    (embedBigGram Ghat 0 0 0).submatrix (Fin.cast (by omega)) (Fin.cast (by omega))
  else if hpar : n % 2 = 0 then
    (embedBigGram Ghat 0 0 (n / 2)).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) +
      (embedBigGram Ghat 1 1 (n / 2 - 1)).submatrix (Fin.cast (by omega)) (Fin.cast (by omega))
  else
    (embedBigGram Ghat 1 0 (n / 2)).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) +
      (embedBigGram Ghat 0 1 (n / 2)).submatrix (Fin.cast (by omega)) (Fin.cast (by omega))

@[simp] theorem reconstructSymmGram_zero
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    reconstructSymmGram Ghat 0 =
      (4 : ℝ) • ((extractParityMat ℝ 0 0 0)ᵀ * Ghat 0 0 0 * extractParityMat ℝ 0 0 0) := by
  ext r s
  simp [reconstructSymmGram, embedBigGram]

theorem reconstructSymmGram_even_succ
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (m : ℕ) :
    reconstructSymmGram Ghat (2 * (m + 1)) =
      (4 : ℝ) • ((extractParityMat ℝ 0 0 (m + 1))ᵀ * Ghat 0 0 (m + 1) *
        extractParityMat ℝ 0 0 (m + 1)) +
      (4 : ℝ) • ((extractParityMat ℝ 1 1 m)ᵀ * Ghat 1 1 m * extractParityMat ℝ 1 1 m) := by
  have hne : 2 * (m + 1) ≠ 0 := by omega
  have hmod : (2 * (m + 1)) % 2 = 0 := by omega
  ext r s
  simp only [reconstructSymmGram, hne, hmod, ↓reduceDIte, Matrix.add_apply,
    Matrix.submatrix_apply]
  rw [embedBigGram_congr Ghat 0 0 (by omega : 2 * (m + 1) / 2 = m + 1) r s,
    embedBigGram_congr Ghat 1 1 (by omega : 2 * (m + 1) / 2 - 1 = m) r s]
  rfl

theorem reconstructSymmGram_odd
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (n : ℕ) :
    reconstructSymmGram Ghat (2 * n + 1) =
      (4 : ℝ) • ((extractParityMat ℝ 1 0 n)ᵀ * Ghat 1 0 n * extractParityMat ℝ 1 0 n) +
      (4 : ℝ) • ((extractParityMat ℝ 0 1 n)ᵀ * Ghat 0 1 n * extractParityMat ℝ 0 1 n) := by
  have hne : 2 * n + 1 ≠ 0 := by omega
  have hmod : ¬ (2 * n + 1) % 2 = 0 := by omega
  ext r s
  simp only [reconstructSymmGram, hne, hmod, ↓reduceDIte, Matrix.add_apply,
    Matrix.submatrix_apply]
  rw [embedBigGram_congr Ghat 1 0 (by omega : (2 * n + 1) / 2 = n) r s,
    embedBigGram_congr Ghat 0 1 (by omega : (2 * n + 1) / 2 = n) r s]
  rfl

/-- Extracting the four small systems from `reconstructSymmPS Phat` recovers `Phat i j`. -/
theorem smallPolySys_reconstructSymmPS
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (i j : Fin 2) :
    smallPolySys (reconstructSymmPS Phat) i j = Phat i j := by
  funext n h
  fin_cases i <;> fin_cases j
  · cases n with
    | zero =>
      rw [Fin.eq_zero h, smallPolySys_apply]
      simp [reconstructSymmPS_zero, reconstructBigPolyVec_apply]
    | succ m =>
      have huniq := (smallPolySys_unique_of_even_succ (reconstructSymmPS Phat) m
        (Phat 0 0 (m + 1)) (Phat 1 1 m) (reconstructSymmPS_even_succ Phat m)).1
      exact congrFun huniq.symm h
  · have huniq := (smallPolySys_unique_of_odd (reconstructSymmPS Phat) n
      (Phat 1 0 n) (Phat 0 1 n) (reconstructSymmPS_odd Phat n)).2
    exact congrFun huniq.symm h
  · have huniq := (smallPolySys_unique_of_odd (reconstructSymmPS Phat) n
      (Phat 1 0 n) (Phat 0 1 n) (reconstructSymmPS_odd Phat n)).1
    exact congrFun huniq.symm h
  · have huniq := (smallPolySys_unique_of_even_succ (reconstructSymmPS Phat) n
      (Phat 0 0 (n + 1)) (Phat 1 1 n) (reconstructSymmPS_even_succ Phat n)).2
    exact congrFun huniq.symm h

private lemma nat_trichotomy_parity (n : ℕ) :
    n = 0 ∨ (∃ m : ℕ, n = 2 * (m + 1)) ∨ (∃ m : ℕ, n = 2 * m + 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero => exact Or.inl (by omega)
    | succ m => exact Or.inr (Or.inl ⟨m, by omega⟩)
  · exact Or.inr (Or.inr ⟨k, by omega⟩)

private lemma reconstructSymmPS_entry_sector
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (n : ℕ) (r : Fin (n + 1)) :
    ∃ (i j : Fin 2) (d : ℕ) (h : Fin (d + 1)),
      n = 2 * d + i.1 + j.1 ∧
      r.1 = 2 * h.1 + j.1 ∧
      reconstructSymmPS Phat n r = X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (Phat i j d h) := by
  have hr_lt : r.1 < n + 1 := r.2
  rcases nat_trichotomy_parity n with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨0, 0, 0, 0, rfl, by omega, ?_⟩
    rw [Fin.eq_zero r, reconstructSymmPS_zero]
    simp [reconstructBigPolyVec_apply]
  · rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr
    · refine ⟨0, 0, m + 1, ⟨r.1 / 2, by omega⟩, rfl, by dsimp; omega, ?_⟩
      rw [reconstructSymmPS_even_succ, Pi.add_apply]
      have hb0 : reconstructBigPolyVec Phat 0 0 (m + 1) r =
          Phat 0 0 (m + 1) ⟨r.1 / 2, by omega⟩ := by
        simp [reconstructBigPolyVec_apply, hr]
      have hb1 : reconstructBigPolyVec Phat 1 1 m r = 0 := by
        simp only [reconstructBigPolyVec_apply, Fin.val_one]
        split_ifs
        · omega
        · rfl
      rw [hb0, hb1, quadSubst_zero, mul_zero, add_zero]
      simp
    · refine ⟨1, 1, m, ⟨r.1 / 2, by omega⟩, by simp; omega, by simp; omega, ?_⟩
      rw [reconstructSymmPS_even_succ, Pi.add_apply]
      have hb0 : reconstructBigPolyVec Phat 0 0 (m + 1) r = 0 := by
        simp only [reconstructBigPolyVec_apply, Fin.val_zero]
        split_ifs
        · omega
        · rfl
      have hb1 : reconstructBigPolyVec Phat 1 1 m r =
          Phat 1 1 m ⟨r.1 / 2, by omega⟩ := by
        simp [reconstructBigPolyVec_apply, hr]
      rw [hb0, hb1, quadSubst_zero, zero_add]
      simp
  · rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr
    · refine ⟨1, 0, k, ⟨r.1 / 2, by omega⟩, rfl, by dsimp; omega, ?_⟩
      rw [reconstructSymmPS_odd, Pi.add_apply]
      have hb10 : reconstructBigPolyVec Phat 1 0 k r =
          Phat 1 0 k ⟨r.1 / 2, by omega⟩ := by
        simp [reconstructBigPolyVec_apply, hr]
      have hb01 : reconstructBigPolyVec Phat 0 1 k r = 0 := by
        simp only [reconstructBigPolyVec_apply, Fin.val_one]
        split_ifs
        · omega
        · rfl
      rw [hb10, hb01, quadSubst_zero, mul_zero, add_zero]
      simp
    · refine ⟨0, 1, k, ⟨r.1 / 2, by omega⟩, rfl, by dsimp; omega, ?_⟩
      rw [reconstructSymmPS_odd, Pi.add_apply]
      have hb10 : reconstructBigPolyVec Phat 1 0 k r = 0 := by
        simp only [reconstructBigPolyVec_apply, Fin.val_zero]
        split_ifs
        · omega
        · rfl
      have hb01 : reconstructBigPolyVec Phat 0 1 k r =
          Phat 0 1 k ⟨r.1 / 2, by omega⟩ := by
        simp [reconstructBigPolyVec_apply, hr]
      rw [hb10, hb01, quadSubst_zero, mul_zero, zero_add]
      simp

private lemma isXSymmetricPoly_X_zero_pow (k : ℕ) :
    IsXSymmetricPoly k ((X 0 : MvPolynomial (Fin 2) ℝ) ^ k) := fun z ↦ by
  simp only [eval2Prod_pow, eval2Prod_X_zero]
  rw [neg_pow]

private lemma isXSymmetricPoly_X_one_pow (k : ℕ) :
    IsXSymmetricPoly 0 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ k) := fun z ↦ by
  simp only [eval2Prod_pow, eval2Prod_X_one, pow_zero, one_mul]

private lemma isYSymmetricPoly_X_zero_pow (k : ℕ) :
    IsYSymmetricPoly 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ k) := fun z ↦ by
  simp only [eval2Prod_pow, eval2Prod_X_zero, pow_zero, one_mul]

private lemma isYSymmetricPoly_X_one_pow (k : ℕ) :
    IsYSymmetricPoly k ((X 1 : MvPolynomial (Fin 2) ℝ) ^ k) := fun z ↦ by
  simp only [eval2Prod_pow, eval2Prod_X_one]
  rw [neg_pow]

private lemma quadSubst_bivariateXVec_eq (R : Type*) [CommRing R] (n : ℕ) (h : Fin (n + 1)) :
    quadSubst (bivariateXVec R n h) =
      X 0 ^ (2 * (n - h.1)) * X 1 ^ (2 * h.1) := by
  simp only [bivariateXVec_apply, quadSubst_mul, quadSubst_pow, quadSubst_X_zero,
    quadSubst_X_one, ← pow_mul]

private lemma X_pow_mul_quadSubst_mem_restrictTotalDegree
    {i j : Fin 2} {m N : ℕ} (hdeg : 2 * m + i.1 + j.1 ≤ N)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ restrictTotalDegree (Fin 2) ℝ m) :
    X 0 ^ i.1 * X 1 ^ j.1 * quadSubst p ∈ restrictTotalDegree (Fin 2) ℝ N := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
  have h0 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ i.1).totalDegree ≤ i.1 :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  have h1 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ j.1).totalDegree ≤ j.1 :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  have h12 : (X 0 ^ i.1 * X 1 ^ j.1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ i.1 + j.1 :=
    (totalDegree_mul _ _).trans (add_le_add h0 h1)
  have h2 : (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst p).totalDegree ≤
      (i.1 + j.1) + 2 * p.totalDegree := by
    rw [← totalDegree_quadSubst_eq p]
    exact (totalDegree_mul _ _).trans (add_le_add h12 le_rfl)
  omega

/-- The reconstructed polynomial system `reconstructSymmPS Phat` is an `xy`-symmetric monic
polynomial system whenever each `Phat i j` is a bivariate monic PS. -/
theorem isXYSymmetricMonicPS_reconstructSymmPS
    {Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hPhat : ∀ i j : Fin 2, IsBivariateMonicPS (Phat i j)) :
    IsXYSymmetricMonicPS (reconstructSymmPS Phat) := by
  refine ⟨⟨?_, ?_⟩, fun n r ↦ ?_⟩
  · simp [reconstructSymmPS_zero, reconstructBigPolyVec_apply, isBivariateMonicPS_zero (hPhat 0 0)]
  · intro N r
    obtain ⟨i, j, d, h, hdeg, hr, hp⟩ := reconstructSymmPS_entry_sector Phat (N + 1) r
    have hh : h.1 < d + 1 := h.2
    have hxv : bivariateXVec ℝ (N + 1) r =
        X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (bivariateXVec ℝ d h) := by
      rw [quadSubst_bivariateXVec_eq, bivariateXVec_apply]
      have he0 : N + 1 - r.1 = i.1 + 2 * (d - h.1) := by omega
      have he1 : r.1 = j.1 + 2 * h.1 := by omega
      rw [he0, he1, pow_add, pow_add]
      ring
    rw [hp, hxv, ← mul_sub, ← quadSubst_sub]
    cases d with
    | zero =>
      rw [Fin.eq_zero h, isBivariateMonicPS_zero (hPhat i j), bivariateXVec_zero, sub_self,
        quadSubst_zero, mul_zero]
      exact Submodule.zero_mem _
    | succ m =>
      exact X_pow_mul_quadSubst_mem_restrictTotalDegree (by omega : 2 * m + i.1 + j.1 ≤ N)
        ((hPhat i j).sub_mem_restrictTotalDegree m h)
  · obtain ⟨i, j, d, h, hn, hr, hp⟩ := reconstructSymmPS_entry_sector Phat n r
    have hi : i.1 < 2 := i.2
    have hj : j.1 < 2 := j.2
    rw [hp]
    refine ⟨(isXSymmetricPoly_mod_two_iff
        (by omega : (n - r.1) % 2 = (i.1 + 0 + 0) % 2)).2
        (((isXSymmetricPoly_X_zero_pow i.1).mul (isXSymmetricPoly_X_one_pow j.1)).mul
          (isXSymmetricPoly_quadSubst (Phat i j d h))),
      (isYSymmetricPoly_mod_two_iff
        (by omega : r.1 % 2 = (0 + j.1 + 0) % 2)).2
        (((isYSymmetricPoly_X_zero_pow i.1).mul (isYSymmetricPoly_X_one_pow j.1)).mul
          (isYSymmetricPoly_quadSubst (Phat i j d h)))⟩

private lemma integrableOn_converseWeight_sector
    {Ωstar : Set (ℝ × ℝ)} (hΩstar_meas : MeasurableSet Ωstar)
    (hΩstar_sub : Ωstar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
    {What : ℝ × ℝ → ℝ}
    {Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hPhat : ∀ i j : Fin 2, IsBivariateMonicOPS Ωstar
      (fun z ↦ z.1 ^ i.1 * z.2 ^ j.1 * What z) (Phat i j) (Ghat i j))
    (i j : Fin 2) (q : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun z ↦ eval2Prod (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q) z *
      converseWeight What z) (quadPreimageDomain Ωstar) := by
  have hbase_int : ∀ a b : Fin 2,
      IntegrableOn (fun z ↦ eval2Prod (quadSubst (X 0 ^ a.1 * X 1 ^ b.1 * q)) z *
        converseWeight What z) (quadPreimageDomain Ωstar) := fun a b ↦ by
    have hq_int :
        IntegrableOn (fun u ↦ eval2Prod (X 0 ^ a.1 * X 1 ^ b.1 * q) u * What u) Ωstar := by
      have h := (hPhat a b).integrableOn_eval_mul_weight q
      refine h.congr_fun (fun u _ ↦ ?_) hΩstar_meas
      simp only [eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one]
      ring
    have h1 := (quadPreimage_integrableOn_iff hΩstar_meas hΩstar_sub What
      (fun u ↦ eval2Prod (X 0 ^ a.1 * X 1 ^ b.1 * q) u)).2 hq_int
    refine h1.congr_fun (fun z _ ↦ ?_) (measurableSet_quadPreimageDomain hΩstar_meas)
    dsimp only
    rw [eval2Prod_quadSubst, converseWeight_apply]
    rfl
  have hweight_meas : AEStronglyMeasurable (converseWeight What)
      (volume.restrict (quadPreimageDomain Ωstar)) := by
    have h1 : IntegrableOn (fun z : ℝ × ℝ ↦ (1 : ℝ) * What z) Ωstar := by
      simpa using (hPhat 0 0).integrableOn_eval_mul_weight 1
    have h2 := (quadPreimage_integrableOn_iff hΩstar_meas hΩstar_sub What (fun _ ↦ (1 : ℝ))).2 h1
    have h3 : (fun z : ℝ × ℝ ↦ (1 : ℝ) * (4 * |z.1| * |z.2| * What (quadMap z))) =
        converseWeight What := by
      ext z; simp [converseWeight_apply]
    rw [← h3]
    exact h2.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun z ↦ eval2Prod (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q) z * converseWeight What z)
      (volume.restrict (quadPreimageDomain Ωstar)) :=
    (continuous_eval2Prod _).aestronglyMeasurable.mul hweight_meas
  have hbound : IntegrableOn
      (fun z ↦ ‖eval2Prod (quadSubst (X 0 ^ 0 * X 1 ^ 0 * q)) z * converseWeight What z‖ +
        ‖eval2Prod (quadSubst (X 0 ^ i.1 * X 1 ^ 0 * q)) z * converseWeight What z‖ +
        ‖eval2Prod (quadSubst (X 0 ^ 0 * X 1 ^ j.1 * q)) z * converseWeight What z‖ +
        ‖eval2Prod (quadSubst (X 0 ^ i.1 * X 1 ^ j.1 * q)) z * converseWeight What z‖)
      (quadPreimageDomain Ωstar) :=
    (((hbase_int 0 0).norm.add (hbase_int i 0).norm).add (hbase_int 0 j).norm).add
      (hbase_int i j).norm
  refine hbound.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  have habs_le : ∀ (a : Fin 2) (t : ℝ), |t| ^ a.1 ≤ 1 + (t ^ 2) ^ a.1 := fun a t ↦ by
    fin_cases a
    · norm_num
    · simp only [pow_one]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hprod_le : |z.1| ^ i.1 * |z.2| ^ j.1 ≤
      1 + (z.1 ^ 2) ^ i.1 + (z.2 ^ 2) ^ j.1 + (z.1 ^ 2) ^ i.1 * (z.2 ^ 2) ^ j.1 := by
    nlinarith [habs_le i z.1, habs_le j z.2, pow_nonneg (abs_nonneg z.1) i.1,
      pow_nonneg (abs_nonneg z.2) j.1, pow_nonneg (sq_nonneg z.1) i.1,
      pow_nonneg (sq_nonneg z.2) j.1]
  have hnonneg : 0 ≤ |eval2Prod (quadSubst q) z * converseWeight What z| := abs_nonneg _
  have hnorm_eq :
      ‖eval2Prod (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst q) z * converseWeight What z‖ =
        (|z.1| ^ i.1 * |z.2| ^ j.1) * |eval2Prod (quadSubst q) z * converseWeight What z| := by
    simp only [Real.norm_eq_abs, eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one,
      abs_mul, abs_pow]
    ring
  rw [hnorm_eq]
  calc (|z.1| ^ i.1 * |z.2| ^ j.1) * |eval2Prod (quadSubst q) z * converseWeight What z|
      ≤ (1 + (z.1 ^ 2) ^ i.1 + (z.2 ^ 2) ^ j.1 + (z.1 ^ 2) ^ i.1 * (z.2 ^ 2) ^ j.1) *
          |eval2Prod (quadSubst q) z * converseWeight What z| :=
        mul_le_mul_of_nonneg_right hprod_le hnonneg
    _ = ‖eval2Prod (quadSubst (X 0 ^ 0 * X 1 ^ 0 * q)) z * converseWeight What z‖ +
          ‖eval2Prod (quadSubst (X 0 ^ i.1 * X 1 ^ 0 * q)) z * converseWeight What z‖ +
          ‖eval2Prod (quadSubst (X 0 ^ 0 * X 1 ^ j.1 * q)) z * converseWeight What z‖ +
          ‖eval2Prod (quadSubst (X 0 ^ i.1 * X 1 ^ j.1 * q)) z * converseWeight What z‖ := by
        simp only [Real.norm_eq_abs, quadSubst_mul, quadSubst_pow, quadSubst_X_zero,
          quadSubst_X_one, quadSubst_one, eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero,
          eval2Prod_X_one, eval2Prod_one, abs_mul, abs_pow, abs_one,
          abs_of_nonneg (sq_nonneg z.1), abs_of_nonneg (sq_nonneg z.2), pow_zero, one_mul]
        ring

private lemma integrableOn_converseWeight_poly
    {Ωstar : Set (ℝ × ℝ)} (hΩstar_meas : MeasurableSet Ωstar)
    (hΩstar_sub : Ωstar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
    {What : ℝ × ℝ → ℝ}
    {Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hPhat : ∀ i j : Fin 2, IsBivariateMonicOPS Ωstar
      (fun z ↦ z.1 ^ i.1 * z.2 ^ j.1 * What z) (Phat i j) (Ghat i j))
    (p : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun z ↦ eval2Prod p z * converseWeight What z) (quadPreimageDomain Ωstar) := by
  have hdecomp : (fun z : ℝ × ℝ ↦ eval2Prod p z * converseWeight What z) =
      fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        eval2Prod (X 0 ^ i.1 * X 1 ^ j.1 * quadSubst (extractParityPoly i j p)) z *
          converseWeight What z := by
    ext z
    conv_lhs => rw [eq_sum_extractParityPoly p]
    simp only [eval2Prod_sum, Finset.sum_mul]
  rw [hdecomp]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_converseWeight_sector hΩstar_meas hΩstar_sub hPhat i j _

private lemma bivariateInner_converseWeight_sector
    {Ωstar : Set (ℝ × ℝ)} (hΩstar_meas : MeasurableSet Ωstar)
    (hΩstar_sub : Ωstar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
    (What : ℝ × ℝ → ℝ) (i₁ j₁ i₂ j₂ : Fin 2) (q₁ q₂ : MvPolynomial (Fin 2) ℝ) :
    bivariateInner (quadPreimageDomain Ωstar) (converseWeight What)
      (X 0 ^ i₁.1 * X 1 ^ j₁.1 * quadSubst q₁)
      (X 0 ^ i₂.1 * X 1 ^ j₂.1 * quadSubst q₂) =
    if i₁ = i₂ ∧ j₁ = j₂ then
      4 * bivariateInner Ωstar (fun u ↦ u.1 ^ i₁.1 * u.2 ^ j₁.1 * What u) q₁ q₂
    else 0 := by
  have hW := isXYSymmetricWeight_converseWeight Ωstar What
  have hΩ_meas := measurableSet_quadPreimageDomain hΩstar_meas
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [and_self, ↓reduceIte, bivariateInner_def]
      have hlhs : ∫ z in quadPreimageDomain Ωstar,
          eval2Prod (X 0 ^ i₁.1 * X 1 ^ j₁.1 * quadSubst q₁) z *
            eval2Prod (X 0 ^ i₁.1 * X 1 ^ j₁.1 * quadSubst q₂) z *
            converseWeight What z =
          ∫ z in quadPreimageDomain Ωstar,
            (fun u : ℝ × ℝ ↦ eval2Prod q₁ u * eval2Prod q₂ u * u.1 ^ i₁.1 * u.2 ^ j₁.1)
              (quadMap z) * (4 * |z.1| * |z.2| * What (quadMap z)) := by
        refine setIntegral_congr_fun hΩ_meas fun z _ ↦ ?_
        simp only [eval2Prod_mul, eval2Prod_pow, eval2Prod_X_zero, eval2Prod_X_one,
          eval2Prod_quadSubst, quadMap_apply, converseWeight_apply]
        rw [show (z.1 ^ 2) ^ i₁.1 = z.1 ^ i₁.1 * z.1 ^ i₁.1 by
              rw [← pow_mul, ← pow_add]; ring_nf,
          show (z.2 ^ 2) ^ j₁.1 = z.2 ^ j₁.1 * z.2 ^ j₁.1 by
              rw [← pow_mul, ← pow_add]; ring_nf]
        ring
      rw [hlhs, integral_quadPreimage_eq hΩstar_meas hΩstar_sub What
        (fun u ↦ eval2Prod q₁ u * eval2Prod q₂ u * u.1 ^ i₁.1 * u.2 ^ j₁.1)]
      congr 1
      refine setIntegral_congr_fun hΩstar_meas fun u _ ↦ by ring
    · rw [ite_eq_right (fun h ↦ hj h.2), bivariateInner_def]
      refine integral_eq_zero_of_neg_snd hΩ_meas hW.2.1 fun x y hxy ↦ ?_
      have hy1 : IsYSymmetricPoly j₁.1 (X 0 ^ i₁.1 * X 1 ^ j₁.1 * quadSubst q₁) := by
        rw [mul_assoc]
        simpa using (isYSymmetricPoly_X_zero_pow i₁.1).mul
          ((isYSymmetricPoly_X_one_pow j₁.1).mul (isYSymmetricPoly_quadSubst q₁))
      have hy2 : IsYSymmetricPoly j₂.1 (X 0 ^ i₁.1 * X 1 ^ j₂.1 * quadSubst q₂) := by
        rw [mul_assoc]
        simpa using (isYSymmetricPoly_X_zero_pow i₁.1).mul
          ((isYSymmetricPoly_X_one_pow j₂.1).mul (isYSymmetricPoly_quadSubst q₂))
      have hmul := hy1.mul hy2 (x, y)
      have hj12 : j₁.1 < 2 := j₁.2
      have hj22 : j₂.1 < 2 := j₂.2
      have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
      have hodd : (j₁.1 + j₂.1) % 2 = 1 := by omega
      have hneg1 : (-1 : ℝ) ^ (j₁.1 + j₂.1) = -1 := by
        rcases Nat.even_or_odd (j₁.1 + j₂.1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · omega
        · rw [hk, pow_add, pow_mul, pow_one]; norm_num
      simp only [eval2Prod_mul] at hmul ⊢
      rw [hmul, hneg1, hW.2.2 x y hxy]
      ring
  · rw [ite_eq_right (fun h ↦ hi h.1), bivariateInner_def]
    refine integral_eq_zero_of_neg_fst hΩ_meas hW.1.1 fun x y hxy ↦ ?_
    have hx1 : IsXSymmetricPoly i₁.1 (X 0 ^ i₁.1 * X 1 ^ j₁.1 * quadSubst q₁) := by
      simpa using ((isXSymmetricPoly_X_zero_pow i₁.1).mul (isXSymmetricPoly_X_one_pow j₁.1)).mul
        (isXSymmetricPoly_quadSubst q₁)
    have hx2 : IsXSymmetricPoly i₂.1 (X 0 ^ i₂.1 * X 1 ^ j₂.1 * quadSubst q₂) := by
      simpa using ((isXSymmetricPoly_X_zero_pow i₂.1).mul (isXSymmetricPoly_X_one_pow j₂.1)).mul
        (isXSymmetricPoly_quadSubst q₂)
    have hmul := hx1.mul hx2 (x, y)
    have hi12 : i₁.1 < 2 := i₁.2
    have hi22 : i₂.1 < 2 := i₂.2
    have hine : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h)
    have hodd : (i₁.1 + i₂.1) % 2 = 1 := by omega
    have hneg1 : (-1 : ℝ) ^ (i₁.1 + i₂.1) = -1 := by
      rcases Nat.even_or_odd (i₁.1 + i₂.1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · rw [hk, pow_add, pow_mul, pow_one]; norm_num
    simp only [eval2Prod_mul] at hmul ⊢
    rw [hmul, hneg1, hW.1.2 x y hxy]
    ring

private lemma posDef_embedBigGram
    {Ωstar : Set (ℝ × ℝ)} {What : ℝ × ℝ → ℝ}
    {Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hPhat : ∀ i j : Fin 2, IsBivariateMonicOPS Ωstar
      (fun z ↦ z.1 ^ i.1 * z.2 ^ j.1 * What z) (Phat i j) (Ghat i j))
    (i j : Fin 2) (m : ℕ) :
    (embedBigGram Ghat i j m).IsSymm ∧
      ∀ v : Fin (2 * m + 1 + i.1 + j.1) → ℝ,
        0 ≤ star v ⬝ᵥ (embedBigGram Ghat i j m *ᵥ v) ∧
        (extractParityMat ℝ i j m *ᵥ v ≠ 0 →
          0 < star v ⬝ᵥ (embedBigGram Ghat i j m *ᵥ v)) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext r s
    simp only [embedBigGram, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    calc ((extractParityMat ℝ i j m)ᵀ * Ghat i j m * extractParityMat ℝ i j m) s r
        = (((extractParityMat ℝ i j m)ᵀ * Ghat i j m * extractParityMat ℝ i j m)ᵀ) r s := rfl
      _ = ((extractParityMat ℝ i j m)ᵀ * (Ghat i j m)ᵀ *
            ((extractParityMat ℝ i j m)ᵀ)ᵀ) r s := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((extractParityMat ℝ i j m)ᵀ * Ghat i j m * extractParityMat ℝ i j m) r s := by
          rw [Matrix.transpose_transpose, (hPhat i j).isSymm_gram m]
  · let u := extractParityMat ℝ i j m *ᵥ v
    have hquad : star v ⬝ᵥ (embedBigGram Ghat i j m *ᵥ v) =
        4 * (star u ⬝ᵥ (Ghat i j m *ᵥ u)) := by
      simp only [embedBigGram, star_trivial, u, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    refine ⟨mul_nonneg (by norm_num) ?_, fun hu ↦
      mul_pos (by norm_num) (((hPhat i j).posDef m).dotProduct_mulVec_pos hu)⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (((hPhat i j).posDef m).dotProduct_mulVec_pos hu).le

/-- **Theorem ** (`Quad_22_02_04.tex`, lines 566–580): given a measurable subset
`Ωstar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}`, a weight `What`, and four MOPS
`Phat i j` with Gram sequences `Ghat i j` associated with `z.1^i * z.2^j * What z` on `Ωstar`,
the reconstructed system `reconstructSymmPS Phat` is an `xy`-symmetric bivariate monic orthogonal
polynomial system on `quadPreimageDomain Ωstar` with respect to `converseWeight What` and
Gram sequence `reconstructSymmGram Ghat`, and satisfies
`smallPolySys (reconstructSymmPS Phat) i j = Phat i j`. -/
theorem converse_quadratic_decomposition
    {Ωstar : Set (ℝ × ℝ)} (hΩstar_meas : MeasurableSet Ωstar)
    (hΩstar_sub : Ωstar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
    (What : ℝ × ℝ → ℝ)
    (Phat : Fin 2 → Fin 2 → ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hPhat : ∀ i j : Fin 2, IsBivariateMonicOPS Ωstar
      (fun z ↦ z.1 ^ i.1 * z.2 ^ j.1 * What z) (Phat i j) (Ghat i j)) :
    IsBivariateMonicOPS (quadPreimageDomain Ωstar) (converseWeight What)
      (reconstructSymmPS Phat) (reconstructSymmGram Ghat) ∧
    IsXYSymmetricMonicPS (reconstructSymmPS Phat) ∧
    ∀ i j : Fin 2, smallPolySys (reconstructSymmPS Phat) i j = Phat i j := by
  have hsymm : IsXYSymmetricMonicPS (reconstructSymmPS Phat) :=
    isXYSymmetricMonicPS_reconstructSymmPS fun i j ↦ (hPhat i j).monicPS
  refine ⟨?_, hsymm, smallPolySys_reconstructSymmPS Phat⟩
  refine
    { monicPS := hsymm.1
      integrable := fun m n r s ↦ by
        have h := integrableOn_converseWeight_poly hΩstar_meas hΩstar_sub hPhat
          (reconstructSymmPS Phat m r * reconstructSymmPS Phat n s)
        simpa only [eval2Prod_mul] using h
      integrable_mul_x := fun m n k r s ↦ by
        have h := integrableOn_converseWeight_poly hΩstar_meas hΩstar_sub hPhat
          (X k * reconstructSymmPS Phat m r * reconstructSymmPS Phat n s)
        simpa only [eval2Prod_mul] using h
      posDef := fun n ↦ ?_
      ortho := ?_ }
  · rcases nat_trichotomy_parity n with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
    · rw [reconstructSymmGram_zero]
      obtain ⟨hsym0, hpos0⟩ := posDef_embedBigGram hPhat 0 0 0
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym0 fun v hv ↦ (hpos0 v).2 ?_
      intro hu0
      apply hv
      ext r
      rw [Fin.eq_zero r]
      have h0 := congrFun hu0 0
      simp only [Matrix.mulVec, dotProduct, extractParityMat_apply, Fin.val_zero, mul_zero,
        zero_add] at h0
      rw [Fin.sum_univ_one] at h0
      simpa using h0
    · rw [reconstructSymmGram_even_succ]
      obtain ⟨hsym0, hpos0⟩ := posDef_embedBigGram hPhat 0 0 (m + 1)
      obtain ⟨hsym1, hpos1⟩ := posDef_embedBigGram hPhat 1 1 m
      have hsym_sum : (embedBigGram Ghat 0 0 (m + 1) + embedBigGram Ghat 1 1 m).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, hsym0.eq, hsym1.eq]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym_sum fun v hv ↦ ?_
      rw [Matrix.add_mulVec, dotProduct_add]
      by_cases hu0 : extractParityMat ℝ 0 0 (m + 1) *ᵥ v = 0
      · have hu1 : extractParityMat ℝ 1 1 m *ᵥ v ≠ 0 := by
          intro hu1
          apply hv
          calc v = (1 : Matrix (Fin (2 * (m + 1) + 1)) (Fin (2 * (m + 1) + 1)) ℝ) *ᵥ v :=
                (Matrix.one_mulVec v).symm
            _ = ((extractParityMat ℝ 0 0 (m + 1))ᵀ * extractParityMat ℝ 0 0 (m + 1) +
                  (extractParityMat ℝ 1 1 m)ᵀ * extractParityMat ℝ 1 1 m) *ᵥ v := by
                rw [transpose_mul_extractParityMat_add_succ_even_odd]
            _ = (extractParityMat ℝ 0 0 (m + 1))ᵀ *ᵥ (extractParityMat ℝ 0 0 (m + 1) *ᵥ v) +
                  (extractParityMat ℝ 1 1 m)ᵀ *ᵥ (extractParityMat ℝ 1 1 m *ᵥ v) := by
                rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hu0, hu1, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
        exact add_pos_of_nonneg_of_pos (hpos0 v).1 ((hpos1 v).2 hu1)
      · exact add_pos_of_pos_of_nonneg ((hpos0 v).2 hu0) (hpos1 v).1
    · rw [reconstructSymmGram_odd]
      obtain ⟨hsym10, hpos10⟩ := posDef_embedBigGram hPhat 1 0 k
      obtain ⟨hsym01, hpos01⟩ := posDef_embedBigGram hPhat 0 1 k
      have hsym_sum : (embedBigGram Ghat 1 0 k + embedBigGram Ghat 0 1 k).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, hsym10.eq, hsym01.eq]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym_sum fun v hv ↦ ?_
      rw [Matrix.add_mulVec, dotProduct_add]
      by_cases hu10 : extractParityMat ℝ 1 0 k *ᵥ v = 0
      · have hu01 : extractParityMat ℝ 0 1 k *ᵥ v ≠ 0 := by
          intro hu01
          apply hv
          calc v = (1 : Matrix (Fin (2 * k + 1 + 1)) (Fin (2 * k + 1 + 1)) ℝ) *ᵥ v :=
                (Matrix.one_mulVec v).symm
            _ = ((extractParityMat ℝ 1 0 k)ᵀ * extractParityMat ℝ 1 0 k +
                  (extractParityMat ℝ 0 1 k)ᵀ * extractParityMat ℝ 0 1 k) *ᵥ v := by
                rw [transpose_mul_extractParityMat_add_even_odd]
            _ = (extractParityMat ℝ 1 0 k)ᵀ *ᵥ (extractParityMat ℝ 1 0 k *ᵥ v) +
                  (extractParityMat ℝ 0 1 k)ᵀ *ᵥ (extractParityMat ℝ 0 1 k *ᵥ v) := by
                rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hu10, hu01, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
        exact add_pos_of_nonneg_of_pos (hpos10 v).1 ((hpos01 v).2 hu01)
      · exact add_pos_of_pos_of_nonneg ((hpos10 v).2 hu10) (hpos01 v).1
  · refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · ext r s
      rw [bivariateGram_apply]
      obtain ⟨i₁, j₁, d₁, h₁, hn₁, hr₁, hp₁⟩ := reconstructSymmPS_entry_sector Phat n r
      obtain ⟨i₂, j₂, d₂, h₂, hn₂, hs₂, hp₂⟩ := reconstructSymmPS_entry_sector Phat n s
      have hi₁ : i₁.1 < 2 := i₁.2
      have hj₁ : j₁.1 < 2 := j₁.2
      have hi₂ : i₂.1 < 2 := i₂.2
      have hj₂ : j₂.1 < 2 := j₂.2
      rw [hp₁, hp₂, bivariateInner_converseWeight_sector hΩstar_meas hΩstar_sub What]
      split_ifs with hij
      · rcases hij with ⟨rfl, rfl⟩
        have hd : d₁ = d₂ := by omega
        subst hd
        have hh₁ : h₁.1 < d₁ + 1 := h₁.2
        have hh₂ : h₂.1 < d₁ + 1 := h₂.2
        have hgram := congrFun (congrFun ((hPhat i₁ j₁).bivariateGram_eq d₁) h₁) h₂
        rw [bivariateGram_apply] at hgram
        rw [hgram]
        rcases nat_trichotomy_parity n with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
        · have hd0 : d₁ = 0 := by omega
          subst hd0
          rw [reconstructSymmGram_zero]
          change _ = embedBigGram Ghat 0 0 0 r s
          rw [embedBigGram_apply]
          have hi0 : i₁ = 0 := Fin.ext (by omega)
          have hj0 : j₁ = 0 := Fin.ext (by omega)
          subst hi0; subst hj0
          have hh₁0 : h₁ = 0 := Fin.ext (by omega)
          have hh₂0 : h₂ = 0 := Fin.ext (by omega)
          subst hh₁0; subst hh₂0
          simp
        · rw [reconstructSymmGram_even_succ, Matrix.add_apply]
          change _ = embedBigGram Ghat 0 0 (m + 1) r s + embedBigGram Ghat 1 1 m r s
          rw [embedBigGram_apply, embedBigGram_apply]
          rcases Nat.lt_or_ge i₁.1 1 with hi0 | hi1
          · have hi_eq : i₁ = 0 := Fin.ext (by omega)
            have hj_eq : j₁ = 0 := Fin.ext (by omega)
            subst hi_eq; subst hj_eq
            have hd_eq : d₁ = m + 1 := by simp at hn₁; omega
            subst hd_eq
            simp only [Fin.val_zero, Fin.val_one] at hr₁ hs₂ ⊢
            have hr0 : r.1 % 2 = 0 := by omega
            have hs0 : s.1 % 2 = 0 := by omega
            simp only [hr0, hs0, (by decide : ¬ (0 : ℕ) = 1), ↓reduceDIte, add_zero]
            congr 2
            · exact Fin.ext (by dsimp; omega)
            · exact Fin.ext (by dsimp; omega)
          · have hi_eq : i₁ = 1 := Fin.ext (by omega)
            have hj_eq : j₁ = 1 := Fin.ext (by omega)
            subst hi_eq; subst hj_eq
            have hd_eq : d₁ = m := by simp at hn₁; omega
            subst hd_eq
            simp only [Fin.val_zero, Fin.val_one] at hr₁ hs₂ ⊢
            have hr1' : r.1 % 2 = 1 := by omega
            have hs1' : s.1 % 2 = 1 := by omega
            simp only [hr1', hs1', (by decide : ¬ (1 : ℕ) = 0), ↓reduceDIte, zero_add]
            congr 2
            · exact Fin.ext (by dsimp; omega)
            · exact Fin.ext (by dsimp; omega)
        · rw [reconstructSymmGram_odd, Matrix.add_apply]
          change _ = embedBigGram Ghat 1 0 k r s + embedBigGram Ghat 0 1 k r s
          rw [embedBigGram_apply, embedBigGram_apply]
          rcases Nat.lt_or_ge i₁.1 1 with hi0 | hi1
          · have hi_eq : i₁ = 0 := Fin.ext (by omega)
            have hj_eq : j₁ = 1 := Fin.ext (by omega)
            subst hi_eq; subst hj_eq
            have hd_eq : d₁ = k := by simp at hn₁; omega
            subst hd_eq
            simp only [Fin.val_zero, Fin.val_one] at hr₁ hs₂ ⊢
            have hr1' : r.1 % 2 = 1 := by omega
            have hs1' : s.1 % 2 = 1 := by omega
            simp only [hr1', hs1', (by decide : ¬ (1 : ℕ) = 0), ↓reduceDIte, zero_add]
            congr 2
            · exact Fin.ext (by dsimp; omega)
            · exact Fin.ext (by dsimp; omega)
          · have hi_eq : i₁ = 1 := Fin.ext (by omega)
            have hj_eq : j₁ = 0 := Fin.ext (by omega)
            subst hi_eq; subst hj_eq
            have hd_eq : d₁ = k := by simp at hn₁; omega
            subst hd_eq
            simp only [Fin.val_zero, Fin.val_one] at hr₁ hs₂ ⊢
            have hr0 : r.1 % 2 = 0 := by omega
            have hs0 : s.1 % 2 = 0 := by omega
            simp only [hr0, hs0, (by decide : ¬ (0 : ℕ) = 1), ↓reduceDIte, add_zero]
            congr 2
            · exact Fin.ext (by dsimp; omega)
            · exact Fin.ext (by dsimp; omega)
      · have hj_ne : j₁.1 ≠ j₂.1 := by
          intro hjeq
          have hieq : i₁.1 = i₂.1 := by omega
          exact hij ⟨Fin.ext hieq, Fin.ext hjeq⟩
        rcases nat_trichotomy_parity n with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
        · omega
        · rw [reconstructSymmGram_even_succ, Matrix.add_apply]
          change 0 = embedBigGram Ghat 0 0 (m + 1) r s + embedBigGram Ghat 1 1 m r s
          rw [embedBigGram_apply, embedBigGram_apply]
          rcases Nat.mod_two_eq_zero_or_one r.1 with hr0 | hr1'
          · have hs0 : ¬ s.1 % 2 = 0 := by omega
            simp only [Fin.val_zero, Fin.val_one, hr0, hs0, (by decide : ¬ (0 : ℕ) = 1),
              ↓reduceDIte, add_zero]
          · have hs1' : ¬ s.1 % 2 = 1 := by omega
            simp only [Fin.val_zero, Fin.val_one, hr1', hs1', (by decide : ¬ (1 : ℕ) = 0),
              ↓reduceDIte, zero_add]
        · rw [reconstructSymmGram_odd, Matrix.add_apply]
          change 0 = embedBigGram Ghat 1 0 k r s + embedBigGram Ghat 0 1 k r s
          rw [embedBigGram_apply, embedBigGram_apply]
          rcases Nat.mod_two_eq_zero_or_one r.1 with hr0 | hr1'
          · have hs0 : ¬ s.1 % 2 = 0 := by omega
            simp only [Fin.val_zero, Fin.val_one, hr0, hs0, (by decide : ¬ (0 : ℕ) = 1),
              ↓reduceDIte, add_zero]
          · have hs1' : ¬ s.1 % 2 = 1 := by omega
            simp only [Fin.val_zero, Fin.val_one, hr1', hs1', (by decide : ¬ (1 : ℕ) = 0),
              ↓reduceDIte, zero_add]
    · ext r s
      rw [bivariateGram_apply, Matrix.zero_apply]
      obtain ⟨i₁, j₁, d₁, h₁, hm₁, _, hp₁⟩ := reconstructSymmPS_entry_sector Phat m r
      obtain ⟨i₂, j₂, d₂, h₂, hn₂, _, hp₂⟩ := reconstructSymmPS_entry_sector Phat n s
      rw [hp₁, hp₂, bivariateInner_converseWeight_sector hΩstar_meas hΩstar_sub What]
      split_ifs with hij
      · rcases hij with ⟨rfl, rfl⟩
        rw [(hPhat i₁ j₁).bivariateInner_ne (by omega : d₁ ≠ d₂) h₁ h₂, mul_zero]
      · rfl

end ConverseTheorem

end Papers.arxiv_2202_09575

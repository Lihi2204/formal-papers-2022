module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.BareissSOS
public import Papers.arxiv_2212_09269.PolyOpSimp

import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Fourth-Order Time Derivative of Tsallis and Shannon Entropy

Section 6 of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for Tsallis
entropy"* (`arXiv:2212.09269v1`): the 15 fourth-order integration-by-parts polynomials
`T_1(ξ), …, T_{15}(ξ)`, the reduced octic polynomial `S_α(ξ)` and its `5 × 5` symmetric matrix
representation, the Bareiss Schur-complement and Bernstein positivity certificate on `α ∈ [1, 2]`
(`e = 2 - α ∈ [0, 1]`), nonpositivity `(d^4 / dt^4) H_α[u(t)] ≤ 0` for `α ∈ (1, 2)` (and `(1, 2]`),
both Shannon limit (`α → 1`) sum-of-squares representations, and a Gaussian heat-flow
counterexample to a typographical index misprint in the first Shannon representation.

## Main declarations

* `ibpGenerator4`, `ibpPoly4`, `ibpPoly4_eq_ibpOp`, `integral_rpow_mul_ibpPoly4_eq_zero`
* `fourthOrderPoly`, `fourthOrderIBPGen`, `fourthOrderPoly_add_ibpOp_eq_dtHatOp_four`,
  `iteratedDeriv_four_tsallisDiffEntropy_eq`
* `fourthOrderMatrixZ`, `fourthOrderMatrix`, `fourthOrderCoeffZ`, `fourthOrderCoeff`,
  `fourthOrderMonomialVec`, `posSemidef_fourthOrderMatrix`, `eval_fourthOrderPoly_eq_quadForm`,
  `eval_fourthOrderPoly_nonneg`, `iteratedDeriv_four_tsallisDiffEntropy_nonpos_Ioc`,
  `iteratedDeriv_four_tsallisDiffEntropy_nonpos`
* `shannonFourthIBPGen`, `fourthOrderPoly_one_add_ibpOp_eq`,
  `iteratedDeriv_four_shannonDiffEntropy_eq`, `fourthOrderPoly_one_sos_repaired_a`,
  `iteratedDeriv_four_shannonDiffEntropy_eq_sos_a`, `iteratedDeriv_four_shannonDiffEntropy_nonpos`,
  `fourthOrderPoly_one_sos_b`, `iteratedDeriv_four_shannonDiffEntropy_eq_sos_b`,
  `shannon_fourth_deriv_published_6a_discrepancy`

## Source correspondence (`arXiv:2212.09269v1`)

* Lemma 6.1 (`\thlabel{lem: IBP formula for 4th time derivative 2}`, `main.tex:1411-1457`):
  `ibpPoly4`, `ibpPoly4_eq_ibpOp`, `integral_rpow_mul_ibpPoly4_eq_zero`.
* Reduced octic polynomial and `5 × 5` matrix (`main.tex:1545-1620`): `fourthOrderPoly`,
  `fourthOrderPoly_add_ibpOp_eq_dtHatOp_four`, `iteratedDeriv_four_tsallisDiffEntropy_eq`,
  `posSemidef_fourthOrderMatrix`, `eval_fourthOrderPoly_eq_quadForm`.
* Theorem 6.2 (`\thlabel{def: 4th Time Derivative}`, `main.tex:1625-1631`):
  `iteratedDeriv_four_tsallisDiffEntropy_nonpos` and
  `iteratedDeriv_four_tsallisDiffEntropy_nonpos_Ioc`.
* Shannon representations `(a)` and `(b)` (`main.tex:1638-1708`):
  `iteratedDeriv_four_shannonDiffEntropy_eq_sos_a`, `iteratedDeriv_four_shannonDiffEntropy_nonpos`,
  `iteratedDeriv_four_shannonDiffEntropy_eq_sos_b`.

## Formalization Notes

In Section 6 `(a)` (`main.tex:1657`), the second squared term prints `+(2 / 5) ξ_1 ξ_2` instead of
homogeneous weight-4 `+(2 / 5) ξ_1 ξ_3` (recovering Cheng–Geng 2015, Theorem 2); proved in
`iteratedDeriv_four_shannonDiffEntropy_eq_sos_a` and refuted for the literal misprint in
`shannon_fourth_deriv_published_6a_discrepancy` (discrepancy `-62 / 25 ≠ 0`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter MeasureTheory MvPolynomial Real Set
open scoped Convolution Matrix Topology

noncomputable section

section FourthOrderIBP

/-- Weight-7 log-derivative generator monomials whose spatial integration-by-parts images give the
15 fourth-order identities `ibpPoly4`. -/
def ibpGenerator4 : Fin 15 → MvPolynomial ℕ ℝ
  | ⟨0, _⟩ => X 7
  | ⟨1, _⟩ => X 3 * X 4
  | ⟨2, _⟩ => X 2 * X 5
  | ⟨3, _⟩ => X 2 ^ 2 * X 3
  | ⟨4, _⟩ => X 1 * X 6
  | ⟨5, _⟩ => X 1 * X 3 ^ 2
  | ⟨6, _⟩ => X 1 * X 2 * X 4
  | ⟨7, _⟩ => X 1 * X 2 ^ 3
  | ⟨8, _⟩ => X 1 ^ 2 * X 5
  | ⟨9, _⟩ => X 1 ^ 2 * X 2 * X 3
  | ⟨10, _⟩ => X 1 ^ 3 * X 4
  | ⟨11, _⟩ => X 1 ^ 3 * X 2 ^ 2
  | ⟨12, _⟩ => X 1 ^ 4 * X 3
  | ⟨13, _⟩ => X 1 ^ 5 * X 2
  | ⟨14, _⟩ => X 1 ^ 7

/-- The 15 octic weight-8 spatial integration-by-parts polynomials in log-derivative coordinates
associated with the fourth-order time derivative of Tsallis entropy. -/
def ibpPoly4 (α : ℝ) : Fin 15 → MvPolynomial ℕ ℝ
  | ⟨0, _⟩ => C (α - 1) * X 1 * X 7 + X 8
  | ⟨1, _⟩ => C (α - 2) * X 1 * X 3 * X 4 + X 4 ^ 2 + X 3 * X 5
  | ⟨2, _⟩ => C (α - 2) * X 1 * X 2 * X 5 + X 3 * X 5 + X 2 * X 6
  | ⟨3, _⟩ => C (α - 3) * X 1 * X 3 * X 2 ^ 2 + X 4 * X 2 ^ 2 + 2 * X 3 ^ 2 * X 2
  | ⟨4, _⟩ => C (α - 2) * X 6 * X 1 ^ 2 + X 7 * X 1 + X 2 * X 6
  | ⟨5, _⟩ => C (α - 3) * X 1 ^ 2 * X 3 ^ 2 + X 2 * X 3 ^ 2 + 2 * X 1 * X 4 * X 3
  | ⟨6, _⟩ => C (α - 3) * X 2 * X 4 * X 1 ^ 2 + X 3 * X 4 * X 1 + X 2 * X 5 * X 1 + X 2 ^ 2 * X 4
  | ⟨7, _⟩ => C (α - 4) * X 1 ^ 2 * X 2 ^ 3 + X 2 ^ 4 + 3 * X 1 * X 3 * X 2 ^ 2
  | ⟨8, _⟩ => C (α - 3) * X 5 * X 1 ^ 3 + X 6 * X 1 ^ 2 + 2 * X 2 * X 5 * X 1
  | ⟨9, _⟩ =>
      C (α - 4) * X 2 * X 3 * X 1 ^ 3 + X 3 ^ 2 * X 1 ^ 2 + X 2 * X 4 * X 1 ^ 2 +
        2 * X 2 ^ 2 * X 3 * X 1
  | ⟨10, _⟩ => C (α - 4) * X 4 * X 1 ^ 4 + X 5 * X 1 ^ 3 + 3 * X 2 * X 4 * X 1 ^ 2
  | ⟨11, _⟩ => C (α - 5) * X 2 ^ 2 * X 1 ^ 4 + 2 * X 2 * X 3 * X 1 ^ 3 + 3 * X 2 ^ 3 * X 1 ^ 2
  | ⟨12, _⟩ => C (α - 5) * X 3 * X 1 ^ 5 + X 4 * X 1 ^ 4 + 4 * X 2 * X 3 * X 1 ^ 3
  | ⟨13, _⟩ => C (α - 6) * X 2 * X 1 ^ 6 + X 3 * X 1 ^ 5 + 5 * X 2 ^ 2 * X 1 ^ 4
  | ⟨14, _⟩ => C (α - 7) * X 1 ^ 8 + 7 * X 2 * X 1 ^ 6

/-- Each polynomial `ibpPoly4 α j` coincides with the spatial divergence operator `ibpOp α`
applied to `ibpGenerator4 j`. -/
theorem ibpPoly4_eq_ibpOp (α : ℝ) (j : Fin 15) :
    ibpPoly4 α j = ibpOp α (ibpGenerator4 j) := by
  fin_cases j <;>
    · simp only [ibpPoly4, ibpGenerator4, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_pow,
        stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_sub, map_one]
      ring

/-- Vanishing of the `u(t, x)^α`-weighted spatial integral of each of the 15 fourth-order
integration-by-parts polynomials `ibpPoly4 α j` for `t > 0` and `α > 0` satisfying
`HasAlphaHeatDecay α g`. -/
theorem integral_rpow_mul_ibpPoly4_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) (j : Fin 15) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpPoly4 α j) = 0 := by
  rw [ibpPoly4_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _

end FourthOrderIBP

section FourthOrderReduction

/-- Reduced 14-monomial octic polynomial in `(ξ_1, ξ_2, ξ_3, ξ_4)` governing the fourth-order time
derivative of Tsallis entropy after eliminating higher spatial derivatives `(ξ_5, ξ_6, ξ_7, ξ_8)`
via integration by parts, parameterized by seven free real coefficients
`(c₄, c₈, c₁₀, c₁₂, c₁₃, c₁₄, c₁₅)`. -/
def fourthOrderPoly (α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) : MvPolynomial ℕ ℝ :=
  C ((α - 7) * c₁₅) * X 1 ^ 8 + C ((α - 6) * c₁₄ + 7 * c₁₅) * X 1 ^ 6 * X 2 +
    C ((α - 5) * c₁₂ + 5 * c₁₄) * X 1 ^ 4 * X 2 ^ 2 + C ((α - 2) * (α - 3) + c₈) * X 2 ^ 4 +
    C ((α - 5) * c₁₃ + c₁₄) * X 1 ^ 5 * X 3 + C ((α - 4) * c₈ + 3 * c₁₂) * X 1 ^ 2 * X 2 ^ 3 +
    C ((α - 4) * c₁₀ + 2 * c₁₂ + 4 * c₁₃) * X 1 ^ 3 * X 2 * X 3 +
    C (2 * c₄ * (3 - α) + c₁₀) * X 1 ^ 2 * X 3 ^ 2 +
    C ((α - 3) * c₄ + 3 * c₈ + 2 * c₁₀) * X 1 * X 2 ^ 2 * X 3 +
    C ((α - 2) * (α - 3) * (α - 4) + c₁₃) * X 1 ^ 4 * X 4 +
    C (10 * (α - 2) * (α - 3) + c₁₀) * X 1 ^ 2 * X 2 * X 4 +
    C (13 * (α - 2) + c₄) * X 2 ^ 2 * X 4 + C (4 * (3 * (α - 2) - c₄)) * X 1 * X 3 * X 4 +
    8 * X 4 ^ 2

/-- Combined spatial divergence generator eliminating `(ξ_5, ξ_6, ξ_7, ξ_8)` from
`(dtHatOp α)^[4] 1` in favor of `fourthOrderPoly`. -/
def fourthOrderIBPGen (α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) : MvPolynomial ℕ ℝ :=
  C α * X 7 - C (α * (α - 1)) *
    (5 * (X 3 * X 4) - 5 * (X 2 * X 5) + C c₄ * (X 2 ^ 2 * X 3) + X 1 * X 6 -
      C (2 * c₄) * (X 1 * X 3 ^ 2) + C (7 * (α - 2)) * (X 1 * X 2 * X 4) +
      C c₈ * (X 1 * X 2 ^ 3) + C (2 - α) * (X 1 ^ 2 * X 5) + C c₁₀ * (X 1 ^ 2 * X 2 * X 3) +
      C ((α - 2) * (α - 3)) * (X 1 ^ 3 * X 4) + C c₁₂ * (X 1 ^ 3 * X 2 ^ 2) +
      C c₁₃ * (X 1 ^ 4 * X 3) + C c₁₄ * (X 1 ^ 5 * X 2) + C c₁₅ * X 1 ^ 7)

/-- Exact polynomial identity decomposing the fourth rescaled heat iterate `(dtHatOp α)^[4] 1` into
`(-1)^4 α (α - 1) * fourthOrderPoly` plus `ibpOp α (fourthOrderIBPGen …)`. -/
theorem fourthOrderPoly_add_ibpOp_eq_dtHatOp_four (α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) :
    C ((-1 : ℝ) ^ 4 * α * (α - 1)) * fourthOrderPoly α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ +
      ibpOp α (fourthOrderIBPGen α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅) = (dtHatOp α)^[4] 1 := by
  rw [dtHatOp_iter_four_one, fourthOrderPoly, fourthOrderIBPGen, ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_add, stepDeriv_sub, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_ofNat, stepDeriv_X, Nat.cast_ofNat, map_ofNat]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
  ring

/-- Integral representation of the fourth time derivative of Tsallis differential entropy along the
heat flow in terms of `fourthOrderPoly` for any `α > 0`, `α ≠ 1` under `HasAlphaHeatDecay α g` and
any choice of `(c₄, c₈, c₁₀, c₁₂, c₁₃, c₁₄, c₁₅)`. -/
theorem iteratedDeriv_four_tsallisDiffEntropy_eq {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hdec : HasAlphaHeatDecay α g)
    {t : ℝ} (ht : 0 < t) (c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t =
      -(α / 16) * ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (fourthOrderPoly α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅) := by
  rw [iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp hgc hM hg hα₀ hα₁ hdec (by decide : 1 ≤ 4) ht
    (fourthOrderPoly_add_ibpOp_eq_dtHatOp_four α c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅)]
  ring

end FourthOrderReduction

section BareissCertificateAndTheorem

/-- Numerator integer-polynomial coefficient lists (in `e = 2 - α`, divided by `40` after
multiplying by `e`) defining the seven specialization parameters `(c₄, c₈, c₁₀, c₁₂, c₁₃, c₁₄, c₁₅)`
for the fourth-order positivity certificate on `α ∈ [1, 2]`. -/
def fourthOrderCoeffZ : Fin 7 → List ℤ :=
  ![[113, -11, -34, 16], [4, 41, 27, -1], [60, 279, -86, 1], [-72, -10, -108, 16],
    [22, 18, -204, 87], [83, -53, 28, 36], [-37, 10, 34, -24]]

/-- Real polynomial specialization `c_k(α) = (2 - α) * P_k(2 - α) / 40` of the seven free IBP
parameters for the fourth-order Tsallis entropy certificate on `α ∈ [1, 2]`. -/
def fourthOrderCoeff (k : Fin 7) (α : ℝ) : ℝ :=
  (2 - α) * evalPolyZ (fourthOrderCoeffZ k) (2 - α) / 40

/-- Symmetric `5 × 5` integer-polynomial matrix (in `e = 2 - α`, scaled by `Mden = 80`)
representing `fourthOrderPoly` in the monomial basis `![ξ_4, ξ_2^2, ξ_1 ξ_3, ξ_1^2 ξ_2, ξ_1^4]`. -/
def fourthOrderMatrixZ (i j : Fin 5) : List ℤ :=
  match i.1, j.1 with
  | 0, 0 => [640]
  | 0, 1 | 1, 0 => [0, -407, -11, -34, 16]
  | 0, 2 | 2, 0 => [0, -932, 44, 136, -64]
  | 0, 3 | 3, 0 => [0, 460, 679, -86, 1]
  | 0, 4 | 4, 0 => [0, -58, -102, -244, 87]
  | 1, 1 => [0, 88, 162, 54, -2]
  | 1, 2 | 2, 1 => [0, 19, 579, -46, 17, -16]
  | 1, 3 | 3, 1 => [0, -224, -116, -419, 23, 1]
  | 1, 4 | 4, 1 => [0, 110, -38, 88, 68]
  | 2, 2 => [0, 572, 966, -352, -70, 64]
  | 2, 3 | 3, 2 => [0, -176, -566, -1139, 464, -1]
  | 2, 4 | 4, 2 => [0, 17, -129, 622, -21, -87]
  | 3, 3 => [0, 1042, -250, 772, 344, -32]
  | 3, 4 | 4, 3 => [0, -591, 199, 179, -340, -36]
  | 4, 4 => [0, 370, -26, -360, 172, 48]
  | _, _ => []

/-- Real symmetric `5 × 5` Gram matrix `M(α)` with entries
`evalPolyZ (fourthOrderMatrixZ i j) (2 - α) / 80`. -/
def fourthOrderMatrix (α : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦ evalPolyZ (fourthOrderMatrixZ i j) (2 - α) / 80

/-- Weight-4 monomial basis vector `![ξ_4, ξ_2^2, ξ_1 ξ_3, ξ_1^2 ξ_2, ξ_1^4]` for the `5 × 5`
symmetric matrix representation of `fourthOrderPoly`. -/
def fourthOrderMonomialVec (ξ : ℕ → ℝ) : Fin 5 → ℝ :=
  ![ξ 4, (ξ 2) ^ 2, ξ 1 * ξ 3, (ξ 1) ^ 2 * ξ 2, (ξ 1) ^ 4]

private def a4MatZ (i j : Fin 4) : List ℤ :=
  match i.1, j.1 with
  | 0, 0 => [56320, -61969, 25606, -29077, 12276, -804, 1088, -256]
  | 0, 1 | 1, 0 => [12160, -8764, -21784, 35028, -18384, 3216, -4352, 1024]
  | 0, 2 | 2, 0 => [-143360, 112980, 13253, 2827, 15827, -13777, 1410, -16]
  | 0, 3 | 3, 0 => [70400, -47926, 14168, -58882, 30185, -5707, 6862, -1392]
  | 1, 1 => [366080, -250384, -143264, 206768, -90304, -12864, 17408, -4096]
  | 1, 2 | 2, 1 => [-112640, 66480, -116372, 124372, -58828, 55108, -5640, 64]
  | 1, 3 | 3, 1 => [10880, -136616, 305568, -228472, 46300, 22828, -27448, 5568]
  | 2, 2 => [666880, -371600, -130600, -161761, 95388, -8754, 172, -1]
  | 2, 3 | 3, 2 => [-378240, 154040, 200862, -41090, 93902, -79955, 7726, -87]
  | 3, 3 => [236800, -20004, -242232, 71372, -8964, -41788, 42456, -7569]
  | _, _ => []

private def a3MatZ (i j : Fin 3) : List ℤ :=
  match i.1, j.1 with
  | 0, 0 => [20469760000, -36574097920, 17274241280, 2233548800, -9206604800, 12089346560,
      -9571738880, 4601103360, -1027896320, 33013760, -50135040, 10485760]
  | 0, 1 | 1, 0 => [-4600627200, 8094097920, -15851984000, 26758151040, -23788001280,
      16665947520, -11095671040, 5002151680, -1979544960, 699362560, -74475520, -655360]
  | 0, 2 | 2, 0 => [-243302400, -7168670080, 26895427200, -38287651200, 31094647680,
      -20557093760, 12048753920, -4462329600, 600063360, 113447680, -23418880]
  | 1, 1 => [17006592000, -29860773120, 23783837440, -32107377920, 34767394560, -19447996160,
      10209103360, -5511768320, 1306725120, 96803840, -79975680, 5263360]
  | 1, 2 | 2, 1 => [-11209932800, 17290224000, -1405577600, -9424855040, 13669151360,
      -16779314560, 11330650240, -5451581440, 2665716480, -791544960, 47544320, 6789120]
  | 2, 2 => [8380416000, -9052903680, -10631133440, 21281506560, -17736421120, 12002283520,
      -5859660800, 1692062720, 434307840, -602351360, 136090880, -7864320]
  | _, _ => []

private def a2MatZ (i j : Fin 2) : List ℤ :=
  match i.1, j.1 with
  | 0, 0 => [5805310476288000, -14187117920256000, 11249492343193600, -4845883249049600,
      1741707932467200, 7706718701158400, -17745286877184000, 18978359213260800,
      -14645964702515200, 9203339752652800, -4631433988505600, 1718638421196800,
      -360353553612800, 14511019212800, 3778779545600, -213909504000]
  | 0, 1 | 1, 0 => [-4094175739904000, 8508467222937600, -795271139737600, -13406326129459200,
      22987195394048000, -26748689723801600, 22564092355379200, -13151526963200000,
      5468967918796800, -1461797345689600, -54896924262400, 316808901836800,
      -175812414668800, 40859323187200, -1739731763200, -278082355200]
  | 1, 1 => [3044849221632000, -5444228850892800, -3469315517644800, 18940259196108800,
      -28635381881241600, 28891426651750400, -21799324522086400, 12836602219724800,
      -6131217159782400, 2273484217958400, -590400747110400, 111474097766400,
      -48678681804800, 29051232665600, -5745410048000, 322122547200]
  | _, _ => []

private def a1MatZ (i j : Fin 1) : List ℤ :=
  match i.1, j.1 with
  | 0, 0 => [44652213598945280000, -170966300129492992000, 264791847398277120000,
      -25923679545196544000, -1528478128499851264000, 6260856187650048000000,
      -14422772803534585856000, 22122250853303189504000, -24449768734170021888000,
      20752488251999125504000, -14220697178269024256000, 8021901259062640640000,
      -3679756357156208640000, 1333659927509991424000, -358641235062685696000,
      60923211509399552000, -4637401492750336000, 60503887446016000,
      74335576915968000, -13946044022784000]
  | _, _ => []

private def bern4List : List ℤ :=
  [5913600, 4984065, 4182560, 3421854, 2651544, 1854035, 1056840, 334320]
private def bern3List : List ℤ :=
  [4728514560000, 3960458503680, 3264954260736, 2645128799488, 2097664464896, 1618843651840,
    1205807608960, 856250145408, 568327958016, 341268899328, 174944931840, 64917135360]
private def bern2List : List ℤ :=
  [52300042080878592000, 43779259057972838400, 36223682478113095680, 29537363852968181760,
    23635849966561198080, 18469303031373004800, 14013679328066764800, 10256536031732121600,
    7183531576964055040, 4767746575062712320, 2962685667201024000, 1698674489171066880,
    882996861120675840, 406500182666772480, 159449276895068160, 50472367084339200]
private def bern1List : List ℤ :=
  [129933788917066062888960000, 103749787153333822685184000, 82071748256778064232448000,
    64821823417724562309120000, 50774658871527828357120000, 39124175159530534993920000,
    29503504006843856191488000, 21735642803726982316032000, 15651070581078523379712000,
    11020956654224940466176000, 7572731811686070091776000, 5039573284273666654208000,
    3204007250942262116352000, 1912451193916923838464000, 1056878401622576332800000,
    540431596753776279552000, 258213821747358597120000, 112992186027132059648000,
    39279020242956189696000, 8228030157699416064000]

private def fourthOrderBareissChain : BareissChain 1 1 4 [1] a4MatZ :=
  .cons [1] a4MatZ a3MatZ 105 7 bern4List (by decide) (by decide) (by decide) <|
    .cons (a4MatZ 0 0) a3MatZ a2MatZ 231 11 bern3List (by decide) (by decide) (by decide) <|
    .cons (a3MatZ 0 0) a2MatZ a1MatZ 9009 15 bern2List (by decide) (by decide) (by decide) <|
    .cons (a2MatZ 0 0) a1MatZ (fun i : Fin 0 ↦ i.elim0) 2909907 19 bern1List
      (by decide) (by decide) (by decide) <| .nil (a1MatZ 0 0) (fun i : Fin 0 ↦ i.elim0)

private lemma fourthOrder_schurBorder :
    schurBorderMatchZ 8 80 51200 fourthOrderMatrixZ a4MatZ = true := by decide

/-- Positive semidefiniteness of the `5 × 5` symmetric matrix `fourthOrderMatrix α` for every
`α ∈ [1, 2]`, certified by the exact Bareiss Schur-complement and Bernstein polynomial chain on
`e = 2 - α ∈ [0, 1]`. -/
theorem posSemidef_fourthOrderMatrix {α : ℝ} (hα : α ∈ Icc 1 2) :
    (fourthOrderMatrix α).PosSemidef := by
  have he : 2 - α ∈ Icc (0 : ℝ) ((1 : ℤ) / (1 : ℤ)) :=
    ⟨by linarith [hα.2], by simp only [Int.cast_one, div_one]; linarith [hα.1]⟩
  simpa [fourthOrderMatrix] using posSemidef_border_of_schurBorderMatchZ
    (by decide) (by decide) (by decide) fourthOrder_schurBorder fourthOrderBareissChain he

/-- Quadratic-form identity equating `fourthOrderPoly` under the polynomial specialization
`fourthOrderCoeff` to `v(ξ)ᵀ M(α) v(ξ)` on `fourthOrderMonomialVec ξ`. -/
theorem eval_fourthOrderPoly_eq_quadForm (α : ℝ) (ξ : ℕ → ℝ) :
    MvPolynomial.eval ξ (fourthOrderPoly α (fourthOrderCoeff 0 α) (fourthOrderCoeff 1 α)
        (fourthOrderCoeff 2 α) (fourthOrderCoeff 3 α) (fourthOrderCoeff 4 α)
        (fourthOrderCoeff 5 α) (fourthOrderCoeff 6 α)) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        fourthOrderMonomialVec ξ i * fourthOrderMatrix α i j * fourthOrderMonomialVec ξ j := by
  simp only [fourthOrderPoly, fourthOrderCoeff, fourthOrderCoeffZ, fourthOrderMatrix,
    fourthOrderMatrixZ, fourthOrderMonomialVec, Fin.sum_univ_five, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalPolyZ_cons, evalPolyZ_nil,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, map_ofNat]
  norm_num; ring

/-- Pointwise nonnegativity of `fourthOrderPoly` specialized at `fourthOrderCoeff` for every
`α ∈ [1, 2]` and arbitrary coordinate vector `ξ : ℕ → ℝ`. -/
theorem eval_fourthOrderPoly_nonneg {α : ℝ} (hα : α ∈ Icc 1 2) (ξ : ℕ → ℝ) :
    0 ≤ MvPolynomial.eval ξ (fourthOrderPoly α (fourthOrderCoeff 0 α) (fourthOrderCoeff 1 α)
        (fourthOrderCoeff 2 α) (fourthOrderCoeff 3 α) (fourthOrderCoeff 4 α)
        (fourthOrderCoeff 5 α) (fourthOrderCoeff 6 α)) := by
  have he : 2 - α ∈ Icc (0 : ℝ) ((1 : ℤ) / (1 : ℤ)) :=
    ⟨by linarith [hα.2], by simp only [Int.cast_one, div_one]; linarith [hα.1]⟩
  rw [eval_fourthOrderPoly_eq_quadForm]
  simpa [fourthOrderMatrix] using quadForm_border_nonnegZ (by decide) (by decide) (by decide)
    fourthOrder_schurBorder fourthOrderBareissChain he (fourthOrderMonomialVec ξ)

/-- Nonpositivity of the fourth time derivative of Tsallis differential entropy `(d^4 / dt^4) H_α`
along the heat flow for every bounded continuous probability density `g`, `α ∈ (1, 2]`, and
`t > 0` (requiring no auxiliary tail-moment hypothesis since `α > 1`). -/
theorem iteratedDeriv_four_tsallisDiffEntropy_nonpos_Ioc {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioc 1 2) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 4 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t ≤ 0 := by
  rw [iteratedDeriv_four_tsallisDiffEntropy_eq hgc hM hg (zero_lt_one.trans hα.1) hα.1.ne'
    (hasAlphaHeatDecay_of_one_lt hα.1 g) ht (fourthOrderCoeff 0 α) (fourthOrderCoeff 1 α)
    (fourthOrderCoeff 2 α) (fourthOrderCoeff 3 α) (fourthOrderCoeff 4 α) (fourthOrderCoeff 5 α)
    (fourthOrderCoeff 6 α)]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have := hα.1; positivity))
    (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (pos_heatSolution hgc hg ht x).le α)
      (eval_fourthOrderPoly_nonneg ⟨hα.1.le, hα.2⟩ _))

/-- Nonpositivity of the fourth time derivative of Tsallis differential entropy
`(d^4 / dt^4) H_α[u(t)] ≤ 0` along the heat flow for every bounded continuous probability density
`g`, `α ∈ (1, 2)`, and `t > 0`. -/
theorem iteratedDeriv_four_tsallisDiffEntropy_nonpos {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioo 1 2) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 4 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t ≤ 0 :=
  iteratedDeriv_four_tsallisDiffEntropy_nonpos_Ioc hgc hM hg ⟨hα.1, hα.2.le⟩ ht

end BareissCertificateAndTheorem

section ShannonFourthOrder

/-- Spatial divergence generator reducing the third rescaled Shannon iterate
`(dtHatOp 1)^[3] (X 1 ^ 2)` to `-fourthOrderPoly 1 c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅`. -/
def shannonFourthIBPGen (c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) : MvPolynomial ℕ ℝ :=
  8 * (X 3 * X 4) - 2 * (X 2 * X 5) + C (c₄ - 3) * (X 2 ^ 2 * X 3) + 2 * (X 1 * X 6) -
    C (2 * c₄) * (X 1 * X 3 ^ 2) - 10 * (X 1 * X 2 * X 4) + C (c₈ + 2) * (X 1 * X 2 ^ 3) +
    X 1 ^ 2 * X 5 + C c₁₀ * (X 1 ^ 2 * X 2 * X 3) + 2 * (X 1 ^ 3 * X 4) +
    C c₁₂ * (X 1 ^ 3 * X 2 ^ 2) + C c₁₃ * (X 1 ^ 4 * X 3) + C c₁₄ * (X 1 ^ 5 * X 2) +
    C c₁₅ * X 1 ^ 7

/-- Exact polynomial identity decomposing `(dtHatOp 1)^[3] (X 1 ^ 2)` into
`-fourthOrderPoly 1 c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ + ibpOp 1 (shannonFourthIBPGen …)`. -/
theorem fourthOrderPoly_one_add_ibpOp_eq (c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) :
    -fourthOrderPoly 1 c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ +
      ibpOp 1 (shannonFourthIBPGen c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅) = (dtHatOp 1)^[3] (X 1 ^ 2) := by
  rw [dtHatOp_one_iter_three_X1_sq, fourthOrderPoly, shannonFourthIBPGen, ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_add, stepDeriv_sub, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_ofNat, stepDeriv_X, Nat.cast_ofNat, map_ofNat]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- General fourth time derivative identity for Shannon differential entropy along the heat flow in
terms of `fourthOrderPoly 1 c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅` under `HasAlphaHeatDecay 1 g`. -/
theorem iteratedDeriv_four_shannonDiffEntropy_eq {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) (c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 16 : ℝ) * ∫ x : ℝ, heatSolution g t x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (fourthOrderPoly 1 c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅) := by
  have hS : C ((-1 : ℝ) ^ (4 + 1)) * fourthOrderPoly 1 c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅ +
      ibpOp 1 (shannonFourthIBPGen c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅) = (dtHatOp 1)^[4 - 1] (X 1 ^ 2) := by
    rw [show ((-1 : ℝ) ^ (4 + 1)) = -1 by norm_num, map_neg, map_one, neg_one_mul]
    exact fourthOrderPoly_one_add_ibpOp_eq c₄ c₈ c₁₀ c₁₂ c₁₃ c₁₄ c₁₅
  rw [iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp hgc hM hg hdec (by decide : 1 ≤ 4) ht hS]
  ring

/-- Rational sum-of-squares decomposition of `fourthOrderPoly 1` at
`(9/5, 146/75, 28/5, -302/75, -2, 272/125, -1516/4375)` with homogeneous weight-4 cross term
`+(2 / 5) ξ_1 ξ_3` in the second square. -/
theorem fourthOrderPoly_one_sos_repaired_a (ξ : ℕ → ℝ) :
    MvPolynomial.eval ξ (fourthOrderPoly 1 (9 / 5) (146 / 75) (28 / 5) (-302 / 75) (-2)
        (272 / 125) (-1516 / 4375)) =
      8 * ((-(1 / 2 : ℝ) * ξ 1 ^ 4 + (8 / 5 : ℝ) * ξ 1 ^ 2 * ξ 2 - (6 / 5 : ℝ) * ξ 1 * ξ 3 -
            (7 / 10 : ℝ) * ξ 2 ^ 2 + ξ 4) ^ 2 +
          ((9 / 100 : ℝ) * ξ 1 ^ 4 - (1 / 3 : ℝ) * ξ 1 ^ 2 * ξ 2 + (2 / 5 : ℝ) * ξ 1 * ξ 3) ^ 2 +
          ((1 / 25 : ℝ) * ξ 1 ^ 4 - (1 / 25 : ℝ) * ξ 1 ^ 2 * ξ 2) ^ 2 +
          (13 / 70000 : ℝ) * ξ 1 ^ 8 + (7 / 11250 : ℝ) * ξ 1 ^ 4 * ξ 2 ^ 2 +
          (1 / 300 : ℝ) * ξ 2 ^ 4) := by
  simp only [fourthOrderPoly, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_ofNat]
  ring

/-- First sum-of-squares integral representation of the fourth time derivative of Shannon
differential entropy along the heat flow (with homogeneous weight-4 term `+(2 / 5) ξ_1 ξ_3` in the
second square). -/
theorem iteratedDeriv_four_shannonDiffEntropy_eq_sos_a {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 4 (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 2 : ℝ) * ∫ x : ℝ, heatSolution g t x *
        ((-(1 / 2 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 4 +
            (8 / 5 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 2 *
              logDerivCoord (heatSolution g t) 2 x -
            (6 / 5 : ℝ) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 3 x -
            (7 / 10 : ℝ) * logDerivCoord (heatSolution g t) 2 x ^ 2 +
            logDerivCoord (heatSolution g t) 4 x) ^ 2 +
          ((9 / 100 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 4 -
            (1 / 3 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 2 *
              logDerivCoord (heatSolution g t) 2 x +
            (2 / 5 : ℝ) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          ((1 / 25 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 4 -
            (1 / 25 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 2 *
              logDerivCoord (heatSolution g t) 2 x) ^ 2 +
          (13 / 70000 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 8 +
          (7 / 11250 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 4 *
            logDerivCoord (heatSolution g t) 2 x ^ 2 +
          (1 / 300 : ℝ) * logDerivCoord (heatSolution g t) 2 x ^ 4) := by
  rw [iteratedDeriv_four_shannonDiffEntropy_eq hgc hM hg hdec ht (9 / 5) (146 / 75) (28 / 5)
    (-302 / 75) (-2) (272 / 125) (-1516 / 4375), show -(1 / 2 : ℝ) = -(1 / 16 : ℝ) * 8 by norm_num,
    mul_assoc, ← integral_const_mul (8 : ℝ)]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only; rw [fourthOrderPoly_one_sos_repaired_a]; ring

/-- Nonpositivity of the fourth time derivative of Shannon differential entropy along the heat flow
for every bounded continuous probability density `g` satisfying `HasAlphaHeatDecay 1 g` and every
`t > 0`. -/
theorem iteratedDeriv_four_shannonDiffEntropy_nonpos {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 4
      (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t ≤ 0 := by
  rw [iteratedDeriv_four_shannonDiffEntropy_eq hgc hM hg hdec ht (fourthOrderCoeff 0 1)
    (fourthOrderCoeff 1 1) (fourthOrderCoeff 2 1) (fourthOrderCoeff 3 1) (fourthOrderCoeff 4 1)
    (fourthOrderCoeff 5 1) (fourthOrderCoeff 6 1)]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (integral_nonneg fun x ↦ mul_nonneg (pos_heatSolution hgc hg ht x).le
      (eval_fourthOrderPoly_nonneg ⟨le_rfl, one_le_two⟩ _))

private lemma sqrt_div_eq_sqrt_mul_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(a / b) = √(a * b) / b := by
  rw [show a / b = (a * b) / b ^ 2 by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]

private lemma inv_sqrt_eq_div {b : ℝ} (hb : 0 < b) : (√b)⁻¹ = √b / b := by
  rw [inv_eq_iff_eq_inv]; field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']; exact Real.sq_sqrt hb.le

/-- Five-term radical sum-of-squares decomposition of `fourthOrderPoly 1` at
`(9/4, 17/10, 7, -23/5, -5/2, 8/3, -4/9)`. -/
theorem fourthOrderPoly_one_sos_b (ξ : ℕ → ℝ) :
    MvPolynomial.eval ξ
        (fourthOrderPoly 1 (9 / 4) (17 / 10) 7 (-23 / 5) (-5 / 2) (8 / 3) (-4 / 9)) =
      (2 * √(2 / 3 : ℝ) * ξ 1 ^ 4 - (37 / (3 * √6)) * ξ 1 ^ 2 * ξ 2 + (19 / (2 * √6)) * ξ 1 * ξ 3 +
          (3 / 2 : ℝ) * √(3 / 2 : ℝ) * ξ 2 ^ 2 - (17 / 8 : ℝ) * √(3 / 2 : ℝ) * ξ 4) ^ 2 +
        ((1 / 3 : ℝ) * √(103 / 30 : ℝ) * ξ 1 ^ 2 * ξ 2 -
          (1 / 2 : ℝ) * √(103 / 30 : ℝ) * ξ 1 * ξ 3 - 3 * √(6 / 515 : ℝ) * ξ 2 ^ 2 +
          (19 / 8 : ℝ) * √(15 / 206 : ℝ) * ξ 4) ^ 2 +
        (-(1 / 4 : ℝ) * √(5 / 2 : ℝ) * ξ 2 ^ 2 + (1 / √10) * ξ 1 * ξ 3 +
          (3 / 8 : ℝ) * √(5 / 2 : ℝ) * ξ 4) ^ 2 +
        ((9 / 4 : ℝ) * √(13 / 1030 : ℝ) * ξ 2 ^ 2 -
          (77 / 72 : ℝ) * √(65 / 206 : ℝ) * ξ 4) ^ 2 + (67 / 648 : ℝ) * ξ 4 ^ 2 := by
  have hsd (a b c : ℝ) (ha : 0 ≤ a := by norm_num) (hb : 0 < b := by norm_num)
      (h : a * b = c := by norm_num) : √(a / b) = √c / b := by
    rw [sqrt_div_eq_sqrt_mul_div ha hb, h]
  rw [hsd 2 3 6, hsd 3 2 6, hsd 103 30 3090, hsd 6 515 3090, hsd 15 206 3090, hsd 5 2 10,
    hsd 13 1030 13390, hsd 65 206 13390, show (1 : ℝ) / √10 = √10 / 10 by
      rw [one_div, inv_sqrt_eq_div (by norm_num)],
    show (37 : ℝ) / (3 * √6) = 37 * √6 / 18 by
      rw [div_mul_eq_div_div, div_eq_mul_inv (_ / _), inv_sqrt_eq_div (by norm_num)]; ring,
    show (19 : ℝ) / (2 * √6) = 19 * √6 / 12 by
      rw [div_mul_eq_div_div, div_eq_mul_inv (_ / _), inv_sqrt_eq_div (by norm_num)]; ring]
  have hs1 : (2 * (√6 / 3) * ξ 1 ^ 4 - 37 * √6 / 18 * ξ 1 ^ 2 * ξ 2 + 19 * √6 / 12 * ξ 1 * ξ 3 +
        3 / 2 * (√6 / 2) * ξ 2 ^ 2 - 17 / 8 * (√6 / 2) * ξ 4) ^ 2 =
      (√6 : ℝ) ^ 2 * ((2 / 3 : ℝ) * ξ 1 ^ 4 - (37 / 18 : ℝ) * ξ 1 ^ 2 * ξ 2 +
        (19 / 12 : ℝ) * ξ 1 * ξ 3 + (3 / 4 : ℝ) * ξ 2 ^ 2 - (17 / 16 : ℝ) * ξ 4) ^ 2 := by ring
  have hs2 : (1 / 3 * (√3090 / 30) * ξ 1 ^ 2 * ξ 2 - 1 / 2 * (√3090 / 30) * ξ 1 * ξ 3 -
        3 * (√3090 / 515) * ξ 2 ^ 2 + 19 / 8 * (√3090 / 206) * ξ 4) ^ 2 =
      (√3090 : ℝ) ^ 2 * ((1 / 90 : ℝ) * ξ 1 ^ 2 * ξ 2 - (1 / 60 : ℝ) * ξ 1 * ξ 3 -
        (3 / 515 : ℝ) * ξ 2 ^ 2 + (19 / 1648 : ℝ) * ξ 4) ^ 2 := by ring
  have hs3 : (-(1 / 4 : ℝ) * (√10 / 2) * ξ 2 ^ 2 + √10 / 10 * ξ 1 * ξ 3 +
        3 / 8 * (√10 / 2) * ξ 4) ^ 2 =
      (√10 : ℝ) ^ 2 * (-(1 / 8 : ℝ) * ξ 2 ^ 2 + (1 / 10 : ℝ) * ξ 1 * ξ 3 +
        (3 / 16 : ℝ) * ξ 4) ^ 2 := by ring
  have hs4 : (9 / 4 * (√13390 / 1030) * ξ 2 ^ 2 - 77 / 72 * (√13390 / 206) * ξ 4) ^ 2 =
      (√13390 : ℝ) ^ 2 * ((9 / 4120 : ℝ) * ξ 2 ^ 2 - (77 / 14832 : ℝ) * ξ 4) ^ 2 := by ring
  rw [hs1, hs2, hs3, hs4, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  simp only [fourthOrderPoly, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_ofNat]; ring

/-- Second five-term radical sum-of-squares integral representation of the fourth time derivative
of Shannon differential entropy along the heat flow, corresponding to the parameter choice
`(9/4, 17/10, 7, -23/5, -5/2, 8/3, -4/9)`. -/
theorem iteratedDeriv_four_shannonDiffEntropy_eq_sos_b {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 4 (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 16 : ℝ) * ∫ x : ℝ, heatSolution g t x *
        ((2 * √(2 / 3 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 4 -
            (37 / (3 * √6)) * logDerivCoord (heatSolution g t) 1 x ^ 2 *
              logDerivCoord (heatSolution g t) 2 x +
            (19 / (2 * √6)) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 3 x +
            (3 / 2 : ℝ) * √(3 / 2 : ℝ) * logDerivCoord (heatSolution g t) 2 x ^ 2 -
            (17 / 8 : ℝ) * √(3 / 2 : ℝ) * logDerivCoord (heatSolution g t) 4 x) ^ 2 +
          ((1 / 3 : ℝ) * √(103 / 30 : ℝ) * logDerivCoord (heatSolution g t) 1 x ^ 2 *
              logDerivCoord (heatSolution g t) 2 x -
            (1 / 2 : ℝ) * √(103 / 30 : ℝ) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 3 x -
            3 * √(6 / 515 : ℝ) * logDerivCoord (heatSolution g t) 2 x ^ 2 +
            (19 / 8 : ℝ) * √(15 / 206 : ℝ) * logDerivCoord (heatSolution g t) 4 x) ^ 2 +
          (-(1 / 4 : ℝ) * √(5 / 2 : ℝ) * logDerivCoord (heatSolution g t) 2 x ^ 2 +
            (1 / √10) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 3 x +
            (3 / 8 : ℝ) * √(5 / 2 : ℝ) * logDerivCoord (heatSolution g t) 4 x) ^ 2 +
          ((9 / 4 : ℝ) * √(13 / 1030 : ℝ) * logDerivCoord (heatSolution g t) 2 x ^ 2 -
            (77 / 72 : ℝ) * √(65 / 206 : ℝ) * logDerivCoord (heatSolution g t) 4 x) ^ 2 +
          (67 / 648 : ℝ) * logDerivCoord (heatSolution g t) 4 x ^ 2) := by
  rw [iteratedDeriv_four_shannonDiffEntropy_eq hgc hM hg hdec ht (9 / 4) (17 / 10) 7 (-23 / 5)
    (-5 / 2) (8 / 3) (-4 / 9)]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only; rw [fourthOrderPoly_one_sos_b]

end ShannonFourthOrder

section GaussianDiscrepancyCounterexample

private lemma heatSolution_isotropicGaussianPDF_half :
    heatSolution (InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ)) (1 / 2 : ℝ) =
      InformationTheory.isotropicGaussianPDF 1 := by
  funext x
  have hg_eq : (InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ) : ℝ → ℝ) =
      TauCeti.heatKernel (1 / 4 : ℝ) := funext fun y ↦ by
    rw [InformationTheory.isotropicGaussianPDF_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  rw [heatSolution_eq_convolution _ (by norm_num : (0 : ℝ) < 1 / 2) x, hg_eq,
    show ((1 / 2 : ℝ) / 2) = (1 / 4 : ℝ) by norm_num,
    congrFun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)) x,
    show (1 / 4 : ℝ) + 1 / 4 = (1 : ℝ) / 2 by norm_num,
    ← InformationTheory.isotropicGaussianPDF_of_pos one_pos x]

private lemma logDerivCoord_isotropicGaussianPDF_one (m : ℕ) (x : ℝ) :
    logDerivCoord (InformationTheory.isotropicGaussianPDF 1) m x =
      (-1 : ℝ) ^ m * (TauCeti.hermiteℝ m).eval x := by
  have hu_eq : (InformationTheory.isotropicGaussianPDF 1 : ℝ → ℝ) =
      TauCeti.heatKernel ((1 : ℝ) / 2) :=
    funext fun y ↦ InformationTheory.isotropicGaussianPDF_of_pos one_pos y
  rw [logDerivCoord_def, hu_eq, iteratedDeriv_heatKernel_half m one_pos x, ← hu_eq]
  simp only [Real.sqrt_one, inv_one, one_pow, mul_one, div_one]
  exact mul_div_cancel_right₀ _ (InformationTheory.isotropicGaussianPDF_pos one_pos x).ne'

private lemma logDerivCoord_isotropicGaussianPDF_one_1 (x : ℝ) :
    logDerivCoord (InformationTheory.isotropicGaussianPDF 1) 1 x = -x := by
  rw [logDerivCoord_isotropicGaussianPDF_one, TauCeti.eval_hermiteℝ]; simp

private lemma logDerivCoord_isotropicGaussianPDF_one_2 (x : ℝ) :
    logDerivCoord (InformationTheory.isotropicGaussianPDF 1) 2 x = x ^ 2 - 1 := by
  rw [logDerivCoord_isotropicGaussianPDF_one, TauCeti.eval_hermiteℝ]
  simp only [Polynomial.hermite_succ, Polynomial.hermite_zero, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_one, map_sub, map_add, map_mul, map_one,
    map_zero, Polynomial.aeval_X]; ring

private lemma logDerivCoord_isotropicGaussianPDF_one_3 (x : ℝ) :
    logDerivCoord (InformationTheory.isotropicGaussianPDF 1) 3 x = -x ^ 3 + 3 * x := by
  rw [logDerivCoord_isotropicGaussianPDF_one, TauCeti.eval_hermiteℝ]
  simp only [Polynomial.hermite_succ, Polynomial.hermite_zero, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_one, map_sub, map_add, map_mul, map_one,
    map_zero, Polynomial.aeval_X]; ring

private lemma gaussian_half_props :
    Continuous (InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ) : ℝ → ℝ) ∧
    (∀ y : ℝ, |InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ) y| ≤ π ^ (-(1 : ℝ) / 2)) ∧
    InformationTheory.IsProbabilityDensity
      (InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ) : ℝ → ℝ) ∧
    HasAlphaHeatDecay 1 (InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨(InformationTheory.contDiff_isotropicGaussianPDF (E := ℝ) (1 / 2 : ℝ)
      (k := 0)).continuous, fun y ↦ ?_,
    InformationTheory.isProbabilityDensity_isotropicGaussianPDF (E := ℝ) hpos,
    hasAlphaHeatDecay_of_hasFiniteSecondMoment (by norm_num : (1 / 3 : ℝ) < 1)
      (InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF (E := ℝ) hpos)⟩
  rw [abs_of_nonneg (InformationTheory.isotropicGaussianPDF_nonneg _ y),
    InformationTheory.isotropicGaussianPDF_apply hpos y, Module.finrank_self, Nat.cast_one,
    show 2 * π * (1 / 2 : ℝ) = π by ring]
  have hexp : Real.exp (-‖y‖ ^ 2 / (2 * (1 / 2 : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num))
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

private lemma integrable_isotropicGaussianPDF_one_mul_pow (n : ℕ) :
    Integrable (fun x : ℝ ↦ InformationTheory.isotropicGaussianPDF 1 x * x ^ n) volume := by
  rcases gaussian_half_props with ⟨hgc, hM, hg, hdec⟩
  refine (integrable_rpow_mul_eval_logDerivCoord hgc hM hg one_pos hdec
    (by norm_num : (0 : ℝ) < 1 / 2) ((-X 1) ^ n)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [heatSolution_isotropicGaussianPDF_half, Real.rpow_one, MvPolynomial.eval_pow,
    map_neg, MvPolynomial.eval_X, logDerivCoord_isotropicGaussianPDF_one_1, neg_neg]

private lemma integral_isotropicGaussianPDF_one_mul_odd (k : ℕ) :
    ∫ x : ℝ, InformationTheory.isotropicGaussianPDF 1 x * x ^ (2 * k + 1) = 0 := by
  have hneg := integral_neg_eq_self
    (fun x : ℝ ↦ InformationTheory.isotropicGaussianPDF 1 x * x ^ (2 * k + 1)) volume
  have hfun : (fun x : ℝ ↦ InformationTheory.isotropicGaussianPDF 1 (-x) * (-x) ^ (2 * k + 1)) =
      fun x : ℝ ↦ -(InformationTheory.isotropicGaussianPDF 1 x * x ^ (2 * k + 1)) := funext fun x ↦
    by rw [InformationTheory.isotropicGaussianPDF_neg, Odd.neg_pow ⟨k, rfl⟩, mul_neg]
  rw [hfun, integral_neg] at hneg; linarith

private lemma integral_isotropicGaussianPDF_one_mul_pow_add_two (n : ℕ) :
    ∫ x : ℝ, InformationTheory.isotropicGaussianPDF 1 x * x ^ (n + 2) =
      (n + 1 : ℝ) * ∫ x : ℝ, InformationTheory.isotropicGaussianPDF 1 x * x ^ n := by
  rcases gaussian_half_props with ⟨hgc, hM, hg, hdec⟩
  let u : ℝ → ℝ := heatSolution (InformationTheory.isotropicGaussianPDF (1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hzero : ∫ x : ℝ, (u x) ^ (1 : ℝ) *
      MvPolynomial.eval (fun i ↦ logDerivCoord u i x) (ibpOp 1 ((-X 1) ^ (n + 1))) = 0 :=
    integral_rpow_mul_ibpOp_eq_zero hgc hM hg one_pos hdec (by norm_num : (0 : ℝ) < 1 / 2) _
  have hrw : (fun x : ℝ ↦ (u x) ^ (1 : ℝ) *
        MvPolynomial.eval (fun i ↦ logDerivCoord u i x) (ibpOp 1 ((-X 1) ^ (n + 1)))) =
      fun x : ℝ ↦ (n + 1 : ℝ) * (InformationTheory.isotropicGaussianPDF 1 x * x ^ n) -
        InformationTheory.isotropicGaussianPDF 1 x * x ^ (n + 2) := funext fun x ↦ by
    dsimp only [u]
    rw [heatSolution_isotropicGaussianPDF_half, Real.rpow_one, ibpOp_eq_add_stepDeriv]
    simp only [stepDeriv_pow, stepDeriv_neg, stepDeriv_X, map_add, map_sub, map_mul, map_neg,
      map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.add_sub_cancel, Nat.reduceAdd,
      logDerivCoord_isotropicGaussianPDF_one_1, logDerivCoord_isotropicGaussianPDF_one_2]
    push_cast; ring
  rw [hrw, integral_sub ((integrable_isotropicGaussianPDF_one_mul_pow n).const_mul _)
    (integrable_isotropicGaussianPDF_one_mul_pow (n + 2)), integral_const_mul] at hzero
  linarith

private def shannonRepaired6aPoly : MvPolynomial ℕ ℝ :=
  (-C (1 / 2) * X 1 ^ 4 + C (8 / 5) * X 1 ^ 2 * X 2 - C (6 / 5) * X 1 * X 3 -
      C (7 / 10) * X 2 ^ 2 + X 4) ^ 2 +
    (C (9 / 100) * X 1 ^ 4 - C (1 / 3) * X 1 ^ 2 * X 2 + C (2 / 5) * X 1 * X 3) ^ 2 +
    (C (1 / 25) * X 1 ^ 4 - C (1 / 25) * X 1 ^ 2 * X 2) ^ 2 +
    C (13 / 70000) * X 1 ^ 8 + C (7 / 11250) * X 1 ^ 4 * X 2 ^ 2 + C (1 / 300) * X 2 ^ 4

private def shannonPublished6aPoly : MvPolynomial ℕ ℝ :=
  (-C (1 / 2) * X 1 ^ 4 + C (8 / 5) * X 1 ^ 2 * X 2 - C (6 / 5) * X 1 * X 3 -
      C (7 / 10) * X 2 ^ 2 + X 4) ^ 2 +
    (C (9 / 100) * X 1 ^ 4 - C (1 / 3) * X 1 ^ 2 * X 2 + C (2 / 5) * X 1 * X 2) ^ 2 +
    (C (1 / 25) * X 1 ^ 4 - C (1 / 25) * X 1 ^ 2 * X 2) ^ 2 +
    C (13 / 70000) * X 1 ^ 8 + C (7 / 11250) * X 1 ^ 4 * X 2 ^ 2 + C (1 / 300) * X 2 ^ 4

/-- Concrete Gaussian heat-flow counterexample at `g = isotropicGaussianPDF (1 / 2)` and
`t = 1 / 2`: `g` is a bounded continuous probability density satisfying `HasAlphaHeatDecay 1 g`,
yet replacing `+(2 / 5) ξ_1 ξ_3` by `+(2 / 5) ξ_1 ξ_2` in the second squared term of the Shannon
fourth-derivative sum-of-squares formula shifts the value by `-62 / 25`, disproving equality. -/
theorem shannon_fourth_deriv_published_6a_discrepancy :
    let g : ℝ → ℝ := InformationTheory.isotropicGaussianPDF (1 / 2)
    let u : ℝ → ℝ := heatSolution g (1 / 2)
    let rhsPub : ℝ := -(1 / 2 : ℝ) * ∫ x : ℝ, u x *
      ((-(1 / 2 : ℝ) * logDerivCoord u 1 x ^ 4 +
          (8 / 5 : ℝ) * logDerivCoord u 1 x ^ 2 * logDerivCoord u 2 x -
          (6 / 5 : ℝ) * logDerivCoord u 1 x * logDerivCoord u 3 x -
          (7 / 10 : ℝ) * logDerivCoord u 2 x ^ 2 + logDerivCoord u 4 x) ^ 2 +
        ((9 / 100 : ℝ) * logDerivCoord u 1 x ^ 4 -
          (1 / 3 : ℝ) * logDerivCoord u 1 x ^ 2 * logDerivCoord u 2 x +
          (2 / 5 : ℝ) * logDerivCoord u 1 x * logDerivCoord u 2 x) ^ 2 +
        ((1 / 25 : ℝ) * logDerivCoord u 1 x ^ 4 -
          (1 / 25 : ℝ) * logDerivCoord u 1 x ^ 2 * logDerivCoord u 2 x) ^ 2 +
        (13 / 70000 : ℝ) * logDerivCoord u 1 x ^ 8 +
        (7 / 11250 : ℝ) * logDerivCoord u 1 x ^ 4 * logDerivCoord u 2 x ^ 2 +
        (1 / 300 : ℝ) * logDerivCoord u 2 x ^ 4)
    Continuous g ∧ (∀ y : ℝ, |g y| ≤ π ^ (-(1 : ℝ) / 2)) ∧
      InformationTheory.IsProbabilityDensity g ∧ HasAlphaHeatDecay 1 g ∧
      rhsPub - iteratedDeriv 4
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) (1 / 2) = -62 / 25 ∧
      iteratedDeriv 4 (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s))
        (1 / 2) ≠ rhsPub := by
  intro g u rhsPub
  rcases gaussian_half_props with ⟨hgc, hM, hg, hdec⟩
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hrhs_eq : rhsPub = -(1 / 2 : ℝ) * ∫ x : ℝ, u x *
      MvPolynomial.eval (fun i ↦ logDerivCoord u i x) shannonPublished6aPoly :=
    congrArg (-(1 / 2 : ℝ) * ·)
      (integral_congr_ae (ae_of_all _ fun x ↦ by simp [shannonPublished6aPoly]))
  have hlhs_eq : iteratedDeriv 4
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) (1 / 2) =
      -(1 / 2 : ℝ) * ∫ x : ℝ, u x *
        MvPolynomial.eval (fun i ↦ logDerivCoord u i x) shannonRepaired6aPoly := by
    rw [iteratedDeriv_four_shannonDiffEntropy_eq_sos_a hgc hM hg hdec ht]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun x ↦ by simp [shannonRepaired6aPoly, u, g]))
  have hdiff : rhsPub - iteratedDeriv 4
      (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) (1 / 2) = -62 / 25 := by
    have hint (P : MvPolynomial ℕ ℝ) : Integrable (fun x : ℝ ↦ u x *
        MvPolynomial.eval (fun i ↦ logDerivCoord u i x) P) volume := by
      simpa only [u, Real.rpow_one] using
        integrable_rpow_mul_eval_logDerivCoord hgc hM hg one_pos hdec ht P
    rw [hrhs_eq, hlhs_eq, ← mul_sub, ← integral_sub (hint _) (hint _)]
    let w : ℝ → ℝ := InformationTheory.isotropicGaussianPDF 1
    let c : Fin 9 → ℝ := ![(0 : ℝ), 0, 4 / 25, 4 / 15, -24 / 25, -173 / 375, 101 / 375, 73 / 375,
      13 / 375]
    have hint_poly : (∫ x : ℝ,
          (u x * MvPolynomial.eval (fun i ↦ logDerivCoord u i x) shannonPublished6aPoly -
            u x * MvPolynomial.eval (fun i ↦ logDerivCoord u i x) shannonRepaired6aPoly)) =
        ∫ x : ℝ, ∑ k : Fin 9, c k * (w x * x ^ k.1) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u, g, w, c]; rw [heatSolution_isotropicGaussianPDF_half]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, shannonPublished6aPoly, shannonRepaired6aPoly,
        map_add, map_sub, map_mul, map_pow, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X,
        logDerivCoord_isotropicGaussianPDF_one_1, logDerivCoord_isotropicGaussianPDF_one_2,
        logDerivCoord_isotropicGaussianPDF_one_3]; ring
    rw [hint_poly, integral_finsetSum _ fun k _ ↦
      (integrable_isotropicGaussianPDF_one_mul_pow k.1).const_mul _]
    have hm0 : ∫ x : ℝ, w x * x ^ 0 = 1 := by
      simp only [pow_zero, mul_one]; exact InformationTheory.integral_isotropicGaussianPDF one_pos
    have hm2 : ∫ x : ℝ, w x * x ^ 2 = 1 := by
      rw [integral_isotropicGaussianPDF_one_mul_pow_add_two 0, hm0]; norm_num
    have hm4 : ∫ x : ℝ, w x * x ^ 4 = 3 := by
      rw [integral_isotropicGaussianPDF_one_mul_pow_add_two 2, hm2]; norm_num
    have hm6 : ∫ x : ℝ, w x * x ^ 6 = 15 := by
      rw [integral_isotropicGaussianPDF_one_mul_pow_add_two 4, hm4]; norm_num
    have hm8 : ∫ x : ℝ, w x * x ^ 8 = 105 := by
      rw [integral_isotropicGaussianPDF_one_mul_pow_add_two 6, hm6]; norm_num
    have hm3 : ∫ x : ℝ, w x * x ^ 3 = 0 := integral_isotropicGaussianPDF_one_mul_odd 1
    have hm5 : ∫ x : ℝ, w x * x ^ 5 = 0 := integral_isotropicGaussianPDF_one_mul_odd 2
    have hm7 : ∫ x : ℝ, w x * x ^ 7 = 0 := integral_isotropicGaussianPDF_one_mul_odd 3
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, Nat.reduceAdd, zero_mul, zero_add, integral_const_mul,
      hm0, hm2, hm3, hm4, hm5, hm6, hm7, hm8]
    norm_num
  exact ⟨hgc, hM, hg, hdec, hdiff, fun heq ↦ by linarith⟩

end GaussianDiscrepancyCounterexample

end
end Papers.arxiv_2212_09269

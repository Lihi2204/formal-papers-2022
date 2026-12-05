module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rajendra Bhatia and Rajesh Sharma, "Eigenvalues and Diagonal Elements", arXiv:2205.02756
(2022-04-03), https://arxiv.org/abs/2205.02756. Original paper copyright (c) 2022 Rajendra Bhatia
and Rajesh Sharma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2205_02756.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Counterexamples for Class $\mathcal{P}$: Limitations Beyond $\lambda_2 \le a_3$

This module formalizes the two explicit counterexamples from Rajendra Bhatia and Rajesh Sharma,
*Eigenvalues and Diagonal Elements* (`arXiv:2205.02756`), demonstrating that neither
Equation `(4)` nor Equation `(5)` extends from $\mathcal{I}$ to the class $\mathcal{P}$:

- **Example 1 (`4 × 4` matrix $A = E - I \in \mathcal{P}$)**: the all-ones $4 \times 4$ matrix $E$
  has eigenvalues `(4, 0, 0, 0)`, so `A = E - I` has eigenvalues `(3, -1, -1, -1)` (increasingly
  `(-1, -1, -1, 3)`). Hence $\lambda_3 = -1 < 0 = a_2$, refuting Equation `(4)`
  ($\lambda_{n-1} \ge a_{n-2}$) for $\mathcal{P}$.
- **Example 2 (`5 × 5` circulant matrix $B = S^2 + S^3 \in \mathcal{P}$)**: for the cyclic shift
  matrix $S$ whose eigenvalues are the fifth roots of unity, $B = S^2 + S^3$ has eigenvalues
  `2` (multiplicity 1), `2 cos(2π/5)` (multiplicity 2), and `2 cos(4π/5)` (multiplicity 2).
  In particular, $\lambda_3 = 2\cos(2\pi/5) > 0 = a_5$, refuting Equation `(5)`
  ($\lambda_k \le a_{2k-1}$) at $k = 3$ for $\mathcal{P}$.

## Main declarations

- `Papers.arxiv_2205_02756.exampleOneE`, `Papers.arxiv_2205_02756.exampleOneMatrix`,
  `Papers.arxiv_2205_02756.exampleOneMatrix_eq_sub_one`,
  `Papers.arxiv_2205_02756.isHermitian_exampleOneE`,
  `Papers.arxiv_2205_02756.isHermitianNonnegOffDiag_exampleOneMatrix`,
  `Papers.arxiv_2205_02756.exampleOneE_eigenvalues₀`,
  `Papers.arxiv_2205_02756.exampleOneMatrix_eigenvaluesInc`,
  `Papers.arxiv_2205_02756.exampleOne_refutes_theorem_one_lower`,
  `Papers.arxiv_2205_02756.not_theorem_one_lower_for_P`.
- `Papers.arxiv_2205_02756.exampleTwoShift`, `Papers.arxiv_2205_02756.exampleTwoMatrix`,
  `Papers.arxiv_2205_02756.exampleTwoShift_eq_circulant`,
  `Papers.arxiv_2205_02756.exampleTwoMatrix_eq_circulant`,
  `Papers.arxiv_2205_02756.exampleTwoMatrix_eq_sq_add_cube`,
  `Papers.arxiv_2205_02756.isHermitianNonnegOffDiag_exampleTwoMatrix`,
  `Papers.arxiv_2205_02756.exampleTwoShift_eigenpairs`,
  `Papers.arxiv_2205_02756.exampleTwoShift_charpoly`,
  `Papers.arxiv_2205_02756.exampleTwoShift_fifth_roots_of_unity`,
  `Papers.arxiv_2205_02756.exampleTwoMatrix_eigenvaluesInc`,
  `Papers.arxiv_2205_02756.exampleTwoMatrix_eigenvalue_multiplicities`,
  `Papers.arxiv_2205_02756.exampleTwo_refutes_theorem_two`,
  `Papers.arxiv_2205_02756.not_theorem_two_for_P`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02756

open Finset Matrix
open scoped BigOperators Finset InnerProductSpace Matrix

private lemma orthonormalBasis_of_orthonormal {m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin m))
    (hv : Orthonormal ℂ v) :
    ∃ b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)), ∀ i, b i = v i := by
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    refine Eq.ge (Submodule.eq_top_of_finrank_eq ?_)
    rw [finrank_span_eq_card hv.linearIndependent, finrank_euclideanSpace, Fintype.card_fin]
  exact ⟨OrthonormalBasis.mk hv hsp, fun i ↦ by simp⟩

/-! ### Example 1: 4 × 4 Matrix $A = E - I \in \mathcal{P}$ Refuting Equation `(4)` -/

section ExampleOne

/-- The $4 \times 4$ all-ones matrix $E$. -/
def exampleOneE : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun _ _ ↦ 1

/-- The $4 \times 4$ matrix $A = E - I \in \mathcal{P}$ with zeros on the diagonal and ones off the
diagonal. -/
def exampleOneMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Identity relating `exampleOneMatrix` to the all-ones matrix minus the identity:
`exampleOneMatrix = exampleOneE - 1`. -/
theorem exampleOneMatrix_eq_sub_one : exampleOneMatrix = exampleOneE - 1 := by
  ext i j
  by_cases hij : i = j <;> simp [exampleOneMatrix, exampleOneE, hij]

/-- The $4 \times 4$ all-ones matrix `exampleOneE` is Hermitian. -/
theorem isHermitian_exampleOneE : exampleOneE.IsHermitian := by
  ext i j; simp [exampleOneE]

/-- The $4 \times 4$ matrix `exampleOneMatrix = E - I` is Hermitian with nonnegative real
off-diagonal entries ($\in \mathcal{P}$). -/
theorem isHermitianNonnegOffDiag_exampleOneMatrix :
    IsHermitianNonnegOffDiag exampleOneMatrix := by
  rw [isHermitianNonnegOffDiag_iff]
  refine ⟨?_, ?_⟩
  · ext i j; simp [exampleOneMatrix, eq_comm]
  · rw [hasNonnegOffDiag_complex_iff]
    intro i j hij
    simp [exampleOneMatrix, hij]

private def hadamard4 (k : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match k, j with
    | 0, _ => ((1 / 2 : ℝ) : ℂ)
    | 1, 0 | 1, 1 => ((1 / 2 : ℝ) : ℂ)
    | 1, 2 | 1, 3 => ((-1 / 2 : ℝ) : ℂ)
    | 2, 0 | 2, 2 => ((1 / 2 : ℝ) : ℂ)
    | 2, 1 | 2, 3 => ((-1 / 2 : ℝ) : ℂ)
    | 3, 0 | 3, 3 => ((1 / 2 : ℝ) : ℂ)
    | 3, 1 | 3, 2 => ((-1 / 2 : ℝ) : ℂ)

private lemma orthonormal_hadamard4 : Orthonormal ℂ hadamard4 := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [hadamard4, RCLike.inner_apply, map_ofNat] <;> norm_num

private lemma exampleOneE_mulVec_hadamard4 (k : Fin 4) :
    exampleOneE.toEuclideanLin (hadamard4 k) =
      ((if k = 0 then (4 : ℝ) else 0 : ℝ) : ℂ) • hadamard4 k := by
  ext i
  simp only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> norm_num [exampleOneE, hadamard4]

/-- The $4 \times 4$ all-ones matrix `E` has decreasing eigenvalues `(4, 0, 0, 0)`. -/
theorem exampleOneE_eigenvalues₀ (i : Fin (Fintype.card (Fin 4))) :
    isHermitian_exampleOneE.eigenvalues₀ i =
      if Fin.cast (Fintype.card_fin 4) i = 0 then 4 else 0 := by
  obtain ⟨b, hb⟩ := orthonormalBasis_of_orthonormal hadamard4 orthonormal_hadamard4
  let μ : Fin 4 → ℝ := fun k ↦ if k = 0 then 4 else 0
  have hμ : Antitone μ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [μ]
  have hwe : ∀ k, exampleOneE.toEuclideanLin (b k) = (μ k : ℂ) • b k := fun k ↦ by
    rw [hb k]; exact exampleOneE_mulVec_hadamard4 k
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr isHermitian_exampleOneE) finrank_euclideanSpace
    b hμ hwe
  rw [IsHermitian.eigenvalues₀]
  have h0 := congrFun heq i
  rw [h0]
  fin_cases i <;> rfl

/-- The $4 \times 4$ matrix `exampleOneMatrix = E - I` has decreasing eigenvalues `(3, -1, -1, -1)`
and ascending eigenvalues `(-1, -1, -1, 3)`. -/
theorem exampleOneMatrix_eigenvaluesInc (i : Fin (Fintype.card (Fin 4))) :
    isHermitianNonnegOffDiag_exampleOneMatrix.isHermitian.eigenvaluesInc i =
      if Fin.cast (Fintype.card_fin 4) i = 3 then 3 else -1 := by
  obtain ⟨b, hb⟩ := orthonormalBasis_of_orthonormal hadamard4 orthonormal_hadamard4
  let μ : Fin 4 → ℝ := fun k ↦ if k = 0 then 3 else -1
  have hμ : Antitone μ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [μ] <;> norm_num
  have hwe : ∀ k, exampleOneMatrix.toEuclideanLin (b k) = (μ k : ℂ) • b k := fun k ↦ by
    rw [hb k, exampleOneMatrix_eq_sub_one, map_sub, toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, exampleOneE_mulVec_hadamard4 k]
    ext j
    fin_cases k <;> simp [μ]; ring
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr isHermitianNonnegOffDiag_exampleOneMatrix.isHermitian)
    finrank_euclideanSpace b hμ hwe
  have h0 := congrFun heq i.rev
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀]
  rw [h0]
  fin_cases i <;> rfl

/-- **Counterexample in $\mathcal{P}$ refuting $\lambda_{n-1} \ge a_{n-2}$**: for
`exampleOneMatrix ∈ 𝒫` ($n = 4$), $\lambda_3 = -1 < 0 = a_2$. -/
theorem exampleOne_refutes_theorem_one_lower :
    IsHermitianNonnegOffDiag exampleOneMatrix ∧
      isHermitianNonnegOffDiag_exampleOneMatrix.isHermitian.eigenvaluesInc ⟨2, by decide⟩ = -1 ∧
      sortedDiag exampleOneMatrix ⟨1, by decide⟩ = 0 ∧
      ¬(sortedDiag exampleOneMatrix ⟨Fintype.card (Fin 4) - 3, by decide⟩ ≤
        isHermitianNonnegOffDiag_exampleOneMatrix.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin 4) - 2, by decide⟩) := by
  have hdiag : ∀ k : Fin (Fintype.card (Fin 4)), sortedDiag exampleOneMatrix k = 0 := by
    intro k
    have hcongr := sortedDiag_congr (A := exampleOneMatrix) (B := 0) fun r ↦ by
      simp [exampleOneMatrix]
    rw [hcongr, sortedDiag_eq_of_monotone (fun _ _ _ ↦ le_rfl)]
    simp
  have hl3 : isHermitianNonnegOffDiag_exampleOneMatrix.isHermitian.eigenvaluesInc
      ⟨2, by decide⟩ = -1 := by
    rw [exampleOneMatrix_eigenvaluesInc]
    simp
  refine ⟨isHermitianNonnegOffDiag_exampleOneMatrix, hl3, hdiag ⟨1, by decide⟩, fun h ↦ ?_⟩
  have h1 : sortedDiag exampleOneMatrix ⟨Fintype.card (Fin 4) - 3, by decide⟩ = 0 := hdiag _
  have h2 : isHermitianNonnegOffDiag_exampleOneMatrix.isHermitian.eigenvaluesInc
      ⟨Fintype.card (Fin 4) - 2, by decide⟩ = -1 := hl3
  rw [h1, h2] at h
  linarith

/-- **Universal refutation of $\lambda_{n-1} \ge a_{n-2}$ for $\mathcal{P}$**: Equation `(4)`
does not hold for all matrices in $\mathcal{P}$ with $n \ge 3$, as witnessed by
`exampleOneMatrix`. -/
theorem not_theorem_one_lower_for_P :
    ¬∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : IsHermitianNonnegOffDiag A) (hn : 3 ≤ Fintype.card n),
      sortedDiag A ⟨Fintype.card n - 3, by omega⟩ ≤
        hA.isHermitian.eigenvaluesInc ⟨Fintype.card n - 2, by omega⟩ := by
  intro h
  exact exampleOne_refutes_theorem_one_lower.2.2.2
    (h isHermitianNonnegOffDiag_exampleOneMatrix (by decide))

end ExampleOne

/-! ### Example 2: 5 × 5 Circulant Matrix $B = S^2 + S^3 \in \mathcal{P}$ Refuting Equation `(5)` -/

section ExampleTwo

/-- The $5 \times 5$ cyclic shift matrix `S` with `S i j = 1` iff `j = i + 1` in `Fin 5`. -/
def exampleTwoShift : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- The $5 \times 5$ matrix `B = S^2 + S^3 ∈ 𝒫`. -/
def exampleTwoMatrix : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ if j = i + 2 ∨ j = i + 3 then 1 else 0

/-- `exampleTwoShift` is the $5 \times 5$ circulant matrix with first column `![0, 0, 0, 0, 1]`. -/
theorem exampleTwoShift_eq_circulant :
    exampleTwoShift = Matrix.circulant ![0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleTwoShift, Matrix.circulant_apply]

/-- `exampleTwoMatrix` is the $5 \times 5$ circulant matrix with first column
`![0, 0, 1, 1, 0]`. -/
theorem exampleTwoMatrix_eq_circulant :
    exampleTwoMatrix = Matrix.circulant ![0, 0, 1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleTwoMatrix, Matrix.circulant_apply]

/-- Explicit decomposition of the $5 \times 5$ circulant matrix `exampleTwoMatrix` as
`exampleTwoShift ^ 2 + exampleTwoShift ^ 3`. -/
theorem exampleTwoMatrix_eq_sq_add_cube :
    exampleTwoMatrix = exampleTwoShift ^ 2 + exampleTwoShift ^ 3 := by
  ext i j
  simp only [pow_succ, pow_zero, one_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five,
    exampleTwoMatrix, exampleTwoShift, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The $5 \times 5$ circulant matrix `exampleTwoMatrix = S^2 + S^3` is Hermitian with nonnegative
real off-diagonal entries ($\in \mathcal{P}$). -/
theorem isHermitianNonnegOffDiag_exampleTwoMatrix :
    IsHermitianNonnegOffDiag exampleTwoMatrix := by
  rw [isHermitianNonnegOffDiag_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleTwoMatrix]
  · rw [hasNonnegOffDiag_complex_iff]
    intro i j _
    fin_cases i <;> fin_cases j <;> simp [exampleTwoMatrix]

private def zeta5 : ℂ := Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

private lemma star_zeta5_mul_zeta5 : star zeta5 * zeta5 = 1 := by
  rw [zeta5, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
  simp

private lemma star_zeta5_eq_pow_four : star zeta5 = zeta5 ^ 4 := by
  calc star zeta5 = star zeta5 * zeta5 ^ 5 := by rw [zeta5_pow_five, mul_one]
    _ = (star zeta5 * zeta5) * zeta5 ^ 4 := by ring
    _ = zeta5 ^ 4 := by rw [star_zeta5_mul_zeta5, one_mul]

private lemma zeta5_pow_re (m : ℕ) : (zeta5 ^ m).re = Real.cos (2 * Real.pi * m / 5) := by
  rw [zeta5, ← Complex.exp_nat_mul]
  have heq : (m : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * m / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

private lemma zeta5_pow_ne_one {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) : zeta5 ^ m ≠ 1 := by
  intro h
  have hre : Real.cos (2 * Real.pi * m / 5) = 1 := by
    rw [← zeta5_pow_re m, h, Complex.one_re]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_lt : (m : ℝ) < 5 := by exact_mod_cast (by omega : m < 5)
  have h0 : 2 * Real.pi * m / 5 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).mp hre
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

private lemma zeta5_pow_mod (m : ℕ) : zeta5 ^ m = zeta5 ^ (m % 5) := by
  conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

private def dft5 (r : Fin 5) : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 fun j : Fin 5 ↦ ((Real.sqrt 5 : ℂ)⁻¹) * zeta5 ^ (r.1 * j.1)

private lemma orthonormal_dft5 : Orthonormal ℂ dft5 := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [PiLp.inner_apply]
  have h5 : ((Real.sqrt 5 : ℂ)⁻¹) * ((Real.sqrt 5 : ℂ)⁻¹) = (5⁻¹ : ℂ) := by
    have hsq : ((Real.sqrt 5 : ℂ)) * ((Real.sqrt 5 : ℂ)) = 5 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [← mul_inv, hsq]
  have hterm : ∀ j : Fin 5, ⟪dft5 a j, dft5 b j⟫_ℂ =
      (5⁻¹ : ℂ) * (zeta5 ^ (4 * a.1 + b.1)) ^ j.1 := fun j ↦ by
    simp only [dft5, RCLike.inner_apply, map_mul, Complex.conj_inv, Complex.conj_ofReal, map_pow]
    rw [← Complex.star_def, star_zeta5_eq_pow_four]
    calc ((Real.sqrt 5 : ℂ)⁻¹ * zeta5 ^ (b.1 * j.1)) *
          ((Real.sqrt 5 : ℂ)⁻¹ * (zeta5 ^ 4) ^ (a.1 * j.1))
        = ((Real.sqrt 5 : ℂ)⁻¹ * (Real.sqrt 5 : ℂ)⁻¹) *
            ((zeta5 ^ 4) ^ (a.1 * j.1) * zeta5 ^ (b.1 * j.1)) := by ring
      _ = (5⁻¹ : ℂ) * (zeta5 ^ (4 * a.1 + b.1)) ^ j.1 := by
          rw [h5]; congr 1; rw [← pow_mul, ← pow_mul, ← pow_add, pow_mul]; ring_nf
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hab : a = b
  · subst hab
    have h1 : zeta5 ^ (4 * a.1 + a.1) = 1 := by
      rw [show 4 * a.1 + a.1 = 5 * a.1 by omega, pow_mul, zeta5_pow_five, one_pow]
    simp [h1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hmod : 1 ≤ (4 * a.1 + b.1) % 5 ∧ (4 * a.1 + b.1) % 5 ≤ 4 := by
      have ha : a.1 < 5 := a.isLt
      have hb : b.1 < 5 := b.isLt
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      omega
    have hw_ne : zeta5 ^ (4 * a.1 + b.1) ≠ 1 := by
      rw [zeta5_pow_mod]
      exact zeta5_pow_ne_one hmod.1 hmod.2
    set w : ℂ := zeta5 ^ (4 * a.1 + b.1)
    have hw5 : w ^ 5 = 1 := by
      rw [show w ^ 5 = (zeta5 ^ 5) ^ (4 * a.1 + b.1) by simp only [w, ← pow_mul, mul_comm]]
      rw [zeta5_pow_five, one_pow]
    have hsum : (w - 1) * ∑ j : Fin 5, w ^ j.1 = 0 := by
      rw [Fin.sum_univ_five]
      calc (w - 1) * (w ^ 0 + w ^ 1 + w ^ 2 + w ^ 3 + w ^ 4) = w ^ 5 - 1 := by ring
        _ = 0 := by rw [hw5, sub_self]
    have hs0 : ∑ j : Fin 5, w ^ j.1 = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hw_ne)
    rw [hs0, mul_zero]

private lemma exampleTwoShift_mulVec_dft5 (k : Fin 5) :
    exampleTwoShift *ᵥ (dft5 k).ofLp = zeta5 ^ k.1 • (dft5 k).ofLp := by
  ext i
  simp only [mulVec, dotProduct, exampleTwoShift, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, dft5]
  rw [mul_left_comm (zeta5 ^ k.1) ((Real.sqrt 5 : ℂ)⁻¹), ← pow_add]
  congr 1
  rw [zeta5_pow_mod (k.1 * (i + 1).1), zeta5_pow_mod (k.1 + k.1 * i.1)]
  congr 1
  rw [Fin.val_add, show (1 : Fin 5).1 = 1 from rfl, Nat.mul_mod_mod,
    show k.1 * (i.1 + 1) = k.1 + k.1 * i.1 by ring]

private lemma zeta5_pow_eq_exp (k : Fin 5) :
    zeta5 ^ k.1 = Complex.exp ((2 * Real.pi * k.1 / 5 : ℝ) * Complex.I) := by
  rw [zeta5, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma zeta5_pow_injective : Function.Injective (fun k : Fin 5 ↦ zeta5 ^ k.1) := by
  intro a b hab
  have hdiff : ∀ {x y : ℕ}, x < y → y < 5 → zeta5 ^ x ≠ zeta5 ^ y := by
    intro x y hxy hy h
    have h1 : zeta5 ^ (y - x) = 1 := by
      have hne : zeta5 ^ x ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      apply mul_right_cancel₀ hne
      rw [one_mul, ← pow_add, Nat.sub_add_cancel hxy.le, h]
    exact zeta5_pow_ne_one (by omega) (by omega) h1
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact absurd hab (hdiff h b.isLt)
  · exact Fin.ext h
  · exact absurd hab.symm (hdiff h a.isLt)

private lemma X_pow_five_sub_one_eq_prod :
    (Polynomial.X ^ 5 - 1 : Polynomial ℂ) =
      ∏ k : Fin 5, (Polynomial.X - Polynomial.C (zeta5 ^ k.1)) := by
  let p : Polynomial ℂ := Polynomial.X ^ 5 - 1
  let q : Polynomial ℂ := ∏ k : Fin 5, (Polynomial.X - Polynomial.C (zeta5 ^ k.1))
  have hp_monic : p.Monic := by
    simpa [p] using Polynomial.monic_X_pow_sub_C (1 : ℂ) (by decide : 5 ≠ 0)
  have hq_monic : q.Monic := Polynomial.monic_prod_X_sub_C (fun k : Fin 5 ↦ zeta5 ^ k.1) univ
  have hp_deg : p.natDegree = 5 := by
    simpa [p] using Polynomial.natDegree_X_pow_sub_C (n := 5) (1 : ℂ)
  have hq_deg : q.natDegree = 5 := by
    rw [show q = ∏ k : Fin 5, (Polynomial.X - Polynomial.C (zeta5 ^ k.1)) from rfl,
      Polynomial.natDegree_prod_of_monic univ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hsub_deg : (p - q).natDegree < Fintype.card (Fin 5) := by
    rw [Fintype.card_fin]
    have hdeg_eq : p.degree = q.degree := by
      rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero,
        Polynomial.degree_eq_natDegree hq_monic.ne_zero, hp_deg, hq_deg]
    have hlc_eq : p.leadingCoeff = q.leadingCoeff := by
      rw [hp_monic.leadingCoeff, hq_monic.leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left hdeg_eq hp_monic.ne_zero hlc_eq
    rcases eq_or_ne (p - q) 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp_monic.ne_zero,
        hp_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  apply sub_eq_zero.mp
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q) zeta5_pow_injective ?_
    hsub_deg
  intro k
  simp only [p, q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C]
  have h5 : (zeta5 ^ k.1) ^ 5 - 1 = 0 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow, sub_self]
  have hprod : (∏ x : Fin 5, (zeta5 ^ k.1 - zeta5 ^ x.1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  rw [h5, hprod, sub_zero]

/-- Each fifth root of unity `exp (2π i k / 5)` (`k : Fin 5`) is an eigenvalue of the $5 \times 5$
cyclic shift matrix `exampleTwoShift`, with explicit nonzero eigenvector `dft5 k`. -/
theorem exampleTwoShift_eigenpairs (k : Fin 5) :
    ∃ v : Fin 5 → ℂ, v ≠ 0 ∧
      exampleTwoShift *ᵥ v =
        (Complex.exp ((2 * Real.pi * k.1 / 5 : ℝ) * Complex.I)) • v ∧
      (Complex.exp ((2 * Real.pi * k.1 / 5 : ℝ) * Complex.I)) ^ 5 = 1 := by
  refine ⟨(dft5 k).ofLp, ?_, ?_, ?_⟩
  · intro hv
    have h0 : (dft5 k).ofLp 0 = 0 := congrFun hv 0
    simp only [dft5, Fin.coe_ofNat_eq_mod, Nat.zero_mod, mul_zero, pow_zero, mul_one,
      inv_eq_zero, Complex.ofReal_eq_zero] at h0
    have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · rw [← zeta5_pow_eq_exp]
    exact exampleTwoShift_mulVec_dft5 k
  · rw [← zeta5_pow_eq_exp, ← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]

/-- The characteristic polynomial of the $5 \times 5$ cyclic shift matrix `exampleTwoShift` is
`X ^ 5 - 1`. -/
theorem exampleTwoShift_charpoly :
    exampleTwoShift.charpoly = Polynomial.X ^ 5 - 1 := by
  let P : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i k ↦ (dft5 k).ofLp i
  have hPunit : Pᴴ * P = 1 := by
    ext a b
    have h1 := orthonormal_iff_ite.mp orthonormal_dft5 a b
    simpa [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, PiLp.inner_apply,
      RCLike.inner_apply, mul_comm] using h1
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPunit
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmul : exampleTwoShift * P = P * Matrix.diagonal (fun k : Fin 5 ↦ zeta5 ^ k.1) := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hi := congrFun (exampleTwoShift_mulVec_dft5 k) i
    simpa [P, mulVec, dotProduct, mul_comm] using hi
  rw [Matrix.charpoly_eq_of_mul_eq_mul hPdet hmul, Matrix.charpoly_diagonal,
    ← X_pow_five_sub_one_eq_prod]

/-- The five eigenvalues `exp (2π i k / 5)` (`k : Fin 5`) of `exampleTwoShift` are pairwise
distinct and exhaust all complex fifth roots of unity (equivalently, all roots of
`exampleTwoShift.charpoly`). -/
theorem exampleTwoShift_fifth_roots_of_unity :
    Function.Injective
        (fun k : Fin 5 ↦ Complex.exp ((2 * Real.pi * k.1 / 5 : ℝ) * Complex.I)) ∧
      (∀ z : ℂ, Polynomial.IsRoot exampleTwoShift.charpoly z ↔ z ^ 5 = 1) ∧
      (∀ z : ℂ, z ^ 5 = 1 ↔
        ∃ k : Fin 5, z = Complex.exp ((2 * Real.pi * k.1 / 5 : ℝ) * Complex.I)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    dsimp only at hab
    rw [← zeta5_pow_eq_exp a, ← zeta5_pow_eq_exp b] at hab
    exact zeta5_pow_injective hab
  · intro z
    rw [exampleTwoShift_charpoly, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
  · intro z
    constructor
    · intro hz
      have h0 : (∏ k : Fin 5, (z - zeta5 ^ k.1)) = 0 := by
        have h1 : (Polynomial.X ^ 5 - 1 : Polynomial ℂ).eval z = 0 := by simp [hz]
        rw [X_pow_five_sub_one_eq_prod, Polynomial.eval_prod] at h1
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h0
      exact ⟨k, by rw [← zeta5_pow_eq_exp k, sub_eq_zero.mp hk]⟩
    · rintro ⟨k, rfl⟩
      rw [← zeta5_pow_eq_exp k, ← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]

private lemma exampleTwoMatrix_mulVec_dft5 (k : Fin 5) :
    exampleTwoMatrix.toEuclideanLin (dft5 k) =
      ((2 * Real.cos (2 * Real.pi * (2 * k.1) / 5) : ℝ) : ℂ) • dft5 k := by
  have hS : exampleTwoShift *ᵥ (dft5 k).ofLp = zeta5 ^ k.1 • (dft5 k).ofLp :=
    exampleTwoShift_mulVec_dft5 k
  have hS2 : (exampleTwoShift ^ 2) *ᵥ (dft5 k).ofLp = zeta5 ^ (2 * k.1) • (dft5 k).ofLp := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hS, Matrix.mulVec_smul, hS, smul_smul, ← pow_add,
      show k.1 + k.1 = 2 * k.1 by omega]
  have hS3 : (exampleTwoShift ^ 3) *ᵥ (dft5 k).ofLp = zeta5 ^ (3 * k.1) • (dft5 k).ofLp := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hS2, Matrix.mulVec_smul, hS, smul_smul, ← pow_add,
      show 2 * k.1 + k.1 = 3 * k.1 by omega]
  have hB : exampleTwoMatrix *ᵥ (dft5 k).ofLp =
      (zeta5 ^ (2 * k.1) + zeta5 ^ (3 * k.1)) • (dft5 k).ofLp := by
    rw [exampleTwoMatrix_eq_sq_add_cube, Matrix.add_mulVec, hS2, hS3, add_smul]
  have hconj : zeta5 ^ (3 * k.1) = star (zeta5 ^ (2 * k.1)) := by
    rw [star_pow, star_zeta5_eq_pow_four, ← pow_mul]
    rw [zeta5_pow_mod (3 * k.1), zeta5_pow_mod (4 * (2 * k.1))]
    fin_cases k <;> norm_num
  have hre : zeta5 ^ (2 * k.1) + zeta5 ^ (3 * k.1) =
      ((2 * Real.cos (2 * Real.pi * (2 * k.1) / 5) : ℝ) : ℂ) := by
    rw [hconj, Complex.star_def, Complex.add_conj, zeta5_pow_re (2 * k.1)]
    push_cast
    ring
  ext i
  have hi := congrFun hB i
  simpa only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, hre] using hi

private lemma cos_two_pi_div_five_pos : 0 < Real.cos (2 * Real.pi / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma cos_two_pi_div_five_lt_one : Real.cos (2 * Real.pi / 5) < 1 := by
  have hz1 : (zeta5 ^ 1).re = Real.cos (2 * Real.pi / 5) := by
    simpa using zeta5_pow_re 1
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h ↦ zeta5_pow_ne_one (m := 1) le_rfl (by decide) ?_
  apply Complex.ext
  · rw [hz1, h, Complex.one_re]
  · have hnorm : ‖zeta5 ^ 1‖ = 1 := by
      simpa [zeta5] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 5)
    have hsq := Complex.normSq_eq_norm_sq (zeta5 ^ 1)
    rw [hnorm, one_pow, Complex.normSq_apply, hz1, h] at hsq
    simp only [Complex.one_im]
    nlinarith [sq_nonneg (zeta5 ^ 1).im]

private lemma cos_four_pi_div_five_neg : Real.cos (4 * Real.pi / 5) < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private def perm5Fun : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | 4 => 4

private def perm5Inv : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 2
  | 4 => 4

private def perm5 : Equiv.Perm (Fin 5) where
  toFun := perm5Fun
  invFun := perm5Inv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The $5 \times 5$ circulant matrix `exampleTwoMatrix = S^2 + S^3` has ascending eigenvalues
`(2 cos(4π/5), 2 cos(4π/5), 2 cos(2π/5), 2 cos(2π/5), 2)`. -/
theorem exampleTwoMatrix_eigenvaluesInc (i : Fin (Fintype.card (Fin 5))) :
    isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i =
      ![2 * Real.cos (4 * Real.pi / 5), 2 * Real.cos (4 * Real.pi / 5),
        2 * Real.cos (2 * Real.pi / 5), 2 * Real.cos (2 * Real.pi / 5), 2]
        (Fin.cast (Fintype.card_fin 5) i) := by
  obtain ⟨b0, hb0⟩ := orthonormalBasis_of_orthonormal dft5 orthonormal_dft5
  let b := b0.reindex perm5.symm
  let μ : Fin 5 → ℝ := fun k ↦
    match k with
    | 0 => 2
    | 1 | 2 => 2 * Real.cos (2 * Real.pi / 5)
    | 3 | 4 => 2 * Real.cos (4 * Real.pi / 5)
  have hc0 : 2 * Real.cos (4 * Real.pi / 5) < 0 := by linarith [cos_four_pi_div_five_neg]
  have hc1 : 0 < 2 * Real.cos (2 * Real.pi / 5) := by linarith [cos_two_pi_div_five_pos]
  have hc2 : 2 * Real.cos (2 * Real.pi / 5) < 2 := by linarith [cos_two_pi_div_five_lt_one]
  have hμ : Antitone μ := fun a c hac ↦ by
    fin_cases a <;> fin_cases c <;> simp_all [μ] <;> linarith
  have hwe : ∀ k : Fin 5, exampleTwoMatrix.toEuclideanLin (b k) = (μ k : ℂ) • b k := fun k ↦ by
    have hbk : b k = dft5 (perm5 k) := by
      simp [b, OrthonormalBasis.reindex_apply, hb0]
    rw [hbk, exampleTwoMatrix_mulVec_dft5]
    congr 2
    fin_cases k
    · simp [perm5, perm5Fun, μ]
    · simp only [perm5, Equiv.coe_fn_mk, perm5Fun, μ]
      have harg : 2 * Real.pi * (2 * ((2 : Fin 5).1 : ℝ)) / 5 =
          2 * Real.pi - 2 * Real.pi / 5 := by
        simp; ring
      rw [harg, Real.cos_two_pi_sub]
    · simp only [perm5, Equiv.coe_fn_mk, perm5Fun, μ]
      have harg : 2 * Real.pi * (2 * ((3 : Fin 5).1 : ℝ)) / 5 =
          2 * Real.pi / 5 + 2 * Real.pi := by
        simp; ring
      rw [harg, Real.cos_add_two_pi]
    · simp only [perm5, Equiv.coe_fn_mk, perm5Fun, μ]
      have harg : 2 * Real.pi * (2 * ((1 : Fin 5).1 : ℝ)) / 5 = 4 * Real.pi / 5 := by
        simp; ring
      rw [harg]
    · simp only [perm5, Equiv.coe_fn_mk, perm5Fun, μ]
      have harg : 2 * Real.pi * (2 * ((4 : Fin 5).1 : ℝ)) / 5 =
          (2 * Real.pi - 4 * Real.pi / 5) + 2 * Real.pi := by
        simp; ring
      rw [harg, Real.cos_add_two_pi, Real.cos_two_pi_sub]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian)
    finrank_euclideanSpace b hμ hwe
  have h0 := congrFun heq i.rev
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀]
  rw [h0]
  fin_cases i <;> rfl

/-- The eigenvalues of `exampleTwoMatrix` are `2` with multiplicity `1`, `2 cos(2π/5)` with
multiplicity `2`, and `2 cos(4π/5)` with multiplicity `2`. -/
theorem exampleTwoMatrix_eigenvalue_multiplicities :
    #{i : Fin (Fintype.card (Fin 5)) |
        isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i = 2} = 1 ∧
      #{i : Fin (Fintype.card (Fin 5)) |
        isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i =
          2 * Real.cos (2 * Real.pi / 5)} = 2 ∧
      #{i : Fin (Fintype.card (Fin 5)) |
        isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i =
          2 * Real.cos (4 * Real.pi / 5)} = 2 := by
  have hc0 : 2 * Real.cos (4 * Real.pi / 5) < 0 := by linarith [cos_four_pi_div_five_neg]
  have hc1 : 0 < 2 * Real.cos (2 * Real.pi / 5) := by linarith [cos_two_pi_div_five_pos]
  have hc2 : 2 * Real.cos (2 * Real.pi / 5) < 2 := by linarith [cos_two_pi_div_five_lt_one]
  have hne42 : 2 * Real.cos (4 * Real.pi / 5) ≠ 2 := by linarith
  have hne41 : 2 * Real.cos (4 * Real.pi / 5) ≠ 2 * Real.cos (2 * Real.pi / 5) := by linarith
  have hne22 : 2 * Real.cos (2 * Real.pi / 5) ≠ 2 := by linarith
  have hs1 : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 5)) ↦
      isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i = 2) =
      {⟨4, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exampleTwoMatrix_eigenvaluesInc]
    fin_cases i <;> dsimp [Fin.cast] <;> simp [hne42, hne22]
  have hs2 : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 5)) ↦
      isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i =
        2 * Real.cos (2 * Real.pi / 5)) =
      {⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exampleTwoMatrix_eigenvaluesInc]
    fin_cases i <;> dsimp [Fin.cast] <;> simp [Fin.ext_iff, hne41, hne22.symm]
  have hs3 : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 5)) ↦
      isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc i =
        2 * Real.cos (4 * Real.pi / 5)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exampleTwoMatrix_eigenvaluesInc]
    fin_cases i <;> dsimp [Fin.cast] <;> simp [Fin.ext_iff, hne41.symm, hne42.symm]
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg Finset.card hs1).trans (Finset.card_singleton _)
  · exact (congrArg Finset.card hs2).trans (Finset.card_pair (by decide))
  · exact (congrArg Finset.card hs3).trans (Finset.card_pair (by decide))

/-- **Counterexample in $\mathcal{P}$ refuting $\lambda_k \le a_{2k-1}$**: for
`exampleTwoMatrix ∈ 𝒫` ($n = 5$), $\lambda_3 = 2\cos(2\pi/5) > 0 = a_5$ at $k = 3$. -/
theorem exampleTwo_refutes_theorem_two :
    IsHermitianNonnegOffDiag exampleTwoMatrix ∧
      0 < isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc ⟨2, by decide⟩ ∧
      sortedDiag exampleTwoMatrix ⟨4, by decide⟩ = 0 ∧
      ¬(isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc ⟨2, by decide⟩ ≤
        sortedDiag exampleTwoMatrix ⟨4, by decide⟩) := by
  have hl3 : isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc ⟨2, by decide⟩ =
      2 * Real.cos (2 * Real.pi / 5) := by
    rw [exampleTwoMatrix_eigenvaluesInc]
    rfl
  have hl3_pos : 0 <
      isHermitianNonnegOffDiag_exampleTwoMatrix.isHermitian.eigenvaluesInc ⟨2, by decide⟩ := by
    rw [hl3]
    linarith [cos_two_pi_div_five_pos]
  have ha5 : sortedDiag exampleTwoMatrix ⟨4, by decide⟩ = 0 := by
    have hcongr := sortedDiag_congr (A := exampleTwoMatrix) (B := 0) fun r ↦ by
      fin_cases r <;> simp [exampleTwoMatrix]
    rw [hcongr, sortedDiag_eq_of_monotone (fun _ _ _ ↦ le_rfl)]
    simp
  refine ⟨isHermitianNonnegOffDiag_exampleTwoMatrix, hl3_pos, ha5, fun h ↦ ?_⟩
  linarith

/-- **Universal refutation of $\lambda_k \le a_{2k-1}$ for $\mathcal{P}$**: Equation `(5)`
does not hold for all matrices in $\mathcal{P}$ and $1 \le k \le \lceil n / 2 \rceil$, as
witnessed by `exampleTwoMatrix` at $n = 5, k = 3$. -/
theorem not_theorem_two_for_P :
    ¬∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : IsHermitianNonnegOffDiag A) {k : ℕ}, 1 ≤ k →
      k ≤ Nat.ceil ((Fintype.card n : ℝ) / 2) →
      ∀ (hk_lt : k - 1 < Fintype.card n) (h2k_lt : 2 * k - 2 < Fintype.card n),
      hA.isHermitian.eigenvaluesInc ⟨k - 1, hk_lt⟩ ≤
        sortedDiag A ⟨2 * k - 2, h2k_lt⟩ := by
  intro h
  have hk2 : (3 : ℕ) ≤ Nat.ceil ((Fintype.card (Fin 5) : ℝ) / 2) := by
    rw [Fintype.card_fin]
    exact Nat.lt_ceil.mpr (by norm_num : ((2 : ℕ) : ℝ) < (5 : ℝ) / 2)
  exact exampleTwo_refutes_theorem_two.2.2.2
    (h isHermitianNonnegOffDiag_exampleTwoMatrix (k := 3) (by decide) hk2 (by decide) (by decide))

end ExampleTwo

end Papers.arxiv_2205_02756

end

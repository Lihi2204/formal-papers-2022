module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2211_02362.CliffordBasis

import PaperLib.LinearAlgebra.Charpoly.Anticommuting
import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Degree-3 Chiral Building Blocks and Chiral Hamiltonians

Formalizes the degree-3 real/pseudo-real decomposition `(tb)` (`Υᵢ Λ_{ab}`, `Λₐ Υ_{ij}`,
`Υ₁₂₃`, `Λ₁₂₃`), the 26-term and full 32-term chiral Hamiltonians `(hk)`–`(572)`,
characterization of `chiralHam32` for Hermitian `Γ₇`-anticommuting matrices, and `±E` spectral
symmetry from Section 3.1 of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological
matter and fractional chiral states* (`arXiv:2211.02362v1`).

## Main declarations

- `upsilonProd2`, `lambdaProd2`, `upsilon123`, `lambda123`: degree-3 building blocks of `(tb)`.
- `chiralHam26`, `chiralHam32`, `chiralHam26_eq_chiralHam32`,
  `eq_chiralHam32_of_isHermitian_of_gamma7_anticomm`: the 26-term and full 32-term chiral
  Hamiltonians, embedding of the 26-term model into degrees `1` and `3`, and their even
  characteristic polynomials (`±E` pairing).
- `mulVec_gamma7_of_mulVec_eq_smul`, `sum_eigenvalues_eq_zero_of_gamma7_anticomm`,
  `exists_chiralHam26_eight_distinct_eigenvalues`: `±μ` pairing of eigenvectors under `Γ₇`,
  zero eigenvalue sum, and 8 distinct eigenvalues (`±1, ±3, ±5, ±7`) when `F_{ABC} ≠ 0`.
- `degreeThreeBlock`, `linearIndependent_degreeThreeBlocks`,
  `linearIndependent_complex_degreeThreeBlocks`: enumeration and linear independence of the `20`
  Hermitian degree-3 blocks of `(tb)`.

## Source correspondence

- `1Manuscript.tex`: Section 2.1 `eq. (hk)` and Section 3.1
  `eqs. (tb), (565), (572)`.

## Formalization notes

See `Papers/arxiv-2211.02362/README.md` (`## Formalization Notes`)
for the omitted `6` anticommuting generators `i Γ₇ Γ_A` (`32` vs `26` chiral parameters) and the
swapped real / pseudo-real labels in Section 3.1.
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex
open scoped Kronecker

section DegreeThreeBlocks

private lemma kronecker_neg''' {l m n p R : Type*} [Ring R]
    (A : Matrix l m R) (B : Matrix n p R) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma neg_kronecker''' {l m n p R : Type*} [Ring R]
    (A : Matrix l m R) (B : Matrix n p R) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

/-- Degree-2 Hermitian anti-symmetric product `Υ_{ij} = i Υᵢ Υⱼ`. -/
noncomputable def upsilonProd2 (i j : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  I • (upsilon i * upsilon j)

/-- Degree-2 Hermitian anti-symmetric product `Λ_{ab} = i Λₐ Λ_b`. -/
noncomputable def lambdaProd2 (a b : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  I • (lambda a * lambda b)

/-- Degree-3 real block `Υ₁₂₃ = -i Υ₁ Υ₂ Υ₃` (`eq. (tb)`). -/
noncomputable def upsilon123 : Matrix SpinorIdx SpinorIdx ℂ :=
  (-I) • (upsilon 0 * upsilon 1 * upsilon 2)

/-- Degree-3 pseudo-real block `Λ₁₂₃ = -i Λ₁ Λ₂ Λ₃` (`eq. (tb)`). -/
noncomputable def lambda123 : Matrix SpinorIdx SpinorIdx ℂ :=
  (-I) • (lambda 0 * lambda 1 * lambda 2)

/-- Explicit tensor expression `Υ₁₂₃ = ϱ₂ ⊗ τ₃ ⊗ σ₂` (`eq. (565)`). -/
theorem upsilon123_eq_pauli :
    upsilon123 = pauliMat 2 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 2) := by
  unfold upsilon123
  rw [upsilon_zero, upsilon_one, upsilon_two, gamma_zero, gamma_two, gamma_four,
    smallGamma_zero, smallGamma_two, smallGamma_four]
  have h13 : pauliMat 1 * pauliMat 3 = (-I) • pauliMat 2 := by
    have h := eq_neg_of_add_eq_zero_left
      (pauliMat_anticomm_fin4 (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
        (by decide : (1 : Fin 4) ≠ 3))
    rw [h, pauliMat_three_mul_one, neg_smul]
  simp only [← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_mul_self, h13,
    kronecker_smul, kronecker_neg''', mul_neg, smul_mul_assoc, ← mul_kronecker_mul, one_mul,
    smul_neg, smul_smul]
  simp [I_mul_I]

/-- Explicit tensor expression `Λ₁₂₃ = ϱ₁ ⊗ τ₀ ⊗ σ₂` (`eq. (565)`). -/
theorem lambda123_eq_pauli :
    lambda123 = pauliMat 1 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 2) := by
  unfold lambda123
  rw [lambda_zero, lambda_one, lambda_two, gamma_one, gamma_three, gamma_five,
    smallGamma_one, smallGamma_three, smallGamma_four]
  simp only [← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_two_mul_one,
    smul_kronecker, kronecker_smul, kronecker_neg''', mul_neg, smul_mul_assoc,
    ← mul_kronecker_mul, one_mul, pauliMat_mul_self, smul_neg, smul_smul]
  simp [I_mul_I]

/-- `Υ_{ij}` (`i ≠ j`) is Hermitian. -/
theorem isHermitian_upsilonProd2 {i j : Fin 3} (hij : i ≠ j) :
    (upsilonProd2 i j).IsHermitian := by
  have hanti : upsilon i * upsilon j = -(upsilon j * upsilon i) := by
    have h := upsilon_clifford i j
    simp only [hij, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [IsHermitian, upsilonProd2, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_upsilon, conjTranspose_upsilon, RCLike.star_def, conj_I,
    hanti, smul_neg, neg_smul]

/-- `Λ_{ab}` (`a ≠ b`) is Hermitian. -/
theorem isHermitian_lambdaProd2 {a b : Fin 3} (hab : a ≠ b) :
    (lambdaProd2 a b).IsHermitian := by
  have hanti : lambda a * lambda b = -(lambda b * lambda a) := by
    have h := lambda_clifford a b
    simp only [hab, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [IsHermitian, lambdaProd2, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_lambda, conjTranspose_lambda, RCLike.star_def, conj_I,
    hanti, smul_neg, neg_smul]

/-- `Υᵢ Λ_{ab}` (`a ≠ b`) is Hermitian. -/
theorem isHermitian_upsilon_mul_lambdaProd2 (i : Fin 3) {a b : Fin 3} (hab : a ≠ b) :
    (upsilon i * lambdaProd2 a b).IsHermitian := by
  have hcomm (x y : Fin 3) : lambda y * upsilon x = -(upsilon x * lambda y) := by
    rw [upsilon_mul_lambda, neg_neg]
  rw [IsHermitian, conjTranspose_mul, (isHermitian_lambdaProd2 hab).eq, conjTranspose_upsilon]
  simp only [lambdaProd2, smul_mul_assoc, mul_smul_comm]
  congr 1
  calc lambda a * lambda b * upsilon i
      = lambda a * (lambda b * upsilon i) := by rw [mul_assoc]
    _ = lambda a * (-(upsilon i * lambda b)) := by rw [hcomm]
    _ = (-(lambda a * upsilon i)) * lambda b := by rw [mul_neg, neg_mul, mul_assoc]
    _ = (upsilon i * lambda a) * lambda b := by rw [hcomm, neg_neg]
    _ = upsilon i * (lambda a * lambda b) := by rw [mul_assoc]

/-- `Λₐ Υ_{ij}` (`i ≠ j`) is Hermitian. -/
theorem isHermitian_lambda_mul_upsilonProd2 (a : Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    (lambda a * upsilonProd2 i j).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, (isHermitian_upsilonProd2 hij).eq, conjTranspose_lambda]
  simp only [upsilonProd2, smul_mul_assoc, mul_smul_comm]
  congr 1
  calc upsilon i * upsilon j * lambda a
      = upsilon i * (upsilon j * lambda a) := by rw [mul_assoc]
    _ = upsilon i * (-(lambda a * upsilon j)) := by rw [upsilon_mul_lambda]
    _ = (-(upsilon i * lambda a)) * upsilon j := by rw [mul_neg, neg_mul, mul_assoc]
    _ = (lambda a * upsilon i) * upsilon j := by rw [upsilon_mul_lambda, neg_neg]
    _ = lambda a * (upsilon i * upsilon j) := by rw [mul_assoc]

/-- `Υ₁₂₃` is Hermitian. -/
theorem isHermitian_upsilon123 : upsilon123.IsHermitian := by
  rw [upsilon123_eq_pauli]
  exact (isHermitian_pauliMat 2).kronecker
    ((isHermitian_pauliMat 3).kronecker (isHermitian_pauliMat 2))

/-- `Λ₁₂₃` is Hermitian. -/
theorem isHermitian_lambda123 : lambda123.IsHermitian := by
  rw [lambda123_eq_pauli]
  exact (isHermitian_pauliMat 1).kronecker
    ((isHermitian_pauliMat 0).kronecker (isHermitian_pauliMat 2))

/-- Complex conjugation of `Υ_{ij}` (`Υ_{ij}^* = -Υ_{ij}`). -/
@[simp]
theorem matConj_upsilonProd2 (i j : Fin 3) : matConj (upsilonProd2 i j) = -upsilonProd2 i j := by
  simp [upsilonProd2]

/-- Complex conjugation of `Λ_{ab}` (`Λ_{ab}^* = -Λ_{ab}`). -/
@[simp]
theorem matConj_lambdaProd2 (a b : Fin 3) : matConj (lambdaProd2 a b) = -lambdaProd2 a b := by
  simp [lambdaProd2]

/-- Corrected reality of degree-3 blocks (`L537-540`): `Υ₁₂₃` and `Υᵢ Λ_{ab}` are real
(`M^* = M`). -/
@[simp]
theorem matConj_upsilon123 : matConj upsilon123 = upsilon123 := by
  rw [upsilon123_eq_pauli]
  simp only [matConj_kronecker, matConj_pauliMat_two, matConj_pauliMat_three,
    kronecker_neg''', neg_kronecker''', neg_neg]

theorem matConj_upsilon_mul_lambdaProd2 (i a b : Fin 3) :
    matConj (upsilon i * lambdaProd2 a b) = upsilon i * lambdaProd2 a b := by
  simp

/-- Corrected reality of degree-3 blocks (`L537-540`): `Λ₁₂₃` and `Λₐ Υ_{ij}` are pseudo-real
(`M^* = -M`). -/
@[simp]
theorem matConj_lambda123 : matConj lambda123 = -lambda123 := by
  rw [lambda123_eq_pauli]
  simp [kronecker_neg''']

theorem matConj_lambda_mul_upsilonProd2 (a i j : Fin 3) :
    matConj (lambda a * upsilonProd2 i j) = -(lambda a * upsilonProd2 i j) := by
  simp

end DegreeThreeBlocks

section ChiralHamiltonians

/-- The 26-parameter chiral Hamiltonian `H = ∑ F_A Γ^A + ∑ F_{ABC} Γ^{ABC}` (`eqs. (hk), (572)`). -/
noncomputable def chiralHam26 (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (f123 g123 : ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  (∑ i : Fin 3, (f i : ℂ) • upsilon i) +
  (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
    if a < b then (f' i a b : ℂ) • (upsilon i * lambdaProd2 a b) else 0) +
  (f123 : ℂ) • upsilon123 +
  (∑ a : Fin 3, (g a : ℂ) • lambda a) +
  (∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    if i < j then (g' i j a : ℂ) • (lambda a * upsilonProd2 i j) else 0) +
  (g123 : ℂ) • lambda123

/-- Definitional unfolding of `chiralHam26`. -/
theorem chiralHam26_def (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (f123 g123 : ℝ) :
    chiralHam26 f g f' g' f123 g123 =
      (∑ i : Fin 3, (f i : ℂ) • upsilon i) +
      (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        if a < b then (f' i a b : ℂ) • (upsilon i * lambdaProd2 a b) else 0) +
      (f123 : ℂ) • upsilon123 +
      (∑ a : Fin 3, (g a : ℂ) • lambda a) +
      (∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        if i < j then (g' i j a : ℂ) • (lambda a * upsilonProd2 i j) else 0) +
      (g123 : ℂ) • lambda123 := by rfl

/-- Definitional unfolding of `upsilonProd2`. -/
theorem upsilonProd2_def (i j : Fin 3) : upsilonProd2 i j = I • (upsilon i * upsilon j) := by rfl

/-- Definitional unfolding of `lambdaProd2`. -/
theorem lambdaProd2_def (a b : Fin 3) : lambdaProd2 a b = I • (lambda a * lambda b) := by rfl

/-- Definitional unfolding of `upsilon123`. -/
theorem upsilon123_def : upsilon123 = (-I) • (upsilon 0 * upsilon 1 * upsilon 2) := by rfl

/-- Definitional unfolding of `lambda123`. -/
theorem lambda123_def : lambda123 = (-I) • (lambda 0 * lambda 1 * lambda 2) := by rfl

/-- Full 32-parameter chiral Hamiltonian spanning all `32` odd-cardinality Clifford basis elements
`S` (`6` of size `1`, `20` of size `3`, `6` of size `5`). -/
noncomputable def chiralHam32 (c : Finset (Fin 6) → ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  ∑ S : Finset (Fin 6), if Odd S.card then (c S : ℂ) • genBasisMat S else 0

private lemma isHermitian_smul_of_real {M : Matrix SpinorIdx SpinorIdx ℂ}
    (hM : M.IsHermitian) (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

private lemma isHermitian_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix SpinorIdx SpinorIdx ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every `chiralHam32 c` is Hermitian. -/
theorem isHermitian_chiralHam32 (c : Finset (Fin 6) → ℝ) : (chiralHam32 c).IsHermitian := by
  unfold chiralHam32
  refine isHermitian_sum _ _ fun S _ ↦ ?_
  split_ifs
  · exact isHermitian_smul_of_real (isHermitian_genBasisMat S) (c S)
  · exact isHermitian_zero

/-- Every `chiralHam32 c` satisfies chiral symmetry `Γ₇ H = -H Γ₇`. -/
theorem gamma7_mul_chiralHam32 (c : Finset (Fin 6) → ℝ) :
    gamma7 * chiralHam32 c = -(chiralHam32 c * gamma7) := by
  unfold chiralHam32
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · rw [mul_smul_comm, smul_mul_assoc, gamma7_mul_genBasisMat, h.neg_one_pow, neg_one_smul]
    simp only [smul_neg]
  · simp

/-- Every `chiralHam32 c` is traceless. -/
theorem trace_chiralHam32 (c : Finset (Fin 6) → ℝ) : (chiralHam32 c).trace = 0 :=
  trace_eq_zero_of_gamma7_anticomm (gamma7_mul_chiralHam32 c)

/-- Every `chiralHam26` is Hermitian. -/
theorem isHermitian_chiralHam26 (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (f123 g123 : ℝ) : (chiralHam26 f g f' g' f123 g123).IsHermitian := by
  unfold chiralHam26
  refine (((((isHermitian_sum _ _ fun i _ ↦
      isHermitian_smul_of_real (isHermitian_upsilon i) (f i)).add
    (isHermitian_sum _ _ fun i _ ↦ isHermitian_sum _ _ fun a _ ↦ isHermitian_sum _ _ fun b _ ↦ by
      split_ifs with hab
      · exact isHermitian_smul_of_real (isHermitian_upsilon_mul_lambdaProd2 i hab.ne) _
      · exact isHermitian_zero)).add
    (isHermitian_smul_of_real isHermitian_upsilon123 f123)).add
    (isHermitian_sum _ _ fun a _ ↦
      isHermitian_smul_of_real (isHermitian_lambda a) (g a))).add
    (isHermitian_sum _ _ fun a _ ↦ isHermitian_sum _ _ fun i _ ↦ isHermitian_sum _ _ fun j _ ↦ by
      split_ifs with hij
      · exact isHermitian_smul_of_real (isHermitian_lambda_mul_upsilonProd2 a hij.ne) _
      · exact isHermitian_zero)).add
    (isHermitian_smul_of_real isHermitian_lambda123 g123)

/-- Every `chiralHam26` anticommutes with `Γ₇`. -/
theorem gamma7_mul_chiralHam26 (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (f123 g123 : ℝ) :
    gamma7 * chiralHam26 f g f' g' f123 g123 = -(chiralHam26 f g f' g' f123 g123 * gamma7) := by
  have hlam2 (a b : Fin 3) : gamma7 * lambdaProd2 a b = lambdaProd2 a b * gamma7 := by
    rw [lambdaProd2, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← mul_assoc, gamma7_mul_lambda, neg_mul, mul_assoc, gamma7_mul_lambda, mul_neg, neg_neg,
      ← mul_assoc]
  have hups2 (i j : Fin 3) : gamma7 * upsilonProd2 i j = upsilonProd2 i j * gamma7 := by
    rw [upsilonProd2, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← mul_assoc, gamma7_mul_upsilon, neg_mul, mul_assoc, gamma7_mul_upsilon, mul_neg, neg_neg,
      ← mul_assoc]
  have h123u : gamma7 * upsilon123 = -(upsilon123 * gamma7) := by
    rw [upsilon123, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    calc gamma7 * (upsilon 0 * upsilon 1 * upsilon 2)
        = (gamma7 * upsilon 0) * upsilon 1 * upsilon 2 := by simp [mul_assoc]
      _ = -(upsilon 0 * (gamma7 * upsilon 1) * upsilon 2) := by
          rw [gamma7_mul_upsilon]; simp [mul_assoc]
      _ = upsilon 0 * upsilon 1 * (gamma7 * upsilon 2) := by
          rw [gamma7_mul_upsilon]; simp [mul_assoc]
      _ = -(upsilon 0 * upsilon 1 * upsilon 2 * gamma7) := by
          rw [gamma7_mul_upsilon]; simp [mul_assoc]
  have h123l : gamma7 * lambda123 = -(lambda123 * gamma7) := by
    rw [lambda123, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    calc gamma7 * (lambda 0 * lambda 1 * lambda 2)
        = (gamma7 * lambda 0) * lambda 1 * lambda 2 := by simp [mul_assoc]
      _ = -(lambda 0 * (gamma7 * lambda 1) * lambda 2) := by
          rw [gamma7_mul_lambda]; simp [mul_assoc]
      _ = lambda 0 * lambda 1 * (gamma7 * lambda 2) := by
          rw [gamma7_mul_lambda]; simp [mul_assoc]
      _ = -(lambda 0 * lambda 1 * lambda 2 * gamma7) := by
          rw [gamma7_mul_lambda]; simp [mul_assoc]
  have hupslam (i a b : Fin 3) :
      gamma7 * (upsilon i * lambdaProd2 a b) = -((upsilon i * lambdaProd2 a b) * gamma7) := by
    rw [← mul_assoc, gamma7_mul_upsilon, neg_mul, mul_assoc, hlam2, ← mul_assoc]
  have hlamups (a i j : Fin 3) :
      gamma7 * (lambda a * upsilonProd2 i j) = -((lambda a * upsilonProd2 i j) * gamma7) := by
    rw [← mul_assoc, gamma7_mul_lambda, neg_mul, mul_assoc, hups2, ← mul_assoc]
  unfold chiralHam26
  simp only [mul_add, add_mul, neg_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    mul_smul_comm, smul_mul_assoc, gamma7_mul_upsilon, gamma7_mul_lambda, h123u, h123l,
    hupslam, hlamups, smul_neg, apply_ite (fun M ↦ gamma7 * M), apply_ite (fun M ↦ M * gamma7),
    mul_zero, zero_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) rfl ?_) rfl) rfl) ?_) rfl <;>
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Every `chiralHam26` is traceless (`E₁ + … + E₈ = 0`). -/
theorem trace_chiralHam26 (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (f123 g123 : ℝ) : (chiralHam26 f g f' g' f123 g123).trace = 0 :=
  trace_eq_zero_of_gamma7_anticomm (gamma7_mul_chiralHam26 f g f' g' f123 g123)

/-- Spectral symmetry: any matrix `H` anticommuting with `Γ₇` has even characteristic
polynomial (`χ_{-H} = χ_H`), so its eigenvalues are symmetric about zero and sum to `0`. -/
theorem charpoly_even_of_gamma7_anticomm {H : Matrix SpinorIdx SpinorIdx ℂ}
    (hanti : gamma7 * H = -(H * gamma7)) :
    (-H.toEuclideanLin).charpoly = H.toEuclideanLin.charpoly ∧
    H.toEuclideanLin.charpoly.IsEven := by
  have hlin : H.toEuclideanLin ∘ₗ gamma7.toEuclideanLin =
      -(gamma7.toEuclideanLin ∘ₗ H.toEuclideanLin) := by
    ext v
    have hv := congrArg (fun M ↦ M *ᵥ v.ofLp) hanti
    simp only [neg_mulVec, ← mulVec_mulVec] at hv
    simp [hv]
  have hbij : Function.Bijective gamma7.toEuclideanLin :=
    Function.bijective_iff_has_inverse.mpr ⟨gamma7.toEuclideanLin,
      fun v ↦ by
        ext i
        change (gamma7 *ᵥ (gamma7 *ᵥ v.ofLp)) i = v.ofLp i
        rw [mulVec_mulVec, gamma7_mul_self, one_mulVec],
      fun v ↦ by
        ext i
        change (gamma7 *ᵥ (gamma7 *ᵥ v.ofLp)) i = v.ofLp i
        rw [mulVec_mulVec, gamma7_mul_self, one_mulVec]⟩
  have heven : Even (Module.finrank ℂ SpinorSpace) := by
    simp only [finrank_euclideanSpace, card_spinorIdx]
    decide
  exact ⟨LinearMap.charpoly_neg_eq_of_comp_eq_neg_comp hlin hbij,
    LinearMap.isEven_charpoly_of_comp_eq_neg_comp_of_even_finrank' heven hlin hbij⟩

/-- Every Hermitian `8 × 8` matrix anticommuting with `Γ₇` is of the form `chiralHam32 c`
(establishing characterization of the `32`-dimensional chiral subspace). -/
theorem eq_chiralHam32_of_isHermitian_of_gamma7_anticomm
    {H : Matrix SpinorIdx SpinorIdx ℂ} (hH : H.IsHermitian)
    (hanti : gamma7 * H = -(H * gamma7)) :
    ∃ c : Finset (Fin 6) → ℝ, H = chiralHam32 c := by
  let b : Module.Basis (Finset (Fin 6)) ℂ (Matrix SpinorIdx SpinorIdx ℂ) :=
    Module.Basis.mk linearIndependent_complex_genBasisMat
      (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card linearIndependent_complex_genBasisMat,
          Module.finrank_matrix, Fintype.card_finset, card_spinorIdx]
        norm_num)).ge
  let z : Finset (Fin 6) → ℂ := fun S ↦ b.repr H S
  have hH_eq : H = ∑ S : Finset (Fin 6), z S • genBasisMat S := by
    simpa [b, z] using (b.sum_repr H).symm
  have hz : ∀ S : Finset (Fin 6), z S = (genBasisMat S * H).trace / 8 := fun S ↦ by
    have htr := congrArg (fun M ↦ (genBasisMat S * M).trace) hH_eq
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
      trace_genBasisMat_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at htr
    rw [htr]; ring
  have hz_real : ∀ S : Finset (Fin 6), (z S).im = 0 := fun S ↦ by
    have hconj : star (genBasisMat S * H).trace = (genBasisMat S * H).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hH.eq, (isHermitian_genBasisMat S).eq,
        trace_mul_comm]
    have him : (genBasisMat S * H).trace.im = 0 := Complex.conj_eq_iff_im.mp hconj
    simp [hz S, him]
  have hz_even : ∀ S : Finset (Fin 6), Even S.card → z S = 0 := fun S hS ↦ by
    have ha : gamma7 * (genBasisMat S * H) = -((genBasisMat S * H) * gamma7) := by
      rw [← mul_assoc, gamma7_mul_genBasisMat, hS.neg_one_pow, one_smul, mul_assoc, hanti,
        mul_neg, mul_assoc]
    rw [hz S, trace_eq_zero_of_gamma7_anticomm ha, zero_div]
  refine ⟨fun S ↦ (z S).re, ?_⟩
  rw [hH_eq, chiralHam32]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rcases Nat.even_or_odd S.card with hev | hod
  · simp [Nat.not_odd_iff_even.mpr hev, hz_even S hev]
  · simp only [hod, ↓reduceIte]
    congr 1
    exact Complex.ext rfl (hz_real S)

private def uIdx (i : Fin 3) : Fin 6 := ⟨2 * i.1, by omega⟩

private def lIdx (a : Fin 3) : Fin 6 := ⟨2 * a.1 + 1, by omega⟩

private lemma uIdx_ne_lIdx (i a : Fin 3) : uIdx i ≠ lIdx a := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [uIdx, lIdx] at hv
  omega

private lemma uIdx_lt_uIdx {i j : Fin 3} (hij : i < j) : uIdx i < uIdx j := by
  change 2 * i.1 < 2 * j.1
  omega

private lemma lIdx_lt_lIdx {a b : Fin 3} (hab : a < b) : lIdx a < lIdx b := by
  change 2 * a.1 + 1 < 2 * b.1 + 1
  omega

private lemma upsilon_eq_gamma_uIdx (i : Fin 3) : upsilon i = gamma (uIdx i) := by
  fin_cases i <;> simp [uIdx, upsilon_zero, upsilon_one, upsilon_two]

private lemma lambda_eq_gamma_lIdx (a : Fin 3) : lambda a = gamma (lIdx a) := by
  fin_cases a <;> simp [lIdx, lambda_zero, lambda_one, lambda_two]

private lemma card_triple {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin 6)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]

private lemma upsilon_eq_genBasisMat (i : Fin 3) :
    upsilon i = genBasisMat ({uIdx i} : Finset (Fin 6)) := by
  rw [genBasisMat_singleton, upsilon_eq_gamma_uIdx]

private lemma lambda_eq_genBasisMat (a : Fin 3) :
    lambda a = genBasisMat ({lIdx a} : Finset (Fin 6)) := by
  rw [genBasisMat_singleton, lambda_eq_gamma_lIdx]

private lemma upsilon123_eq_genBasisMat :
    upsilon123 = genBasisMat ({0, 2, 4} : Finset (Fin 6)) := by
  rw [genBasisMat_triple_of_lt (by decide : (0 : Fin 6) < 2) (by decide : (2 : Fin 6) < 4),
    upsilon123_def, upsilon_zero, upsilon_one, upsilon_two]

private lemma lambda123_eq_genBasisMat :
    lambda123 = genBasisMat ({1, 3, 5} : Finset (Fin 6)) := by
  rw [genBasisMat_triple_of_lt (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5),
    lambda123_def, lambda_zero, lambda_one, lambda_two]

private lemma i_mul_gamma_triple {x y z : Fin 6} (hyz : y < z) (hxy : x ≠ y) (hxz : x ≠ z) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      I • (gamma x * gamma y * gamma z) = (ε : ℂ) • genBasisMat ({x, y, z} : Finset (Fin 6)) := by
  rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [genBasisMat_triple_of_lt hxy_lt hyz, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul, ← neg_smul, neg_neg]
  · rcases lt_or_gt_of_ne hxz with hxz_lt | hzx_lt
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hset : ({x, y, z} : Finset (Fin 6)) = {y, x, z} := by
        ext w; simp [or_left_comm]
      rw [hset, genBasisMat_triple_of_lt hyx_lt hxz_lt, gamma_mul_anticomm hxy, neg_mul,
        smul_neg, neg_smul, Complex.ofReal_one, one_smul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hset : ({x, y, z} : Finset (Fin 6)) = {y, z, x} := by
        ext w; simp [or_comm, or_left_comm]
      have hprod : gamma x * gamma y * gamma z = gamma y * gamma z * gamma x := by
        calc gamma x * gamma y * gamma z
            = -(gamma y * gamma x * gamma z) := by rw [gamma_mul_anticomm hxy, neg_mul]
          _ = -(gamma y * (gamma x * gamma z)) := by rw [mul_assoc]
          _ = -(gamma y * (-(gamma z * gamma x))) := by rw [gamma_mul_anticomm hxz]
          _ = gamma y * gamma z * gamma x := by rw [mul_neg, neg_neg, mul_assoc]
      rw [hset, genBasisMat_triple_of_lt hyz hzx_lt, hprod, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul, ← neg_smul, neg_neg]

private lemma upsilon_mul_lambdaProd2_eq_genBasisMat (i : Fin 3) {a b : Fin 3} (hab : a < b) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      upsilon i * lambdaProd2 a b =
        (ε : ℂ) • genBasisMat ({uIdx i, lIdx a, lIdx b} : Finset (Fin 6)) := by
  have hmul : upsilon i * lambdaProd2 a b =
      I • (gamma (uIdx i) * gamma (lIdx a) * gamma (lIdx b)) := by
    rw [lambdaProd2_def, mul_smul_comm, mul_assoc, upsilon_eq_gamma_uIdx,
      lambda_eq_gamma_lIdx, lambda_eq_gamma_lIdx]
  rw [hmul]
  exact i_mul_gamma_triple (lIdx_lt_lIdx hab) (uIdx_ne_lIdx i a) (uIdx_ne_lIdx i b)

private lemma lambda_mul_upsilonProd2_eq_genBasisMat (a : Fin 3) {i j : Fin 3} (hij : i < j) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      lambda a * upsilonProd2 i j =
        (ε : ℂ) • genBasisMat ({lIdx a, uIdx i, uIdx j} : Finset (Fin 6)) := by
  have hmul : lambda a * upsilonProd2 i j =
      I • (gamma (lIdx a) * gamma (uIdx i) * gamma (uIdx j)) := by
    rw [upsilonProd2_def, mul_smul_comm, mul_assoc, lambda_eq_gamma_lIdx,
      upsilon_eq_gamma_uIdx, upsilon_eq_gamma_uIdx]
  rw [hmul]
  exact i_mul_gamma_triple (uIdx_lt_uIdx hij) (uIdx_ne_lIdx i a).symm (uIdx_ne_lIdx j a).symm

/-- The 26-parameter chiral Hamiltonian `chiralHam26` embeds into the 32-parameter chiral
Hamiltonian `chiralHam32 c` with coefficients `c` supported solely on subsets of Clifford
degree `1` or `3`. -/
theorem chiralHam26_eq_chiralHam32 (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (f123 g123 : ℝ) :
    ∃ c : Finset (Fin 6) → ℝ, (∀ S, c S ≠ 0 → S.card = 1 ∨ S.card = 3) ∧
      chiralHam26 f g f' g' f123 g123 = chiralHam32 c := by
  let T : Set (Finset (Fin 6)) := {S : Finset (Fin 6) | S.card = 1 ∨ S.card = 3}
  let V : Submodule ℝ (Matrix SpinorIdx SpinorIdx ℂ) :=
    Submodule.span ℝ (genBasisMat '' T)
  have hgen : ∀ S ∈ T, genBasisMat S ∈ V := fun S hS ↦
    Submodule.subset_span ⟨S, hS, rfl⟩
  have hrsmul : ∀ (r : ℝ) {M : Matrix SpinorIdx SpinorIdx ℂ}, M ∈ V → (r : ℂ) • M ∈ V :=
    fun r _ hM ↦ V.smul_mem r hM
  have hu : ∀ i : Fin 3, upsilon i ∈ V := fun i ↦ by
    rw [upsilon_eq_genBasisMat]
    exact hgen _ (Or.inl (Finset.card_singleton _))
  have hl : ∀ a : Fin 3, lambda a ∈ V := fun a ↦ by
    rw [lambda_eq_genBasisMat]
    exact hgen _ (Or.inl (Finset.card_singleton _))
  have hul : ∀ (i a b : Fin 3), a < b → upsilon i * lambdaProd2 a b ∈ V := by
    intro i a b hab
    obtain ⟨ε, _, hε⟩ := upsilon_mul_lambdaProd2_eq_genBasisMat i hab
    rw [hε]
    exact hrsmul ε (hgen _ (Or.inr
      (card_triple (uIdx_ne_lIdx i a) (uIdx_ne_lIdx i b) (lIdx_lt_lIdx hab).ne)))
  have hlu : ∀ (a i j : Fin 3), i < j → lambda a * upsilonProd2 i j ∈ V := by
    intro a i j hij
    obtain ⟨ε, _, hε⟩ := lambda_mul_upsilonProd2_eq_genBasisMat a hij
    rw [hε]
    exact hrsmul ε (hgen _ (Or.inr
      (card_triple (uIdx_ne_lIdx i a).symm (uIdx_ne_lIdx j a).symm (uIdx_lt_uIdx hij).ne)))
  have hu123 : upsilon123 ∈ V := by
    rw [upsilon123_eq_genBasisMat]
    exact hgen _ (Or.inr (by decide))
  have hl123 : lambda123 ∈ V := by
    rw [lambda123_eq_genBasisMat]
    exact hgen _ (Or.inr (by decide))
  have hmem : chiralHam26 f g f' g' f123 g123 ∈ V := by
    rw [chiralHam26_def]
    refine V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.add_mem
      (sum_mem fun i _ ↦ hrsmul (f i) (hu i))
      (sum_mem fun i _ ↦ sum_mem fun a _ ↦ sum_mem fun b _ ↦ ?_))
      (hrsmul f123 hu123))
      (sum_mem fun a _ ↦ hrsmul (g a) (hl a)))
      (sum_mem fun a _ ↦ sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_))
      (hrsmul g123 hl123)
    · split_ifs with hab
      · exact hrsmul (f' i a b) (hul i a b hab)
      · exact V.zero_mem
    · split_ifs with hij
      · exact hrsmul (g' i j a) (hlu a i j hij)
      · exact V.zero_mem
  obtain ⟨l, hlsupp, hlsum⟩ := Submodule.mem_span_set.mp hmem
  let c : Finset (Fin 6) → ℝ := fun S ↦ if S ∈ T then l (genBasisMat S) else 0
  refine ⟨c, fun S hc ↦ ?_, ?_⟩
  · by_cases hS : S ∈ T
    · exact hS
    · simp [c, hS] at hc
  · rw [← hlsum, Finsupp.sum, chiralHam32]
    let TF : Finset (Finset (Fin 6)) :=
      Finset.univ.filter (fun S : Finset (Fin 6) ↦ S.card = 1 ∨ S.card = 3)
    have h1 : (∑ S : Finset (Fin 6), if Odd S.card then (c S : ℂ) • genBasisMat S else 0) =
        ∑ S ∈ TF, l (genBasisMat S) • genBasisMat S := by
      rw [← Finset.sum_subset (Finset.subset_univ TF)]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hST : S ∈ T := (Finset.mem_filter.mp hS).2
        have hodd : Odd S.card := by
          rcases hST with hcard | hcard <;> rw [hcard] <;> decide
        simp [c, hST, hodd]
      · intro S _ hST
        have hnotT : S ∉ T := fun h ↦ hST (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
        simp [c, hnotT]
    rw [h1]
    have hinj : Set.InjOn genBasisMat (TF : Set (Finset (Fin 6))) :=
      linearIndependent_genBasisMat.injective.injOn
    classical
    rw [← Finset.sum_image (f := fun M ↦ l M • M) hinj]
    refine Finset.sum_subset (fun M hM ↦ ?_) (fun M _ hM ↦ ?_)
    · obtain ⟨S, hST, rfl⟩ := hlsupp hM
      exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hST⟩, rfl⟩
    · simp [Finsupp.notMem_support_iff.mp hM]

/-- Enumeration of the `20` Hermitian degree-3 blocks from `eq. (tb)`:
`Υ₁₂₃` (`k = 0`), the `9` blocks `Υᵢ Λ_{ab}` (`a < b`, `k = 1..9`),
`Λ₁₂₃` (`k = 10`), and the `9` blocks `Λₐ Υ_{ij}` (`i < j`, `k = 11..19`). -/
noncomputable def degreeThreeBlock (k : Fin 20) : Matrix SpinorIdx SpinorIdx ℂ :=
  if k.1 = 0 then
    upsilon123
  else if h10 : k.1 < 10 then
    let i : Fin 3 := ⟨(k.1 - 1) / 3, by omega⟩
    let a : Fin 3 := if (k.1 - 1) % 3 = 2 then 1 else 0
    let b : Fin 3 := if (k.1 - 1) % 3 = 0 then 1 else 2
    upsilon i * lambdaProd2 a b
  else if k.1 = 10 then
    lambda123
  else
    let a : Fin 3 := ⟨(k.1 - 11) / 3, by omega⟩
    let i : Fin 3 := if (k.1 - 11) % 3 = 2 then 1 else 0
    let j : Fin 3 := if (k.1 - 11) % 3 = 0 then 1 else 2
    lambda a * upsilonProd2 i j

/-- Definitional unfolding of `degreeThreeBlock`. -/
theorem degreeThreeBlock_def (k : Fin 20) :
    degreeThreeBlock k =
      if k.1 = 0 then
        upsilon123
      else if h10 : k.1 < 10 then
        let i : Fin 3 := ⟨(k.1 - 1) / 3, by omega⟩
        let a : Fin 3 := if (k.1 - 1) % 3 = 2 then 1 else 0
        let b : Fin 3 := if (k.1 - 1) % 3 = 0 then 1 else 2
        upsilon i * lambdaProd2 a b
      else if k.1 = 10 then
        lambda123
      else
        let a : Fin 3 := ⟨(k.1 - 11) / 3, by omega⟩
        let i : Fin 3 := if (k.1 - 11) % 3 = 2 then 1 else 0
        let j : Fin 3 := if (k.1 - 11) % 3 = 0 then 1 else 2
        lambda a * upsilonProd2 i j := by rfl

private lemma pair_lt_of_mod3 (m : ℕ) :
    (if m % 3 = 2 then (1 : Fin 3) else 0) < (if m % 3 = 0 then (1 : Fin 3) else 2) := by
  have hm : m % 3 < 3 := Nat.mod_lt m (by decide)
  interval_cases m % 3 <;> decide

/-- Every `degreeThreeBlock k` is Hermitian. -/
theorem isHermitian_degreeThreeBlock (k : Fin 20) : (degreeThreeBlock k).IsHermitian := by
  rw [degreeThreeBlock_def]
  by_cases h0 : k.1 = 0
  · simp [h0, isHermitian_upsilon123]
  · by_cases h10 : k.1 < 10
    · simp only [h0, h10, ↓reduceIte, ↓reduceDIte]
      exact isHermitian_upsilon_mul_lambdaProd2 _ (pair_lt_of_mod3 _).ne
    · by_cases h10' : k.1 = 10
      · simp [h10', isHermitian_lambda123]
      · simp only [h0, h10, h10', ↓reduceIte, ↓reduceDIte]
        exact isHermitian_lambda_mul_upsilonProd2 _ (pair_lt_of_mod3 _).ne

private def degreeThreeSubset (k : Fin 20) : Finset (Fin 6) :=
  if k.1 = 0 then
    {0, 2, 4}
  else if h10 : k.1 < 10 then
    let i : Fin 3 := ⟨(k.1 - 1) / 3, by omega⟩
    let a : Fin 3 := if (k.1 - 1) % 3 = 2 then 1 else 0
    let b : Fin 3 := if (k.1 - 1) % 3 = 0 then 1 else 2
    {uIdx i, lIdx a, lIdx b}
  else if k.1 = 10 then
    {1, 3, 5}
  else
    let a : Fin 3 := ⟨(k.1 - 11) / 3, by omega⟩
    let i : Fin 3 := if (k.1 - 11) % 3 = 2 then 1 else 0
    let j : Fin 3 := if (k.1 - 11) % 3 = 0 then 1 else 2
    {lIdx a, uIdx i, uIdx j}

private lemma degreeThreeSubset_injective : Function.Injective degreeThreeSubset := by
  intro x y h
  revert x y
  decide

private lemma degreeThreeBlock_eq_sign_smul (k : Fin 20) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      degreeThreeBlock k = (ε : ℂ) • genBasisMat (degreeThreeSubset k) := by
  rw [degreeThreeBlock_def]
  unfold degreeThreeSubset
  by_cases h0 : k.1 = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨1, Or.inl rfl, by simp [upsilon123_eq_genBasisMat]⟩
  · by_cases h10 : k.1 < 10
    · simp only [h0, h10, ↓reduceIte, ↓reduceDIte]
      exact upsilon_mul_lambdaProd2_eq_genBasisMat _ (pair_lt_of_mod3 _)
    · by_cases h10' : k.1 = 10
      · simp only [h10', ↓reduceIte]
        exact ⟨1, Or.inl rfl, by simp [lambda123_eq_genBasisMat]⟩
      · simp only [h0, h10, h10', ↓reduceIte, ↓reduceDIte]
        exact lambda_mul_upsilonProd2_eq_genBasisMat _ (pair_lt_of_mod3 _)

/-- The `20` Hermitian degree-3 blocks of `eq. (tb)` are `ℝ`-linearly independent. -/
theorem linearIndependent_degreeThreeBlocks : LinearIndependent ℝ degreeThreeBlock := by
  choose ε hε hblock using degreeThreeBlock_eq_sign_smul
  have hne : ∀ k : Fin 20, ε k ≠ 0 := fun k ↦ by
    rcases hε k with h | h <;> simp [h]
  let u : Fin 20 → ℝˣ := fun k ↦ Units.mk0 (ε k) (hne k)
  have hli : LinearIndependent ℝ (fun k : Fin 20 ↦ u k • genBasisMat (degreeThreeSubset k)) :=
    (linearIndependent_genBasisMat.comp degreeThreeSubset degreeThreeSubset_injective).units_smul u
  have hfun : (fun k : Fin 20 ↦ u k • genBasisMat (degreeThreeSubset k)) = degreeThreeBlock := by
    funext k
    rw [hblock k, Units.smul_def, Units.val_mk0]
    rfl
  exact hfun ▸ hli

/-- The `20` Hermitian degree-3 blocks of `eq. (tb)` are `ℂ`-linearly independent. -/
theorem linearIndependent_complex_degreeThreeBlocks : LinearIndependent ℂ degreeThreeBlock := by
  choose ε hε hblock using degreeThreeBlock_eq_sign_smul
  have hne : ∀ k : Fin 20, ((ε k : ℝ) : ℂ) ≠ 0 := fun k ↦ by
    rcases hε k with h | h <;> simp [h]
  let u : Fin 20 → ℂˣ := fun k ↦ Units.mk0 ((ε k : ℝ) : ℂ) (hne k)
  have hli : LinearIndependent ℂ (fun k : Fin 20 ↦ u k • genBasisMat (degreeThreeSubset k)) :=
    (linearIndependent_complex_genBasisMat.comp
      degreeThreeSubset degreeThreeSubset_injective).units_smul u
  have hfun : (fun k : Fin 20 ↦ u k • genBasisMat (degreeThreeSubset k)) = degreeThreeBlock := by
    funext k
    rw [hblock k, Units.smul_def, Units.val_mk0]
  exact hfun ▸ hli

/-- If `H` anticommutes with `Γ₇`, then `Γ₇ *ᵥ v` is a `-μ`-eigenvector for every
`μ`-eigenvector `v` of `H`. -/
theorem mulVec_gamma7_of_mulVec_eq_smul {H : Matrix SpinorIdx SpinorIdx ℂ}
    (hanti : gamma7 * H = -(H * gamma7)) {v : SpinorVec} {μ : ℂ} (hv : H *ᵥ v = μ • v) :
    H *ᵥ (gamma7 *ᵥ v) = (-μ) • (gamma7 *ᵥ v) := by
  calc H *ᵥ (gamma7 *ᵥ v)
      = (H * gamma7) *ᵥ v := by rw [mulVec_mulVec]
    _ = (-(gamma7 * H)) *ᵥ v := by rw [hanti, neg_neg]
    _ = -(gamma7 *ᵥ (H *ᵥ v)) := by rw [neg_mulVec, mulVec_mulVec]
    _ = -(gamma7 *ᵥ (μ • v)) := by rw [hv]
    _ = (-μ) • (gamma7 *ᵥ v) := by rw [mulVec_smul, neg_smul]

/-- Every Hermitian matrix `H` anticommuting with `Γ₇` has zero eigenvalue sum. -/
theorem sum_eigenvalues_eq_zero_of_gamma7_anticomm {H : Matrix SpinorIdx SpinorIdx ℂ}
    (hH : H.IsHermitian) (hanti : gamma7 * H = -(H * gamma7)) :
    ∑ k : SpinorIdx, hH.eigenvalues k = 0 := by
  have htr : H.trace = 0 := trace_eq_zero_of_gamma7_anticomm hanti
  rw [hH.trace_eq_sum_eigenvalues] at htr
  have hsum : ((∑ k : SpinorIdx, hH.eigenvalues k : ℝ) : ℂ) = 0 := by
    simpa [Complex.ofReal_sum] using htr
  exact Complex.ofReal_eq_zero.mp hsum

private lemma pauliMat_one_mul_three : pauliMat 1 * pauliMat 3 = (-I) • pauliMat 2 := by
  have h := eq_neg_of_add_eq_zero_left
    (pauliMat_anticomm_fin4 (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
      (by decide : (1 : Fin 4) ≠ 3))
  rw [h, pauliMat_three_mul_one, neg_smul]

private lemma pauliMat_three_mul_two : pauliMat 3 * pauliMat 2 = (-I) • pauliMat 1 := by
  have h := eq_neg_of_add_eq_zero_right
    (pauliMat_anticomm_fin4 (by decide : (2 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
      (by decide : (2 : Fin 4) ≠ 3))
  rw [h, pauliMat_two_mul_three, neg_smul]

private lemma pauliMat_three_mulVec_std0 :
    pauliMat 3 *ᵥ (![1, 0] : Fin 2 → ℂ) = ![1, 0] := by
  ext i; fin_cases i <;> simp [pauliMat_three_eq, mulVec, dotProduct]

private lemma pauliMat_three_mulVec_std1 :
    pauliMat 3 *ᵥ (![0, 1] : Fin 2 → ℂ) = -![0, 1] := by
  ext i; fin_cases i <;> simp [pauliMat_three_eq, mulVec, dotProduct]

private lemma pauliMat_one_mulVec_stdAdd :
    pauliMat 1 *ᵥ (![1, 1] : Fin 2 → ℂ) = ![1, 1] := by
  ext i; fin_cases i <;> simp [pauliMat_one_eq, mulVec, dotProduct]

private lemma pauliMat_one_mulVec_stdSub :
    pauliMat 1 *ᵥ (![1, -1] : Fin 2 → ℂ) = -(![1, -1]) := by
  ext i; fin_cases i <;> simp [pauliMat_one_eq, mulVec, dotProduct]

private lemma upsilon0_mul_lambdaProd2_01_eq_pauli :
    upsilon 0 * lambdaProd2 0 1 =
      -((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliMat 1 ⊗ₖ pauliMat 3)) := by
  have hl01 : lambda 0 * lambda 1 =
      (-I) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 2)) := by
    rw [lambda_zero, lambda_one, gamma_one, gamma_three, smallGamma_one, smallGamma_three]
    simp only [← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_two_mul_one,
      smul_kronecker, kronecker_smul]
  have hlp : lambdaProd2 0 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 2) := by
    rw [lambdaProd2_def, hl01, smul_smul,
      show (I : ℂ) * (-I) = 1 by calc (I : ℂ) * (-I) = -(I * I) := by ring
        _ = 1 := by rw [I_mul_I]; ring, one_smul]
  rw [hlp, upsilon_zero, gamma_zero, smallGamma_zero, pauliMat_zero, ← mul_kronecker_mul,
    ← mul_kronecker_mul, one_mul, pauliMat_two_mul_three, pauliMat_one_mul_two]
  simp only [smul_kronecker, kronecker_smul, smul_smul, I_mul_I, neg_one_smul, kronecker_neg''']

private lemma upsilon2_mul_lambdaProd2_12_eq_pauli :
    upsilon 2 * lambdaProd2 1 2 =
      -(pauliMat 3 ⊗ₖ (pauliMat 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hl12 : lambda 1 * lambda 2 =
      I • (pauliMat 1 ⊗ₖ (pauliMat 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [lambda_one, lambda_two, gamma_three, gamma_five, smallGamma_three, smallGamma_four]
    simp only [kronecker_neg''', mul_neg, ← mul_kronecker_mul, pauliMat_zero, one_mul, mul_one,
      pauliMat_one_mul_three]
    simp only [smul_kronecker, kronecker_smul, ← neg_smul, neg_neg]
  have hlp : lambdaProd2 1 2 =
      -(pauliMat 1 ⊗ₖ (pauliMat 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [lambdaProd2_def, hl12, smul_smul, I_mul_I, neg_one_smul]
  rw [hlp, upsilon_two, gamma_four, smallGamma_four, kronecker_neg''', neg_mul_neg,
    ← mul_kronecker_mul, ← mul_kronecker_mul, pauliMat_two_mul_one, pauliMat_three_mul_two,
    pauliMat_zero, mul_one]
  simp only [smul_kronecker, kronecker_smul, smul_smul]
  rw [show (-I : ℂ) * (-I) = -1 by calc (-I : ℂ) * (-I) = I * I := by ring
    _ = -1 := I_mul_I, neg_one_smul]

/-- Turning on the degree-3 couplings `F_{ABC}` lifts the 4-fold degeneracy into `8` distinct
simple eigenvalues `±1, ±3, ±5, ±7`. -/
theorem exists_chiralHam26_eight_distinct_eigenvalues :
    ∃ (f g : Fin 3 → ℝ) (f' g' : Fin 3 → Fin 3 → Fin 3 → ℝ) (f123 g123 : ℝ)
      (v : Fin 8 → SpinorVec) (E : Fin 8 → ℝ),
      (∀ i, v i ≠ 0) ∧ Function.Injective E ∧
      ∀ i, chiralHam26 f g f' g' f123 g123 *ᵥ v i = (E i : ℂ) • v i := by
  let f : Fin 3 → ℝ := 0
  let g : Fin 3 → ℝ := ![0, 4, 0]
  let f' : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i a b ↦
    if i = 0 ∧ a = 0 ∧ b = 1 then 2 else if i = 2 ∧ a = 1 ∧ b = 2 then -1 else 0
  let g' : Fin 3 → Fin 3 → Fin 3 → ℝ := 0
  let b0 : Fin 8 → Bool := fun i ↦ decide (i.1 / 4 = 1)
  let b1 : Fin 8 → Bool := fun i ↦ decide ((i.1 / 2) % 2 = 1)
  let b2 : Fin 8 → Bool := fun i ↦ decide (i.1 % 2 = 1)
  let ePm : Bool → (Fin 2 → ℂ) := fun b ↦ if b then ![1, 0] else ![0, 1]
  let eX : Bool → (Fin 2 → ℂ) := fun b ↦ if b then ![1, 1] else ![1, -1]
  let v : Fin 8 → SpinorVec := fun i ↦ tensorSpinor (ePm (b0 i)) (eX (b1 i)) (ePm (b2 i))
  let EInt : Fin 8 → ℤ := fun i ↦
    (if b1 i then 1 else -1) *
      (4 - 2 * (if b2 i then 1 else -1) + (if b0 i then 1 else -1))
  let E : Fin 8 → ℝ := fun i ↦ (EInt i : ℝ)
  refine ⟨f, g, f', g', 0, 0, v, E, ?_, ?_, ?_⟩
  · intro i hv
    have hidx : v i (if b0 i then 0 else 1, 0, if b2 i then 0 else 1) = 1 := by
      simp only [v, tensorSpinor_apply]
      cases b0 i <;> cases b1 i <;> cases b2 i <;> simp [ePm, eX]
    rw [hv] at hidx
    simp at hidx
  · have hInt : Function.Injective EInt := by decide
    exact Int.cast_injective.comp hInt
  · intro i
    have hH : chiralHam26 f g f' g' 0 0 =
        (4 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliMat 1 ⊗ₖ 1)) -
        (2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauliMat 1 ⊗ₖ pauliMat 3)) +
        (pauliMat 3 ⊗ₖ (pauliMat 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      rw [chiralHam26_def]
      simp only [f, g, f', g', Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
        add_zero, zero_add, ite_self, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.lt_def, Fin.ext_iff, Fin.val_zero,
        Fin.val_one, Fin.val_two]
      norm_num
      rw [upsilon0_mul_lambdaProd2_01_eq_pauli, upsilon2_mul_lambdaProd2_12_eq_pauli, lambda_one,
        gamma_three, smallGamma_three, pauliMat_zero]
      simp only [smul_neg]
      abel
    have he3_0 : pauliMat 3 *ᵥ ePm (b0 i) = boolSign (b0 i) • ePm (b0 i) := by
      cases b0 i <;> simp [ePm, pauliMat_three_mulVec_std0, pauliMat_three_mulVec_std1]
    have he3_2 : pauliMat 3 *ᵥ ePm (b2 i) = boolSign (b2 i) • ePm (b2 i) := by
      cases b2 i <;> simp [ePm, pauliMat_three_mulVec_std0, pauliMat_three_mulVec_std1]
    have he1_1 : pauliMat 1 *ᵥ eX (b1 i) = boolSign (b1 i) • eX (b1 i) := by
      cases b1 i <;> simp [eX, pauliMat_one_mulVec_stdAdd, pauliMat_one_mulVec_stdSub]
    have hs1 : ∀ (c : ℂ) (a b c' : Fin 2 → ℂ),
        tensorSpinor a (c • b) c' = c • tensorSpinor a b c' := by
      intro c a b c'; ext ⟨x, y, z⟩; simp [tensorSpinor_apply]; ring
    have hs0 : ∀ (c : ℂ) (a b c' : Fin 2 → ℂ),
        tensorSpinor (c • a) b c' = c • tensorSpinor a b c' := by
      intro c a b c'; ext ⟨x, y, z⟩; simp [tensorSpinor_apply]; ring
    have hs2 : ∀ (c : ℂ) (a b c' : Fin 2 → ℂ),
        tensorSpinor a b (c • c') = c • tensorSpinor a b c' := by
      intro c a b c'; ext ⟨x, y, z⟩; simp [tensorSpinor_apply]; ring
    rw [hH, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec]
    dsimp [v]
    rw [mulVec_kronecker_tensorSpinor, mulVec_kronecker_tensorSpinor,
      mulVec_kronecker_tensorSpinor]
    rw [one_mulVec, one_mulVec, he3_0, he1_1, he3_2]
    rw [hs1, hs1, hs2, hs1, hs0]
    simp only [smul_smul, ← add_smul, ← sub_smul]
    congr 1
    dsimp [E, EInt]
    cases b0 i <;> cases b1 i <;> cases b2 i <;> simp <;> norm_num

end ChiralHamiltonians

end Papers.arxiv_2211_02362

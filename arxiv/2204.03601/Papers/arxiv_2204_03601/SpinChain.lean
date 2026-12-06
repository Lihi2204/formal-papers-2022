module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v1),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2204_03601.PauliAndMajorana

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spin-1/2 Chain Defect Hamiltonians and Symmetries

This module formalizes the lattice spin-1/2 Hamiltonians and exact unitary symmetries of Section 2
(`sec:defects`) of Rogerson, Pollmann, and Roy, *Entanglement entropy and negativity in the Ising
model with defects* (`arXiv:2204.03601v1`).

## Main declarations

- Single-site spin-1/2 operators and Pauli algebra on `Fin L → Fin 2`:
  `Papers.arxiv_2204_03601.siteOp`, `Papers.arxiv_2204_03601.sigmaX`,
  `Papers.arxiv_2204_03601.sigmaY`, `Papers.arxiv_2204_03601.sigmaZ`, `_def` expansions,
  `siteOp_one`, `siteOp_mul`, `siteOp_conjTranspose`, `commute_siteOp_of_ne`, Hermiticity,
  involution, and same-site Pauli product and anticommutation identities.
- Open transverse-field Ising and defect Hamiltonians:
  `Papers.arxiv_2204_03601.tfimOpen`, `Papers.arxiv_2204_03601.energyDefectHamiltonian`,
  `Papers.arxiv_2204_03601.dualityDefectHamiltonian`, `isHermitian_energyDefectHamiltonian`,
  `isHermitian_dualityDefectHamiltonian`, and `energyDefectHamiltonian_one` ($b_\epsilon = 1$).
- Global $\mathbb{Z}_2$ spin-flip parity symmetry:
  `Papers.arxiv_2204_03601.parityOp`, `parityOp_isHermitian`, `parityOp_mul_self`,
  `parityOp_mem_unitaryGroup`, `parityOp_commute_energyDefectHamiltonian`, and
  `parityOp_commute_dualityDefectHamiltonian`.
- Half-chain spin-flip unitary removing the antiferromagnetic energy defect:
  `Papers.arxiv_2204_03601.halfChainSpinFlip`, `halfChainSpinFlip_conj_sigmaZ`,
  `halfChainSpinFlip_conj_sigmaX`, `halfChainSpinFlip_conj_energyDefectHamiltonian`,
  `halfChainSpinFlip_conj_energyDefectHamiltonian_one`,
  `gibbsFreeEnergy_energyDefectHamiltonian_neg`, and
  `vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_neg`.

## Source correspondence

- Section 2, Eq. (2.1): `energyDefectHamiltonian`, `isHermitian_energyDefectHamiltonian`,
  `energyDefectHamiltonian_one`.
- Section 2, discussion following Eq. (2.3): `halfChainSpinFlip`,
  `halfChainSpinFlip_conj_energyDefectHamiltonian`,
  `halfChainSpinFlip_conj_energyDefectHamiltonian_one`,
  `gibbsFreeEnergy_energyDefectHamiltonian_neg`, and
  `vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_neg`.
- Section 2, Eq. (2.4): `dualityDefectHamiltonian`, `isHermitian_dualityDefectHamiltonian`,
  `parityOp`, `parityOp_commute_energyDefectHamiltonian`, and
  `parityOp_commute_dualityDefectHamiltonian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2204_03601

/-! ### Section 1: Single-Site Spin-1/2 Operators and Pauli Algebra -/

section SingleSiteOperators

private lemma pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def]
private lemma pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_def]
private lemma pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]
private lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX_def, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY_def, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def, Matrix.mul_apply]
private lemma pauliX_mul_pauliY :
    pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliY_mul_pauliX :
    pauliY * pauliX =
      -(Complex.I • pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliY_mul_pauliZ :
    pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply]
private lemma pauliZ_mul_pauliY :
    pauliZ * pauliY =
      -(Complex.I • pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply]
private lemma pauliZ_mul_pauliX :
    pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]
private lemma pauliX_mul_pauliZ :
    pauliX * pauliZ =
      -(Complex.I • pauliY) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def,
    pauliY_def, pauliZ_def, Matrix.mul_apply]
private lemma pauliZ_conj_pauliX :
    pauliZ * pauliX * pauliZ =
      -pauliX := by
  rw [pauliZ_mul_pauliX, Matrix.smul_mul, pauliY_mul_pauliZ, smul_smul, Complex.I_mul_I,
    neg_one_smul]
private lemma pauliZ_conj_pauliY :
    pauliZ * pauliY * pauliZ =
      -pauliY := by
  rw [pauliZ_mul_pauliY, neg_mul, Matrix.smul_mul, pauliX_mul_pauliZ, smul_neg, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_neg]
private lemma pauliZ_conj_pauliZ :
    pauliZ * pauliZ * pauliZ =
      pauliZ := by rw [pauliZ_sq, one_mul]

/-- Single-site operator inserting a $2 \times 2$ matrix `M` at site `i : Fin L` and the identity
on all other sites of `Fin L → Fin 2`. -/
def siteOp (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  tensorSite (Function.update (fun _ ↦ 1) i M)

/-- Definitional expansion of `siteOp`. -/
lemma siteOp_def (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i M = tensorSite (Function.update (fun _ ↦ 1) i M) := by rfl

/-- Entry formula for `siteOp`. -/
lemma siteOp_apply (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin L → Fin 2) :
    siteOp L i M a b =
      ∏ r : Fin L, Function.update (fun _ : Fin L ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M r
        (a r) (b r) :=
  tensorSite_apply _ a b

private lemma siteOp_apply_split (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin L → Fin 2) :
    siteOp L i M a b =
      M (a i) (b i) *
        ∏ r ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a r) (b r) := by
  rw [siteOp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun r hr ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]

/-- Inserting the $2 \times 2$ identity at site `i` yields the chain identity matrix. -/
@[simp, grind =] lemma siteOp_one (L : ℕ) (i : Fin L) : siteOp L i 1 = 1 := by
  rw [siteOp_def, Function.update_eq_self_iff.mpr rfl, tensorSite_one]

/-- Single-site operators at the same site multiply via their $2 \times 2$ factors. -/
@[simp, grind =] lemma siteOp_mul (L : ℕ) (i : Fin L) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i M * siteOp L i N = siteOp L i (M * N) := by
  rw [siteOp_def, siteOp_def, siteOp_def, tensorSite_mul]
  congr 1; ext r; by_cases hr : r = i <;> simp [hr]

/-- Conjugate transpose of a single-site operator acts on the local $2 \times 2$ factor. -/
@[simp, grind =] lemma siteOp_conjTranspose (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp L i M)ᴴ = siteOp L i Mᴴ := by
  rw [siteOp_def, siteOp_def, tensorSite_conjTranspose]
  congr 1; ext r a b
  by_cases hr : r = i
  · subst hr; simp
  · fin_cases a <;> fin_cases b <;> simp [hr, Matrix.conjTranspose_apply]

/-- Zero $2 \times 2$ matrix at site `i` gives the zero chain operator. -/
@[simp] lemma siteOp_zero (L : ℕ) (i : Fin L) : siteOp L i 0 = 0 := by
  ext a b; simp [siteOp_apply_split]

/-- Negation commutes with `siteOp`. -/
@[simp] lemma siteOp_neg (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i (-M) = -siteOp L i M := by ext a b; simp [siteOp_apply_split]

/-- Addition commutes with `siteOp`. -/
@[simp] lemma siteOp_add (L : ℕ) (i : Fin L) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i (M + N) = siteOp L i M + siteOp L i N := by
  ext a b; simp [siteOp_apply_split, add_mul]

/-- Subtraction commutes with `siteOp`. -/
@[simp] lemma siteOp_sub (L : ℕ) (i : Fin L) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i (M - N) = siteOp L i M - siteOp L i N := by
  ext a b; simp [siteOp_apply_split, sub_mul]

/-- Scalar multiplication commutes with `siteOp`. -/
@[simp] lemma siteOp_smul (L : ℕ) (i : Fin L) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i (c • M) = c • siteOp L i M := by ext a b; simp [siteOp_apply_split, mul_assoc]

/-- Natural powers commute with `siteOp`. -/
lemma siteOp_pow (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    siteOp L i M ^ k = siteOp L i (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, siteOp_mul]

/-- Matrix exponential commutes with `siteOp`. -/
lemma exp_siteOp (L : ℕ) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (siteOp L i M) = siteOp L i (NormedSpace.exp M) := by
  ext a b
  set p : ℂ := ∏ r ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a r) (b r)
  have h1 := (Matrix.exp_series_hasSum_exp_apply M (a i) (b i)).mul_right p
  have h2 := Matrix.exp_series_hasSum_exp_apply (siteOp L i M) a b
  have hterm : ∀ k : ℕ, ((k.factorial⁻¹ : ℚ) • (M ^ k) (a i) (b i)) * p =
      (k.factorial⁻¹ : ℚ) • (siteOp L i M ^ k) a b := fun k ↦ by
    rw [siteOp_pow, siteOp_apply_split]; exact Algebra.smul_mul_assoc _ _ _
  rw [siteOp_apply_split, ← h2.tsum_eq, ← h1.tsum_eq]
  exact tsum_congr fun k ↦ (hterm k).symm

/-- `siteOp L i M` is Hermitian whenever `M` is Hermitian. -/
lemma siteOp_isHermitian {L : ℕ} (i : Fin L) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) : (siteOp L i M).IsHermitian := by
  rw [Matrix.IsHermitian, siteOp_conjTranspose, hM.eq]

/-- `siteOp L i U` is unitary whenever `U` is a $2 \times 2$ unitary matrix. -/
lemma siteOp_mem_unitaryGroup {L : ℕ} (i : Fin L) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    siteOp L i U ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, siteOp_conjTranspose, siteOp_mul,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).mp hU, siteOp_one]

/-- Single-site operators on distinct sites commute. -/
lemma commute_siteOp_of_ne {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) : Commute (siteOp L i M) (siteOp L j N) := by
  rw [Commute, SemiconjBy, siteOp_def, siteOp_def, tensorSite_mul,
    tensorSite_mul]
  congr 1; ext r
  by_cases hri : r = i <;> by_cases hrj : r = j
  · exact False.elim (hij (hri.symm.trans hrj))
  · simp [hri, hij]
  · simp [hrj, hij.symm]
  · simp [hri, hrj]

/-- Multiplication order of single-site operators on distinct sites can be swapped. -/
lemma siteOp_mul_comm_of_ne {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp L i M * siteOp L j N = siteOp L j N * siteOp L i M :=
  (commute_siteOp_of_ne hij M N).eq

/-- Pauli-$X$ spin operator $\sigma_i^x$ on site `i` of an $L$-site spin-$1/2$ chain. -/
def sigmaX (L : ℕ) (i : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  siteOp L i pauliX
/-- Definitional expansion of `sigmaX`. -/
lemma sigmaX_def (L : ℕ) (i : Fin L) : sigmaX L i = siteOp L i pauliX := by rfl

/-- Pauli-$Y$ spin operator $\sigma_i^y$ on site `i` of an $L$-site spin-$1/2$ chain. -/
def sigmaY (L : ℕ) (i : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  siteOp L i pauliY
/-- Definitional expansion of `sigmaY`. -/
lemma sigmaY_def (L : ℕ) (i : Fin L) : sigmaY L i = siteOp L i pauliY := by rfl

/-- Pauli-$Z$ spin operator $\sigma_i^z$ on site `i` of an $L$-site spin-$1/2$ chain. -/
def sigmaZ (L : ℕ) (i : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  siteOp L i pauliZ
/-- Definitional expansion of `sigmaZ`. -/
lemma sigmaZ_def (L : ℕ) (i : Fin L) : sigmaZ L i = siteOp L i pauliZ := by rfl

/-- Each $\sigma_i^x$ is Hermitian. -/
lemma sigmaX_isHermitian (L : ℕ) (i : Fin L) : (sigmaX L i).IsHermitian :=
  siteOp_isHermitian i pauliX_herm
/-- Each $\sigma_i^y$ is Hermitian. -/
lemma sigmaY_isHermitian (L : ℕ) (i : Fin L) : (sigmaY L i).IsHermitian :=
  siteOp_isHermitian i pauliY_herm
/-- Each $\sigma_i^z$ is Hermitian. -/
lemma sigmaZ_isHermitian (L : ℕ) (i : Fin L) : (sigmaZ L i).IsHermitian :=
  siteOp_isHermitian i pauliZ_herm

/-- $\sigma_i^x \sigma_i^x = I$. -/
@[simp] lemma sigmaX_mul_self (L : ℕ) (i : Fin L) : sigmaX L i * sigmaX L i = 1 := by
  rw [sigmaX_def, siteOp_mul, pauliX_sq, siteOp_one]
/-- $\sigma_i^y \sigma_i^y = I$. -/
@[simp] lemma sigmaY_mul_self (L : ℕ) (i : Fin L) : sigmaY L i * sigmaY L i = 1 := by
  rw [sigmaY_def, siteOp_mul, pauliY_sq, siteOp_one]
/-- $\sigma_i^z \sigma_i^z = I$. -/
@[simp] lemma sigmaZ_mul_self (L : ℕ) (i : Fin L) : sigmaZ L i * sigmaZ L i = 1 := by
  rw [sigmaZ_def, siteOp_mul, pauliZ_sq, siteOp_one]

/-- Each $\sigma_i^x$ is unitary. -/
lemma sigmaX_mem_unitaryGroup (L : ℕ) (i : Fin L) :
    sigmaX L i ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (sigmaX_isHermitian L i).eq,
    sigmaX_mul_self]
/-- Each $\sigma_i^y$ is unitary. -/
lemma sigmaY_mem_unitaryGroup (L : ℕ) (i : Fin L) :
    sigmaY L i ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (sigmaY_isHermitian L i).eq,
    sigmaY_mul_self]
/-- Each $\sigma_i^z$ is unitary. -/
lemma sigmaZ_mem_unitaryGroup (L : ℕ) (i : Fin L) :
    sigmaZ L i ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (sigmaZ_isHermitian L i).eq,
    sigmaZ_mul_self]

/-- Same-site Pauli product $\sigma_i^x \sigma_i^y = i \sigma_i^z$. -/
lemma sigmaX_mul_sigmaY (L : ℕ) (i : Fin L) : sigmaX L i * sigmaY L i = Complex.I • sigmaZ L i := by
  rw [sigmaX_def, sigmaY_def, sigmaZ_def, siteOp_mul, pauliX_mul_pauliY, siteOp_smul]
/-- Same-site Pauli product $\sigma_i^y \sigma_i^x = -i \sigma_i^z$. -/
lemma sigmaY_mul_sigmaX (L : ℕ) (i : Fin L) :
    sigmaY L i * sigmaX L i = -(Complex.I • sigmaZ L i) := by
  rw [sigmaY_def, sigmaX_def, sigmaZ_def, siteOp_mul, pauliY_mul_pauliX, siteOp_neg, siteOp_smul]
/-- Same-site Pauli product $\sigma_i^y \sigma_i^z = i \sigma_i^x$. -/
lemma sigmaY_mul_sigmaZ (L : ℕ) (i : Fin L) : sigmaY L i * sigmaZ L i = Complex.I • sigmaX L i := by
  rw [sigmaY_def, sigmaZ_def, sigmaX_def, siteOp_mul, pauliY_mul_pauliZ, siteOp_smul]
/-- Same-site Pauli product $\sigma_i^z \sigma_i^y = -i \sigma_i^x$. -/
lemma sigmaZ_mul_sigmaY (L : ℕ) (i : Fin L) :
    sigmaZ L i * sigmaY L i = -(Complex.I • sigmaX L i) := by
  rw [sigmaZ_def, sigmaY_def, sigmaX_def, siteOp_mul, pauliZ_mul_pauliY, siteOp_neg, siteOp_smul]
/-- Same-site Pauli product $\sigma_i^z \sigma_i^x = i \sigma_i^y$. -/
lemma sigmaZ_mul_sigmaX (L : ℕ) (i : Fin L) : sigmaZ L i * sigmaX L i = Complex.I • sigmaY L i := by
  rw [sigmaZ_def, sigmaX_def, sigmaY_def, siteOp_mul, pauliZ_mul_pauliX, siteOp_smul]
/-- Same-site Pauli product $\sigma_i^x \sigma_i^z = -i \sigma_i^y$. -/
lemma sigmaX_mul_sigmaZ (L : ℕ) (i : Fin L) :
    sigmaX L i * sigmaZ L i = -(Complex.I • sigmaY L i) := by
  rw [sigmaX_def, sigmaZ_def, sigmaY_def, siteOp_mul, pauliX_mul_pauliZ, siteOp_neg, siteOp_smul]

/-- Same-site Pauli anticommutation $\sigma_i^x \sigma_i^y + \sigma_i^y \sigma_i^x = 0$. -/
lemma sigmaX_anticomm_sigmaY (L : ℕ) (i : Fin L) :
    sigmaX L i * sigmaY L i + sigmaY L i * sigmaX L i = 0 := by
  rw [sigmaX_mul_sigmaY, sigmaY_mul_sigmaX, add_neg_cancel]
/-- Same-site Pauli anticommutation $\sigma_i^y \sigma_i^z + \sigma_i^z \sigma_i^y = 0$. -/
lemma sigmaY_anticomm_sigmaZ (L : ℕ) (i : Fin L) :
    sigmaY L i * sigmaZ L i + sigmaZ L i * sigmaY L i = 0 := by
  rw [sigmaY_mul_sigmaZ, sigmaZ_mul_sigmaY, add_neg_cancel]
/-- Same-site Pauli anticommutation $\sigma_i^z \sigma_i^x + \sigma_i^x \sigma_i^z = 0$. -/
lemma sigmaZ_anticomm_sigmaX (L : ℕ) (i : Fin L) :
    sigmaZ L i * sigmaX L i + sigmaX L i * sigmaZ L i = 0 := by
  rw [sigmaZ_mul_sigmaX, sigmaX_mul_sigmaZ, add_neg_cancel]

/-- Distinct-site commutation of $\sigma_i^x$ and $\sigma_j^x$. -/
lemma commute_sigmaX_sigmaX {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Commute (sigmaX L i) (sigmaX L j) := commute_siteOp_of_ne hij _ _
/-- Distinct-site commutation of $\sigma_i^y$ and $\sigma_j^y$. -/
lemma commute_sigmaY_sigmaY {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Commute (sigmaY L i) (sigmaY L j) := commute_siteOp_of_ne hij _ _
/-- Distinct-site commutation of $\sigma_i^z$ and $\sigma_j^z$. -/
lemma commute_sigmaZ_sigmaZ {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Commute (sigmaZ L i) (sigmaZ L j) := commute_siteOp_of_ne hij _ _
/-- Distinct-site commutation of $\sigma_i^x$ and $\sigma_j^y$. -/
lemma commute_sigmaX_sigmaY {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Commute (sigmaX L i) (sigmaY L j) := commute_siteOp_of_ne hij _ _
/-- Distinct-site commutation of $\sigma_i^x$ and $\sigma_j^z$. -/
lemma commute_sigmaX_sigmaZ {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Commute (sigmaX L i) (sigmaZ L j) := commute_siteOp_of_ne hij _ _
/-- Distinct-site commutation of $\sigma_i^y$ and $\sigma_j^z$. -/
lemma commute_sigmaY_sigmaZ {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    Commute (sigmaY L i) (sigmaZ L j) := commute_siteOp_of_ne hij _ _

end SingleSiteOperators

/-! ### Section 2: Open-Chain TFIM and Defect Hamiltonians -/

section DefectHamiltonians

/-- Left endpoint $i$ in `Fin L` of bond $i : \mathrm{Fin}\,(L - 1)$. -/
abbrev bondLeft {L : ℕ} (i : Fin (L - 1)) : Fin L :=
  i.castSucc.cast (by have hi := i.isLt; omega)

/-- Right endpoint $i + 1$ in `Fin L` of bond $i : \mathrm{Fin}\,(L - 1)$. -/
abbrev bondRight {L : ℕ} (i : Fin (L - 1)) : Fin L :=
  i.succ.cast (by have hi := i.isLt; omega)

/-- Homogeneous open-chain transverse-field Ising Hamiltonian
$H = -\sum_{i=1}^{N-1} \sigma_i^x \sigma_{i+1}^x - \sum_{i=1}^N \sigma_i^z$
on $N$ spin-$1/2$ sites. -/
def tfimOpen (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  - (∑ i : Fin (N - 1), sigmaX N (bondLeft i) * sigmaX N (bondRight i)) -
    (∑ i : Fin N, sigmaZ N i)

/-- Definitional expansion of `tfimOpen`. -/
lemma tfimOpen_def (N : ℕ) :
    tfimOpen N =
      - (∑ i : Fin (N - 1), sigmaX N (bondLeft i) * sigmaX N (bondRight i)) -
        (∑ i : Fin N, sigmaZ N i) := by rfl

/-- Open-chain transverse-field Ising Hamiltonian with an energy defect of strength $b$ on bond
$j$:
$H_\epsilon = -\sum_{i \neq j} \sigma_i^x \sigma_{i+1}^x - \sum_{i=1}^L \sigma_i^z -
b \sigma_j^x \sigma_{j+1}^x$. -/
def energyDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
    (∑ i : Fin L, sigmaZ L i) -
    b • (sigmaX L (bondLeft j) * sigmaX L (bondRight j))

/-- Definitional expansion of `energyDefectHamiltonian`. -/
lemma energyDefectHamiltonian_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    energyDefectHamiltonian L j b =
      - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
        (∑ i : Fin L, sigmaZ L i) -
        b • (sigmaX L (bondLeft j) * sigmaX L (bondRight j)) := by rfl

/-- Open-chain transverse-field Ising Hamiltonian with a duality defect of strength $b$ on bond
$j$ and missing transverse field on site $j + 1$:
$H_\sigma = -\sum_{i \neq j} \sigma_i^x \sigma_{i+1}^x - \sum_{i \neq j+1} \sigma_i^z -
b \sigma_j^x \sigma_{j+1}^y$. -/
def dualityDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
    (∑ i ∈ Finset.univ.erase (bondRight j), sigmaZ L i) -
    b • (sigmaX L (bondLeft j) * sigmaY L (bondRight j))

/-- Definitional expansion of `dualityDefectHamiltonian`. -/
lemma dualityDefectHamiltonian_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    dualityDefectHamiltonian L j b =
      - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
        (∑ i ∈ Finset.univ.erase (bondRight j), sigmaZ L i) -
        b • (sigmaX L (bondLeft j) * sigmaY L (bondRight j)) := by rfl

private lemma isHermitian_sum {ι α : Type*} (s : Finset ι) (f : ι → Matrix α α ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).eq

private lemma isHermitian_bondXX {L : ℕ} (i : Fin (L - 1)) :
    (sigmaX L (bondLeft i) * sigmaX L (bondRight i)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (sigmaX_isHermitian L _).eq,
    (sigmaX_isHermitian L _).eq, (commute_sigmaX_sigmaX (Fin.ne_of_val_ne (by simp))).eq]

private lemma isHermitian_bondXY {L : ℕ} (i : Fin (L - 1)) :
    (sigmaX L (bondLeft i) * sigmaY L (bondRight i)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (sigmaY_isHermitian L _).eq,
    (sigmaX_isHermitian L _).eq, (commute_sigmaX_sigmaY (Fin.ne_of_val_ne (by simp))).eq]

/-- The homogeneous open TFIM Hamiltonian is Hermitian. -/
lemma isHermitian_tfimOpen (N : ℕ) : (tfimOpen N).IsHermitian := by
  rw [tfimOpen_def]
  exact (isHermitian_sum _ _ fun i _ ↦ isHermitian_bondXX i).neg.sub
    (isHermitian_sum _ _ fun i _ ↦ sigmaZ_isHermitian N i)

/-- The energy defect Hamiltonian is Hermitian for every real defect strength $b$. -/
lemma isHermitian_energyDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (energyDefectHamiltonian L j b).IsHermitian := by
  rw [energyDefectHamiltonian_def]
  refine ((isHermitian_sum _ _ fun i _ ↦ isHermitian_bondXX i).neg.sub
    (isHermitian_sum _ _ fun i _ ↦ sigmaZ_isHermitian L i)).sub ?_
  simpa using (isHermitian_bondXX j).smul (IsSelfAdjoint.all b)

/-- The duality defect Hamiltonian is Hermitian for every real defect strength $b$. -/
lemma isHermitian_dualityDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (dualityDefectHamiltonian L j b).IsHermitian := by
  rw [dualityDefectHamiltonian_def]
  refine ((isHermitian_sum _ _ fun i _ ↦ isHermitian_bondXX i).neg.sub
    (isHermitian_sum _ _ fun i _ ↦ sigmaZ_isHermitian L i)).sub ?_
  simpa using (isHermitian_bondXY j).smul (IsSelfAdjoint.all b)

/-- At defect strength $b = 1$, the energy defect Hamiltonian reduces to the homogeneous open
transverse-field Ising chain. -/
theorem energyDefectHamiltonian_one (L : ℕ) (j : Fin (L - 1)) :
    energyDefectHamiltonian L j 1 = tfimOpen L := by
  rw [energyDefectHamiltonian_def, tfimOpen_def, one_smul]
  have hsum :
      (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) +
        sigmaX L (bondLeft j) * sigmaX L (bondRight j) =
      ∑ i : Fin (L - 1), sigmaX L (bondLeft i) * sigmaX L (bondRight i) := by
    rw [add_comm]
    exact Finset.add_sum_erase Finset.univ
      (fun i ↦ sigmaX L (bondLeft i) * sigmaX L (bondRight i)) (Finset.mem_univ j)
  rw [← hsum]
  ext a b
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply]
  ring

end DefectHamiltonians

/-! ### Section 3: Global $\mathbb{Z}_2$ Parity Symmetry -/

section ParitySymmetry

private lemma tensorSite_conj_siteOp {L : ℕ} (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ r, f r * (f r)ᴴ = 1) (i : Fin L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorSite f * siteOp L i M * (tensorSite f)ᴴ =
      siteOp L i (f i * M * (f i)ᴴ) := by
  rw [siteOp_def, siteOp_def, tensorSite_conjTranspose,
    tensorSite_mul, tensorSite_mul]
  congr 1; ext r
  by_cases hr : r = i
  · subst hr; simp
  · simp [hr, hf r]

/-- Global $\mathbb{Z}_2$ spin-flip parity operator $P = \bigotimes_{i=1}^L \sigma_i^z$. -/
def parityOp (L : ℕ) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  tensorSite (fun _ ↦ pauliZ)

/-- Definitional expansion of `parityOp`. -/
lemma parityOp_def (L : ℕ) :
    parityOp L = tensorSite (fun _ ↦ pauliZ) := by rfl

/-- The $\mathbb{Z}_2$ parity operator is Hermitian. -/
lemma parityOp_isHermitian (L : ℕ) : (parityOp L).IsHermitian := by
  rw [Matrix.IsHermitian, parityOp_def, tensorSite_conjTranspose]
  congr 1; funext _; exact pauliZ_herm.eq

/-- The $\mathbb{Z}_2$ parity operator squares to the identity: $P^2 = I$. -/
@[simp] lemma parityOp_mul_self (L : ℕ) : parityOp L * parityOp L = 1 := by
  rw [parityOp_def, tensorSite_mul]; simp [pauliZ_sq]

/-- The $\mathbb{Z}_2$ parity operator is unitary. -/
lemma parityOp_mem_unitaryGroup (L : ℕ) :
    parityOp L ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (parityOp_isHermitian L).eq,
    parityOp_mul_self]

/-- Conjugating $\sigma_i^z$ by `parityOp` leaves $\sigma_i^z$ invariant. -/
lemma parityOp_conj_sigmaZ (L : ℕ) (i : Fin L) :
    parityOp L * sigmaZ L i * (parityOp L)ᴴ = sigmaZ L i := by
  rw [parityOp_def, sigmaZ_def, tensorSite_conj_siteOp _ (fun _ ↦ by
    rw [pauliZ_herm.eq, pauliZ_sq]), pauliZ_herm.eq, pauliZ_conj_pauliZ]

/-- Conjugating $\sigma_i^x$ by `parityOp` negates $\sigma_i^x$. -/
lemma parityOp_conj_sigmaX (L : ℕ) (i : Fin L) :
    parityOp L * sigmaX L i * (parityOp L)ᴴ = -sigmaX L i := by
  rw [parityOp_def, sigmaX_def, tensorSite_conj_siteOp _ (fun _ ↦ by
    rw [pauliZ_herm.eq, pauliZ_sq]), pauliZ_herm.eq, pauliZ_conj_pauliX, siteOp_neg]

/-- Conjugating $\sigma_i^y$ by `parityOp` negates $\sigma_i^y$. -/
lemma parityOp_conj_sigmaY (L : ℕ) (i : Fin L) :
    parityOp L * sigmaY L i * (parityOp L)ᴴ = -sigmaY L i := by
  rw [parityOp_def, sigmaY_def, tensorSite_conj_siteOp _ (fun _ ↦ by
    rw [pauliZ_herm.eq, pauliZ_sq]), pauliZ_herm.eq, pauliZ_conj_pauliY, siteOp_neg]

/-- `parityOp L` commutes with every $\sigma_i^z$. -/
lemma parityOp_mul_sigmaZ (L : ℕ) (i : Fin L) :
    parityOp L * sigmaZ L i = sigmaZ L i * parityOp L := by
  simpa [(parityOp_isHermitian L).eq, Matrix.mul_assoc] using
    congrArg (· * parityOp L) (parityOp_conj_sigmaZ L i)

/-- `parityOp L` anticommutes with every $\sigma_i^x$. -/
lemma parityOp_mul_sigmaX (L : ℕ) (i : Fin L) :
    parityOp L * sigmaX L i = -(sigmaX L i * parityOp L) := by
  simpa [(parityOp_isHermitian L).eq, Matrix.mul_assoc] using
    congrArg (· * parityOp L) (parityOp_conj_sigmaX L i)

/-- `parityOp L` anticommutes with every $\sigma_i^y$. -/
lemma parityOp_mul_sigmaY (L : ℕ) (i : Fin L) :
    parityOp L * sigmaY L i = -(sigmaY L i * parityOp L) := by
  simpa [(parityOp_isHermitian L).eq, Matrix.mul_assoc] using
    congrArg (· * parityOp L) (parityOp_conj_sigmaY L i)

private lemma parityOp_commute_sigmaX_mul_sigmaX (L : ℕ) (i k : Fin L) :
    Commute (parityOp L) (sigmaX L i * sigmaX L k) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_assoc, parityOp_mul_sigmaX, Matrix.neg_mul,
    Matrix.mul_assoc, parityOp_mul_sigmaX, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma parityOp_commute_sigmaX_mul_sigmaY (L : ℕ) (i k : Fin L) :
    Commute (parityOp L) (sigmaX L i * sigmaY L k) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_assoc, parityOp_mul_sigmaX, Matrix.neg_mul,
    Matrix.mul_assoc, parityOp_mul_sigmaY, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- The $\mathbb{Z}_2$ parity operator commutes with the energy defect Hamiltonian for all $b \in
\mathbb{C}$. -/
theorem parityOp_commute_energyDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Commute (parityOp L) (energyDefectHamiltonian L j b) := by
  rw [energyDefectHamiltonian_def]
  refine ((Commute.sum_right _ _ _ fun i _ ↦
    parityOp_commute_sigmaX_mul_sigmaX L _ _).neg_right.sub_right
    (Commute.sum_right _ _ _ fun i _ ↦ parityOp_mul_sigmaZ L i)).sub_right ?_
  exact (parityOp_commute_sigmaX_mul_sigmaX L _ _).smul_right b

/-- The $\mathbb{Z}_2$ parity operator commutes with the duality defect Hamiltonian for all
$b \in \mathbb{C}$. -/
theorem parityOp_commute_dualityDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Commute (parityOp L) (dualityDefectHamiltonian L j b) := by
  rw [dualityDefectHamiltonian_def]
  refine ((Commute.sum_right _ _ _ fun i _ ↦
    parityOp_commute_sigmaX_mul_sigmaX L _ _).neg_right.sub_right
    (Commute.sum_right _ _ _ fun i _ ↦ parityOp_mul_sigmaZ L i)).sub_right ?_
  exact (parityOp_commute_sigmaX_mul_sigmaY L _ _).smul_right b

end ParitySymmetry

/-! ### Section 4: Half-Chain Spin-Flip Unitary Removing the Antiferromagnetic Energy Defect -/

section HalfChainSpinFlip

/-- Half-chain spin-flip unitary operator $\prod_{k > j} \sigma_k^z$ acting as $\sigma_k^z$ on all
sites strictly to the right of bond $j$ and as the identity on sites $k \le j$. -/
def halfChainSpinFlip (L : ℕ) (j : Fin (L - 1)) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  tensorSite (fun k : Fin L ↦ if j.1 < k.1 then pauliZ else 1)

/-- Definitional expansion of `halfChainSpinFlip`. -/
lemma halfChainSpinFlip_def (L : ℕ) (j : Fin (L - 1)) :
    halfChainSpinFlip L j =
      tensorSite
        (fun k : Fin L ↦ if j.1 < k.1 then pauliZ else 1) := by rfl

private lemma halfChainSpinFlip_factor_herm (j k : ℕ) :
    ((if j < k then pauliZ else 1) : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  split_ifs
  · exact pauliZ_herm
  · exact Matrix.isHermitian_one

private lemma halfChainSpinFlip_factor_mul_conj (j k : ℕ) :
    (if j < k then pauliZ else 1) *
      ((if j < k then pauliZ else 1) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
  rw [(halfChainSpinFlip_factor_herm j k).eq]; split_ifs
  · exact pauliZ_sq
  · exact one_mul 1

/-- The half-chain spin-flip operator is Hermitian. -/
lemma halfChainSpinFlip_isHermitian (L : ℕ) (j : Fin (L - 1)) :
    (halfChainSpinFlip L j).IsHermitian := by
  rw [Matrix.IsHermitian, halfChainSpinFlip_def, tensorSite_conjTranspose]
  congr 1; funext k; exact (halfChainSpinFlip_factor_herm j.1 k.1).eq

/-- The half-chain spin-flip operator is an involution: $U^2 = I$. -/
@[simp] lemma halfChainSpinFlip_mul_self (L : ℕ) (j : Fin (L - 1)) :
    halfChainSpinFlip L j * halfChainSpinFlip L j = 1 := by
  rw [halfChainSpinFlip_def, tensorSite_mul]
  have hsq :
      (fun k : Fin L ↦
        (if j.1 < k.1 then pauliZ else 1) *
          (if j.1 < k.1 then pauliZ else 1)) = fun _ ↦ 1 := by
    funext k; split_ifs
    · exact pauliZ_sq
    · exact one_mul 1
  rw [hsq, tensorSite_one]

/-- The half-chain spin-flip operator is unitary. -/
lemma halfChainSpinFlip_mem_unitaryGroup (L : ℕ) (j : Fin (L - 1)) :
    halfChainSpinFlip L j ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]

/-- Conjugating any $\sigma_k^z$ by `halfChainSpinFlip L j` leaves $\sigma_k^z$ unchanged. -/
lemma halfChainSpinFlip_conj_sigmaZ (L : ℕ) (j : Fin (L - 1)) (k : Fin L) :
    halfChainSpinFlip L j * sigmaZ L k * (halfChainSpinFlip L j)ᴴ = sigmaZ L k := by
  rw [halfChainSpinFlip_def, sigmaZ_def,
    tensorSite_conj_siteOp _ (fun r ↦ halfChainSpinFlip_factor_mul_conj j.1 r.1),
    (halfChainSpinFlip_factor_herm j.1 k.1).eq]
  split_ifs
  · rw [pauliZ_conj_pauliZ]
  · rw [one_mul, mul_one]

/-- Conjugating $\sigma_k^x$ by `halfChainSpinFlip L j` negates $\sigma_k^x$ for $k > j$ and
fixes $\sigma_k^x$ for $k \le j$. -/
lemma halfChainSpinFlip_conj_sigmaX (L : ℕ) (j : Fin (L - 1)) (k : Fin L) :
    halfChainSpinFlip L j * sigmaX L k * (halfChainSpinFlip L j)ᴴ =
      if j.1 < k.1 then -sigmaX L k else sigmaX L k := by
  rw [halfChainSpinFlip_def, sigmaX_def,
    tensorSite_conj_siteOp _ (fun r ↦ halfChainSpinFlip_factor_mul_conj j.1 r.1),
    (halfChainSpinFlip_factor_herm j.1 k.1).eq]
  split_ifs
  · rw [pauliZ_conj_pauliX, siteOp_neg]
  · rw [one_mul, mul_one]

/-- Conjugating $\sigma_k^x$ by `halfChainSpinFlip L j` fixes $\sigma_k^x$ when $k \le j$. -/
lemma halfChainSpinFlip_conj_sigmaX_of_le {L : ℕ} (j : Fin (L - 1)) {k : Fin L} (hk : k.1 ≤ j.1) :
    halfChainSpinFlip L j * sigmaX L k * (halfChainSpinFlip L j)ᴴ = sigmaX L k := by
  rw [halfChainSpinFlip_conj_sigmaX, ite_eq_right (Nat.not_lt.mpr hk)]

/-- Conjugating $\sigma_k^x$ by `halfChainSpinFlip L j` negates $\sigma_k^x$ when $j < k$. -/
lemma halfChainSpinFlip_conj_sigmaX_of_lt {L : ℕ} (j : Fin (L - 1)) {k : Fin L} (hk : j.1 < k.1) :
    halfChainSpinFlip L j * sigmaX L k * (halfChainSpinFlip L j)ᴴ = -sigmaX L k := by
  rw [halfChainSpinFlip_conj_sigmaX, ite_eq_left hk]

/-- Conjugation by a unitary matrix (`Uᴴ * U = 1`) distributes over matrix multiplication. -/
lemma unitary_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (A B : Matrix ι ι ℂ) :
    U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
  calc U * (A * B) * Uᴴ
      = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]

private lemma halfChainSpinFlip_conj_bondXX_of_ne {L : ℕ} (j i : Fin (L - 1)) (hij : i ≠ j) :
    halfChainSpinFlip L j * (sigmaX L (bondLeft i) * sigmaX L (bondRight i)) *
        (halfChainSpinFlip L j)ᴴ =
      sigmaX L (bondLeft i) * sigmaX L (bondRight i) := by
  have hU : (halfChainSpinFlip L j)ᴴ * halfChainSpinFlip L j = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  rw [unitary_conj_mul hU]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [halfChainSpinFlip_conj_sigmaX_of_le j (by simp; omega),
      halfChainSpinFlip_conj_sigmaX_of_le j (by simp; omega)]
  · rw [halfChainSpinFlip_conj_sigmaX_of_lt j (by simp; omega),
      halfChainSpinFlip_conj_sigmaX_of_lt j (by simp; omega), neg_mul_neg]

private lemma halfChainSpinFlip_conj_bondXX_self {L : ℕ} (j : Fin (L - 1)) :
    halfChainSpinFlip L j * (sigmaX L (bondLeft j) * sigmaX L (bondRight j)) *
        (halfChainSpinFlip L j)ᴴ =
      -(sigmaX L (bondLeft j) * sigmaX L (bondRight j)) := by
  have hU : (halfChainSpinFlip L j)ᴴ * halfChainSpinFlip L j = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  rw [unitary_conj_mul hU, halfChainSpinFlip_conj_sigmaX_of_le j (by simp),
    halfChainSpinFlip_conj_sigmaX_of_lt j (by simp), mul_neg]

/-- Conjugating `energyDefectHamiltonian L j b` by the half-chain spin-flip unitary negates the
defect coupling $b \mapsto -b$ for every $b \in \mathbb{C}$. -/
theorem halfChainSpinFlip_conj_energyDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    halfChainSpinFlip L j * energyDefectHamiltonian L j b * (halfChainSpinFlip L j)ᴴ =
      energyDefectHamiltonian L j (-b) := by
  rw [energyDefectHamiltonian_def, energyDefectHamiltonian_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  have hbond :
      (∑ i ∈ Finset.univ.erase j,
        halfChainSpinFlip L j * (sigmaX L (bondLeft i) * sigmaX L (bondRight i)) *
          (halfChainSpinFlip L j)ᴴ) =
      ∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i) :=
    Finset.sum_congr rfl fun i hi ↦
      halfChainSpinFlip_conj_bondXX_of_ne j i (Finset.mem_erase.mp hi).1
  have hfield :
      (∑ i : Fin L, halfChainSpinFlip L j * sigmaZ L i * (halfChainSpinFlip L j)ᴴ) =
        ∑ i : Fin L, sigmaZ L i :=
    Finset.sum_congr rfl fun i _ ↦ halfChainSpinFlip_conj_sigmaZ L j i
  rw [hbond, hfield, halfChainSpinFlip_conj_bondXX_self, smul_neg, neg_smul]

/-- Specialization at $b = 1$: the half-chain spin-flip unitary maps the homogeneous chain
($b = 1$) to the antiferromagnetic defect chain ($b = -1$). -/
theorem halfChainSpinFlip_conj_energyDefectHamiltonian_one (L : ℕ) (j : Fin (L - 1)) :
    halfChainSpinFlip L j * energyDefectHamiltonian L j 1 * (halfChainSpinFlip L j)ᴴ =
      energyDefectHamiltonian L j (-1) :=
  halfChainSpinFlip_conj_energyDefectHamiltonian L j 1

/-- Specialization at $b = -1$: the half-chain spin-flip unitary removes the antiferromagnetic
energy defect ($b = -1 \mapsto b = 1$). -/
theorem halfChainSpinFlip_conj_energyDefectHamiltonian_neg_one (L : ℕ) (j : Fin (L - 1)) :
    halfChainSpinFlip L j * energyDefectHamiltonian L j (-1) * (halfChainSpinFlip L j)ᴴ =
      energyDefectHamiltonian L j 1 := by
  simpa using halfChainSpinFlip_conj_energyDefectHamiltonian L j (-1)

private lemma exp_conj_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (X : Matrix ι ι ℂ) :
    NormedSpace.exp (U * X * Uᴴ) = U * NormedSpace.exp X * Uᴴ := by
  let u : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  simpa [u] using Matrix.exp_units_conj u X

/-- Unitary conjugation preserves the Gibbs free energy of any matrix Hamiltonian. -/
lemma gibbsFreeEnergy_conj_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (H : Matrix ι ι ℂ) (ε : ℝ) :
    Matrix.gibbsFreeEnergy (U * H * Uᴴ) ε = Matrix.gibbsFreeEnergy H ε := by
  rw [Matrix.gibbsFreeEnergy_def, Matrix.gibbsFreeEnergy_def]
  have harg : -(ε⁻¹ • (U * H * Uᴴ)) = U * (-(ε⁻¹ • H)) * Uᴴ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg]
  rw [harg, exp_conj_of_unitary hU1 hU2, Matrix.trace_conj_of_conjTranspose_mul_self hU2]

/-- Unitary conjugation transforms the Gibbs density matrix covariantly. -/
lemma gibbsDensity_conj_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (H : Matrix ι ι ℂ) (ε : ℝ) :
    Matrix.gibbsDensity (U * H * Uᴴ) ε = U * Matrix.gibbsDensity H ε * Uᴴ := by
  rw [Matrix.gibbsDensity_def, Matrix.gibbsDensity_def]
  have harg : -(ε⁻¹ • (U * H * Uᴴ)) = U * (-(ε⁻¹ • H)) * Uᴴ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg]
  rw [harg, exp_conj_of_unitary hU1 hU2, Matrix.trace_conj_of_conjTranspose_mul_self hU2,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The Gibbs free energy of the energy defect chain is invariant under $b \mapsto -b$. -/
theorem gibbsFreeEnergy_energyDefectHamiltonian_neg (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    Matrix.gibbsFreeEnergy (energyDefectHamiltonian L j (-b)) ε =
      Matrix.gibbsFreeEnergy (energyDefectHamiltonian L j b) ε := by
  have hU : halfChainSpinFlip L j * (halfChainSpinFlip L j)ᴴ = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  have hU' : (halfChainSpinFlip L j)ᴴ * halfChainSpinFlip L j = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  rw [← halfChainSpinFlip_conj_energyDefectHamiltonian L j b]
  exact gibbsFreeEnergy_conj_of_unitary hU hU' (energyDefectHamiltonian L j b) ε

/-- The von Neumann entropy of the Gibbs thermal state of the energy defect chain is invariant under
$b \mapsto -b$. -/
theorem vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_neg
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    (Matrix.gibbsDensity (energyDefectHamiltonian L j (-b)) ε).vonNeumannEntropy =
      (Matrix.gibbsDensity (energyDefectHamiltonian L j b) ε).vonNeumannEntropy := by
  have hU : halfChainSpinFlip L j * (halfChainSpinFlip L j)ᴴ = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  have hU' : (halfChainSpinFlip L j)ᴴ * halfChainSpinFlip L j = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  rw [← halfChainSpinFlip_conj_energyDefectHamiltonian L j b,
    gibbsDensity_conj_of_unitary hU hU' (energyDefectHamiltonian L j b) ε]
  exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hU' _

/-- At $b = -1$ and $b = 1$, the energy defect chain has the same Gibbs free energy as the
homogeneous open chain. -/
theorem gibbsFreeEnergy_energyDefectHamiltonian_neg_one (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    Matrix.gibbsFreeEnergy (energyDefectHamiltonian L j (-1)) ε =
      Matrix.gibbsFreeEnergy (tfimOpen L) ε := by
  rw [gibbsFreeEnergy_energyDefectHamiltonian_neg L j 1 ε, energyDefectHamiltonian_one]

/-- At $b = -1$ and $b = 1$, the Gibbs thermal state of the energy defect chain has the same von
Neumann entropy as the homogeneous open chain. -/
theorem vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_neg_one
    (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    (Matrix.gibbsDensity (energyDefectHamiltonian L j (-1)) ε).vonNeumannEntropy =
      (Matrix.gibbsDensity (tfimOpen L) ε).vonNeumannEntropy := by
  rw [vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_neg L j 1 ε,
    energyDefectHamiltonian_one]

end HalfChainSpinFlip

end Papers.arxiv_2204_03601

end

end

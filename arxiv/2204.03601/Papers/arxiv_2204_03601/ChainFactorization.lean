module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v3),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2204_03601.SpinChain

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Decoupled Chain Factorization and Local Spin-Rotation Equivalences

This module formalizes the decoupled open-chain factorization at vanishing energy-defect coupling
$b_\epsilon = 0$ and the Footnote 2 local $\pi/2$ $x$-rotation unitary equivalence between
duality-defect conventions in Section 2 (`sec:defects`) of Rogerson, Pollmann, and Roy,
*Entanglement entropy and negativity in the Ising model with defects* (`arXiv:2204.03601v3`).

## Main declarations

- Decoupled open-chain factorization at $b_\epsilon = 0$:
  `Papers.arxiv_2204_03601.siteSplitEquiv`, `Papers.arxiv_2204_03601.spinSplitEquiv`,
  `reindex_spinSplitEquiv_energyDefectHamiltonian_zero`,
  `reindex_spinSplitEquiv_gibbsDensity_zero`, `gibbsFreeEnergy_energyDefectHamiltonian_zero`, and
  `vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_zero`.
- Local $x$-rotation unitary relating duality defect conventions:
  `Papers.arxiv_2204_03601.xRot2`, `Papers.arxiv_2204_03601.xRotSite`,
  `Papers.arxiv_2204_03601.dualityDefectHamiltonianOA`,
  `xRotSite_conj_dualityDefectHamiltonian`, `isHermitian_dualityDefectHamiltonianOA`,
  `gibbsFreeEnergy_dualityDefectHamiltonianOA`, and
  `vonNeumannEntropy_gibbsDensity_dualityDefectHamiltonianOA`.

## Source correspondence

- Section 2, discussion following Eq. (2.1): `siteSplitEquiv`, `spinSplitEquiv`,
  `reindex_spinSplitEquiv_energyDefectHamiltonian_zero`,
  `reindex_spinSplitEquiv_gibbsDensity_zero`, `gibbsFreeEnergy_energyDefectHamiltonian_zero`, and
  `vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_zero`.
- Section 2, Footnote 2: `xRot2`, `xRotSite`, `dualityDefectHamiltonianOA`,
  `xRotSite_conj_dualityDefectHamiltonian`, `isHermitian_dualityDefectHamiltonianOA`,
  `gibbsFreeEnergy_dualityDefectHamiltonianOA`, and
  `vonNeumannEntropy_gibbsDensity_dualityDefectHamiltonianOA`.

## Formalization Notes

- **Footnote 2 local rotation axis**: In the spin basis of Eq. (2.4)
  ($-\sigma_i^x \sigma_{i+1}^x$ bonds and $-\sigma_i^z$ transverse field), conjugating site
  $j + 1$ by the $\pi/2$ $x$-rotation $U_x = \exp(-i\frac{\pi}{4}\sigma^x)$ (`xRotSite`) fixes
  $\sigma_{j+1}^x$ (leaving all bulk bonds $-\sigma_i^x \sigma_{i+1}^x$ for $i \neq j$ unchanged)
  and maps $\sigma_{j+1}^y \mapsto \sigma_{j+1}^z$, turning the defect bond
  $-b_\sigma \sigma_j^x \sigma_{j+1}^y$ into $-b_\sigma \sigma_j^x \sigma_{j+1}^z$
  (`dualityDefectHamiltonianOA`), which agrees with the Oshikawa–Affleck duality defect
  convention up to a global spin-axis convention.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2204_03601

/-! ### Section 5: Decoupled Chain Factorization at $b_\epsilon = 0$ -/

section DecoupledSplitting

/-- Canonical site partition splitting `Fin L` at bond `j : Fin (L - 1)` into the left subchain
`Fin (j.1 + 1)` and right subchain `Fin (L - (j.1 + 1))`. -/
def siteSplitEquiv (L : ℕ) (j : Fin (L - 1)) :
    Fin (j.1 + 1) ⊕ Fin (L - (j.1 + 1)) ≃ Fin L where
  toFun
    | Sum.inl k => ⟨k.1, by have hj := j.isLt; omega⟩
    | Sum.inr k => ⟨j.1 + 1 + k.1, by omega⟩
  invFun i :=
    if h : i.1 < j.1 + 1 then Sum.inl ⟨i.1, h⟩
    else Sum.inr ⟨i.1 - (j.1 + 1), by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp [k.isLt]
    · have hnot : ¬(j.1 + 1 + k.1 < j.1 + 1) := by omega
      simp [hnot]
  right_inv i := by
    by_cases h : i.1 < j.1 + 1
    · simp [h]
    · simp [h, Fin.ext_iff]; omega

/-- Definitional expansion of `siteSplitEquiv`. -/
lemma siteSplitEquiv_def (L : ℕ) (j : Fin (L - 1)) :
    siteSplitEquiv L j =
      { toFun := fun
          | Sum.inl k => ⟨k.1, by have hj := j.isLt; omega⟩
          | Sum.inr k => ⟨j.1 + 1 + k.1, by omega⟩
        invFun := fun i ↦
          if h : i.1 < j.1 + 1 then Sum.inl ⟨i.1, h⟩
          else Sum.inr ⟨i.1 - (j.1 + 1), by omega⟩
        left_inv := fun x ↦ by
          rcases x with k | k
          · simp [k.isLt]
          · have hnot : ¬(j.1 + 1 + k.1 < j.1 + 1) := by omega
            simp [hnot]
        right_inv := fun i ↦ by
          by_cases h : i.1 < j.1 + 1
          · simp [h]
          · simp [h, Fin.ext_iff]; omega } := by rfl

/-- Left inclusion formula for `siteSplitEquiv`. -/
lemma siteSplitEquiv_inl (L : ℕ) (j : Fin (L - 1)) (k : Fin (j.1 + 1)) :
    siteSplitEquiv L j (Sum.inl k) = ⟨k.1, by have hj := j.isLt; omega⟩ := by rfl

/-- Right inclusion formula for `siteSplitEquiv`. -/
lemma siteSplitEquiv_inr (L : ℕ) (j : Fin (L - 1)) (k : Fin (L - (j.1 + 1))) :
    siteSplitEquiv L j (Sum.inr k) = ⟨j.1 + 1 + k.1, by omega⟩ := by rfl

/-- Canonical configuration-space equivalence splitting `Fin L → Fin 2` across bond `j` into left
and right open-chain configuration spaces. -/
def spinSplitEquiv (L : ℕ) (j : Fin (L - 1)) :
    (Fin L → Fin 2) ≃ (Fin (j.1 + 1) → Fin 2) × (Fin (L - (j.1 + 1)) → Fin 2) where
  toFun σ :=
    (fun k ↦ σ (siteSplitEquiv L j (Sum.inl k)), fun k ↦ σ (siteSplitEquiv L j (Sum.inr k)))
  invFun p i := Sum.elim p.1 p.2 ((siteSplitEquiv L j).symm i)
  left_inv σ := by
    funext i; obtain ⟨k | k, hk⟩ := (siteSplitEquiv L j).surjective i <;> simp [← hk]
  right_inv p := by ext k <;> simp

/-- Definitional expansion of `spinSplitEquiv`. -/
lemma spinSplitEquiv_def (L : ℕ) (j : Fin (L - 1)) :
    spinSplitEquiv L j =
      { toFun := fun σ ↦
          (fun k ↦ σ (siteSplitEquiv L j (Sum.inl k)),
           fun k ↦ σ (siteSplitEquiv L j (Sum.inr k)))
        invFun := fun p i ↦ Sum.elim p.1 p.2 ((siteSplitEquiv L j).symm i)
        left_inv := fun σ ↦ by
          funext i; obtain ⟨k | k, hk⟩ := (siteSplitEquiv L j).surjective i <;> simp [← hk]
        right_inv := fun p ↦ by ext k <;> simp } := by rfl

/-- Forward action of `spinSplitEquiv`. -/
@[simp] lemma spinSplitEquiv_apply (L : ℕ) (j : Fin (L - 1)) (σ : Fin L → Fin 2) :
    spinSplitEquiv L j σ =
      (fun k ↦ σ (siteSplitEquiv L j (Sum.inl k)),
       fun k ↦ σ (siteSplitEquiv L j (Sum.inr k))) := by rfl

/-- Inverse action of `spinSplitEquiv`. -/
@[simp] lemma spinSplitEquiv_symm_apply (L : ℕ) (j : Fin (L - 1))
    (p : (Fin (j.1 + 1) → Fin 2) × (Fin (L - (j.1 + 1)) → Fin 2)) (i : Fin L) :
    (spinSplitEquiv L j).symm p i = Sum.elim p.1 p.2 ((siteSplitEquiv L j).symm i) := by rfl

private lemma reindex_spinSplitEquiv_siteOp_inl (L : ℕ) (j : Fin (L - 1))
    (rL : Fin (j.1 + 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j)
        (siteOp L (siteSplitEquiv L j (Sum.inl rL)) M) =
      siteOp (j.1 + 1) rL M ⊗ₖ (1 : Matrix (Fin (L - (j.1 + 1)) → Fin 2) _ ℂ) := by
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, siteOp_apply,
    ← Fintype.prod_equiv (siteSplitEquiv L j) _ _ fun _ ↦ rfl, Fintype.prod_sum_type,
    Matrix.kroneckerMap_apply]
  congr 1
  · rw [siteOp_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    by_cases hk : k = rL
    · subst hk; simp
    · have hne : siteSplitEquiv L j (Sum.inl k) ≠ siteSplitEquiv L j (Sum.inl rL) :=
        fun h ↦ hk (Sum.inl.inj ((siteSplitEquiv L j).injective h))
      rw [Function.update_of_ne hne, Function.update_of_ne hk]
  · rw [← tensorSite_one, tensorSite_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hne : siteSplitEquiv L j (Sum.inr k) ≠ siteSplitEquiv L j (Sum.inl rL) :=
      fun h ↦ by cases ((siteSplitEquiv L j).injective h)
    simp [hne]

private lemma reindex_spinSplitEquiv_siteOp_inr (L : ℕ) (j : Fin (L - 1))
    (rR : Fin (L - (j.1 + 1))) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j)
        (siteOp L (siteSplitEquiv L j (Sum.inr rR)) M) =
      (1 : Matrix (Fin (j.1 + 1) → Fin 2) _ ℂ) ⊗ₖ siteOp (L - (j.1 + 1)) rR M := by
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, siteOp_apply,
    ← Fintype.prod_equiv (siteSplitEquiv L j) _ _ fun _ ↦ rfl, Fintype.prod_sum_type,
    Matrix.kroneckerMap_apply]
  congr 1
  · rw [← tensorSite_one, tensorSite_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hne : siteSplitEquiv L j (Sum.inl k) ≠ siteSplitEquiv L j (Sum.inr rR) :=
      fun h ↦ by cases ((siteSplitEquiv L j).injective h)
    simp [hne]
  · rw [siteOp_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    by_cases hk : k = rR
    · subst hk; simp
    · have hne : siteSplitEquiv L j (Sum.inr k) ≠ siteSplitEquiv L j (Sum.inr rR) :=
        fun h ↦ hk (Sum.inr.inj ((siteSplitEquiv L j).injective h))
      rw [Function.update_of_ne hne, Function.update_of_ne hk]

private def bondSplitEquiv (L : ℕ) (j : Fin (L - 1)) :
    (Fin j.1 ⊕ Unit) ⊕ Fin (L - (j.1 + 1) - 1) ≃ Fin (L - 1) where
  toFun
    | Sum.inl (Sum.inl k) => ⟨k.1, by have hj := j.isLt; omega⟩
    | Sum.inl (Sum.inr ()) => j
    | Sum.inr k => ⟨j.1 + 1 + k.1, by have hk := k.isLt; omega⟩
  invFun i :=
    if h1 : i.1 < j.1 then Sum.inl (Sum.inl ⟨i.1, h1⟩)
    else if h2 : i.1 = j.1 then Sum.inl (Sum.inr ())
    else Sum.inr ⟨i.1 - (j.1 + 1), by have hj := j.isLt; omega⟩
  left_inv x := by
    rcases x with (k | ⟨⟩) | k
    · simp
    · simp
    · have h1 : ¬(j.1 + 1 + k.1 < j.1) := by omega
      have h2 : ¬(j.1 + 1 + k.1 = j.1) := by omega
      simp [h1, h2]
  right_inv i := by
    by_cases h1 : i.1 < j.1
    · simp [h1]
    · by_cases h2 : i.1 = j.1
      · simp [Fin.ext_iff, h2]
      · simp [h1, h2, Fin.ext_iff]; omega

private lemma sum_erase_bond {M : Type*} [AddCommMonoid M] (L : ℕ) (j : Fin (L - 1))
    (f : Fin (L - 1) → M) :
    (∑ i ∈ Finset.univ.erase j, f i) =
      (∑ k : Fin j.1, f ⟨k.1, by have hj := j.isLt; omega⟩) +
        (∑ k : Fin (L - (j.1 + 1) - 1), f ⟨j.1 + 1 + k.1, by have hk := k.isLt; omega⟩) := by
  have hfilt : (∑ i ∈ Finset.univ.erase j, f i) =
      ∑ i : Fin (L - 1), if i ≠ j then f i else 0 := by
    rw [← Finset.filter_ne', Finset.sum_filter]
  rw [hfilt, ← Fintype.sum_equiv (bondSplitEquiv L j) _ _ fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  have h1 : ∀ k : Fin j.1,
      (if bondSplitEquiv L j (Sum.inl (Sum.inl k)) ≠ j
        then f (bondSplitEquiv L j (Sum.inl (Sum.inl k))) else 0) =
      f ⟨k.1, by have hj := j.isLt; omega⟩ := fun k ↦ by
    rw [ite_eq_left (Fin.ne_of_val_ne (by simp [bondSplitEquiv]; omega))]; rfl
  have h2 : (if bondSplitEquiv L j (Sum.inl (Sum.inr ())) ≠ j
      then f (bondSplitEquiv L j (Sum.inl (Sum.inr ()))) else 0) = 0 := by simp [bondSplitEquiv]
  have h3 : ∀ k : Fin (L - (j.1 + 1) - 1),
      (if bondSplitEquiv L j (Sum.inr k) ≠ j
        then f (bondSplitEquiv L j (Sum.inr k)) else 0) =
      f ⟨j.1 + 1 + k.1, by have hk := k.isLt; omega⟩ := fun k ↦ by
    rw [ite_eq_left (Fin.ne_of_val_ne (by simp [bondSplitEquiv]; omega))]; rfl
  simp_rw [h1, h2, h3, add_zero]

private lemma reindex_sub_eq {m n : Type*} (e : m ≃ n) (A B : Matrix m m ℂ) :
    Matrix.reindex e e (A - B) = Matrix.reindex e e A - Matrix.reindex e e B := by ext i j; simp

private lemma reindex_neg_eq {m n : Type*} (e : m ≃ n) (A : Matrix m m ℂ) :
    Matrix.reindex e e (-A) = -Matrix.reindex e e A := by ext i j; simp

private lemma reindex_smul_eq {m n : Type*} (e : m ≃ n) (c : ℝ) (A : Matrix m m ℂ) :
    Matrix.reindex e e (c • A) = c • Matrix.reindex e e A := by ext i j; simp

private lemma reindex_sum_eq {ι m n : Type*} (e : m ≃ n) (s : Finset ι)
    (f : ι → Matrix m m ℂ) :
    Matrix.reindex e e (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.reindex e e (f i) := by
  ext i j; simp [Matrix.sum_apply]

private lemma reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

private lemma sum_kronecker_one {ι m n : Type*} [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m m ℂ) :
    (∑ i ∈ s, f i ⊗ₖ (1 : Matrix n n ℂ)) = (∑ i ∈ s, f i) ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma one_kronecker_sum {ι m n : Type*} [DecidableEq m]
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    (∑ i ∈ s, (1 : Matrix m m ℂ) ⊗ₖ f i) = (1 : Matrix m m ℂ) ⊗ₖ (∑ i ∈ s, f i) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp [Matrix.sum_apply, Finset.mul_sum]

/-- At $b_\epsilon = 0$, the energy defect Hamiltonian reindexed by `spinSplitEquiv L j` decomposes
into the Kronecker sum of two decoupled open transverse-field Ising chains of lengths $j + 1$ and
$L - (j + 1)$. -/
theorem reindex_spinSplitEquiv_energyDefectHamiltonian_zero (L : ℕ) (j : Fin (L - 1)) :
    Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j)
        (energyDefectHamiltonian L j 0) =
      (tfimOpen (j.1 + 1) ⊗ₖ 1) + (1 ⊗ₖ tfimOpen (L - (j.1 + 1))) := by
  let e := spinSplitEquiv L j
  have hzero : energyDefectHamiltonian L j 0 =
      - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
        (∑ i : Fin L, sigmaZ L i) := by
    rw [energyDefectHamiltonian_def, zero_smul, sub_zero]
  rw [hzero, reindex_sub_eq, reindex_neg_eq, reindex_sum_eq, reindex_sum_eq]
  have hfield :
      (∑ i : Fin L, Matrix.reindex e e (sigmaZ L i)) =
        (∑ rL : Fin (j.1 + 1), sigmaZ (j.1 + 1) rL) ⊗ₖ 1 +
          1 ⊗ₖ (∑ rR : Fin (L - (j.1 + 1)), sigmaZ (L - (j.1 + 1)) rR) := by
    rw [← Fintype.sum_equiv (siteSplitEquiv L j) _ _ fun _ ↦ rfl, Fintype.sum_sum_type,
      ← sum_kronecker_one, ← one_kronecker_sum]
    congr 1
    · exact Finset.sum_congr rfl fun rL _ ↦ by
        rw [sigmaZ_def, sigmaZ_def]
        exact reindex_spinSplitEquiv_siteOp_inl L j rL pauliZ
    · exact Finset.sum_congr rfl fun rR _ ↦ by
        rw [sigmaZ_def, sigmaZ_def]
        exact reindex_spinSplitEquiv_siteOp_inr L j rR pauliZ
  have hbond :
      (∑ i ∈ Finset.univ.erase j,
        Matrix.reindex e e (sigmaX L (bondLeft i) * sigmaX L (bondRight i))) =
      (∑ k : Fin ((j.1 + 1) - 1),
        sigmaX (j.1 + 1) (bondLeft k) * sigmaX (j.1 + 1) (bondRight k)) ⊗ₖ 1 +
        1 ⊗ₖ (∑ k : Fin (L - (j.1 + 1) - 1),
          sigmaX (L - (j.1 + 1)) (bondLeft k) * sigmaX (L - (j.1 + 1)) (bondRight k)) := by
    rw [sum_erase_bond L j]
    congr 1
    · conv_lhs =>
        rw [← Fintype.sum_equiv (Fin.castOrderIso (by omega : (j.1 + 1) - 1 = j.1)).toEquiv
          _ _ fun _ ↦ rfl]
      rw [← sum_kronecker_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hL1 : bondLeft (⟨k.1, by have hk := k.isLt; omega⟩ : Fin (L - 1)) =
          siteSplitEquiv L j (Sum.inl (bondLeft k)) := Fin.ext (by simp [siteSplitEquiv_inl])
      have hL2 : bondRight (⟨k.1, by have hk := k.isLt; omega⟩ : Fin (L - 1)) =
          siteSplitEquiv L j (Sum.inl (bondRight k)) := Fin.ext (by simp [siteSplitEquiv_inl])
      rw [reindex_mul_eq]
      conv_lhs => rw [sigmaX_def, sigmaX_def, hL1, hL2]
      rw [reindex_spinSplitEquiv_siteOp_inl, reindex_spinSplitEquiv_siteOp_inl,
        ← Matrix.mul_kronecker_mul, one_mul, ← sigmaX_def, ← sigmaX_def]
    · rw [← one_kronecker_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hR1 : bondLeft (⟨j.1 + 1 + k.1, by have hk := k.isLt; omega⟩ : Fin (L - 1)) =
          siteSplitEquiv L j (Sum.inr (bondLeft k)) := Fin.ext (by simp [siteSplitEquiv_inr])
      have hR2 : bondRight (⟨j.1 + 1 + k.1, by have hk := k.isLt; omega⟩ : Fin (L - 1)) =
          siteSplitEquiv L j (Sum.inr (bondRight k)) :=
        Fin.ext (by simp [siteSplitEquiv_inr]; omega)
      rw [reindex_mul_eq]
      conv_lhs => rw [sigmaX_def, sigmaX_def, hR1, hR2]
      rw [reindex_spinSplitEquiv_siteOp_inr, reindex_spinSplitEquiv_siteOp_inr,
        ← Matrix.mul_kronecker_mul, mul_one, ← sigmaX_def, ← sigmaX_def]
  rw [hbond, hfield, tfimOpen_def, tfimOpen_def]
  ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp; ring

private lemma reindex_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) (k : ℕ) :
    Matrix.reindex e e A ^ k = Matrix.reindex e e (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← reindex_mul_eq]

private lemma exp_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq (Matrix.reindex e e A) A i j
    (e.symm i) (e.symm j) fun k ↦ by
      rw [reindex_pow, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma kronecker_one_pow {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, one_mul]

private lemma one_kronecker_pow {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix n n ℂ) (k : ℕ) :
    ((1 : Matrix m m ℂ) ⊗ₖ B) ^ k = (1 : Matrix m m ℂ) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, mul_one]

private lemma exp_kronecker_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  by_cases hj : j1 = j2
  · subst hj; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq
      (A ⊗ₖ (1 : Matrix n n ℂ)) A (i1, j1) (i2, j1) i1 i2 fun k ↦ by simp [kronecker_one_pow]
  · have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ))
        (NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) (i1, j1) (i2, j2)) :=
      (Matrix.exp_series_hasSum_exp_apply _ _ _).congr fun k ↦ by simp [kronecker_one_pow, hj]
    rw [← hasSum_zero.unique hzero]; simp [hj]

private lemma exp_one_kronecker {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix n n ℂ) :
    NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ B) = (1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp B := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  by_cases hi : i1 = i2
  · subst hi; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq
      ((1 : Matrix m m ℂ) ⊗ₖ B) B (i1, j1) (i1, j2) j1 j2 fun k ↦ by simp [one_kronecker_pow]
  · have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ))
        (NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ B) (i1, j1) (i2, j2)) :=
      (Matrix.exp_series_hasSum_exp_apply _ _ _).congr fun k ↦ by simp [one_kronecker_pow, hi]
    rw [← hasSum_zero.unique hzero]; simp [hi]

private lemma exp_kronecker_sum {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    NormedSpace.exp ((A ⊗ₖ (1 : Matrix n n ℂ)) + ((1 : Matrix m m ℂ) ⊗ₖ B)) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have hcomm : Commute (A ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, mul_one, one_mul]
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_kronecker_one, exp_one_kronecker,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

private lemma trace_reindex_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℂ) : (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma exp_neg_inv_smul_energyDefect_zero (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j)
        (NormedSpace.exp (-(ε⁻¹ • energyDefectHamiltonian L j 0))) =
      NormedSpace.exp (-(ε⁻¹ • tfimOpen (j.1 + 1))) ⊗ₖ
        NormedSpace.exp (-(ε⁻¹ • tfimOpen (L - (j.1 + 1)))) := by
  rw [← exp_reindex, reindex_neg_eq, reindex_smul_eq,
    reindex_spinSplitEquiv_energyDefectHamiltonian_zero]
  have harg :
      -(ε⁻¹ • ((tfimOpen (j.1 + 1) ⊗ₖ (1 : Matrix (Fin (L - (j.1 + 1)) → Fin 2) _ ℂ)) +
          ((1 : Matrix (Fin (j.1 + 1) → Fin 2) _ ℂ) ⊗ₖ tfimOpen (L - (j.1 + 1))))) =
        ((-(ε⁻¹ • tfimOpen (j.1 + 1))) ⊗ₖ 1) +
          (1 ⊗ₖ (-(ε⁻¹ • tfimOpen (L - (j.1 + 1))))) := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩; simp; ring
  rw [harg, exp_kronecker_sum]

private lemma re_trace_exp_neg_inv_smul_energyDefect_zero (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    RCLike.re (NormedSpace.exp (-(ε⁻¹ • energyDefectHamiltonian L j 0))).trace =
      RCLike.re (NormedSpace.exp (-(ε⁻¹ • tfimOpen (j.1 + 1)))).trace *
        RCLike.re (NormedSpace.exp (-(ε⁻¹ • tfimOpen (L - (j.1 + 1))))).trace := by
  have hKL : (-(ε⁻¹ • tfimOpen (j.1 + 1))).IsHermitian :=
    ((isHermitian_tfimOpen (j.1 + 1)).smul (IsSelfAdjoint.all ε⁻¹)).neg
  have hKR : (-(ε⁻¹ • tfimOpen (L - (j.1 + 1)))).IsHermitian :=
    ((isHermitian_tfimOpen (L - (j.1 + 1))).smul (IsSelfAdjoint.all ε⁻¹)).neg
  have htr :
      (NormedSpace.exp (-(ε⁻¹ • energyDefectHamiltonian L j 0))).trace =
        (NormedSpace.exp (-(ε⁻¹ • tfimOpen (j.1 + 1)))).trace *
          (NormedSpace.exp (-(ε⁻¹ • tfimOpen (L - (j.1 + 1))))).trace := by
    rw [← trace_reindex_eq (spinSplitEquiv L j), exp_neg_inv_smul_energyDefect_zero,
      Matrix.trace_kronecker]
  rw [htr, hKL.trace_exp_eq_ofReal_re, hKR.trace_exp_eq_ofReal_re]
  simp [RCLike.re_to_complex, ← Complex.ofReal_mul]

/-- At $b_\epsilon = 0$, the Gibbs thermal density matrix reindexed by `spinSplitEquiv L j` factors
as the Kronecker product of the Gibbs density matrices of the decoupled left and right open
chains. -/
theorem reindex_spinSplitEquiv_gibbsDensity_zero (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j)
        (Matrix.gibbsDensity (energyDefectHamiltonian L j 0) ε) =
      Matrix.gibbsDensity (tfimOpen (j.1 + 1)) ε ⊗ₖ
        Matrix.gibbsDensity (tfimOpen (L - (j.1 + 1))) ε := by
  rw [Matrix.gibbsDensity_def, Matrix.gibbsDensity_def, Matrix.gibbsDensity_def,
    reindex_smul_eq, exp_neg_inv_smul_energyDefect_zero,
    re_trace_exp_neg_inv_smul_energyDefect_zero, mul_inv_rev,
    mul_smul, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul]

/-- At $b_\epsilon = 0$, the Gibbs free energy of the energy defect chain equals the sum of the
Gibbs free energies of the two decoupled open chains. -/
theorem gibbsFreeEnergy_energyDefectHamiltonian_zero (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    Matrix.gibbsFreeEnergy (energyDefectHamiltonian L j 0) ε =
      Matrix.gibbsFreeEnergy (tfimOpen (j.1 + 1)) ε +
        Matrix.gibbsFreeEnergy (tfimOpen (L - (j.1 + 1))) ε := by
  have hKL : (-(ε⁻¹ • tfimOpen (j.1 + 1))).IsHermitian :=
    ((isHermitian_tfimOpen (j.1 + 1)).smul (IsSelfAdjoint.all ε⁻¹)).neg
  have hKR : (-(ε⁻¹ • tfimOpen (L - (j.1 + 1)))).IsHermitian :=
    ((isHermitian_tfimOpen (L - (j.1 + 1))).smul (IsSelfAdjoint.all ε⁻¹)).neg
  have : Nonempty (Fin (j.1 + 1) → Fin 2) := ⟨fun _ ↦ 0⟩
  have : Nonempty (Fin (L - (j.1 + 1)) → Fin 2) := ⟨fun _ ↦ 0⟩
  have hZL : RCLike.re (NormedSpace.exp (-(ε⁻¹ • tfimOpen (j.1 + 1)))).trace ≠ 0 :=
    hKL.re_trace_exp_pos.ne'
  have hZR : RCLike.re (NormedSpace.exp (-(ε⁻¹ • tfimOpen (L - (j.1 + 1))))).trace ≠ 0 :=
    hKR.re_trace_exp_pos.ne'
  rw [Matrix.gibbsFreeEnergy_def, Matrix.gibbsFreeEnergy_def, Matrix.gibbsFreeEnergy_def,
    re_trace_exp_neg_inv_smul_energyDefect_zero, Real.log_mul hZL hZR, mul_add]

private lemma vonNeumannEntropy_kronecker_of_posDef {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htrρ : ρ.trace = 1) (htrσ : σ.trace = 1) :
    (ρ ⊗ₖ σ).vonNeumannEntropy = ρ.vonNeumannEntropy + σ.vonNeumannEntropy := by
  have hρσ : (ρ ⊗ₖ σ).IsHermitian := (hρ.kronecker hσ).isHermitian
  rw [hρσ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρ.cfc_log_kronecker hσ, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.trace_add, Matrix.trace_kronecker, htrρ, htrσ, mul_one, one_mul, map_add]
  ring

/-- At $b_\epsilon = 0$, the von Neumann entropy of the thermal Gibbs state equals the sum of the
von Neumann entropies of the two decoupled open chains. -/
theorem vonNeumannEntropy_gibbsDensity_energyDefectHamiltonian_zero
    (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    (Matrix.gibbsDensity (energyDefectHamiltonian L j 0) ε).vonNeumannEntropy =
      (Matrix.gibbsDensity (tfimOpen (j.1 + 1)) ε).vonNeumannEntropy +
        (Matrix.gibbsDensity (tfimOpen (L - (j.1 + 1))) ε).vonNeumannEntropy := by
  have hL : (tfimOpen (j.1 + 1)).IsHermitian := isHermitian_tfimOpen (j.1 + 1)
  have hR : (tfimOpen (L - (j.1 + 1))).IsHermitian := isHermitian_tfimOpen (L - (j.1 + 1))
  have : Nonempty (Fin (j.1 + 1) → Fin 2) := ⟨fun _ ↦ 0⟩
  have : Nonempty (Fin (L - (j.1 + 1)) → Fin 2) := ⟨fun _ ↦ 0⟩
  rw [← Matrix.vonNeumannEntropy_submatrix_equiv (spinSplitEquiv L j).symm]
  change (Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j)
    (Matrix.gibbsDensity (energyDefectHamiltonian L j 0) ε)).vonNeumannEntropy = _
  rw [reindex_spinSplitEquiv_gibbsDensity_zero]
  exact vonNeumannEntropy_kronecker_of_posDef
    (hL.posDef_gibbsDensity ε) (hR.posDef_gibbsDensity ε)
    (hL.isDensityMatrix_gibbsDensity ε).trace (hR.isDensityMatrix_gibbsDensity ε).trace

end DecoupledSplitting

/-! ### Section 6: Footnote 2 Local $x$-Rotation Relating Duality Defect Conventions -/

section DualityDefectRotation

/-- Single-qubit local $\pi/2$ spin rotation around the $x$-axis:
$U_x = \exp(-i\frac{\pi}{4}\sigma^x) = \frac{1}{\sqrt{2}}(I - i\sigma^x)$. -/
def xRot2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 - Complex.I • pauliX)

/-- Definitional expansion of `xRot2`. -/
lemma xRot2_def :
    xRot2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 - Complex.I • pauliX) := by rfl

private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma xRot2_mul_conjTranspose : xRot2 * xRot2ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xRot2_def, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> norm_num

private lemma xRot2_conjTranspose_mul : xRot2ᴴ * xRot2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xRot2_def, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> norm_num

/-- `xRot2` is a $2 \times 2$ unitary matrix. -/
lemma xRot2_mem_unitaryGroup : xRot2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, xRot2_mul_conjTranspose]

/-- `xRot2` commutes with $\sigma^x$. -/
lemma commute_xRot2_pauliX : Commute xRot2 pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xRot2_def, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `xRot2` fixes $\sigma^x$. -/
lemma xRot2_conj_pauliX : xRot2 * pauliX * xRot2ᴴ = pauliX := by
  rw [commute_xRot2_pauliX.eq, Matrix.mul_assoc, xRot2_mul_conjTranspose, Matrix.mul_one]

/-- Conjugation by `xRot2` maps $\sigma^y \mapsto \sigma^z$. -/
lemma xRot2_conj_pauliY : xRot2 * pauliY * xRot2ᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xRot2_def, pauliY_def, pauliZ_def, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> norm_num

/-- Conjugation by `xRot2` maps $\sigma^z \mapsto -\sigma^y$. -/
lemma xRot2_conj_pauliZ : xRot2 * pauliZ * xRot2ᴴ = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xRot2_def, pauliZ_def, pauliY_def, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring

private def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (Real.sqrt 2 : ℂ)⁻¹ * (if i = 1 ∧ j = 1 then -1 else 1)

private lemma hadamard2_herm : hadamard2ᴴ = hadamard2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard2]

private lemma hadamard2_sq : hadamard2 * hadamard2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_two_sq_c]

private lemma hadamard2_mul_conjTranspose : hadamard2 * hadamard2ᴴ = 1 := by
  rw [hadamard2_herm, hadamard2_sq]

private lemma hadamard2_conjTranspose_mul : hadamard2ᴴ * hadamard2 = 1 := by
  rw [hadamard2_herm, hadamard2_sq]

private lemma hadamard2_conj_pauliZ : hadamard2 * pauliZ * hadamard2ᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard2, pauliZ_def, pauliX_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [sqrt_two_sq_c]

/-- Explicit $x$-rotation exponential form $U_x = \exp(-i\frac{\pi}{4}\sigma^x)$. -/
lemma xRot2_eq_exp :
    xRot2 = NormedSpace.exp ((-Complex.I * (Real.pi / 4)) • pauliX) := by
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨hadamard2, hadamard2ᴴ, hadamard2_mul_conjTranspose, hadamard2_conjTranspose_mul⟩
  have hu_val : (u : Matrix (Fin 2) (Fin 2) ℂ) = hadamard2 := rfl
  have hu_inv :
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = hadamard2ᴴ := by rfl
  have hconj : (-Complex.I * (Real.pi / 4)) • pauliX =
      (u : Matrix (Fin 2) (Fin 2) ℂ) * ((-Complex.I * (Real.pi / 4)) • pauliZ) *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hu_val, hu_inv, Matrix.mul_smul, Matrix.smul_mul, hadamard2_conj_pauliZ]
  rw [hconj, Matrix.exp_units_conj u]
  have hdiag : (-Complex.I * (Real.pi / 4)) • pauliZ =
      Matrix.diagonal ![-Complex.I * (Real.pi / 4), Complex.I * (Real.pi / 4)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]
  rw [hdiag, Matrix.exp_diagonal]
  have hsqrt_div : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]
    calc (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      _ = (Real.sqrt 2 : ℂ)⁻¹ * 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hexp0 : NormedSpace.exp (-Complex.I * (Real.pi / 4)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I) := by
    rw [← Complex.exp_eq_exp_ℂ,
      show (-Complex.I * (Real.pi / 4) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; rw [hsqrt_div]; ring
  have hexp1 : NormedSpace.exp (Complex.I * (Real.pi / 4)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
    rw [← Complex.exp_eq_exp_ℂ,
      show (Complex.I * (Real.pi / 4) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; rw [hsqrt_div]; ring
  have hdiag_exp :
      Matrix.diagonal (NormedSpace.exp ![-Complex.I * (Real.pi / 4), Complex.I * (Real.pi / 4)]) =
        Matrix.diagonal ![(Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I),
          (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)] := by
    congr 1; ext k; fin_cases k
    · simpa [Pi.coe_exp] using hexp0
    · simpa [Pi.coe_exp] using hexp1
  have hsqrt_cube : ((Real.sqrt 2 : ℂ) ^ 3)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ * (1 / 2 : ℂ) := by
    rw [pow_succ, sqrt_two_sq_c, mul_inv]
    ring
  rw [hu_val, hu_inv, hdiag_exp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xRot2_def, pauliX_def, hadamard2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsqrt_cube] <;> ring

/-- Local $\pi/2$ spin rotation around the $x$-axis acting on site `i : Fin L`. -/
def xRotSite (L : ℕ) (i : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ := siteOp L i xRot2

/-- Definitional expansion of `xRotSite`. -/
lemma xRotSite_def (L : ℕ) (i : Fin L) : xRotSite L i = siteOp L i xRot2 := by rfl

private lemma xRotSite_mul_conjTranspose (L : ℕ) (i : Fin L) :
    xRotSite L i * (xRotSite L i)ᴴ = 1 := by
  rw [xRotSite_def, siteOp_conjTranspose, siteOp_mul, xRot2_mul_conjTranspose, siteOp_one]

private lemma xRotSite_conjTranspose_mul (L : ℕ) (i : Fin L) :
    (xRotSite L i)ᴴ * xRotSite L i = 1 := by
  rw [xRotSite_def, siteOp_conjTranspose, siteOp_mul, xRot2_conjTranspose_mul, siteOp_one]

/-- `xRotSite L i` is a unitary operator on the $L$-site spin chain. -/
lemma xRotSite_mem_unitaryGroup (L : ℕ) (i : Fin L) :
    xRotSite L i ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ :=
  siteOp_mem_unitaryGroup i xRot2_mem_unitaryGroup

/-- `xRotSite L i` commutes with $\sigma_k^x$ for every site $k$. -/
lemma commute_xRotSite_sigmaX (L : ℕ) (i k : Fin L) : Commute (xRotSite L i) (sigmaX L k) := by
  by_cases hki : k = i
  · subst hki; rw [xRotSite_def, sigmaX_def, Commute, SemiconjBy, siteOp_mul, siteOp_mul,
      commute_xRot2_pauliX.eq]
  · rw [xRotSite_def, sigmaX_def]
    exact commute_siteOp_of_ne (Ne.symm hki) xRot2 pauliX

/-- `xRotSite L i` commutes with every single-site operator supported at $k \neq i$. -/
lemma commute_xRotSite_of_ne {L : ℕ} {i k : Fin L} (hki : k ≠ i)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Commute (xRotSite L i) (siteOp L k M) :=
  commute_siteOp_of_ne (Ne.symm hki) xRot2 M

/-- Conjugation by `xRotSite L i` fixes $\sigma_k^x$ for every site $k$. -/
lemma xRotSite_conj_sigmaX (L : ℕ) (i k : Fin L) :
    xRotSite L i * sigmaX L k * (xRotSite L i)ᴴ = sigmaX L k := by
  rw [(commute_xRotSite_sigmaX L i k).eq, Matrix.mul_assoc, xRotSite_mul_conjTranspose,
    Matrix.mul_one]

/-- Conjugation by `xRotSite L i` fixes any single-site operator on $k \neq i$. -/
lemma xRotSite_conj_siteOp_of_ne {L : ℕ} {i k : Fin L} (hki : k ≠ i)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    xRotSite L i * siteOp L k M * (xRotSite L i)ᴴ = siteOp L k M := by
  rw [(commute_xRotSite_of_ne hki M).eq, Matrix.mul_assoc, xRotSite_mul_conjTranspose,
    Matrix.mul_one]

private lemma xRotSite_conj_sigmaZ_of_ne {L : ℕ} {i k : Fin L} (hki : k ≠ i) :
    xRotSite L i * sigmaZ L k * (xRotSite L i)ᴴ = sigmaZ L k := by
  rw [sigmaZ_def]
  exact xRotSite_conj_siteOp_of_ne hki pauliZ

/-- Conjugation by `xRotSite L i` transforms $\sigma_i^y \mapsto \sigma_i^z$. -/
lemma xRotSite_conj_sigmaY (L : ℕ) (i : Fin L) :
    xRotSite L i * sigmaY L i * (xRotSite L i)ᴴ = sigmaZ L i := by
  rw [xRotSite_def, sigmaY_def, sigmaZ_def, siteOp_conjTranspose, siteOp_mul, siteOp_mul,
    xRot2_conj_pauliY]

/-- Conjugation by `xRotSite L i` transforms $\sigma_i^z \mapsto -\sigma_i^y$. -/
lemma xRotSite_conj_sigmaZ (L : ℕ) (i : Fin L) :
    xRotSite L i * sigmaZ L i * (xRotSite L i)ᴴ = -sigmaY L i := by
  rw [xRotSite_def, sigmaZ_def, sigmaY_def, siteOp_conjTranspose, siteOp_mul, siteOp_mul,
    xRot2_conj_pauliZ, siteOp_neg]

/-- Explicit $x$-rotation exponential form on site `i`:
$U_{x, i} = \exp(-i\frac{\pi}{4}\sigma_i^x)$. -/
lemma xRotSite_eq_exp (L : ℕ) (i : Fin L) :
    xRotSite L i = NormedSpace.exp ((-Complex.I * (Real.pi / 4)) • sigmaX L i) := by
  rw [xRotSite_def, xRot2_eq_exp, sigmaX_def, ← exp_siteOp, siteOp_smul]

/-- Duality defect Hamiltonian in the Oshikawa–Affleck convention (in the paper's basis),
obtained from `dualityDefectHamiltonian` by a local $\pi/2$ $x$-rotation on site $j + 1$:
$H_\sigma^{\mathrm{OA}} = -\sum_{i \neq j} \sigma_i^x \sigma_{i+1}^x -
\sum_{i \neq j+1} \sigma_i^z - b \sigma_j^x \sigma_{j+1}^z$. -/
def dualityDefectHamiltonianOA (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
    (∑ i ∈ Finset.univ.erase (bondRight j), sigmaZ L i) -
    b • (sigmaX L (bondLeft j) * sigmaZ L (bondRight j))

/-- Definitional expansion of `dualityDefectHamiltonianOA`. -/
lemma dualityDefectHamiltonianOA_def (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    dualityDefectHamiltonianOA L j b =
      - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
        (∑ i ∈ Finset.univ.erase (bondRight j), sigmaZ L i) -
        b • (sigmaX L (bondLeft j) * sigmaZ L (bondRight j)) := by rfl

/-- Conjugating `dualityDefectHamiltonian L j b` by the local $\pi/2$ $x$-rotation unitary on
site `bondRight j` yields `dualityDefectHamiltonianOA L j b` (with defect coupling
$-b \sigma_j^x \sigma_{j+1}^z$, missing transverse field on site $j + 1$, and all bulk bonds
$i \neq j$ unchanged). -/
theorem xRotSite_conj_dualityDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    xRotSite L (bondRight j) * dualityDefectHamiltonian L j b * (xRotSite L (bondRight j))ᴴ =
      dualityDefectHamiltonianOA L j b := by
  let s : Fin L := bondRight j
  have hU : (xRotSite L s)ᴴ * xRotSite L s = 1 := xRotSite_conjTranspose_mul L s
  rw [dualityDefectHamiltonian_def, dualityDefectHamiltonianOA_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  have hbond :
      (∑ i ∈ Finset.univ.erase j,
        xRotSite L s * (sigmaX L (bondLeft i) * sigmaX L (bondRight i)) * (xRotSite L s)ᴴ) =
      ∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitary_conj_mul hU, xRotSite_conj_sigmaX, xRotSite_conj_sigmaX]
  have hfield :
      (∑ i ∈ Finset.univ.erase s, xRotSite L s * sigmaZ L i * (xRotSite L s)ᴴ) =
        ∑ i ∈ Finset.univ.erase s, sigmaZ L i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact xRotSite_conj_sigmaZ_of_ne (Finset.mem_erase.mp hi).1
  have hdef :
      xRotSite L s * (sigmaX L (bondLeft j) * sigmaY L (bondRight j)) * (xRotSite L s)ᴴ =
        sigmaX L (bondLeft j) * sigmaZ L (bondRight j) := by
    rw [unitary_conj_mul hU, xRotSite_conj_sigmaX, show bondRight j = s from rfl,
      xRotSite_conj_sigmaY]
  rw [hbond, hfield, hdef]

/-- The Oshikawa–Affleck duality defect Hamiltonian is Hermitian for every real $b$. -/
lemma isHermitian_dualityDefectHamiltonianOA (L : ℕ) (j : Fin (L - 1)) (b : ℝ) :
    (dualityDefectHamiltonianOA L j b).IsHermitian := by
  let s : Fin L := bondRight j
  have hU : (xRotSite L s)ᴴ * xRotSite L s = 1 := xRotSite_conjTranspose_mul L s
  have heq : (dualityDefectHamiltonianOA L j b : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) =
      xRotSite L s * dualityDefectHamiltonian L j b * (xRotSite L s)ᴴ := by
    simpa using (xRotSite_conj_dualityDefectHamiltonian L j b).symm
  rw [heq]
  exact (Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hU).mpr
    (isHermitian_dualityDefectHamiltonian L j b)

/-- The two duality defect conventions have identical Gibbs free energy for all $b \in \mathbb{C}$
and $\varepsilon \in \mathbb{R}$. -/
theorem gibbsFreeEnergy_dualityDefectHamiltonianOA (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    Matrix.gibbsFreeEnergy (dualityDefectHamiltonianOA L j b) ε =
      Matrix.gibbsFreeEnergy (dualityDefectHamiltonian L j b) ε := by
  let s : Fin L := bondRight j
  rw [← xRotSite_conj_dualityDefectHamiltonian L j b]
  exact gibbsFreeEnergy_conj_of_unitary
    (xRotSite_mul_conjTranspose L s) (xRotSite_conjTranspose_mul L s)
    (dualityDefectHamiltonian L j b) ε

/-- The two duality defect conventions have identical thermal von Neumann entropy for all
$b \in \mathbb{C}$ and $\varepsilon \in \mathbb{R}$. -/
theorem vonNeumannEntropy_gibbsDensity_dualityDefectHamiltonianOA
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    (Matrix.gibbsDensity (dualityDefectHamiltonianOA L j b) ε).vonNeumannEntropy =
      (Matrix.gibbsDensity (dualityDefectHamiltonian L j b) ε).vonNeumannEntropy := by
  let s : Fin L := bondRight j
  rw [← xRotSite_conj_dualityDefectHamiltonian L j b,
    gibbsDensity_conj_of_unitary (xRotSite_mul_conjTranspose L s) (xRotSite_conjTranspose_mul L s)
      (dualityDefectHamiltonian L j b) ε]
  exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
    (xRotSite_conjTranspose_mul L s) _

/-- Single-qubit local $\pi/2$ phase gate
$U_z = \mathrm{diag}(1, -i) = e^{-i\pi/4} e^{i\frac{\pi}{4}\sigma^z}$
rotating around the spin $z$-axis. -/
def zRot2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -Complex.I]

/-- Definitional expansion of `zRot2`. -/
lemma zRot2_def : zRot2 = Matrix.diagonal ![1, -Complex.I] := by rfl

private lemma zRot2_mul_conjTranspose : zRot2 * zRot2ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRot2_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma zRot2_conjTranspose_mul : zRot2ᴴ * zRot2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRot2_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `zRot2` is a $2 \times 2$ unitary matrix. -/
lemma zRot2_mem_unitaryGroup : zRot2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, zRot2_mul_conjTranspose]

/-- `zRot2` commutes with $\sigma^z$. -/
lemma commute_zRot2_pauliZ : Commute zRot2 pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRot2_def, pauliZ_def, Matrix.mul_apply]

/-- Conjugation by `zRot2` fixes $\sigma^z$. -/
lemma zRot2_conj_pauliZ :
    zRot2 * pauliZ * zRot2ᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRot2_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `zRot2` maps $\sigma^y \mapsto \sigma^x$. -/
lemma zRot2_conj_pauliY :
    zRot2 * pauliY * zRot2ᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRot2_def, pauliY_def, pauliX_def,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `zRot2` maps $\sigma^x \mapsto -\sigma^y$. -/
lemma zRot2_conj_pauliX :
    zRot2 * pauliX * zRot2ᴴ = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRot2_def, pauliX_def, pauliY_def,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit $z$-rotation exponential form $U_z = e^{-i\pi/4} \exp(i \frac{\pi}{4} \sigma^z)$. -/
lemma zRot2_eq_exp :
    zRot2 =
      Complex.exp (-Complex.I * (Real.pi / 4)) •
        NormedSpace.exp ((Complex.I * (Real.pi / 4)) • pauliZ) := by
  have hdiag :
      (Complex.I * (Real.pi / 4)) • pauliZ =
        Matrix.diagonal ![Complex.I * (Real.pi / 4), -(Complex.I * (Real.pi / 4))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [zRot2_def, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.coe_exp,
      smul_eq_mul, Complex.exp_eq_exp_ℂ]
    rw [← NormedSpace.exp_add]
    have h0 : (-Complex.I * (Real.pi / 4) +
        ![Complex.I * (Real.pi / 4), -(Complex.I * (Real.pi / 4))] ⟨0, by decide⟩) = 0 := by simp
    rw [h0, NormedSpace.exp_zero]; rfl
  · simp [zRot2_def]
  · simp [zRot2_def]
  · simp only [zRot2_def, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.coe_exp,
      smul_eq_mul, Complex.exp_eq_exp_ℂ]
    rw [← NormedSpace.exp_add]
    have h1 : (-Complex.I * (Real.pi / 4) +
        ![Complex.I * (Real.pi / 4), -(Complex.I * (Real.pi / 4))] ⟨1, by decide⟩) =
        -Real.pi / 2 * Complex.I := by simp; ring
    rw [h1, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg_pi_div_two_mul_I]; rfl

/-- Local $\pi/2$ spin rotation around the $z$-axis acting on site `i : Fin L`. -/
def zRotSite (L : ℕ) (i : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ := siteOp L i zRot2

/-- Definitional expansion of `zRotSite`. -/
lemma zRotSite_def (L : ℕ) (i : Fin L) : zRotSite L i = siteOp L i zRot2 := by rfl

private lemma zRotSite_mul_conjTranspose (L : ℕ) (i : Fin L) :
    zRotSite L i * (zRotSite L i)ᴴ = 1 := by
  rw [zRotSite_def, siteOp_conjTranspose, siteOp_mul, zRot2_mul_conjTranspose, siteOp_one]

private lemma zRotSite_conjTranspose_mul (L : ℕ) (i : Fin L) :
    (zRotSite L i)ᴴ * zRotSite L i = 1 := by
  rw [zRotSite_def, siteOp_conjTranspose, siteOp_mul, zRot2_conjTranspose_mul, siteOp_one]

/-- `zRotSite L i` is a unitary operator on the $L$-site spin chain. -/
lemma zRotSite_mem_unitaryGroup (L : ℕ) (i : Fin L) :
    zRotSite L i ∈ Matrix.unitaryGroup (Fin L → Fin 2) ℂ :=
  siteOp_mem_unitaryGroup i zRot2_mem_unitaryGroup

/-- `zRotSite L i` commutes with $\sigma_k^z$ for every site $k$. -/
lemma commute_zRotSite_sigmaZ (L : ℕ) (i k : Fin L) : Commute (zRotSite L i) (sigmaZ L k) := by
  by_cases hki : k = i
  · subst hki; rw [zRotSite_def, sigmaZ_def, Commute, SemiconjBy, siteOp_mul, siteOp_mul,
      commute_zRot2_pauliZ.eq]
  · rw [zRotSite_def, sigmaZ_def]
    exact commute_siteOp_of_ne (Ne.symm hki) zRot2 pauliZ

/-- `zRotSite L i` commutes with every single-site operator supported at $k \neq i$. -/
lemma commute_zRotSite_of_ne {L : ℕ} {i k : Fin L} (hki : k ≠ i)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Commute (zRotSite L i) (siteOp L k M) :=
  commute_siteOp_of_ne (Ne.symm hki) zRot2 M

/-- Conjugation by `zRotSite L i` fixes $\sigma_k^z$ for every site $k$. -/
lemma zRotSite_conj_sigmaZ (L : ℕ) (i k : Fin L) :
    zRotSite L i * sigmaZ L k * (zRotSite L i)ᴴ = sigmaZ L k := by
  rw [(commute_zRotSite_sigmaZ L i k).eq, Matrix.mul_assoc, zRotSite_mul_conjTranspose,
    Matrix.mul_one]

/-- Conjugation by `zRotSite L i` fixes any single-site operator on $k \neq i$. -/
lemma zRotSite_conj_siteOp_of_ne {L : ℕ} {i k : Fin L} (hki : k ≠ i)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    zRotSite L i * siteOp L k M * (zRotSite L i)ᴴ = siteOp L k M := by
  rw [(commute_zRotSite_of_ne hki M).eq, Matrix.mul_assoc, zRotSite_mul_conjTranspose,
    Matrix.mul_one]

private lemma zRotSite_conj_sigmaX_of_ne {L : ℕ} {i k : Fin L} (hki : k ≠ i) :
    zRotSite L i * sigmaX L k * (zRotSite L i)ᴴ = sigmaX L k := by
  rw [sigmaX_def]
  exact zRotSite_conj_siteOp_of_ne hki pauliX

/-- Conjugation by `zRotSite L i` transforms $\sigma_i^y \mapsto \sigma_i^x$. -/
lemma zRotSite_conj_sigmaY (L : ℕ) (i : Fin L) :
    zRotSite L i * sigmaY L i * (zRotSite L i)ᴴ = sigmaX L i := by
  rw [zRotSite_def, sigmaY_def, sigmaX_def, siteOp_conjTranspose, siteOp_mul, siteOp_mul,
    zRot2_conj_pauliY]

/-- Conjugation by `zRotSite L i` transforms $\sigma_i^x \mapsto -\sigma_i^y$. -/
lemma zRotSite_conj_sigmaX (L : ℕ) (i : Fin L) :
    zRotSite L i * sigmaX L i * (zRotSite L i)ᴴ = -sigmaY L i := by
  rw [zRotSite_def, sigmaX_def, sigmaY_def, siteOp_conjTranspose, siteOp_mul, siteOp_mul,
    zRot2_conj_pauliX, siteOp_neg]

/-- Explicit $z$-rotation exponential form on site `i`:
$U_{z, i} = e^{-i\pi/4} \exp(i \frac{\pi}{4} \sigma_i^z)$. -/
lemma zRotSite_eq_exp (L : ℕ) (i : Fin L) :
    zRotSite L i =
      Complex.exp (-Complex.I * (Real.pi / 4)) •
        NormedSpace.exp ((Complex.I * (Real.pi / 4)) • sigmaZ L i) := by
  rw [zRotSite_def, zRot2_eq_exp, siteOp_smul, sigmaZ_def, ← exp_siteOp, siteOp_smul]

/-- Conjugating `dualityDefectHamiltonian L j b` by the local $z$-rotation unitary on site
`bondRight j` maps the defect bond to $-b \sigma_j^x \sigma_{j+1}^x$, eliminates the transverse
field on site $j + 1$, and mutates an adjacent $(j+1, j+2)$ bond (if present) to
$+\sigma_{j+1}^y \sigma_{j+2}^x$. -/
theorem zRotSite_conj_dualityDefectHamiltonian (L : ℕ) (j : Fin (L - 1)) (b : ℂ) :
    zRotSite L (bondRight j) * dualityDefectHamiltonian L j b * (zRotSite L (bondRight j))ᴴ =
      - (∑ i ∈ Finset.univ.erase j,
          (if i.1 = j.1 + 1 then -sigmaY L (bondLeft i) else sigmaX L (bondLeft i)) *
            sigmaX L (bondRight i)) -
        (∑ i ∈ Finset.univ.erase (bondRight j), sigmaZ L i) -
        b • (sigmaX L (bondLeft j) * sigmaX L (bondRight j)) := by
  let s : Fin L := bondRight j
  have hU : (zRotSite L s)ᴴ * zRotSite L s = 1 := zRotSite_conjTranspose_mul L s
  rw [dualityDefectHamiltonian_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  have hbond :
      (∑ i ∈ Finset.univ.erase j,
        zRotSite L s * (sigmaX L (bondLeft i) * sigmaX L (bondRight i)) * (zRotSite L s)ᴴ) =
      ∑ i ∈ Finset.univ.erase j,
        (if i.1 = j.1 + 1 then -sigmaY L (bondLeft i) else sigmaX L (bondLeft i)) *
          sigmaX L (bondRight i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [unitary_conj_mul hU]
    have hRne : bondRight i ≠ s := Fin.ne_of_val_ne (by simp [s, Fin.ext_iff] at hij ⊢; omega)
    rw [zRotSite_conj_sigmaX_of_ne hRne]
    congr 1
    by_cases hL : i.1 = j.1 + 1
    · rw [ite_eq_left hL, show bondLeft i = s from Fin.ext (by simp [s, hL]),
        zRotSite_conj_sigmaX]
    · rw [ite_eq_right hL]
      exact zRotSite_conj_sigmaX_of_ne (Fin.ne_of_val_ne (by simp [s, hL]))
  have hfield :
      (∑ i ∈ Finset.univ.erase s, zRotSite L s * sigmaZ L i * (zRotSite L s)ᴴ) =
        ∑ i ∈ Finset.univ.erase s, sigmaZ L i :=
    Finset.sum_congr rfl fun i _ ↦ zRotSite_conj_sigmaZ L s i
  have hdef :
      zRotSite L s * (sigmaX L (bondLeft j) * sigmaY L (bondRight j)) * (zRotSite L s)ᴴ =
        sigmaX L (bondLeft j) * sigmaX L (bondRight j) := by
    rw [unitary_conj_mul hU,
      zRotSite_conj_sigmaX_of_ne (Fin.ne_of_val_ne (by simp [s])),
      show bondRight j = s from rfl, zRotSite_conj_sigmaY]
  rw [hbond, hfield, hdef]

/-- When the duality defect sits on the final bond ($j + 1 = L - 1$), no $(j+1, j+2)$ bond exists,
so the local $z$-rotation on site `j.succ` transforms `dualityDefectHamiltonian L j b` directly
into $-\sum_{i \neq j} \sigma_i^x \sigma_{i+1}^x - \sum_{i \neq j+1} \sigma_i^z -
b \sigma_j^x \sigma_{j+1}^x$. -/
theorem zRotSite_conj_dualityDefectHamiltonian_last {L : ℕ} (j : Fin (L - 1))
    (hj : j.1 + 1 = L - 1) (b : ℂ) :
    zRotSite L (bondRight j) * dualityDefectHamiltonian L j b * (zRotSite L (bondRight j))ᴴ =
      - (∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i)) -
        (∑ i ∈ Finset.univ.erase (bondRight j), sigmaZ L i) -
        b • (sigmaX L (bondLeft j) * sigmaX L (bondRight j)) := by
  have hbond :
      (∑ i ∈ Finset.univ.erase j,
        (if i.1 = j.1 + 1 then -sigmaY L (bondLeft i) else sigmaX L (bondLeft i)) *
          sigmaX L (bondRight i)) =
      ∑ i ∈ Finset.univ.erase j, sigmaX L (bondLeft i) * sigmaX L (bondRight i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : i.1 ≠ j.1 + 1 := by omega
    rw [ite_eq_right hne]
  rw [zRotSite_conj_dualityDefectHamiltonian, hbond]

end DualityDefectRotation

end Papers.arxiv_2204_03601

end

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.FermionicFock
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian Slater-Determinant States and Wick's Theorem

Constructs the many-body Gaussian ground state $|\psi\rangle$ of an orthogonal single-particle
projector $P$ on `QuantumInformation.FermionicFock ι` via `QuantumInformation.slaterDet` and
`QuantumInformation.exists_slaterDet_oneRDM_eq`, proving the two-point correlation identities
(Eq. 2.2) and four-point Wick's theorem.
-/

public section

noncomputable section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2211_04510

/-- Occupied single-particle eigenmode indices $\lambda_m = 1$ of an orthogonal projector `P`. -/
def occupiedModeFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hHerm : P.IsHermitian) : Finset ι :=
  Finset.univ.filter fun m ↦ hHerm.eigenvalues m = 1

theorem occupiedModeFinset_def {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hHerm : P.IsHermitian) :
    occupiedModeFinset hHerm = Finset.univ.filter fun m ↦ hHerm.eigenvalues m = 1 := by
  rw [occupiedModeFinset]

theorem spectral_eq_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have hd : Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
    ext i j
    simp [Matrix.diagonal_apply]
  ext j k
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hd] using
    congrArg (fun M : Matrix ι ι ℂ ↦ M j k) hA.spectral_theorem

theorem star_eigenvectorUnitary_mul_self_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * A *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
    Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
  have hd : Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
    ext i j
    simp [Matrix.diagonal_apply]
  ext j k
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hd] using
    congrArg (fun M : Matrix ι ι ℂ ↦ M j k) hA.conjStarAlgAut_star_eigenvectorUnitary

private theorem projector_eigenvalue_zero_or_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (m : ι) :
    hHerm.eigenvalues m = 0 ∨ hHerm.eigenvalues m = 1 := by
  let U : Matrix ι ι ℂ := hHerm.eigenvectorUnitary
  have hdiag : (star U) * P * U = Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) :=
    star_eigenvectorUnitary_mul_self_mul hHerm
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hsq : ((star U) * P * U) * ((star U) * P * U) = (star U) * P * U := by
    calc
      ((star U) * P * U) * ((star U) * P * U)
        = (star U) * P * (U * star U) * P * U := by simp only [Matrix.mul_assoc]
      _ = (star U) * (P * P) * U := by
        rw [hUU]
        simp [Matrix.mul_assoc]
      _ = (star U) * P * U := by rw [hP]
  rw [hdiag, Matrix.diagonal_mul_diagonal] at hsq
  have hmm := congrArg (fun M : Matrix ι ι ℂ ↦ M m m) hsq
  simp only [Matrix.diagonal_apply_eq] at hmm
  have hreal : hHerm.eigenvalues m * hHerm.eigenvalues m = hHerm.eigenvalues m := by
    exact_mod_cast hmm
  have hfac : hHerm.eigenvalues m * (hHerm.eigenvalues m - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private theorem projector_trace_eq_card_occupied {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) :
    P.trace = ((occupiedModeFinset hHerm).card : ℂ) := by
  rw [hHerm.trace_eq_sum_eigenvalues]
  have hterm : ∀ m : ι, (hHerm.eigenvalues m : ℂ) =
      if m ∈ occupiedModeFinset hHerm then 1 else 0 := fun m ↦ by
    rcases projector_eigenvalue_zero_or_one hP hHerm m with h0 | h1
    · simp [occupiedModeFinset_def, h0]
    · simp [occupiedModeFinset_def, h1]
  refine (Finset.sum_congr rfl fun m _ ↦ hterm m).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private def gaussianStateData {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) :
    { v : Fin (occupiedModeFinset hHerm).card → EuclideanSpace ℂ ι //
        Orthonormal ℂ v ∧ QuantumInformation.oneRDM (QuantumInformation.slaterDet v) = P } :=
  let h := QuantumInformation.exists_slaterDet_oneRDM_eq hHerm hP
    (projector_trace_eq_card_occupied hP hHerm)
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Normalized Slater-determinant Gaussian ground state associated with an orthogonal projector
$P = P^2 = P^\dagger$ (Eq. 2.2), constructed via `QuantumInformation.slaterDet` and
`QuantumInformation.exists_slaterDet_oneRDM_eq`. -/
def gaussianState {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) :
    QuantumInformation.FermionicFock ι :=
  QuantumInformation.slaterDet (gaussianStateData hP hHerm).1

/-- The 1-RDM of `gaussianState hP hHerm` equals `P`. -/
@[simp]
theorem gaussianState_oneRDM {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) :
    QuantumInformation.oneRDM (gaussianState hP hHerm) = P :=
  (gaussianStateData hP hHerm).2.2

/-- The Gaussian ground state is normalized: $\langle\psi|\psi\rangle = 1$. -/
theorem gaussianState_norm_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) :
    ⟪gaussianState hP hHerm, gaussianState hP hHerm⟫_ℂ = 1 :=
  QuantumInformation.inner_slaterDet_self (gaussianStateData hP hHerm).2.1

/-- Two-point correlation matrix $\langle\psi|c_j^\dagger c_k|\psi\rangle = P_{kj}$
(Eq. 2.2). -/
theorem gaussianState_twoPoint_create_annihilate {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (j k : ι) :
    ⟪gaussianState hP hHerm,
      QuantumInformation.fermionCreate j
        (QuantumInformation.fermionAnnihilate k (gaussianState hP hHerm))⟫_ℂ = P k j := by
  simpa [QuantumInformation.oneRDM_apply] using
    congrArg (fun M : Matrix ι ι ℂ ↦ M k j) (gaussianState_oneRDM hP hHerm)

/-- Complementary two-point correlation matrix
$\langle\psi|c_j c_k^\dagger|\psi\rangle = \delta_{jk} - P_{jk}$ (Eq. 2.2). -/
theorem gaussianState_twoPoint_annihilate_create {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (j k : ι) :
    ⟪gaussianState hP hHerm,
      QuantumInformation.fermionAnnihilate j
        (QuantumInformation.fermionCreate k (gaussianState hP hHerm))⟫_ℂ =
      (if j = k then 1 else 0) - P j k := by
  have hcar := LinearMap.congr_fun
    (QuantumInformation.fermionCreate_annihilate_anticomm k j) (gaussianState hP hHerm)
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
  rw [eq_sub_of_add_eq' hcar, inner_sub_right,
    gaussianState_twoPoint_create_annihilate hP hHerm k j]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, LinearMap.id_apply, gaussianState_norm_sq hP hHerm]
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj]

/-- Wick's theorem for four-fermion ground state expectation values:
$\langle\psi|c_i^\dagger c_j c_k^\dagger c_l|\psi\rangle =
P_{ji} P_{lk} + P_{li}(\delta_{jk} - P_{jk})$. -/
theorem gaussianState_wick_four {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (i j k l : ι) :
    ⟪gaussianState hP hHerm,
      QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
        (QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate l
          (gaussianState hP hHerm))))⟫_ℂ =
      P j i * P l k + P l i * ((if j = k then 1 else 0) - P j k) := by
  let ψ := gaussianState hP hHerm
  have hcar := LinearMap.congr_fun
    (QuantumInformation.fermionCreate_annihilate_anticomm k j)
    (QuantumInformation.fermionAnnihilate l ψ)
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
  have hcomm := eq_sub_of_add_eq' hcar
  change ⟪ψ, QuantumInformation.fermionCreate i
    (QuantumInformation.fermionAnnihilate j
      (QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate l ψ)))⟫_ℂ = _
  rw [hcomm, map_sub, inner_sub_right]
  have hwick : ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionCreate k
      (QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionAnnihilate l ψ)))⟫_ℂ =
      P l i * P j k - P j i * P l k := by
    have hw := QuantumInformation.wick_slaterDet (gaussianStateData hP hHerm).2.1 i k j l
    rw [(gaussianStateData hP hHerm).2.2] at hw
    exact hw
  rw [hwick]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, LinearMap.id_apply]
    rw [gaussianState_twoPoint_create_annihilate hP hHerm i l]
    ring
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte, LinearMap.zero_apply, map_zero, inner_zero_right]
    ring

end Papers.arxiv_2211_04510

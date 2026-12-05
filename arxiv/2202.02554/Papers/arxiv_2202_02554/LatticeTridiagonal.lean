module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Confluences of
   exceptional points and a systematic classification of quantum catastrophes", arXiv:2202.02554
   (v1), https://arxiv.org/abs/2202.02554, DOI: https://doi.org/10.1038/s41598-022-07345-7.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Lattice Tridiagonal Hamiltonians, $\mathcal{PT}$-Symmetry, and the $6 \times 6$ Model

Formalization of the discrete-lattice finite-difference Schrödinger operator, its tridiagonal
matrix representation, anti-diagonal parity $\mathcal{PT}$-symmetry, and the introductory
$6 \times 6$ constant-interaction benchmark Hamiltonian from Sections 1, 2, and 3.2 of Miloslav
Znojil, *Confluences of exceptional points and a systematic classification of quantum catastrophes*
(`arXiv:2202.02554v1`).

## Main declarations

* `latticePoint`, `discreteSchrodingerOp`, `tridiagHam`,
  `discreteSchrodinger_iff_tridiagHam_mulVec`: equidistant grid, second-order finite-difference
  Schrödinger operator with Dirichlet boundary conditions, and exact equivalence with the
  tridiagonal eigenvalue problem $(H v)\psi = (h^2 E - 2)\psi$.
* `singularHOEnergy`, `singularHOEnergy_strictMono`: strictly increasing sequence of critical
  merger energies $E^{(EP2)}_m = 4m + 2$ of the regularized singular harmonic oscillator.
* `antiDiagUnit`, `IsPTSymmetric`, `IsPTSymmetric.charpoly_map_starRingEnd`,
  `IsPTSymmetric.isRoot_charpoly_star_iff`, `isPTSymmetric_tridiagHam_iff`: anti-diagonal spatial
  inversion operator $\mathcal{P}$, $\mathcal{PT}$-symmetry
  $\mathcal{P}\overline{H}\mathcal{P} = H$, conjugate symmetry of the characteristic polynomial
  and spectrum, and diagonal symmetry criterion for tridiagonal matrices.
* `ham6Const`, `isPTSymmetric_ham6Const`, `secularPoly6`, `ham6Const_charpoly_eval`,
  `ham6Const_six_distinct_real_roots`, `secularCubic6Disc`, `exists_exceptional_param_left`,
  `exists_exceptional_param_zero_eigenvalue`: the $6 \times 6$ constant-interaction
  $\mathcal{PT}$-symmetric Hamiltonian, its exact secular polynomial, six distinct real eigenvalues
  for $|w| \le 3/10$, and the two positive real exceptional-point couplings in $(3/10, 7/20)$ and
  $(1/2, 3/5)$.

## Source correspondence

* `parlme.tex` (`arXiv:2202.02554v1`):
  * Eqs. , ,  (Section 2.2): `singularHOEnergy`,
    `singularHOEnergy_zero`, `singularHOEnergy_succ`, `singularHOEnergy_strictMono`.
  * Eqs. , ,  (Section 3.2): `latticePoint`,
    `latticePoint_succ`, `discreteSchrodingerOp`, `tridiagHam`,
    `discreteSchrodinger_iff_tridiagHam_mulVec`.
  * Eq.  (Section 4.1): `antiDiagUnit`, `IsPTSymmetric`,
    `IsPTSymmetric.charpoly_map_starRingEnd`, `IsPTSymmetric.isRoot_charpoly_star_iff`,
    `isPTSymmetric_tridiagHam_iff`.
  * Section 3.2, $6 \times 6$ constant-interaction benchmark: `ham6Const`,
    `isPTSymmetric_ham6Const`, `secularPoly6`, `ham6Const_charpoly_eval`,
    `ham6Const_six_distinct_real_roots`, `secularCubic6Disc`, `exists_exceptional_param_left`,
    `exists_exceptional_param_zero_eigenvalue`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_02554

/-! ### Part 1: Discrete Lattice and Tridiagonal Schrödinger Operator -/

/-- Equidistant lattice coordinate $x_k = x_0 + k h$ on $\mathbb{R}$. -/
def latticePoint (x₀ h : ℝ) (k : ℕ) : ℝ :=
  x₀ + (k : ℝ) * h

@[simp]
theorem latticePoint_zero (x₀ h : ℝ) : latticePoint x₀ h 0 = x₀ := by
  simp [latticePoint]

@[simp]
theorem latticePoint_succ (x₀ h : ℝ) (k : ℕ) :
    latticePoint x₀ h (k + 1) = latticePoint x₀ h k + h := by
  simp [latticePoint]
  ring

/-- Second-order central finite-difference Schrödinger operator at interior grid index $k + 1$:
$-(\psi_{k+2} - 2\psi_{k+1} + \psi_k) / h^2 + V_{k+1} \psi_{k+1}$. -/
noncomputable def discreteSchrodingerOp {N : ℕ} (V : Fin (N + 2) → ℂ) (h : ℂ)
    (ψ : Fin (N + 2) → ℂ) (k : Fin N) : ℂ :=
  -(ψ k.succ.succ - 2 * ψ k.succ.castSucc + ψ k.castSucc.castSucc) / h ^ 2 +
    V k.succ.castSucc * ψ k.succ.castSucc

/-- Definitional expansion of `discreteSchrodingerOp`. -/
theorem discreteSchrodingerOp_def {N : ℕ} (V : Fin (N + 2) → ℂ) (h : ℂ) (ψ : Fin (N + 2) → ℂ)
    (k : Fin N) :
    discreteSchrodingerOp V h ψ k =
      -(ψ k.succ.succ - 2 * ψ k.succ.castSucc + ψ k.castSucc.castSucc) / h ^ 2 +
        V k.succ.castSucc * ψ k.succ.castSucc :=
  rfl

/-- Symmetric $N \times N$ tridiagonal Hamiltonian matrix with diagonal entries $v_i$,
sub- and superdiagonal entries $-1$, and $0$ elsewhere. -/
def tridiagHam {N : ℕ} (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then v i
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- Entrywise expansion of `tridiagHam`. -/
theorem tridiagHam_apply {N : ℕ} (v : Fin N → ℂ) (i j : Fin N) :
    tridiagHam v i j =
      if i = j then v i
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 :=
  rfl

@[simp]
theorem tridiagHam_apply_diag {N : ℕ} (v : Fin N → ℂ) (i : Fin N) :
    tridiagHam v i i = v i := by
  simp [tridiagHam]

@[simp]
theorem tridiagHam_apply_superdiag {N : ℕ} (v : Fin N → ℂ) {i j : Fin N} (h : i.1 + 1 = j.1) :
    tridiagHam v i j = -1 := by
  have hne : i ≠ j := fun hij ↦ by subst hij; omega
  simp [tridiagHam, hne, h]

@[simp]
theorem tridiagHam_apply_subdiag {N : ℕ} (v : Fin N → ℂ) {i j : Fin N} (h : j.1 + 1 = i.1) :
    tridiagHam v i j = -1 := by
  have hne : i ≠ j := fun hij ↦ by subst hij; omega
  simp [tridiagHam, hne, h]

@[simp]
theorem tridiagHam_apply_of_two_le_dist {N : ℕ} (v : Fin N → ℂ) {i j : Fin N}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) : tridiagHam v i j = 0 := by
  have hne : i ≠ j := fun hij ↦ by subst hij; omega
  have h1 : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  simp [tridiagHam, hne, h1]

@[simp]
theorem tridiagHam_transpose {N : ℕ} (v : Fin N → ℂ) :
    (tridiagHam v)ᵀ = tridiagHam v := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagHam, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : j ≠ i := Ne.symm hij
    simp only [hij, hij', ↓reduceIte, or_comm]

private lemma tridiagHam_mulVec_apply {N : ℕ} (v : Fin N → ℂ) (ψ : Fin (N + 2) → ℂ)
    (hψ0 : ψ 0 = 0) (hψN : ψ (Fin.last (N + 1)) = 0) (k : Fin N) :
    ((tridiagHam v).mulVec fun i ↦ ψ i.succ.castSucc) k =
      -ψ k.castSucc.castSucc + v k * ψ k.succ.castSucc - ψ k.succ.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hdiag : tridiagHam v k k * ψ k.succ.castSucc = v k * ψ k.succ.castSucc := by
    simp
  have hleft :
      (if hk : 0 < k.1 then
        tridiagHam v k ⟨k.1 - 1, by omega⟩ * ψ (⟨k.1 - 1, by omega⟩ : Fin N).succ.castSucc
      else 0) = -ψ k.castSucc.castSucc := by
    split_ifs with hk
    · have hsub : (⟨k.1 - 1, by omega⟩ : Fin N).1 + 1 = k.1 := by dsimp; omega
      have hidx : (⟨k.1 - 1, by omega⟩ : Fin N).succ.castSucc = k.castSucc.castSucc := by
        ext; dsimp; omega
      rw [tridiagHam_apply_subdiag v hsub, hidx]; ring
    · have hk0 : k.castSucc.castSucc = 0 := by ext; dsimp; omega
      rw [hk0, hψ0]; ring
  have hright :
      (if hk : k.1 + 1 < N then
        tridiagHam v k ⟨k.1 + 1, hk⟩ * ψ (⟨k.1 + 1, hk⟩ : Fin N).succ.castSucc
      else 0) = -ψ k.succ.succ := by
    split_ifs with hk
    · have hsup : k.1 + 1 = (⟨k.1 + 1, hk⟩ : Fin N).1 := rfl
      have hidx : (⟨k.1 + 1, hk⟩ : Fin N).succ.castSucc = k.succ.succ := by ext; simp
      rw [tridiagHam_apply_superdiag v hsup, hidx]; ring
    · have hkN : k.succ.succ = Fin.last (N + 1) := by ext; dsimp [Fin.last]; omega
      rw [hkN, hψN]; ring
  have hsum :
      (∑ j : Fin N, tridiagHam v k j * ψ j.succ.castSucc) =
        tridiagHam v k k * ψ k.succ.castSucc +
        (if hk : 0 < k.1 then
          tridiagHam v k ⟨k.1 - 1, by omega⟩ * ψ (⟨k.1 - 1, by omega⟩ : Fin N).succ.castSucc
        else 0) +
        (if hk : k.1 + 1 < N then
          tridiagHam v k ⟨k.1 + 1, hk⟩ * ψ (⟨k.1 + 1, hk⟩ : Fin N).succ.castSucc
        else 0) := by
    let S : Finset (Fin N) :=
      {k} ∪ (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else ∅) ∪
        (if hk : k.1 + 1 < N then {(⟨k.1 + 1, hk⟩ : Fin N)} else ∅)
    rw [← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    · have hdisj1 : Disjoint ({k} : Finset (Fin N))
          (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else ∅) := by
        split_ifs with hk <;> simp [Fin.ext_iff]; omega
      have hdisj2 : Disjoint
          ({k} ∪ (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else (∅ : Finset (Fin N))))
          (if hk : k.1 + 1 < N then {(⟨k.1 + 1, hk⟩ : Fin N)} else ∅) := by
        split_ifs with hk1 hk2 <;> simp [Fin.ext_iff]; omega
      simp only [S, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      congr 1
      · congr 1; split_ifs <;> simp
      · split_ifs <;> simp
    · intro j _ hjS
      have hdist : k.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ k.1 := by
        simp only [S, Finset.mem_union, Finset.mem_singleton] at hjS
        push Not at hjS
        obtain ⟨⟨hjk, hleft_ne⟩, hright_ne⟩ := hjS
        have h1 : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        have h2 : ¬ (0 < k.1 ∧ j.1 = k.1 - 1) := by
          rintro ⟨hk, h⟩
          have hj_eq : j = ⟨k.1 - 1, by omega⟩ := Fin.ext h
          rw [hj_eq] at hleft_ne
          simp [hk] at hleft_ne
        have h3 : ¬ (k.1 + 1 < N ∧ j.1 = k.1 + 1) := by
          rintro ⟨hk, h⟩
          have hj_eq : j = ⟨k.1 + 1, hk⟩ := Fin.ext h
          rw [hj_eq] at hright_ne
          simp [hk] at hright_ne
        have hjlt := j.isLt
        omega
      rw [tridiagHam_apply_of_two_le_dist v hdist, zero_mul]
  rw [hsum, hdiag, hleft, hright]
  ring

/-- **Reduction of the finite-difference Schrödinger equation to a tridiagonal eigenproblem**:
for nonzero grid spacing $h \neq 0$ and Dirichlet boundary values $\psi_0 = \psi_{N+1} = 0$, the
discrete Schrödinger equation $-\Delta_h \psi + V \psi = E \psi$ holds at every interior node if and
only if the interior vector $(\psi_1, \dots, \psi_N)$ is an eigenvector of the tridiagonal
Hamiltonian with diagonal $v_k = h^2 V_{k+1}$ and shifted spectral parameter $F = h^2 E - 2$. -/
theorem discreteSchrodinger_iff_tridiagHam_mulVec {N : ℕ} (V : Fin (N + 2) → ℂ)
    {h : ℂ} (hh : h ≠ 0) (ψ : Fin (N + 2) → ℂ)
    (hψ0 : ψ 0 = 0) (hψN : ψ (Fin.last (N + 1)) = 0) (E : ℂ) :
    (∀ k : Fin N, discreteSchrodingerOp V h ψ k = E * ψ k.succ.castSucc) ↔
      (tridiagHam fun i ↦ h ^ 2 * V i.succ.castSucc).mulVec (fun i ↦ ψ i.succ.castSucc) =
        (h ^ 2 * E - 2) • (fun i ↦ ψ i.succ.castSucc) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [discreteSchrodingerOp_def, Pi.smul_apply, smul_eq_mul,
    tridiagHam_mulVec_apply _ ψ hψ0 hψN k]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hmul := congrArg (fun z : ℂ ↦ h ^ 2 * z) hk
    rw [mul_add, mul_div_cancel₀ _ hh2] at hmul
    linear_combination hmul
  · apply mul_left_cancel₀ hh2
    rw [mul_add, mul_div_cancel₀ _ hh2]
    linear_combination hk

/-- Critical merger energies $E^{(EP2)}_m = 4m + 2$ ($m \in \mathbb{N}$) of the regularized
singular harmonic oscillator $V^{(HO)}(x) = x^2 - g / x^2$ at the confluent collapse coupling
$g = 1/4$. -/
def singularHOEnergy (m : ℕ) : ℝ :=
  4 * (m : ℝ) + 2

@[simp]
theorem singularHOEnergy_zero : singularHOEnergy 0 = 2 := by
  simp [singularHOEnergy]

theorem singularHOEnergy_succ (m : ℕ) :
    singularHOEnergy (m + 1) = singularHOEnergy m + 4 := by
  simp [singularHOEnergy]
  ring

/-- The critical merger energies $E^{(EP2)}_m = 4m + 2$ of the singular harmonic oscillator form a
strictly increasing sequence. -/
theorem singularHOEnergy_strictMono : StrictMono singularHOEnergy := by
  intro m n hmn
  simp only [singularHOEnergy]
  have hcast : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  linarith

/-! ### Part 2: Anti-Diagonal Parity Operator and $\mathcal{PT}$-Symmetry -/

/-- The $N \times N$ anti-diagonal unit (spatial parity) matrix $\mathcal{P}$ with entries
$\mathcal{P}_{i,j} = \delta_{i + j + 1, N}$. -/
def antiDiagUnit (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = N then 1 else 0

@[simp]
theorem antiDiagUnit_apply (N : ℕ) (i j : Fin N) :
    antiDiagUnit N i j = if i.1 + j.1 + 1 = N then 1 else 0 :=
  rfl

private lemma antiDiagUnit_apply_iff_rev {N : ℕ} (i j : Fin N) :
    i.1 + j.1 + 1 = N ↔ j = Fin.rev i := by
  rw [Fin.ext_iff, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma sum_antiDiagUnit_left {N : ℕ} (i : Fin N) (f : Fin N → ℂ) :
    (∑ k : Fin N, antiDiagUnit N i k * f k) = f (Fin.rev i) := by
  rw [Finset.sum_eq_single (Fin.rev i)
    (fun k _ hk ↦ by
      have h0 : ¬ (i.1 + k.1 + 1 = N) := by rwa [antiDiagUnit_apply_iff_rev]
      simp only [antiDiagUnit_apply, h0, ↓reduceIte, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have h1 : i.1 + (Fin.rev i).1 + 1 = N := (antiDiagUnit_apply_iff_rev i (Fin.rev i)).mpr rfl
  simp only [antiDiagUnit_apply, h1, ↓reduceIte, one_mul]

@[simp]
theorem antiDiagUnit_mul_self (N : ℕ) :
    antiDiagUnit N * antiDiagUnit N = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_antiDiagUnit_left, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have h1' : (Fin.rev i).1 + i.1 + 1 = N :=
      (antiDiagUnit_apply_iff_rev (Fin.rev i) i).mpr (Fin.rev_rev i).symm
    simp only [antiDiagUnit_apply, h1', ↓reduceIte]
  · have h0' : ¬ ((Fin.rev i).1 + j.1 + 1 = N) := by
      rw [antiDiagUnit_apply_iff_rev, Fin.rev_rev]
      exact Ne.symm hij
    simp only [antiDiagUnit_apply, hij, h0', ↓reduceIte]

/-- The anti-diagonal parity operator $\mathcal{P}$ is Hermitian ($\mathcal{P}^* = \mathcal{P}$). -/
theorem antiDiagUnit_isHermitian (N : ℕ) :
    (antiDiagUnit N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, antiDiagUnit_apply]
  have hcomm : j.1 + i.1 + 1 = N ↔ i.1 + j.1 + 1 = N := by omega
  simp only [hcomm]
  split_ifs <;> simp

@[simp]
theorem antiDiagUnit_conjTranspose (N : ℕ) :
    (antiDiagUnit N)ᴴ = antiDiagUnit N :=
  antiDiagUnit_isHermitian N

/-- The anti-diagonal parity operator $\mathcal{P}$ belongs to the complex unitary group
$\mathrm{U}(N)$. -/
theorem antiDiagUnit_isUnitary (N : ℕ) :
    antiDiagUnit N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, antiDiagUnit_conjTranspose,
    antiDiagUnit_mul_self]

/-- The anti-diagonal parity operator $\mathcal{P}$ is invertible in $M_N(\mathbb{C})$. -/
theorem isUnit_antiDiagUnit (N : ℕ) : IsUnit (antiDiagUnit N) :=
  isUnit_iff_exists.mpr ⟨antiDiagUnit N, antiDiagUnit_mul_self N, antiDiagUnit_mul_self N⟩

@[simp]
theorem antiDiagUnit_inv (N : ℕ) : (antiDiagUnit N)⁻¹ = antiDiagUnit N :=
  Matrix.inv_eq_left_inv (antiDiagUnit_mul_self N)

@[simp]
theorem antiDiagUnit_mulVec (N : ℕ) (v : Fin N → ℂ) (i : Fin N) :
    ((antiDiagUnit N).mulVec v) i = v (Fin.rev i) := by
  rw [Matrix.mulVec, dotProduct, sum_antiDiagUnit_left]

/-- A matrix $H \in M_N(\mathbb{C})$ is **$\mathcal{PT}$-symmetric** with respect to the
anti-diagonal spatial inversion $\mathcal{P}$ and complex-conjugation time reversal $\mathcal{T}$ if
$\mathcal{P} \overline{H} \mathcal{P} = H$. -/
def IsPTSymmetric {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  antiDiagUnit N * H.map (starRingEnd ℂ) * antiDiagUnit N = H

/-- Definitional expansion of `IsPTSymmetric`. -/
theorem isPTSymmetric_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    IsPTSymmetric H = (antiDiagUnit N * H.map (starRingEnd ℂ) * antiDiagUnit N = H) :=
  rfl

@[simp]
theorem isPTSymmetric_iff {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} :
    IsPTSymmetric H ↔ antiDiagUnit N * H.map (starRingEnd ℂ) * antiDiagUnit N = H :=
  Iff.rfl

/-- Every $\mathcal{PT}$-symmetric matrix has star-self-conjugate characteristic polynomial
$\overline{\chi_H}(X) = \chi_H(X)$. -/
theorem IsPTSymmetric.charpoly_map_starRingEnd {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (h : IsPTSymmetric H) : H.charpoly.map (starRingEnd ℂ) = H.charpoly := by
  rw [← Matrix.charpoly_map]
  conv_rhs => rw [← h]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, antiDiagUnit_mul_self, Matrix.one_mul]

/-- For a $\mathcal{PT}$-symmetric matrix $H \in M_N(\mathbb{C})$, $\overline{\mu}$ is a root of
$\chi_H$ if and only if $\mu$ is a root of $\chi_H$. -/
theorem IsPTSymmetric.isRoot_charpoly_star_iff {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (h : IsPTSymmetric H) (μ : ℂ) :
    Polynomial.IsRoot H.charpoly (star μ) ↔ Polynomial.IsRoot H.charpoly μ := by
  have heval : H.charpoly.eval (star μ) = star (H.charpoly.eval μ) := by
    conv_lhs => rw [← h.charpoly_map_starRingEnd]
    simpa only [starRingEnd_apply] using
      Polynomial.eval_map_apply (starRingEnd ℂ) μ (p := H.charpoly)
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, heval, star_eq_zero]

/-- Compatibility abbreviation forwarding `Matrix.IsPseudoHermitianWith` to
`PaperLib.Matrix.IsPseudoHermitianWith`. -/
abbrev _root_.Matrix.IsPseudoHermitianWith {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] (A η : Matrix n n R) : Prop :=
  PaperLib.Matrix.IsPseudoHermitianWith A η

/-- Any complex-symmetric ($H^T = H$) $\mathcal{PT}$-symmetric matrix is pseudo-Hermitian with
respect to the anti-diagonal metric $\mathcal{P}$. -/
theorem IsPTSymmetric.isPseudoHermitianWith_of_transpose_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hPT : IsPTSymmetric H) (hT : Hᵀ = H) :
    H.IsPseudoHermitianWith (antiDiagUnit N) := by
  rw [isPTSymmetric_iff] at hPT
  refine ⟨antiDiagUnit_isHermitian N, isUnit_antiDiagUnit N, ?_⟩
  have hH : Hᴴ = H.map (starRingEnd ℂ) := by
    change Hᵀ.map (starRingEnd ℂ) = H.map (starRingEnd ℂ)
    rw [hT]
  rw [hH, antiDiagUnit_inv]
  conv_rhs => rw [← hPT]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, antiDiagUnit_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, antiDiagUnit_mul_self, Matrix.mul_one]

private lemma antiDiagUnit_conj_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (antiDiagUnit N * M * antiDiagUnit N) i j = M (Fin.rev i) (Fin.rev j) := by
  rw [Matrix.mul_apply]
  have hrow :
      (∑ k : Fin N, (antiDiagUnit N * M) i k * antiDiagUnit N k j) =
        (antiDiagUnit N * M) i (Fin.rev j) := by
    have hcomm :
        (∑ k : Fin N, (antiDiagUnit N * M) i k * antiDiagUnit N k j) =
          ∑ k : Fin N, antiDiagUnit N j k * (antiDiagUnit N * M) i k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, antiDiagUnit_apply, antiDiagUnit_apply, add_comm j.1 k.1]
    rw [hcomm, sum_antiDiagUnit_left]
  rw [hrow, Matrix.mul_apply, sum_antiDiagUnit_left]

/-- **Diagonal $\mathcal{PT}$-symmetry criterion**: a tridiagonal Hamiltonian `tridiagHam v` is
$\mathcal{PT}$-symmetric if and only if $v_{N - 1 - i}^* = v_i$ for every $i \in \mathrm{Fin}\,N$.
-/
theorem isPTSymmetric_tridiagHam_iff {N : ℕ} (v : Fin N → ℂ) :
    IsPTSymmetric (tridiagHam v) ↔ ∀ i : Fin N, star (v (Fin.rev i)) = v i := by
  rw [isPTSymmetric_iff]
  refine ⟨fun h i ↦ ?_, fun hv ↦ ?_⟩
  · have hii := congrFun (congrFun h i) i
    simpa [antiDiagUnit_conj_apply] using hii
  · ext i j
    simp only [antiDiagUnit_conj_apply, Matrix.map_apply, starRingEnd_apply]
    by_cases hij : i = j
    · subst hij; simpa using hv i
    · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
      have hadj :
          ((Fin.rev i).1 + 1 = (Fin.rev j).1 ∨
            (Fin.rev j).1 + 1 = (Fin.rev i).1) ↔
            (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
        simp only [Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        omega
      simp only [tridiagHam, Matrix.of_apply, hrev_ne, hij, ↓reduceIte, hadj]
      split_ifs <;> simp

/-! ### Part 3: The $6 \times 6$ Constant-Interaction Benchmark Hamiltonian -/

/-- Introductory $6 \times 6$ constant-interaction non-Hermitian tridiagonal Hamiltonian
$H^{(6)}(w) = \mathrm{tridiag}(-iw, -iw, -iw, iw, iw, iw)$ with off-diagonal couplings $-1$. -/
def ham6Const (w : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  tridiagHam fun i : Fin 6 ↦ if i.1 < 3 then -Complex.I * w else Complex.I * w

/-- Definitional expansion of `ham6Const`. -/
theorem ham6Const_def (w : ℂ) :
    ham6Const w =
      tridiagHam fun i : Fin 6 ↦ if i.1 < 3 then -Complex.I * w else Complex.I * w :=
  rfl

/-- For every real coupling $w \in \mathbb{R}$, `ham6Const w` is $\mathcal{PT}$-symmetric. -/
theorem isPTSymmetric_ham6Const (w : ℝ) : IsPTSymmetric (ham6Const w) := by
  rw [ham6Const_def, isPTSymmetric_tridiagHam_iff]
  intro i
  fin_cases i <;> simp [Fin.rev]

/-- For every real coupling $w \in \mathbb{R}$, `ham6Const w` is pseudo-Hermitian with respect to
`antiDiagUnit 6`. -/
theorem ham6Const_isPseudoHermitianWith (w : ℝ) :
    (ham6Const w).IsPseudoHermitianWith (antiDiagUnit 6) :=
  IsPTSymmetric.isPseudoHermitianWith_of_transpose_eq
    (isPTSymmetric_ham6Const w) (tridiagHam_transpose _)

/-- Exact secular polynomial
$P^{(6)}(F, w) = F^6 + (3w^2 - 5)F^4 + (3w^4 - 2w^2 + 6)F^2 + (w^6 + 3w^4 + 2w^2 - 1)$
of `ham6Const w`. -/
def secularPoly6 (F w : ℂ) : ℂ :=
  F ^ 6 + (3 * w ^ 2 - 5) * F ^ 4 + (3 * w ^ 4 - 2 * w ^ 2 + 6) * F ^ 2 +
    (w ^ 6 + 3 * w ^ 4 + 2 * w ^ 2 - 1)

private def tridiagUnitOff {N : ℕ} (d : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then d i
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

private lemma scalar_sub_tridiagHam {N : ℕ} (F : ℂ) (v : Fin N → ℂ) :
    Matrix.scalar (Fin N) F - tridiagHam v = tridiagUnitOff fun i ↦ F - v i := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.scalar_apply, tridiagUnitOff]
  · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, zero_sub,
      tridiagHam, Matrix.of_apply, hij, ↓reduceIte, tridiagUnitOff]
    split_ifs <;> simp

private lemma det_tridiagUnitOff_succ_succ {n : ℕ} (d : Fin (n + 2) → ℂ) :
    (tridiagUnitOff d).det =
      d 0 * (tridiagUnitOff (d ∘ Fin.succ)).det -
        (tridiagUnitOff (d ∘ Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      (∑ i : Fin n,
        (-1 : ℂ) ^ (i.succ.succ : ℕ) * tridiagUnitOff d i.succ.succ 0 *
          ((tridiagUnitOff d).submatrix i.succ.succ.succAbove Fin.succ).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : tridiagUnitOff d i.succ.succ 0 = 0 := by
      simp [tridiagUnitOff, Fin.ext_iff]
    rw [h0, mul_zero, zero_mul]
  have hsub0 :
      (tridiagUnitOff d).submatrix (Fin.succAbove 0) Fin.succ = tridiagUnitOff (d ∘ Fin.succ) := by
    ext a b
    rw [Matrix.submatrix_apply, Fin.succAbove_zero]
    by_cases hab : a = b
    · subst hab; simp [tridiagUnitOff]
    · have hab' : Fin.succ a ≠ Fin.succ b := (Fin.succ_injective _).ne hab
      simp [tridiagUnitOff, hab, hab']
  have hd0 : tridiagUnitOff d 0 0 = d 0 := by simp [tridiagUnitOff]
  have hd10 : tridiagUnitOff d (Fin.succ 0) 0 = 1 := by simp [tridiagUnitOff, Fin.ext_iff]
  have hminor1 :
      ((tridiagUnitOff d).submatrix (Fin.succ 0).succAbove Fin.succ).det =
        (tridiagUnitOff (d ∘ Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrowtail :
        (∑ j : Fin n,
          (-1 : ℂ) ^ (j.succ : ℕ) *
            ((tridiagUnitOff d).submatrix (Fin.succ 0).succAbove Fin.succ) 0 j.succ *
            (((tridiagUnitOff d).submatrix (Fin.succ 0).succAbove Fin.succ).submatrix
              Fin.succ j.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ((tridiagUnitOff d).submatrix (Fin.succ 0).succAbove Fin.succ) 0 j.succ = 0 := by
        simp [tridiagUnitOff, Fin.succAbove, Fin.ext_iff]
      rw [h0, mul_zero, zero_mul]
    have h00 : ((tridiagUnitOff d).submatrix (Fin.succ 0).succAbove Fin.succ) 0 0 = 1 := by
      simp [tridiagUnitOff, Fin.succAbove, Fin.ext_iff]
    have hsub1 :
        (((tridiagUnitOff d).submatrix (Fin.succ 0).succAbove Fin.succ).submatrix
          Fin.succ (Fin.succAbove 0)) = tridiagUnitOff (d ∘ Fin.succ ∘ Fin.succ) := by
      ext a b
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero]
      by_cases hab : a = b
      · subst hab; simp [tridiagUnitOff]
      · have hab' : a.succ.succ ≠ b.succ.succ := by simp [Fin.ext_iff, Fin.ext_iff.ne.mp hab]
        simp [tridiagUnitOff, hab, hab']
    rw [hrowtail, add_zero, h00, hsub1]
    simp
  rw [htail, add_zero, hd0, hd10, hsub0, hminor1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  ring

private lemma det_tridiagUnitOff_six (d : Fin 6 → ℂ) :
    (tridiagUnitOff d).det =
      d 0 * (d 1 * (d 2 * (d 3 * (d 4 * d 5 - 1) - d 5) - (d 4 * d 5 - 1)) -
        (d 3 * (d 4 * d 5 - 1) - d 5)) -
      (d 2 * (d 3 * (d 4 * d 5 - 1) - d 5) - (d 4 * d 5 - 1)) := by
  have h1 (e : Fin 1 → ℂ) : (tridiagUnitOff e).det = e 0 := by
    rw [Matrix.det_fin_one]; simp [tridiagUnitOff]
  have h2 (e : Fin 2 → ℂ) : (tridiagUnitOff e).det = e 0 * e 1 - 1 := by
    rw [det_tridiagUnitOff_succ_succ, h1, Matrix.det_fin_zero]; rfl
  have h3 (e : Fin 3 → ℂ) : (tridiagUnitOff e).det = e 0 * (e 1 * e 2 - 1) - e 2 := by
    rw [det_tridiagUnitOff_succ_succ, h2, h1]; rfl
  have h4 (e : Fin 4 → ℂ) :
      (tridiagUnitOff e).det = e 0 * (e 1 * (e 2 * e 3 - 1) - e 3) - (e 2 * e 3 - 1) := by
    rw [det_tridiagUnitOff_succ_succ, h3, h2]; rfl
  have h5 (e : Fin 5 → ℂ) :
      (tridiagUnitOff e).det =
        e 0 * (e 1 * (e 2 * (e 3 * e 4 - 1) - e 4) - (e 3 * e 4 - 1)) -
          (e 2 * (e 3 * e 4 - 1) - e 4) := by
    rw [det_tridiagUnitOff_succ_succ, h4, h3]; rfl
  rw [det_tridiagUnitOff_succ_succ, h5, h4]
  rfl

/-- Evaluation of the characteristic polynomial of `ham6Const w` equals `secularPoly6 F w`
for all $F, w \in \mathbb{C}$. -/
theorem ham6Const_charpoly_eval (F w : ℂ) :
    (ham6Const w).charpoly.eval F = secularPoly6 F w := by
  rw [Matrix.eval_charpoly, ham6Const_def, scalar_sub_tridiagHam, det_tridiagUnitOff_six]
  have hv0 : ((0 : Fin 6).1 < 3) := by decide
  have hv1 : ((1 : Fin 6).1 < 3) := by decide
  have hv2 : ((2 : Fin 6).1 < 3) := by decide
  have hv3 : ¬ ((3 : Fin 6).1 < 3) := by decide
  have hv4 : ¬ ((4 : Fin 6).1 < 3) := by decide
  have hv5 : ¬ ((5 : Fin 6).1 < 3) := by decide
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  have hi6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = -1 := by rw [Complex.I_sq]; ring
  simp only [hv0, hv1, hv2, hv3, hv4, hv5, ↓reduceIte, secularPoly6]
  ring_nf
  simp only [Complex.I_sq, hi4, hi6]
  ring

/-- Reduced cubic polynomial $P_3(u, w) = u^3 + (3w^2 - 5)u^2 + (3w^4 - 2w^2 + 6)u +
(w^6 + 3w^4 + 2w^2 - 1)$ governing $u = F^2$ in `secularPoly6 F w`. -/
def secularCubic6 (u w : ℝ) : ℝ :=
  u ^ 3 + (3 * w ^ 2 - 5) * u ^ 2 + (3 * w ^ 4 - 2 * w ^ 2 + 6) * u +
    (w ^ 6 + 3 * w ^ 4 + 2 * w ^ 2 - 1)

private lemma secularPoly6_ofReal (F w : ℝ) :
    secularPoly6 (F : ℂ) (w : ℂ) = ((secularCubic6 (F ^ 2) w : ℝ) : ℂ) := by
  simp only [secularPoly6, secularCubic6, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma sq_le_nine_hundredths {w : ℝ} (hw : |w| ≤ 3 / 10) :
    w ^ 2 ≤ 9 / 100 := by
  have habs : |w| ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by nlinarith [abs_nonneg w]
  rw [sq_abs] at habs
  linarith

/-- For $|w| \le 3/10$, the reduced cubic `secularCubic6 · w` is strictly negative at $u = 0$. -/
theorem secularCubic6_zero_neg {w : ℝ} (hw : |w| ≤ 3 / 10) :
    secularCubic6 0 w < 0 := by
  have hs0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hs1 : w ^ 2 ≤ 9 / 100 := sq_le_nine_hundredths hw
  have hs2 : w ^ 4 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith
  have hs3 : w ^ 6 ≤ (9 / 100 : ℝ) ^ 3 := by nlinarith
  simp only [secularCubic6]
  linarith

/-- For every $w \in \mathbb{R}$, the reduced cubic `secularCubic6 · w` is strictly positive at
$u = 1/4$. -/
theorem secularCubic6_quarter_pos (w : ℝ) :
    0 < secularCubic6 (1 / 4) w := by
  have hs0 : 0 ≤ w ^ 2 := sq_nonneg w
  simp only [secularCubic6]
  nlinarith [sq_nonneg (w ^ 2)]

/-- For $|w| \le 3/10$, the reduced cubic `secularCubic6 · w` is strictly negative at $u = 2$. -/
theorem secularCubic6_two_neg {w : ℝ} (hw : |w| ≤ 3 / 10) :
    secularCubic6 2 w < 0 := by
  have hs0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hs1 : w ^ 2 ≤ 9 / 100 := sq_le_nine_hundredths hw
  have hs2 : w ^ 4 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith
  have hs3 : w ^ 6 ≤ (9 / 100 : ℝ) ^ 3 := by nlinarith
  have hexp : secularCubic6 2 w = -1 + 10 * w ^ 2 + 9 * w ^ 4 + w ^ 6 := by
    simp only [secularCubic6]
    ring
  rw [hexp]
  linarith

/-- For every $w \in \mathbb{R}$, the reduced cubic `secularCubic6 · w` is strictly positive at
$u = 4$. -/
theorem secularCubic6_four_pos (w : ℝ) :
    0 < secularCubic6 4 w := by
  have hs0 : 0 ≤ w ^ 2 := sq_nonneg w
  simp only [secularCubic6]
  nlinarith [sq_nonneg (w ^ 2)]

private lemma continuous_secularCubic6 (w : ℝ) : Continuous (fun u : ℝ ↦ secularCubic6 u w) := by
  unfold secularCubic6
  fun_prop

private lemma exists_root_Ioo_of_neg_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
  refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩, hfx⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_root_Ioo_of_pos_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < f a) (hb : f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩
  refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩, hfx⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- **Real-spectrum regime of `ham6Const w` for $|w| \le 3/10$**: sign changes of the reduced cubic
on $0 < 1/4 < 2 < 4$ yield three positive roots $u_1 < u_2 < u_3$ and hence six strictly
increasing real eigenvalues $-\sqrt{u_3} < -\sqrt{u_2} < -\sqrt{u_1} < \sqrt{u_1} < \sqrt{u_2} <
\sqrt{u_3}$ of `ham6Const w`. -/
theorem ham6Const_six_distinct_real_roots {w : ℝ} (hw : |w| ≤ 3 / 10) :
    ∃ r : Fin 6 → ℝ, StrictMono r ∧
      ∀ k : Fin 6,
        secularPoly6 (r k : ℂ) w = 0 ∧ Polynomial.IsRoot (ham6Const w).charpoly (r k : ℂ) := by
  obtain ⟨u₁, hu₁, hfu₁⟩ := exists_root_Ioo_of_neg_pos (continuous_secularCubic6 w)
    (by norm_num) (secularCubic6_zero_neg hw) (secularCubic6_quarter_pos w)
  obtain ⟨u₂, hu₂, hfu₂⟩ := exists_root_Ioo_of_pos_neg (continuous_secularCubic6 w)
    (by norm_num) (secularCubic6_quarter_pos w) (secularCubic6_two_neg hw)
  obtain ⟨u₃, hu₃, hfu₃⟩ := exists_root_Ioo_of_neg_pos (continuous_secularCubic6 w)
    (by norm_num) (secularCubic6_two_neg hw) (secularCubic6_four_pos w)
  have hu1_pos : 0 < u₁ := hu₁.1
  have hu12 : u₁ < u₂ := lt_trans hu₁.2 hu₂.1
  have hu23 : u₂ < u₃ := lt_trans hu₂.2 hu₃.1
  have hs1_pos : 0 < Real.sqrt u₁ := Real.sqrt_pos.mpr hu1_pos
  have hs12 : Real.sqrt u₁ < Real.sqrt u₂ := Real.sqrt_lt_sqrt hu1_pos.le hu12
  have hs23 : Real.sqrt u₂ < Real.sqrt u₃ := Real.sqrt_lt_sqrt (lt_trans hu1_pos hu12).le hu23
  let r : Fin 6 → ℝ := fun
    | 0 => -Real.sqrt u₃
    | 1 => -Real.sqrt u₂
    | 2 => -Real.sqrt u₁
    | 3 => Real.sqrt u₁
    | 4 => Real.sqrt u₂
    | 5 => Real.sqrt u₃
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [r] <;> linarith
  · intro k
    have hsq : r k ^ 2 = u₁ ∨ r k ^ 2 = u₂ ∨ r k ^ 2 = u₃ := by
      fin_cases k <;> simp [r, Real.sq_sqrt hu1_pos.le, Real.sq_sqrt (lt_trans hu1_pos hu12).le,
        Real.sq_sqrt (lt_trans (lt_trans hu1_pos hu12) hu23).le]
    have hcub : secularCubic6 (r k ^ 2) w = 0 := by
      rcases hsq with h | h | h <;> rw [h] <;> assumption
    have hsec : secularPoly6 (r k : ℂ) w = 0 := by
      rw [secularPoly6_ofReal, hcub, Complex.ofReal_zero]
    refine ⟨hsec, ?_⟩
    rw [Polynomial.IsRoot.def, ham6Const_charpoly_eval, hsec]

/-- Discriminant $\Delta(w)$ of the reduced cubic `secularCubic6 · w`, whose real zeros locate the
coalescence of pairs of nonzero eigenvalues of `ham6Const w`. -/
def secularCubic6Disc (w : ℝ) : ℝ :=
  let a := 3 * w ^ 2 - 5
  let b := 3 * w ^ 4 - 2 * w ^ 2 + 6
  let c := w ^ 6 + 3 * w ^ 4 + 2 * w ^ 2 - 1
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c

/-- Closed-form polynomial expansion $\Delta(w) = 49 - 392 w^2 - 560 w^4 - 2048 w^6$. -/
theorem secularCubic6Disc_eq (w : ℝ) :
    secularCubic6Disc w = 49 - 392 * w ^ 2 - 560 * w ^ 4 - 2048 * w ^ 6 := by
  simp only [secularCubic6Disc]
  ring

private lemma continuous_secularCubic6Disc : Continuous secularCubic6Disc := by
  unfold secularCubic6Disc
  fun_prop

/-- Existence of the inner positive exceptional-point coupling $w_1 \in (3/10, 7/20)$
($w_1 \approx 0.32214$, cited as $0.32215$ in `arXiv:2202.02554v1`) where the cubic discriminant
of `ham6Const` vanishes and nonzero eigenvalue pairs merge. -/
theorem exists_exceptional_param_left :
    ∃ w₁ ∈ Set.Ioo (3 / 10 : ℝ) (7 / 20), secularCubic6Disc w₁ = 0 := by
  refine exists_root_Ioo_of_pos_neg continuous_secularCubic6Disc (by norm_num) ?_ ?_
  · rw [secularCubic6Disc_eq]; norm_num
  · rw [secularCubic6Disc_eq]; norm_num

/-- Existence of the outer positive exceptional-point coupling $w_2 \in (1/2, 3/5)$
($w_2 \approx 0.56984$, where $w_2^6 + 3w_2^4 + 2w_2^2 - 1 = 0$) at which the central eigenvalues
of `ham6Const w₂` coalesce at $F = 0$. -/
theorem exists_exceptional_param_zero_eigenvalue :
    ∃ w₂ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 5),
      secularPoly6 0 (w₂ : ℂ) = 0 ∧ Polynomial.IsRoot (ham6Const w₂).charpoly 0 := by
  have hcont : Continuous (fun w : ℝ ↦ secularCubic6 0 w) := by
    unfold secularCubic6
    fun_prop
  obtain ⟨w₂, hw₂, h0⟩ := exists_root_Ioo_of_neg_pos hcont (a := (1 / 2 : ℝ)) (b := (3 / 5 : ℝ))
    (by norm_num) (by simp only [secularCubic6]; norm_num) (by simp only [secularCubic6]; norm_num)
  refine ⟨w₂, hw₂, ?_⟩
  have hsec : secularPoly6 (0 : ℂ) (w₂ : ℂ) = 0 := by
    have hof := secularPoly6_ofReal 0 w₂
    simpa [h0] using hof
  refine ⟨hsec, ?_⟩
  rw [Polynomial.IsRoot.def, ham6Const_charpoly_eval, hsec]

end Papers.arxiv_2202_02554

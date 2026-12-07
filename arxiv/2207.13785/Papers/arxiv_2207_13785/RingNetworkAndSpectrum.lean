module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Budzinski, Tung T. Nguyen,
Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, and Lyle E. Muller,
"Analytical prediction of specific spatiotemporal patterns in nonlinear oscillator networks with
distance-dependent time delays", arXiv:2207.13785 (v2), https://arxiv.org/abs/2207.13785
(DOI: 10.1103/PhysRevResearch.5.013159). Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Papers.arxiv_2207_13785.DelayOperator

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ring Network Geometry, Circulant Delay Operator, and Spectral Rotation

This module formalizes the periodic ring graph $\mathfrak{G}_{RG}$ with $k$-nearest-neighbor
coupling and distance-dependent time delays $\tau_{ij} = d_{ij} / \nu$, the Hadamard and
entrywise-exponential circulant closure of the complex delay operator
$W = \epsilon e^{-\mathrm{i}\eta} \circ A$, simultaneous unitary discrete Fourier diagonalization
of $\epsilon A$ and $W$, exact real and imaginary cosine eigenvalue formulas, opposite-mode
spectral degeneracy $\lambda_{-k}(W) = \lambda_k(W)$, synchronous-mode dominance without delay,
and delay-induced traveling-wave mode selection.

## Main declarations

- `ringDist`, `ringDist_self`, `ringDist_symm`, `ringDist_eq_zero_iff`, `ringDist_le_half`,
  `ringDist_eq_zero_sub`, `ringDist_zero_neg`: periodic ring geodesic distance
  $d_{ij} = \min(|i - j|, N - |i - j|)$ on $\mathrm{Fin}\,N$ and its cyclic translation invariance.
- `ringGraphAdj`, `ringDelayMatrix`, `ringDelayOperator`, `ringGraphAdj_eq_rowCirculant`,
  `ringDelayMatrix_eq_rowCirculant`, `isSymm_ringGraphAdj`, `isSymm_ringDelayMatrix`:
  undirected $k$-nearest-neighbor ring network $\mathfrak{G}_{RG}$, distance-dependent delay
  matrix $\tau_{ij} = d_{ij}/\nu$, and ring delay operator.
- `expHadamard`, `circulant_hadamard`, `rowCirculant_hadamard`, `expHadamard_circulant`,
  `expHadamard_rowCirculant`, `circulantDelayGen`, `delayOperatorMatrix_rowCirculant`,
  `ringDelayOperator_eq_rowCirculant`, `isSymm_ringDelayOperator`: entrywise matrix exponential
  $e^{\circ c A}$, Hadamard and entrywise-exponential circulant closure (Appendix B, Proposition 1),
  and circulant symmetry preservation under the delay operator.
- `nonDelayedCirculant_eq_dft_diag`, `delayedCirculant_eq_dft_diag`,
  `nonDelayedCirculantEigenvalue_re`, `nonDelayedCirculantEigenvalue_im_eq_zero`,
  `delayedCirculantEigenvalue_eq_sum_cos`, `delayedCirculantEigenvalue_re`,
  `delayedCirculantEigenvalue_im`, `delayedCirculantEigenvalue_neg`,
  `nonDelayedCirculantEigenvalue_re_le_zero`: simultaneous DFT diagonalization (Appendix C) and
  delay-induced rotation of eigenvalues in the complex plane (Section III).
- `ringGraph_delay_induced_wave_dominance`: analytical witness on $\mathfrak{G}_{RG}$
  ($N = 6, k = 2$) showing that zero delay selects the synchronous mode $k = 0$ uniquely while
  heterogeneous distance-dependent delays rotate the spectrum into the complex plane so the
  opposite-chirality traveling-wave modes $k = 1$ and $k = 5 = -1$ strictly dominate all other
  modes in real part.

## Source correspondence

Corresponds to Section II (lines 95–111), Section III (lines 152–167), Appendix B
(Proposition 1), and Appendix C (Eqs. (16)–(17)) of `arXiv:2207.13785v2`:
- Periodic ring graph $\mathfrak{G}_{RG}$ and $\tau_{ij} = d_{ij} / \nu$ (line 95): `ringDist`,
  `ringGraphAdj`, `ringDelayMatrix`, `ringDelayOperator`.
- Circulant Hadamard and entrywise exponential closure: `expHadamard`,
  `circulant_hadamard`, `rowCirculant_hadamard`, `expHadamard_circulant`,
  `expHadamard_rowCirculant`, `circulantDelayGen`, `delayOperatorMatrix_rowCirculant`,
  `ringDelayOperator_eq_rowCirculant`.
- Simultaneous DFT diagonalization and eigenvalue cosine formulas:
  `nonDelayedCirculant_eq_dft_diag`, `delayedCirculant_eq_dft_diag`,
  `delayedCirculantEigenvalue_eq_sum_cos`, `delayedCirculantEigenvalue_re`,
  `delayedCirculantEigenvalue_im`.
- Eigenvalue rotation, opposite-mode degeneracy $\lambda_{-k} = \lambda_k$, and wave mode
  dominance (lines 156–167): `delayedCirculantEigenvalue_neg`,
  `nonDelayedCirculantEigenvalue_re_le_zero`, `ringGraph_delay_induced_wave_dominance`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_13785

section RingGeometry

/-- Periodic ring distance $d_{ij} = \min(|i - j|, N - |i - j|)$ between nodes
$i, j : \mathrm{Fin}\,N$ on a one-dimensional ring of $N$ nodes with periodic boundary
conditions. -/
def ringDist (N : ℕ) (i j : Fin N) : ℕ :=
  let d := ((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ))
  min d (N - d)

theorem ringDist_def (N : ℕ) (i j : Fin N) :
    ringDist N i j =
      let d := ((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ))
      min d (N - d) := by
  rfl

@[simp]
theorem ringDist_self (N : ℕ) (i : Fin N) : ringDist N i i = 0 := by
  simp [ringDist]

theorem ringDist_symm (N : ℕ) (i j : Fin N) : ringDist N i j = ringDist N j i := by
  simp only [ringDist]
  have hd : ((i : ℕ) - (j : ℕ)) + ((j : ℕ) - (i : ℕ)) =
      ((j : ℕ) - (i : ℕ)) + ((i : ℕ) - (j : ℕ)) := by omega
  rw [hd]

theorem ringDist_eq_zero_iff {N : ℕ} (i j : Fin N) : ringDist N i j = 0 ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [ringDist, Fin.ext_iff]
  omega

theorem ringDist_le_half {N : ℕ} (i j : Fin N) : 2 * ringDist N i j ≤ N := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [ringDist]
  omega

/-- Cyclic translation invariance of the periodic ring distance on $\mathrm{Fin}\,N$:
$d_{i, j} = d_{0, j - i}$. -/
theorem ringDist_eq_zero_sub {N : ℕ} [NeZero N] (i j : Fin N) :
    ringDist N i j = ringDist N 0 (j - i) := by
  have hi := i.isLt
  have hj := j.isLt
  have hsub : ((j - i : Fin N) : ℕ) = (N - (i : ℕ) + (j : ℕ)) % N := Fin.val_sub j i
  simp only [ringDist, Fin.val_zero, tsub_zero, zero_tsub, zero_add, hsub]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hmod : (N - (i : ℕ) + (j : ℕ)) % N = (j : ℕ) - (i : ℕ) := by
      have h1 : N - (i : ℕ) + (j : ℕ) = ((j : ℕ) - (i : ℕ)) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · have hmod : (N - (i : ℕ) + (j : ℕ)) % N = N - ((i : ℕ) - (j : ℕ)) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod]
    omega

/-- Reflection symmetry of the ring distance profile around the origin: $d_{0, -j} = d_{0, j}$. -/
theorem ringDist_zero_neg {N : ℕ} [NeZero N] (j : Fin N) :
    ringDist N 0 (-j) = ringDist N 0 j := by
  have h := ringDist_eq_zero_sub j 0
  rw [zero_sub] at h
  rw [← h, ringDist_symm]

/-- Adjacency matrix of the undirected $k$-nearest-neighbor ring graph $\mathfrak{G}_{RG}$ on
$N$ nodes: $A_{ij} = 1$ if $0 < d_{ij} \le k$ and $0$ otherwise. -/
def ringGraphAdj (N k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if 0 < ringDist N i j ∧ ringDist N i j ≤ k then 1 else 0

theorem ringGraphAdj_apply (N k : ℕ) (i j : Fin N) :
    ringGraphAdj N k i j = if 0 < ringDist N i j ∧ ringDist N i j ≤ k then 1 else 0 := by
  rfl

/-- Generating row vector of the $k$-nearest-neighbor ring graph $\mathfrak{G}_{RG}$. -/
def ringGraphGen (N k : ℕ) [NeZero N] : Fin N → ℝ :=
  fun m ↦ if 0 < ringDist N 0 m ∧ ringDist N 0 m ≤ k then 1 else 0

theorem ringGraphGen_apply (N k : ℕ) [NeZero N] (m : Fin N) :
    ringGraphGen N k m = if 0 < ringDist N 0 m ∧ ringDist N 0 m ≤ k then 1 else 0 := by
  rfl

theorem ringGraphGen_neg (N k : ℕ) [NeZero N] (m : Fin N) :
    ringGraphGen N k (-m) = ringGraphGen N k m := by
  simp [ringGraphGen, ringDist_zero_neg]

theorem ringGraphGen_nonneg (N k : ℕ) [NeZero N] (m : Fin N) :
    0 ≤ ringGraphGen N k m := by
  simp only [ringGraphGen]
  split_ifs <;> norm_num

theorem ringGraphAdj_eq_rowCirculant (N k : ℕ) [NeZero N] :
    ringGraphAdj N k = Matrix.rowCirculant (ringGraphGen N k) := by
  ext i j
  simp [ringGraphAdj, Matrix.rowCirculant_apply, ringGraphGen, ringDist_eq_zero_sub i j]

theorem isSymm_ringGraphAdj (N k : ℕ) : (ringGraphAdj N k).IsSymm := by
  ext i j
  simp [ringGraphAdj, ringDist_symm]

/-- Distance-dependent time-delay matrix $\tau_{ij} = d_{ij} / \nu$ on the periodic ring of
$N$ nodes with conduction speed $\nu$. -/
noncomputable def ringDelayMatrix (N : ℕ) (ν : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (ringDist N i j : ℝ) / ν

theorem ringDelayMatrix_apply (N : ℕ) (ν : ℝ) (i j : Fin N) :
    ringDelayMatrix N ν i j = (ringDist N i j : ℝ) / ν := by
  rfl

/-- Generating row vector of the distance-dependent ring time-delay matrix. -/
noncomputable def ringDelayGen (N : ℕ) [NeZero N] (ν : ℝ) : Fin N → ℝ :=
  fun m ↦ (ringDist N 0 m : ℝ) / ν

theorem ringDelayGen_apply (N : ℕ) [NeZero N] (ν : ℝ) (m : Fin N) :
    ringDelayGen N ν m = (ringDist N 0 m : ℝ) / ν := by
  rfl

theorem ringDelayGen_neg (N : ℕ) [NeZero N] (ν : ℝ) (m : Fin N) :
    ringDelayGen N ν (-m) = ringDelayGen N ν m := by
  simp [ringDelayGen, ringDist_zero_neg]

theorem ringDelayMatrix_eq_rowCirculant (N : ℕ) [NeZero N] (ν : ℝ) :
    ringDelayMatrix N ν = Matrix.rowCirculant (ringDelayGen N ν) := by
  ext i j
  simp [ringDelayMatrix, Matrix.rowCirculant_apply, ringDelayGen, ringDist_eq_zero_sub i j]

theorem isSymm_ringDelayMatrix (N : ℕ) (ν : ℝ) : (ringDelayMatrix N ν).IsSymm := by
  ext i j
  simp [ringDelayMatrix, ringDist_symm]

/-- Complex delay-operator matrix $W = \epsilon e^{-\mathrm{i}\omega_0 \tau} \circ A$ on the
$k$-nearest-neighbor ring network $\mathfrak{G}_{RG}$ with conduction speed $\nu$. -/
noncomputable def ringDelayOperator (N k : ℕ) (ε ω₀ ν : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  delayOperatorMatrix ε (phaseLagMatrix ω₀ (ringDelayMatrix N ν)) (ringGraphAdj N k)

theorem ringDelayOperator_def (N k : ℕ) (ε ω₀ ν : ℝ) :
    ringDelayOperator N k ε ω₀ ν =
      delayOperatorMatrix ε (phaseLagMatrix ω₀ (ringDelayMatrix N ν)) (ringGraphAdj N k) := by
  rfl

end RingGeometry

section HadamardAndExpClosure

/-- Entrywise (Hadamard) matrix exponential $e^{\circ c A}$ over $\mathbb{C}$, defined
entrywise by $(i, j) \mapsto \exp(c A_{ij})$. -/
noncomputable def expHadamard {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map fun x ↦ Complex.exp (c * x)

theorem expHadamard_def {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    expHadamard c A = A.map fun x ↦ Complex.exp (c * x) := by
  rfl

@[simp, grind =]
theorem expHadamard_apply {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) (i : m) (j : n) :
    expHadamard c A i j = Complex.exp (c * A i j) := by
  rfl

@[simp]
theorem expHadamard_zero_left {m n : Type*} (A : Matrix m n ℂ) :
    expHadamard 0 A = Matrix.of 1 := by
  ext i j
  simp [expHadamard_apply]

@[simp]
theorem expHadamard_zero_right {m n : Type*} (c : ℂ) :
    expHadamard c (0 : Matrix m n ℂ) = Matrix.of 1 := by
  ext i j
  simp [expHadamard_apply]

theorem expHadamard_add_left {m n : Type*} (c₁ c₂ : ℂ) (A : Matrix m n ℂ) :
    expHadamard (c₁ + c₂) A = expHadamard c₁ A ⊙ expHadamard c₂ A := by
  ext i j
  simp [expHadamard_apply, add_mul, Complex.exp_add]

theorem expHadamard_add_right {m n : Type*} (c : ℂ) (A B : Matrix m n ℂ) :
    expHadamard c (A + B) = expHadamard c A ⊙ expHadamard c B := by
  ext i j
  simp [expHadamard_apply, mul_add, Complex.exp_add]

theorem expHadamard_smul_left {m n : Type*} (c₁ c₂ : ℂ) (A : Matrix m n ℂ) :
    expHadamard (c₁ * c₂) A = expHadamard c₁ (c₂ • A) := by
  ext i j
  simp [expHadamard_apply, mul_assoc]

@[simp]
theorem transpose_expHadamard {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    (expHadamard c A)ᵀ = expHadamard c Aᵀ := by
  rfl

@[simp]
theorem conjTranspose_expHadamard {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    (expHadamard c A)ᴴ = expHadamard (star c) Aᴴ := by
  ext i j
  simp [expHadamard_apply, RCLike.star_def, ← Complex.exp_conj]

theorem isSymm_expHadamard {m : Type*} (c : ℂ) {A : Matrix m m ℂ} (hA : A.IsSymm) :
    (expHadamard c A).IsSymm := by
  rw [Matrix.IsSymm, transpose_expHadamard, hA.eq]

theorem expHadamard_ofReal_map {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    expHadamard (c : ℂ) (A.map Complex.ofReal) =
      (A.map fun x ↦ Real.exp (c * x)).map Complex.ofReal := by
  ext i j
  simp [expHadamard_apply, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Hadamard product closure for column-circulant matrices:
$\mathrm{circ}(v) \circ \mathrm{circ}(w) = \mathrm{circ}(v \odot w)$. -/
theorem circulant_hadamard {α n : Type*} [Mul α] [Sub n] (v w : n → α) :
    Matrix.circulant v ⊙ Matrix.circulant w = Matrix.circulant (fun i ↦ v i * w i) := by
  ext i j
  simp [Matrix.circulant_apply]

/-- Hadamard product closure for row-circulant matrices:
$C(a) \circ C(b) = C(i \mapsto a_i b_i)$. -/
theorem rowCirculant_hadamard {R : Type*} [Mul R] {n : ℕ} (a b : Fin n → R) :
    Matrix.rowCirculant a ⊙ Matrix.rowCirculant b =
      Matrix.rowCirculant (fun j ↦ a j * b j) := by
  ext i j
  simp [Matrix.rowCirculant_apply]

/-- Entrywise-exponential closure for column-circulant matrices:
$e^{\circ c\,\mathrm{circ}(v)} = \mathrm{circ}(i \mapsto e^{c v_i})$. -/
@[simp, grind =]
theorem expHadamard_circulant {n : Type*} [Sub n] (c : ℂ) (v : n → ℂ) :
    expHadamard c (Matrix.circulant v) = Matrix.circulant (fun i ↦ Complex.exp (c * v i)) := by
  rfl

/-- Entrywise-exponential closure for row-circulant matrices:
$e^{\circ c\,C(a)} = C(j \mapsto e^{c a_j})$. -/
@[simp, grind =]
theorem expHadamard_rowCirculant {n : ℕ} (c : ℂ) (a : Fin n → ℂ) :
    expHadamard c (Matrix.rowCirculant a) =
      Matrix.rowCirculant (fun j ↦ Complex.exp (c * a j)) := by
  ext i j
  simp [expHadamard_apply, Matrix.rowCirculant_apply]

end HadamardAndExpClosure

section CirculantDelaySpectrum

private lemma exp_neg_two_pi_I_fin {N : ℕ} [NeZero N] (k j : Fin N) :
    Complex.exp (-2 * Real.pi * Complex.I * ((-k : Fin N) : ℂ) * (j : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hk : (k : ℕ) = 0
  · obtain rfl : k = 0 := Fin.ext hk
    simp
  · have hklt := k.isLt
    have hneg : (((-k : Fin N) : ℕ) : ℂ) = (N : ℂ) - (k : ℂ) := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hklt.le]
    rw [hneg, show -2 * Real.pi * Complex.I * ((N : ℂ) - (k : ℂ)) * (j : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hNne]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma dftCirculantEigenvalue_neg_of_even {N : ℕ} {h : Fin N → ℂ}
    (hh : ∀ j : Fin N, h (-j) = h j) (k : Fin N) :
    Matrix.dftCirculantEigenvalue h (-k) = Matrix.dftCirculantEigenvalue h k := by
  rw [← Matrix.dftCirculantEigenvalue_comp_neg]
  congr 1
  ext j
  exact hh j

private lemma dftCirculantEigenvalue_eq_sum_cos_of_even {N : ℕ} [NeZero N] {h : Fin N → ℂ}
    (hh : ∀ j : Fin N, h (-j) = h j) (k : Fin N) :
    Matrix.dftCirculantEigenvalue h k =
      ∑ j : Fin N, h j * Complex.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
  have hneg : Matrix.dftCirculantEigenvalue h (-k) =
      ∑ j : Fin N,
        h j * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by
    rw [Matrix.dftCirculantEigenvalue_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [exp_neg_two_pi_I_fin]
  have havg : Matrix.dftCirculantEigenvalue h k =
      (Matrix.dftCirculantEigenvalue h k + Matrix.dftCirculantEigenvalue h (-k)) / 2 := by
    rw [dftCirculantEigenvalue_neg_of_even hh k]
    ring
  rw [havg, Matrix.dftCirculantEigenvalue_def, hneg, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcos : Complex.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
      (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))) / 2 := by
    rw [Complex.cos]
    push_cast
    congr 1
    ring_nf
  rw [hcos, ← mul_add, mul_div_assoc]

private lemma re_dftCirculantEigenvalue_le_re_zero_of_nonneg {N : ℕ} [NeZero N]
    {a : Fin N → ℝ} (hnn : ∀ j : Fin N, 0 ≤ a j) (k : Fin N) :
    (Matrix.dftCirculantEigenvalue (fun j ↦ (a j : ℂ)) k).re ≤
      (Matrix.dftCirculantEigenvalue (fun j ↦ (a j : ℂ)) 0).re := by
  have hnorm :
      ‖Matrix.dftCirculantEigenvalue (fun j ↦ (a j : ℂ)) k‖ ≤ ∑ j : Fin N, a j := by
    rw [Matrix.dftCirculantEigenvalue_def]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hexp :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
          ((-2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg (hnn j)]
  have hre0 :
      (Matrix.dftCirculantEigenvalue (fun j ↦ (a j : ℂ)) 0).re = ∑ j : Fin N, a j := by
    rw [Matrix.dftCirculantEigenvalue_apply_zero, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (hnorm.trans_eq hre0.symm)

/-- Generating vector $w_j = \epsilon e^{-\mathrm{i}\omega_0 d_j} a_j$ of the circulant delay
operator $W = \epsilon e^{-\mathrm{i}\omega_0 \tau} \circ A$ for row-circulant delay generator
$d$ and row-circulant adjacency generator $a$. -/
noncomputable def circulantDelayGen {N : ℕ} (ε ω₀ : ℝ) (d a : Fin N → ℝ) : Fin N → ℂ :=
  fun j ↦ (ε : ℂ) * Complex.exp (-Complex.I * ((ω₀ * d j : ℝ) : ℂ)) * (a j : ℂ)

theorem circulantDelayGen_def {N : ℕ} (ε ω₀ : ℝ) (d a : Fin N → ℝ) :
    circulantDelayGen ε ω₀ d a =
      fun j ↦ (ε : ℂ) * Complex.exp (-Complex.I * ((ω₀ * d j : ℝ) : ℂ)) * (a j : ℂ) := by
  rfl

@[simp, grind =]
theorem circulantDelayGen_apply {N : ℕ} (ε ω₀ : ℝ) (d a : Fin N → ℝ) (j : Fin N) :
    circulantDelayGen ε ω₀ d a j =
      (ε : ℂ) * Complex.exp (-Complex.I * ((ω₀ * d j : ℝ) : ℂ)) * (a j : ℂ) := by
  rfl

/-- Symmetry preservation for the circulant delay generator: if both $d$ and $a$ are even on
$\mathrm{Fin}\,N$, then $w_{-j} = w_j$. -/
theorem circulantDelayGen_neg_of_even {N : ℕ} (ε ω₀ : ℝ) {d a : Fin N → ℝ}
    (hd : ∀ j : Fin N, d (-j) = d j) (ha : ∀ j : Fin N, a (-j) = a j) (j : Fin N) :
    circulantDelayGen ε ω₀ d a (-j) = circulantDelayGen ε ω₀ d a j := by
  simp [circulantDelayGen_apply, hd j, ha j]

/-- Hadamard and entrywise-exponential circulant closure: for any row-circulant delay matrix
$\tau = C(d)$ and row-circulant adjacency matrix $A = C(a)$, the complex delay operator
$W = \epsilon e^{-\mathrm{i}\omega_0 \tau} \circ A$ is row-circulant with generating vector
`circulantDelayGen ε ω₀ d a`. -/
theorem delayOperatorMatrix_rowCirculant {N : ℕ} (ε ω₀ : ℝ) (d a : Fin N → ℝ) :
    delayOperatorMatrix ε (phaseLagMatrix ω₀ (Matrix.rowCirculant d)) (Matrix.rowCirculant a) =
      Matrix.rowCirculant (circulantDelayGen ε ω₀ d a) := by
  have hlag :
      Matrix.of (fun i j : Fin N ↦
          Complex.exp (-Complex.I * (phaseLagMatrix ω₀ (Matrix.rowCirculant d) i j : ℂ))) =
        expHadamard (-Complex.I * (ω₀ : ℂ))
          ((Matrix.rowCirculant d).map Complex.ofReal) := by
    ext i j
    simp [expHadamard_apply, phaseLagMatrix_apply, mul_assoc]
  have hcirc_d :
      ((Matrix.rowCirculant d).map Complex.ofReal) =
        Matrix.rowCirculant (fun j : Fin N ↦ (d j : ℂ)) := by
    ext i j
    simp [Matrix.rowCirculant_apply]
  have hcirc_a :
      ((Matrix.rowCirculant a).map Complex.ofReal) =
        Matrix.rowCirculant (fun j : Fin N ↦ (a j : ℂ)) := by
    ext i j
    simp [Matrix.rowCirculant_apply]
  rw [delayOperatorMatrix_def, hlag, hcirc_d, hcirc_a, expHadamard_rowCirculant,
    rowCirculant_hadamard, ← Matrix.rowCirculant_smul]
  congr 1
  ext j
  simp [circulantDelayGen_apply, mul_assoc]

/-- The delay-operator matrix on the periodic ring network $\mathfrak{G}_{RG}$ is row-circulant
and complex-symmetric. -/
theorem ringDelayOperator_eq_rowCirculant (N k : ℕ) [NeZero N] (ε ω₀ ν : ℝ) :
    ringDelayOperator N k ε ω₀ ν =
      Matrix.rowCirculant (circulantDelayGen ε ω₀ (ringDelayGen N ν) (ringGraphGen N k)) := by
  rw [ringDelayOperator_def, ringDelayMatrix_eq_rowCirculant, ringGraphAdj_eq_rowCirculant,
    delayOperatorMatrix_rowCirculant]

theorem isSymm_ringDelayOperator (N k : ℕ) (ε ω₀ ν : ℝ) :
    (ringDelayOperator N k ε ω₀ ν).IsSymm := by
  exact isSymm_delayOperatorMatrix
    (by
      rw [phaseLagMatrix_def, Matrix.IsSymm, Matrix.transpose_smul,
        (isSymm_ringDelayMatrix N ν).eq])
    (isSymm_ringGraphAdj N k)

/-- Simultaneous unitary DFT diagonalization of the non-delayed circulant coupling matrix
$\epsilon A = \epsilon C(a)$ for $N \ge 1$. -/
theorem nonDelayedCirculant_eq_dft_diag {N : ℕ} [NeZero N] (ε : ℝ) (a : Fin N → ℝ) :
    (ε : ℂ) • (Matrix.rowCirculant a).map Complex.ofReal =
      Matrix.dftMatrix N *
        Matrix.diagonal (Matrix.dftCirculantEigenvalue (fun j ↦ ((ε * a j : ℝ) : ℂ))) *
        (Matrix.dftMatrix N)ᴴ := by
  have hmat :
      (ε : ℂ) • (Matrix.rowCirculant a).map Complex.ofReal =
        Matrix.rowCirculant (fun j ↦ ((ε * a j : ℝ) : ℂ)) := by
    ext i j
    simp [Matrix.rowCirculant_apply]
  rw [hmat, Matrix.rowCirculant_eq_dftMatrix_mul_diagonal]

/-- Simultaneous unitary DFT diagonalization of the delayed circulant operator
$W = \epsilon e^{-\mathrm{i}\omega_0 C(d)} \circ C(a)$ for $N \ge 1$, sharing the exact same
unitary eigenvector matrix `Matrix.dftMatrix N` as the non-delayed network. -/
theorem delayedCirculant_eq_dft_diag {N : ℕ} [NeZero N] (ε ω₀ : ℝ) (d a : Fin N → ℝ) :
    delayOperatorMatrix ε (phaseLagMatrix ω₀ (Matrix.rowCirculant d)) (Matrix.rowCirculant a) =
      Matrix.dftMatrix N *
        Matrix.diagonal (Matrix.dftCirculantEigenvalue (circulantDelayGen ε ω₀ d a)) *
        (Matrix.dftMatrix N)ᴴ := by
  rw [delayOperatorMatrix_rowCirculant, Matrix.rowCirculant_eq_dftMatrix_mul_diagonal]

/-- For a symmetric real circulant coupling vector $a$, every non-delayed eigenvalue of
$\epsilon C(a)$ is purely real. -/
theorem nonDelayedCirculantEigenvalue_im_eq_zero {N : ℕ} (ε : ℝ) {a : Fin N → ℝ}
    (ha : ∀ j : Fin N, a (-j) = a j) (k : Fin N) :
    (Matrix.dftCirculantEigenvalue (fun j ↦ ((ε * a j : ℝ) : ℂ)) k).im = 0 := by
  have hev : ∀ j : Fin N, (ε * a (-j)) = ε * a j := fun j ↦ by simp [ha j]
  exact Matrix.im_dftCirculantEigenvalue_eq_zero_of_symm hev k

/-- Real cosine formula for non-delayed circulant eigenvalues:
$\lambda_k^{\mathrm{nd}} = \epsilon \sum_{j=0}^{N-1} a_j \cos(2\pi k j / N)$. -/
theorem nonDelayedCirculantEigenvalue_re {N : ℕ} (ε : ℝ) {a : Fin N → ℝ}
    (ha : ∀ j : Fin N, a (-j) = a j) (k : Fin N) :
    (Matrix.dftCirculantEigenvalue (fun j ↦ ((ε * a j : ℝ) : ℂ)) k).re =
      ε * ∑ j : Fin N, a j * Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
  have hev : ∀ j : Fin N, (ε * a (-j)) = ε * a j := fun j ↦ by simp [ha j]
  change (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ (fun j ↦ ε * a j)) k).re = _
  rw [Matrix.dftCirculantEigenvalue_eq_sum_cos_of_symm hev k, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Complex cosine expansion of the delay-operator eigenvalues for symmetric circulant networks:
$\lambda_k(W) = \sum_{j=0}^{N-1} \epsilon e^{-\mathrm{i}\omega_0 d_j} a_j \cos(2\pi k j / N)$. -/
theorem delayedCirculantEigenvalue_eq_sum_cos {N : ℕ} [NeZero N] (ε ω₀ : ℝ) {d a : Fin N → ℝ}
    (hd : ∀ j : Fin N, d (-j) = d j) (ha : ∀ j : Fin N, a (-j) = a j) (k : Fin N) :
    Matrix.dftCirculantEigenvalue (circulantDelayGen ε ω₀ d a) k =
      ∑ j : Fin N,
        circulantDelayGen ε ω₀ d a j *
          Complex.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) :=
  dftCirculantEigenvalue_eq_sum_cos_of_even (circulantDelayGen_neg_of_even ε ω₀ hd ha) k

/-- Real part of the delay-operator eigenvalue $\lambda_k(W)$, showing the distance-dependent
cosine phase rotation $\cos(\omega_0 d_j)$ weighting each spatial Fourier cosine mode. -/
theorem delayedCirculantEigenvalue_re {N : ℕ} [NeZero N] (ε ω₀ : ℝ) {d a : Fin N → ℝ}
    (hd : ∀ j : Fin N, d (-j) = d j) (ha : ∀ j : Fin N, a (-j) = a j) (k : Fin N) :
    (Matrix.dftCirculantEigenvalue (circulantDelayGen ε ω₀ d a) k).re =
      ε * ∑ j : Fin N,
        a j * Real.cos (ω₀ * d j) * Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
  rw [delayedCirculantEigenvalue_eq_sum_cos ε ω₀ hd ha k, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * ((ω₀ * d j : ℝ) : ℂ)) =
        Complex.exp (((-(ω₀ * d j) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  have hcos :
      Complex.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
        ((Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
    push_cast
    rfl
  simp only [circulantDelayGen_apply, hexp, hcos, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg]
  ring

/-- Imaginary part of the delay-operator eigenvalue $\lambda_k(W)$, showing the rotation into the
complex plane generated by $\sin(\omega_0 d_j)$. -/
theorem delayedCirculantEigenvalue_im {N : ℕ} [NeZero N] (ε ω₀ : ℝ) {d a : Fin N → ℝ}
    (hd : ∀ j : Fin N, d (-j) = d j) (ha : ∀ j : Fin N, a (-j) = a j) (k : Fin N) :
    (Matrix.dftCirculantEigenvalue (circulantDelayGen ε ω₀ d a) k).im =
      -ε * ∑ j : Fin N,
        a j * Real.sin (ω₀ * d j) * Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
  rw [delayedCirculantEigenvalue_eq_sum_cos ε ω₀ hd ha k, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * ((ω₀ * d j : ℝ) : ℂ)) =
        Complex.exp (((-(ω₀ * d j) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  have hcos :
      Complex.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
        ((Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
    push_cast
    rfl
  simp only [circulantDelayGen_apply, hexp, hcos, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- Opposite-mode spectral degeneracy: for every symmetric circulant network with symmetric
delays, the opposite wave modes $k$ and $-k$ have identical complex eigenvalues
$\lambda_{-k}(W) = \lambda_k(W)$ (and hence identical real parts). -/
theorem delayedCirculantEigenvalue_neg {N : ℕ} (ε ω₀ : ℝ) {d a : Fin N → ℝ}
    (hd : ∀ j : Fin N, d (-j) = d j) (ha : ∀ j : Fin N, a (-j) = a j) (k : Fin N) :
    Matrix.dftCirculantEigenvalue (circulantDelayGen ε ω₀ d a) (-k) =
      Matrix.dftCirculantEigenvalue (circulantDelayGen ε ω₀ d a) k :=
  dftCirculantEigenvalue_neg_of_even (circulantDelayGen_neg_of_even ε ω₀ hd ha) k

/-- Non-delayed synchronous-mode dominance: for any nonnegative circulant network ($a_j \ge 0$)
with attractive coupling $\epsilon \ge 0$, no mode can exceed the synchronous mode $k = 0$ in real
part: $\mathrm{Re}(\lambda_k^{\mathrm{nd}}) \le \mathrm{Re}(\lambda_0^{\mathrm{nd}})$. -/
theorem nonDelayedCirculantEigenvalue_re_le_zero {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)
    {a : Fin N → ℝ} (ha : ∀ j : Fin N, 0 ≤ a j) (k : Fin N) :
    (Matrix.dftCirculantEigenvalue (fun j ↦ ((ε * a j : ℝ) : ℂ)) k).re ≤
      (Matrix.dftCirculantEigenvalue (fun j ↦ ((ε * a j : ℝ) : ℂ)) 0).re :=
  re_dftCirculantEigenvalue_le_re_zero_of_nonneg (fun j ↦ mul_nonneg hε (ha j)) k

end CirculantDelaySpectrum

section TravelingWaveSelectionWitness

/-- Analytical mechanism of delay-induced traveling-wave mode selection on $\mathfrak{G}_{RG}$:
on the $N = 6$, $k = 2$ ring network with $\epsilon = 1$, $\omega_0 = \pi / 3$, and $\nu = 1$
($\tau_{ij} = d_{ij}$, heterogeneous across active neighbors $d_1 = 1 \ne 2 = d_2$):
1. Without delay ($\tau = 0$), every eigenvalue is purely real and the synchronous mode $k = 0$
   strictly dominates all other modes ($\lambda_0^{\mathrm{nd}} = 4 > 0 \ge \lambda_m^{\mathrm{nd}}$
   for all $m \ne 0$).
2. With distance-dependent time delays, the eigenvalues rotate into the complex plane (e.g.,
   $\mathrm{Im}(\lambda_0(W)) = -2\sqrt{3} \ne 0$), and the degenerate opposite-chirality
   traveling-wave modes $k = 1$ and $k = 5 = -1$ satisfy
   $\lambda_5(W) = \lambda_1(W)$ with $\mathrm{Re}(\lambda_1(W)) = \mathrm{Re}(\lambda_5(W)) = 1$,
   strictly dominating every other mode $m \notin \{1, 5\}$ in real part
   ($\mathrm{Re}(\lambda_0(W)) = \mathrm{Re}(\lambda_2(W)) = \mathrm{Re}(\lambda_4(W)) = 0$ and
   $\mathrm{Re}(\lambda_3(W)) = -2$). -/
theorem ringGraph_delay_induced_wave_dominance :
    let a := ringGraphGen 6 2
    let d := ringDelayGen 6 1
    let lamND := Matrix.dftCirculantEigenvalue (fun j ↦ ((1 * a j : ℝ) : ℂ))
    let lamD := Matrix.dftCirculantEigenvalue (circulantDelayGen 1 (Real.pi / 3) d a)
    a 1 = 1 ∧ a 2 = 1 ∧ d 1 ≠ d 2 ∧
    (lamND 0).re = 4 ∧
    (∀ m : Fin 6, (lamND m).im = 0) ∧
    (∀ m : Fin 6, m ≠ 0 → (lamND m).re < (lamND 0).re) ∧
    (lamD 0).re = 0 ∧
    (lamD 0).im = -2 * Real.sqrt 3 ∧
    (lamD 0).im ≠ 0 ∧
    (lamD 1).re = 1 ∧
    (lamD 5).re = 1 ∧
    lamD 5 = lamD 1 ∧
    (∀ m : Fin 6, m ≠ 1 → m ≠ 5 → (lamD m).re < (lamD 1).re ∧ (lamD m).re < (lamD 5).re) := by
  intro a d lamND lamD
  have ha_val : a = ![0, 1, 1, 0, 1, 1] := by
    ext j
    fin_cases j <;> simp [a, ringGraphGen, ringDist]
  have hd_val : d = ![0, 1, 2, 3, 2, 1] := by
    ext j
    fin_cases j <;> simp [d, ringDelayGen, ringDist]
  have ha_even : ∀ j : Fin 6, a (-j) = a j := ringGraphGen_neg 6 2
  have hd_even : ∀ j : Fin 6, d (-j) = d j := ringDelayGen_neg 6 1
  have ha1 : a 1 = 1 := by simp [ha_val]
  have ha2 : a 2 = 1 := by simp [ha_val]
  have hd_het : d 1 ≠ d 2 := by simp [hd_val]
  have hcos1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hcos1]
  have hcos4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, hcos1]
  have hcos5 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, hcos1]
  have hcos8 : Real.cos (8 * Real.pi / 3) = -(1 / 2) := by
    rw [show 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi, hcos2]
  have hcos10 : Real.cos (10 * Real.pi / 3) = -(1 / 2) := by
    rw [show 10 * Real.pi / 3 = 4 * Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi, hcos4]
  have hcos2pi : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hcos4pi : Real.cos (4 * Real.pi) = 1 := by
    rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, hcos2pi]
  have hcos5pi : Real.cos (5 * Real.pi) = -1 := by
    have h3pi : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    rw [show 5 * Real.pi = 3 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, h3pi]
  have hsin1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hsin1]
  have hv3 : ((3 : Fin 6) : ℝ) = 3 := by norm_num
  have hv4 : ((4 : Fin 6) : ℝ) = 4 := by norm_num
  have hv5 : ((5 : Fin 6) : ℝ) = 5 := by norm_num
  have hND0 : (lamND 0).re = 4 := by
    rw [nonDelayedCirculantEigenvalue_re 1 ha_even 0, Fin.sum_univ_six, ha_val]
    simp
    norm_num
  have hND1 : (lamND 1).re = 0 := by
    rw [nonDelayedCirculantEigenvalue_re 1 ha_even 1, Fin.sum_univ_six, ha_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Fin.val_two]
    rw [hv4, hv5]
    have ha : 2 * Real.pi * 1 * 1 / 6 = Real.pi / 3 := by ring
    have hb : 2 * Real.pi * 1 * 2 / 6 = 2 * Real.pi / 3 := by ring
    have hc : 2 * Real.pi * 1 * 4 / 6 = 4 * Real.pi / 3 := by ring
    have hd : 2 * Real.pi * 1 * 5 / 6 = 5 * Real.pi / 3 := by ring
    rw [ha, hb, hc, hd, hcos1, hcos2, hcos4, hcos5]
    norm_num
  have hND2 : (lamND 2).re = -2 := by
    rw [nonDelayedCirculantEigenvalue_re 1 ha_even 2, Fin.sum_univ_six, ha_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Fin.val_two]
    rw [hv4, hv5]
    have ha : 2 * Real.pi * 2 * 1 / 6 = 2 * Real.pi / 3 := by ring
    have hb : 2 * Real.pi * 2 * 2 / 6 = 4 * Real.pi / 3 := by ring
    have hc : 2 * Real.pi * 2 * 4 / 6 = 8 * Real.pi / 3 := by ring
    have hd : 2 * Real.pi * 2 * 5 / 6 = 10 * Real.pi / 3 := by ring
    rw [ha, hb, hc, hd, hcos2, hcos4, hcos8, hcos10]
    norm_num
  have hND3 : (lamND 3).re = 0 := by
    rw [nonDelayedCirculantEigenvalue_re 1 ha_even 3, Fin.sum_univ_six, ha_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Fin.val_two]
    rw [hv3, hv4, hv5]
    have ha : 2 * Real.pi * 3 * 1 / 6 = Real.pi := by ring
    have hb : 2 * Real.pi * 3 * 2 / 6 = 2 * Real.pi := by ring
    have hc : 2 * Real.pi * 3 * 4 / 6 = 4 * Real.pi := by ring
    have hd : 2 * Real.pi * 3 * 5 / 6 = 5 * Real.pi := by ring
    rw [ha, hb, hc, hd, Real.cos_pi, hcos2pi, hcos4pi, hcos5pi]
    norm_num
  have hND4 : (lamND 4).re = -2 := by
    have h4neg : (4 : Fin 6) = -(2 : Fin 6) := by decide
    dsimp only [lamND]
    rw [h4neg, dftCirculantEigenvalue_neg_of_even (fun j ↦ by simp [ha_even j]) 2, hND2]
  have hND5 : (lamND 5).re = 0 := by
    have h5neg : (5 : Fin 6) = -(1 : Fin 6) := by decide
    dsimp only [lamND]
    rw [h5neg, dftCirculantEigenvalue_neg_of_even (fun j ↦ by simp [ha_even j]) 1, hND1]
  have hND_im : ∀ m : Fin 6, (lamND m).im = 0 :=
    fun m ↦ nonDelayedCirculantEigenvalue_im_eq_zero 1 ha_even m
  have hND_dom : ∀ m : Fin 6, m ≠ 0 → (lamND m).re < (lamND 0).re := by
    intro m hm
    fin_cases m
    · exact False.elim (hm rfl)
    · change (lamND 1).re < (lamND 0).re; linarith [hND0, hND1]
    · change (lamND 2).re < (lamND 0).re; linarith [hND0, hND2]
    · change (lamND 3).re < (lamND 0).re; linarith [hND0, hND3]
    · change (lamND 4).re < (lamND 0).re; linarith [hND0, hND4]
    · change (lamND 5).re < (lamND 0).re; linarith [hND0, hND5]
  have hD0_re : (lamD 0).re = 0 := by
    rw [delayedCirculantEigenvalue_re 1 (Real.pi / 3) hd_even ha_even 0, Fin.sum_univ_six,
      ha_val, hd_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Nat.cast_ofNat]
    have hw2 : Real.pi / 3 * 2 = 2 * Real.pi / 3 := by ring
    rw [hw2, hcos1, hcos2]
    norm_num
  have hD0_im : (lamD 0).im = -2 * Real.sqrt 3 := by
    rw [delayedCirculantEigenvalue_im 1 (Real.pi / 3) hd_even ha_even 0, Fin.sum_univ_six,
      ha_val, hd_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Nat.cast_ofNat]
    have hw2 : Real.pi / 3 * 2 = 2 * Real.pi / 3 := by ring
    rw [hw2, hsin1, hsin2]
    ring
  have hD0_im_ne : (lamD 0).im ≠ 0 := by
    rw [hD0_im]
    have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
    linarith
  have hD1_re : (lamD 1).re = 1 := by
    rw [delayedCirculantEigenvalue_re 1 (Real.pi / 3) hd_even ha_even 1, Fin.sum_univ_six,
      ha_val, hd_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Fin.val_two]
    rw [hv4, hv5]
    have hw1 : Real.pi / 3 * 1 = Real.pi / 3 := mul_one _
    have hw2 : Real.pi / 3 * 2 = 2 * Real.pi / 3 := by ring
    have ha : 2 * Real.pi * 1 * 1 / 6 = Real.pi / 3 := by ring
    have hb : 2 * Real.pi * 1 * 2 / 6 = 2 * Real.pi / 3 := by ring
    have hc : 2 * Real.pi * 1 * 4 / 6 = 4 * Real.pi / 3 := by ring
    have hd : 2 * Real.pi * 1 * 5 / 6 = 5 * Real.pi / 3 := by ring
    rw [hw1, hw2, ha, hb, hc, hd, hcos1, hcos2, hcos4, hcos5]
    norm_num
  have hD2_re : (lamD 2).re = 0 := by
    rw [delayedCirculantEigenvalue_re 1 (Real.pi / 3) hd_even ha_even 2, Fin.sum_univ_six,
      ha_val, hd_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Fin.val_two]
    rw [hv4, hv5]
    have hw1 : Real.pi / 3 * 1 = Real.pi / 3 := mul_one _
    have hw2 : Real.pi / 3 * 2 = 2 * Real.pi / 3 := by ring
    have ha : 2 * Real.pi * 2 * 1 / 6 = 2 * Real.pi / 3 := by ring
    have hb : 2 * Real.pi * 2 * 2 / 6 = 4 * Real.pi / 3 := by ring
    have hc : 2 * Real.pi * 2 * 4 / 6 = 8 * Real.pi / 3 := by ring
    have hd : 2 * Real.pi * 2 * 5 / 6 = 10 * Real.pi / 3 := by ring
    rw [hw1, hw2, ha, hb, hc, hd, hcos1, hcos2, hcos4, hcos8, hcos10]
    norm_num
  have hD3_re : (lamD 3).re = -2 := by
    rw [delayedCirculantEigenvalue_re 1 (Real.pi / 3) hd_even ha_even 3, Fin.sum_univ_six,
      ha_val, hd_val]
    simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul,
      Matrix.cons_val, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, Fin.val_two]
    rw [hv3, hv4, hv5]
    have hw1 : Real.pi / 3 * 1 = Real.pi / 3 := mul_one _
    have hw2 : Real.pi / 3 * 2 = 2 * Real.pi / 3 := by ring
    have ha : 2 * Real.pi * 3 * 1 / 6 = Real.pi := by ring
    have hb : 2 * Real.pi * 3 * 2 / 6 = 2 * Real.pi := by ring
    have hc : 2 * Real.pi * 3 * 4 / 6 = 4 * Real.pi := by ring
    have hd : 2 * Real.pi * 3 * 5 / 6 = 5 * Real.pi := by ring
    rw [hw1, hw2, ha, hb, hc, hd, hcos1, hcos2, Real.cos_pi, hcos2pi, hcos4pi, hcos5pi]
    norm_num
  have hD4_re : (lamD 4).re = 0 := by
    have h4neg : (4 : Fin 6) = -(2 : Fin 6) := by decide
    dsimp only [lamD]
    rw [h4neg, delayedCirculantEigenvalue_neg 1 (Real.pi / 3) hd_even ha_even 2, hD2_re]
  have hD5_eq : lamD 5 = lamD 1 := by
    have h5neg : (5 : Fin 6) = -(1 : Fin 6) := by decide
    rw [h5neg]
    exact delayedCirculantEigenvalue_neg 1 (Real.pi / 3) hd_even ha_even 1
  have hD5_re : (lamD 5).re = 1 := by
    rw [hD5_eq, hD1_re]
  have hD_dom : ∀ m : Fin 6, m ≠ 1 → m ≠ 5 →
      (lamD m).re < (lamD 1).re ∧ (lamD m).re < (lamD 5).re := by
    intro m hm1 hm5
    fin_cases m
    · change (lamD 0).re < (lamD 1).re ∧ (lamD 0).re < (lamD 5).re
      constructor <;> linarith [hD0_re, hD1_re, hD5_re]
    · exact False.elim (hm1 rfl)
    · change (lamD 2).re < (lamD 1).re ∧ (lamD 2).re < (lamD 5).re
      constructor <;> linarith [hD2_re, hD1_re, hD5_re]
    · change (lamD 3).re < (lamD 1).re ∧ (lamD 3).re < (lamD 5).re
      constructor <;> linarith [hD3_re, hD1_re, hD5_re]
    · change (lamD 4).re < (lamD 1).re ∧ (lamD 4).re < (lamD 5).re
      constructor <;> linarith [hD4_re, hD1_re, hD5_re]
    · exact False.elim (hm5 rfl)
  exact ⟨ha1, ha2, hd_het, hND0, hND_im, hND_dom, hD0_re, hD0_im, hD0_im_ne,
    hD1_re, hD5_re, hD5_eq, hD_dom⟩

end TravelingWaveSelectionWitness

end Papers.arxiv_2207_13785

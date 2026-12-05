module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gereon Koßmann, Lennart Binkowski, Lauritz
   van Luijk, Timo Ziegler, René Schwonnek, "Deep-Circuit QAOA", arXiv:2210.12406 (v3),
   https://arxiv.org/abs/2210.12406, DOI: https://doi.org/10.22331/q-2025-10-13-1882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.InformationTheory.Hamming

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Foundations for Deep-Circuit QAOA

Foundations for *Deep-Circuit QAOA* (`arXiv:2210.12406v3`, `main.tex`, Sections II–IV): pure
states, QAOA Hamiltonians $H, C, B$, Rayleigh–Ritz bounds, hypercube sums, and trace–operator
duality.

## Main declarations

- `BitString`, `pureStateMatrix`, `IsPureState`, `isPureState_iff_isDensityMatrix_and_mul_self`,
  `compBasisState`, `plusVec`, `plusState`.
- `objectiveHam`, `phaseSep`, `objectiveFun`, `minObjValue`, `maxObjValue`,
  `minObjValue_le_objectiveFun`, `objectiveFun_le_maxObjValue`, `IsEigenstate`, `IsGroundState`,
  `IsSevering`.
- `pauliXMatrix`, `card_hammingDist_one`, `sum_hammingDist_one_eq_sum_bitFlip`, `mixerHamReal`,
  `mixerHam`, `plusVec_isUniqueGroundState_mixerHam`, `l2OpNorm_mixerHam`.
- `norm_trace_mul_le_schattenNorm_one_mul_l2OpNorm`,
  `isGreatest_re_trace_mul_hermitian_unitBall`, `isLeast_re_trace_mul_hermitian_unitBall`.

## Source correspondence

`arXiv:2210.12406v3` (`main.tex`): Section II (setup, $H, C, B$, Rayleigh–Ritz, $|+\rangle$,
with `phaseSep` defined as the traceless projection $H - 2^{-N}\mathrm{tr}(H)\mathbf{1}$),
Section III.2–III.3 (Theorem 1, Proposition 2, real mixer connectivity), and Section IV (hypercube
sums, $\|B\|_\infty = N$, duality).
-/

public section

namespace Papers.arxiv_2210_12406

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

private lemma I_smul_mem_su_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hH : A.IsHermitian) (hT : A.trace = 0) :
    Complex.I • A ∈ LieAlgebra.Unitary.su V := by
  rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, by rw [Matrix.trace_smul, hT, smul_zero]⟩
  rw [Matrix.conjTranspose_smul, hH.eq, ← neg_smul]; congr 1; simp

/-! ### Bit Strings, Pure States, and Computational Basis -/

/-- Bit strings of length $N$, represented as functions `Fin N → Bool`. -/
abbrev BitString (N : ℕ) : Type := Fin N → Bool
theorem card_bitString (N : ℕ) : Fintype.card (BitString N) = 2 ^ N := by simp

section PureStates
variable {V : Type*}

/-- The rank-one outer product $|\psi\rangle\langle\psi|$ associated with a vector $\psi$. -/
noncomputable def pureStateMatrix (ψ : EuclideanSpace ℂ V) : Matrix V V ℂ :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
theorem pureStateMatrix_def (ψ : EuclideanSpace ℂ V) :
    pureStateMatrix ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by rfl
@[simp, grind =] theorem pureStateMatrix_apply (ψ : EuclideanSpace ℂ V) (i j : V) :
    pureStateMatrix ψ i j = ψ.ofLp i * star (ψ.ofLp j) := by rfl
theorem pureStateMatrix_isHermitian (ψ : EuclideanSpace ℂ V) :
    (pureStateMatrix ψ).IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
/-- Every outer product $|\psi\rangle\langle\psi|$ is positive semidefinite. -/
theorem pureStateMatrix_posSemidef (ψ : EuclideanSpace ℂ V) : (pureStateMatrix ψ).PosSemidef := by
  refine ⟨pureStateMatrix_isHermitian ψ, fun x ↦ ?_⟩
  suffices (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * pureStateMatrix ψ i j * xj) =
      star (x.sum fun j xj ↦ star (ψ.ofLp j) * xj) * (x.sum fun j xj ↦ star (ψ.ofLp j) * xj) from
    this ▸ star_mul_self_nonneg _
  simp only [Finsupp.sum, pureStateMatrix_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Multiplying a state vector by a unit-modulus global phase leaves `pureStateMatrix` invariant. -/
theorem pureStateMatrix_smul_circle {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ V) :
    pureStateMatrix (c • ψ) = pureStateMatrix ψ := by
  ext i j; simp only [pureStateMatrix_apply, PiLp.smul_apply, smul_eq_mul, star_mul']
  rw [mul_mul_mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp

variable [Fintype V]

/-- The trace of `pureStateMatrix ψ` equals $\|\psi\|^2$. -/
@[simp] theorem trace_pureStateMatrix (ψ : EuclideanSpace ℂ V) :
    (pureStateMatrix ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.diag_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
/-- For a unit vector $\psi$, `pureStateMatrix ψ` is a density matrix. -/
theorem pureStateMatrix_isDensityMatrix {ψ : EuclideanSpace ℂ V} (hψ : ‖ψ‖ = 1) :
    (pureStateMatrix ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨pureStateMatrix_posSemidef ψ, by rw [trace_pureStateMatrix, hψ]; simp⟩
private lemma pureStateMatrix_mulVec (ψ φ : EuclideanSpace ℂ V) :
    pureStateMatrix ψ *ᵥ φ.ofLp = ⟪ψ, φ⟫_ℂ • ψ.ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, pureStateMatrix_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
/-- For a unit vector $\psi$, `pureStateMatrix ψ` is idempotent. -/
theorem pureStateMatrix_mul_self {ψ : EuclideanSpace ℂ V} (hψ : ‖ψ‖ = 1) :
    pureStateMatrix ψ * pureStateMatrix ψ = pureStateMatrix ψ := by
  have h1 : ∑ k : V, star (ψ.ofLp k) * ψ.ofLp k = (1 : ℂ) := by
    simpa [Matrix.trace, mul_comm, hψ] using trace_pureStateMatrix ψ
  ext i j; simp only [Matrix.mul_apply, pureStateMatrix_apply]
  rw [show (∑ k : V, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))) =
    ψ.ofLp i * (∑ k : V, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    h1, mul_one]
/-- Two unit vectors define the same pure-state density matrix iff they differ by a global phase. -/
theorem pureStateMatrix_eq_iff {ψ φ : EuclideanSpace ℂ V} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureStateMatrix ψ = pureStateMatrix φ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • φ := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hEq⟩ ↦ hEq ▸ pureStateMatrix_smul_circle hc φ⟩
  set α : ℂ := ⟪ψ, φ⟫_ℂ
  have hvec : α • ψ = φ := WithLp.ofLp_injective 2 <| by
    have h1 := congrArg (fun M : Matrix V V ℂ ↦ M *ᵥ φ.ofLp) h
    rw [pureStateMatrix_mulVec, pureStateMatrix_mulVec, inner_self_eq_norm_sq_to_K, hφ] at h1
    simpa [α] using h1
  have hnorm : ‖α‖ = 1 := by simpa [norm_smul, hψ, hφ] using congrArg norm hvec
  refine ⟨star α, by rw [norm_star, hnorm], ?_⟩
  rw [← hvec, smul_smul, Complex.star_def, Complex.conj_mul', hnorm]; simp
/-- Conjugating a rank-one projector by any matrix $A$ gives the projector of $A\psi$. -/
theorem pureStateMatrix_conj [DecidableEq V] (A : Matrix V V ℂ) (ψ : EuclideanSpace ℂ V) :
    A * pureStateMatrix ψ * Aᴴ = pureStateMatrix (Matrix.toEuclideanLin A ψ) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureStateMatrix_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Conjugating `pureStateMatrix ψ` by a unitary matrix $U$ yields `pureStateMatrix (U ψ)`. -/
theorem pureStateMatrix_conj_unitary [DecidableEq V] (U : Matrix.unitaryGroup V ℂ)
    (ψ : EuclideanSpace ℂ V) :
    (U : Matrix V V ℂ) * pureStateMatrix ψ * (U : Matrix V V ℂ)ᴴ =
      pureStateMatrix (Matrix.toEuclideanLin (U : Matrix V V ℂ) ψ) :=
  pureStateMatrix_conj (U : Matrix V V ℂ) ψ
private lemma norm_toEuclideanLin_unitary [DecidableEq V] {U : Matrix V V ℂ}
    (hU : U ∈ Matrix.unitaryGroup V ℂ) (ψ : EuclideanSpace ℂ V) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have htr : (pureStateMatrix (Matrix.toEuclideanLin U ψ)).trace = (pureStateMatrix ψ).trace := by
    rw [← pureStateMatrix_conj, Matrix.trace_mul_cycle, hUU, one_mul]
  rw [trace_pureStateMatrix, trace_pureStateMatrix] at htr
  nlinarith [Complex.ofReal_injective htr, norm_nonneg (Matrix.toEuclideanLin U ψ), norm_nonneg ψ]
/-- Trace pairing of a pure-state projector with a matrix equals the quadratic expectation. -/
theorem trace_pureStateMatrix_mul [DecidableEq V] (ψ : EuclideanSpace ℂ V) (A : Matrix V V ℂ) :
    (pureStateMatrix ψ * A).trace = ⟪ψ, Matrix.toEuclideanLin A ψ⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateMatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def]; ring
/-- The Schatten-1 norm of `pureStateMatrix ψ` equals $\|\psi\|^2$. -/
theorem schattenNorm_one_pureStateMatrix [DecidableEq V] (ψ : EuclideanSpace ℂ V) :
    Matrix.schattenNorm 1 (pureStateMatrix ψ) = ‖ψ‖ ^ 2 := by
  have hpsd := pureStateMatrix_posSemidef ψ
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef hpsd,
    CFC.rpow_one _ hpsd.nonneg, trace_pureStateMatrix, RCLike.re_to_complex, Complex.ofReal_re,
    div_one, Real.rpow_one]

/-- Predicate asserting that $\rho$ is a pure state $|\psi\rangle\langle\psi|$ ($\|\psi\|=1$). -/
def IsPureState (ρ : Matrix V V ℂ) : Prop :=
  ∃ ψ : EuclideanSpace ℂ V, ‖ψ‖ = 1 ∧ ρ = pureStateMatrix ψ
theorem isPureState_def (ρ : Matrix V V ℂ) :
    IsPureState ρ = (∃ ψ : EuclideanSpace ℂ V, ‖ψ‖ = 1 ∧ ρ = pureStateMatrix ψ) := by rfl
theorem isPureState_iff {ρ : Matrix V V ℂ} :
    IsPureState ρ ↔ ∃ ψ : EuclideanSpace ℂ V, ‖ψ‖ = 1 ∧ ρ = pureStateMatrix ψ := by rfl
theorem IsPureState.isDensityMatrix {ρ : Matrix V V ℂ} (hρ : IsPureState ρ) : ρ.IsDensityMatrix :=
  let ⟨_, hψ, hEq⟩ := hρ; hEq ▸ pureStateMatrix_isDensityMatrix hψ
theorem IsPureState.isHermitian {ρ : Matrix V V ℂ} (hρ : IsPureState ρ) : ρ.IsHermitian :=
  hρ.isDensityMatrix.isHermitian
theorem IsPureState.mul_self {ρ : Matrix V V ℂ} (hρ : IsPureState ρ) : ρ * ρ = ρ :=
  let ⟨_, hψ, hEq⟩ := hρ; hEq ▸ pureStateMatrix_mul_self hψ
/-- A matrix is a pure state if and only if it is an idempotent density matrix. -/
theorem isPureState_iff_isDensityMatrix_and_mul_self {ρ : Matrix V V ℂ} :
    IsPureState ρ ↔ ρ.IsDensityMatrix ∧ ρ * ρ = ρ := by
  refine ⟨fun h ↦ ⟨h.isDensityMatrix, h.mul_self⟩, fun ⟨hρ, hidem⟩ ↦ ?_⟩
  classical
  have hH := hρ.isHermitian
  have heig01 (i : V) : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    have hv1 : ρ *ᵥ (hH.eigenvectorBasis i).ofLp =
        (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
      ext k; simpa [Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis i) k
    have hv2 : ((hH.eigenvalues i * (hH.eigenvalues i - 1) : ℝ) : ℂ) •
        (hH.eigenvectorBasis i).ofLp = 0 := by
      push_cast; rw [mul_sub, mul_one, sub_smul, sub_eq_zero, ← smul_smul, ← hv1,
        ← Matrix.mulVec_smul, ← hv1, Matrix.mulVec_mulVec, hidem, hv1]
    have hv0 : ((hH.eigenvalues i * (hH.eigenvalues i - 1) : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp hv2).resolve_right
        ((WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i))
    exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hv0)).imp_right sub_eq_zero.mp
  set S : Finset V := Finset.univ.filter fun i ↦ hH.eigenvalues i = 1
  have hScard : S.card = 1 := by
    have hsum : ∑ i : V, hH.eigenvalues i = 1 := by
      simpa [Complex.re_sum] using
        congrArg Complex.re (hH.trace_eq_sum_eigenvalues.symm.trans hρ.trace)
    exact_mod_cast (show (S.card : ℝ) = 1 by
      rw [← hsum, ← Finset.sum_boole (s := Finset.univ) (p := fun i ↦ hH.eigenvalues i = 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by rcases heig01 i with h | h <;> simp [h])
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hScard
  have heig_eq (j : V) : hH.eigenvalues j = if j = i₀ then 1 else 0 := by
    have hmem : j ∈ S ↔ j = i₀ := by rw [hi₀, Finset.mem_singleton]
    rcases heig01 j with h0 | h1
    · have hj : j ≠ i₀ := fun h ↦ by linarith [(Finset.mem_filter.mp (hmem.mpr h)).2]
      simp [hj, h0]
    · rw [h1]; simp [hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)]
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.norm_eq_one i₀, ?_⟩
  conv_lhs => rw [hH.spectral_theorem]
  ext a b; rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, pureStateMatrix_apply,
    Finset.sum_eq_single i₀]
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, heig_eq]
  · intro j _ hj; simp [Matrix.mul_apply, Matrix.diagonal_apply, heig_eq, hj]
  · intro h; exact (h (Finset.mem_univ i₀)).elim
/-- Unitary conjugation preserves pure states. -/
theorem IsPureState.conj_unitary [DecidableEq V] {U : Matrix V V ℂ}
    (hU : U ∈ Matrix.unitaryGroup V ℂ) {ρ : Matrix V V ℂ} (hρ : IsPureState ρ) :
    IsPureState (U * ρ * Uᴴ) :=
  let ⟨ψ, hψ, hEq⟩ := hρ
  ⟨Matrix.toEuclideanLin U ψ, (norm_toEuclideanLin_unitary hU ψ).trans hψ,
    hEq ▸ pureStateMatrix_conj U ψ⟩

end PureStates

section QAOA
variable {N : ℕ}

/-- Computational basis state $|z\rangle\langle z|$ as a density matrix. -/
noncomputable def compBasisState (z : BitString N) :
    Matrix (BitString N) (BitString N) ℂ := pureStateMatrix (QuantumInformation.ket z)
theorem compBasisState_def (z : BitString N) :
    compBasisState z = pureStateMatrix (QuantumInformation.ket z) := by rfl
@[simp, grind =] theorem compBasisState_apply (z x y : BitString N) :
    compBasisState z x y = if x = z ∧ y = z then 1 else 0 := by
  simp only [compBasisState_def, pureStateMatrix_apply, QuantumInformation.ket_apply]
  by_cases hx : x = z <;> by_cases hy : y = z <;> simp [hx, hy]
theorem compBasisState_eq_single (z : BitString N) :
    compBasisState z = Matrix.single z z (1 : ℂ) := by ext x y; simp [Matrix.single, eq_comm]
theorem isPureState_compBasisState (z : BitString N) : IsPureState (compBasisState z) :=
  ⟨QuantumInformation.ket z, by simp [QuantumInformation.ket_def], rfl⟩
theorem isDensityMatrix_compBasisState (z : BitString N) :
    (compBasisState z).IsDensityMatrix := (isPureState_compBasisState z).isDensityMatrix
/-- Distinct bit strings yield distinct computational basis states. -/
theorem compBasisState_injective : Function.Injective (compBasisState (N := N)) := by
  intro z z' h; have hzz := congrFun (congrFun h z) z
  simp only [compBasisState_apply, and_self, ite_true] at hzz; by_contra hne; simp [hne] at hzz

/-- The uniform superposition state vector $|+\rangle = 2^{-N/2} \sum_z |z\rangle$. -/
noncomputable def plusVec (N : ℕ) : EuclideanSpace ℂ (BitString N) :=
  WithLp.toLp 2 (fun _ : BitString N ↦ ((Real.sqrt (2 ^ N) : ℝ)⁻¹ : ℂ))
theorem plusVec_def (N : ℕ) :
    plusVec N = WithLp.toLp 2 (fun _ : BitString N ↦ ((Real.sqrt (2 ^ N) : ℝ)⁻¹ : ℂ)) := by rfl
@[simp, grind =] theorem plusVec_apply (N : ℕ) (z : BitString N) :
    (plusVec N).ofLp z = ((Real.sqrt (2 ^ N) : ℝ)⁻¹ : ℂ) := by rfl
@[simp] theorem norm_plusVec (N : ℕ) : ‖plusVec N‖ = 1 := by
  have hsq : ‖plusVec N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ N)]
  nlinarith [norm_nonneg (plusVec N)]
/-- The initial QAOA density matrix $|+\rangle\langle +|$. -/
noncomputable def plusState (N : ℕ) : Matrix (BitString N) (BitString N) ℂ :=
  pureStateMatrix (plusVec N)
theorem plusState_def (N : ℕ) : plusState N = pureStateMatrix (plusVec N) := by rfl
@[simp, grind =] theorem plusState_apply (N : ℕ) (x y : BitString N) :
    plusState N x y = ((2 ^ N : ℝ)⁻¹ : ℂ) := by
  have hnn : (0 : ℝ) ≤ 2 ^ N := by positivity
  simp only [plusState_def, pureStateMatrix_apply, plusVec_apply, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
theorem isPureState_plusState (N : ℕ) : IsPureState (plusState N) :=
  ⟨plusVec N, norm_plusVec N, rfl⟩
theorem isDensityMatrix_plusState (N : ℕ) : (plusState N).IsDensityMatrix :=
  (isPureState_plusState N).isDensityMatrix

/-! ### Objective Hamiltonian, Phase Separator, and Rayleigh–Ritz Principle -/

/-- The diagonal objective Hamiltonian $H = \sum_z f(z)|z\rangle\langle z|$. -/
def objectiveHam (f : BitString N → ℝ) : Matrix (BitString N) (BitString N) ℂ :=
  Matrix.diagonal fun z ↦ (f z : ℂ)
theorem objectiveHam_def (f : BitString N → ℝ) :
    objectiveHam f = Matrix.diagonal fun z ↦ (f z : ℂ) := by rfl
@[simp, grind =] theorem objectiveHam_apply (f : BitString N → ℝ) (x y : BitString N) :
    objectiveHam f x y = if x = y then (f x : ℂ) else 0 := by
  simp [objectiveHam_def, Matrix.diagonal_apply]
theorem objectiveHam_isHermitian (f : BitString N → ℝ) : (objectiveHam f).IsHermitian := by
  ext x y; by_cases h : x = y <;> simp [Matrix.conjTranspose_apply, h, eq_comm]
/-- Each computational basis ket $|z\rangle$ is an eigenvector of $H$ with eigenvalue $f(z)$. -/
theorem objectiveHam_mulVec_ket (f : BitString N → ℝ) (z : BitString N) :
    objectiveHam f *ᵥ (QuantumInformation.ket z).ofLp =
      (f z : ℂ) • (QuantumInformation.ket z).ofLp := by
  ext x; by_cases hx : x = z <;> simp [objectiveHam_def, Matrix.mulVec_diagonal, hx]

/-- The traceless phase-separator Hamiltonian $C = H - 2^{-N}\mathrm{tr}(H)\mathbf{1}$. -/
noncomputable def phaseSep (f : BitString N → ℝ) : Matrix (BitString N) (BitString N) ℂ :=
  LieAlgebra.Unitary.tracelessProj (objectiveHam f)
theorem phaseSep_def (f : BitString N → ℝ) :
    phaseSep f = LieAlgebra.Unitary.tracelessProj (objectiveHam f) := by rfl
/-- Explicit mean-subtracted formula $C = H - \bigl(2^{-N}\sum_z f(z)\bigr)\mathbf{1}$. -/
theorem phaseSep_eq_sub_mean (f : BitString N → ℝ) :
    phaseSep f = objectiveHam f - ((((∑ z : BitString N, f z) / (2 ^ N : ℝ) : ℝ) : ℂ)) •
      (1 : Matrix (BitString N) (BitString N) ℂ) := by
  rw [phaseSep_def, LieAlgebra.Unitary.tracelessProj_def, card_bitString]
  simp [objectiveHam_def, Matrix.trace_diagonal, Complex.ofReal_sum]
theorem phaseSep_isHermitian (f : BitString N → ℝ) : (phaseSep f).IsHermitian := by
  rw [phaseSep_eq_sub_mean]
  exact (objectiveHam_isHermitian f).sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
@[simp] theorem trace_phaseSep (f : BitString N → ℝ) : (phaseSep f).trace = 0 :=
  LieAlgebra.Unitary.trace_tracelessProj (objectiveHam f)
theorem I_smul_phaseSep_mem_su (f : BitString N → ℝ) :
    Complex.I • phaseSep f ∈ LieAlgebra.Unitary.su (BitString N) :=
  I_smul_mem_su_of_isHermitian (phaseSep_isHermitian f) (trace_phaseSep f)
theorem neg_I_smul_phaseSep_mem_su (f : BitString N → ℝ) :
    (-Complex.I) • phaseSep f ∈ LieAlgebra.Unitary.su (BitString N) := by
  simpa [neg_smul] using (LieAlgebra.Unitary.su (BitString N)).neg_mem (I_smul_phaseSep_mem_su f)
/-- The objective Hamiltonian $H$ commutes with its traceless phase separator $C$. -/
theorem commute_objectiveHam_phaseSep (f : BitString N → ℝ) :
    Commute (objectiveHam f) (phaseSep f) := by
  rw [phaseSep_eq_sub_mean]; exact (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
/-- Every computational basis state commutes with the phase separator $C$. -/
theorem commute_phaseSep_compBasisState (f : BitString N → ℝ) (z : BitString N) :
    Commute (phaseSep f) (compBasisState z) := by
  rw [phaseSep_eq_sub_mean]; refine Commute.sub_left ?_ ((Commute.one_left _).smul_left _)
  rw [Commute, SemiconjBy]; ext x y
  simp only [objectiveHam_def, Matrix.diagonal_mul, Matrix.mul_diagonal, compBasisState_apply]
  by_cases hx : x = z <;> by_cases hy : y = z <;> simp [hx, hy]

/-- The linear QAOA objective functional $F(\rho) = \mathrm{Re}\,\mathrm{tr}(\rho H)$. -/
def objectiveFun (f : BitString N → ℝ) (ρ : Matrix (BitString N) (BitString N) ℂ) : ℝ :=
  ((ρ * objectiveHam f).trace).re
theorem objectiveFun_def (f : BitString N → ℝ) (ρ : Matrix (BitString N) (BitString N) ℂ) :
    objectiveFun f ρ = ((ρ * objectiveHam f).trace).re := by rfl
theorem objectiveFun_add (f : BitString N → ℝ) (ρ σ : Matrix (BitString N) (BitString N) ℂ) :
    objectiveFun f (ρ + σ) = objectiveFun f ρ + objectiveFun f σ := by
  simp [objectiveFun_def, add_mul, Matrix.trace_add]
theorem objectiveFun_smul (f : BitString N → ℝ) (r : ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) : objectiveFun f (r • ρ) = r * objectiveFun f ρ := by
  simp [objectiveFun_def, Matrix.trace_smul]
/-- Expansion of $F(\rho)$ as the diagonal sum $\sum_z \mathrm{Re}(\rho_{zz}) f(z)$. -/
theorem objectiveFun_eq_sum_diag (f : BitString N → ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    objectiveFun f ρ = ∑ z : BitString N, (ρ z z).re * f z := by
  rw [objectiveFun_def, Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.diag_apply, objectiveHam_def, Matrix.mul_diagonal]
/-- For a Hermitian matrix $\rho$, $\mathrm{tr}(\rho H)$ has zero imaginary part. -/
theorem trace_mul_objectiveHam_im_eq_zero (f : BitString N → ℝ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsHermitian) :
    ((ρ * objectiveHam f).trace).im = 0 := by
  rw [Matrix.trace, Complex.im_sum]; refine Finset.sum_eq_zero fun z _ ↦ ?_
  have him : (ρ z z).im = 0 := Complex.conj_eq_iff_im.mp (hρ.apply z z)
  simp [Matrix.diag_apply, objectiveHam_def, Matrix.mul_diagonal, him]
@[simp] theorem objectiveFun_compBasisState (f : BitString N → ℝ) (z : BitString N) :
    objectiveFun f (compBasisState z) = f z := by
  simp [objectiveFun_eq_sum_diag, apply_ite Complex.re]
/-- Evaluating $F$ on a pure state $|\psi\rangle\langle\psi|$ gives $\sum_z |\psi_z|^2 f(z)$. -/
theorem objectiveFun_pureStateMatrix (f : BitString N → ℝ) (ψ : EuclideanSpace ℂ (BitString N)) :
    objectiveFun f (pureStateMatrix ψ) = ∑ z : BitString N, ‖ψ.ofLp z‖ ^ 2 * f z := by
  rw [objectiveFun_eq_sum_diag]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [pureStateMatrix_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
/-- The objective functional $F$ is continuous on the space of complex matrices. -/
theorem continuous_objectiveFun (f : BitString N → ℝ) : Continuous (objectiveFun f) := by
  rw [show objectiveFun f = fun ρ ↦ ∑ z : BitString N, (ρ z z).re * f z from
    funext (objectiveFun_eq_sum_diag f)]; fun_prop

/-- The global minimum value $\min_{z \in \{0,1\}^N} f(z)$ of the classical objective function. -/
def minObjValue (f : BitString N → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty f
theorem minObjValue_def (f : BitString N → ℝ) :
    minObjValue f = Finset.univ.inf' Finset.univ_nonempty f := by rfl
/-- The global maximum value $\max_{z \in \{0,1\}^N} f(z)$ of the classical objective function. -/
def maxObjValue (f : BitString N → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f
theorem maxObjValue_def (f : BitString N → ℝ) :
    maxObjValue f = Finset.univ.sup' Finset.univ_nonempty f := by rfl
theorem minObjValue_le (f : BitString N → ℝ) (z : BitString N) : minObjValue f ≤ f z :=
  Finset.inf'_le f (Finset.mem_univ z)
theorem exists_eq_minObjValue (f : BitString N → ℝ) : ∃ z : BitString N, f z = minObjValue f :=
  let ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; ⟨z, hz.symm⟩
theorem le_maxObjValue (f : BitString N → ℝ) (z : BitString N) : f z ≤ maxObjValue f :=
  Finset.le_sup' f (Finset.mem_univ z)
theorem exists_eq_maxObjValue (f : BitString N → ℝ) : ∃ z : BitString N, f z = maxObjValue f :=
  let ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f; ⟨z, hz.symm⟩
private lemma diag_re_nonneg_of_posSemidef {V : Type*} {ρ : Matrix V V ℂ}
    (hρ : ρ.PosSemidef) (z : V) : 0 ≤ (ρ z z).re :=
  (Complex.nonneg_iff.mp (by simpa using hρ.2 (Finsupp.single z 1))).1
private lemma sum_diag_re_eq_one {ρ : Matrix (BitString N) (BitString N) ℂ}
    (hρ : ρ.IsDensityMatrix) : ∑ z : BitString N, (ρ z z).re = 1 := by
  simpa [Matrix.trace, Complex.re_sum] using hρ.re_trace
/-- **Rayleigh–Ritz lower bound**: for every density matrix $\rho$, $\min_z f(z) \le F(\rho)$. -/
theorem minObjValue_le_objectiveFun (f : BitString N → ℝ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    minObjValue f ≤ objectiveFun f ρ := by
  rw [objectiveFun_eq_sum_diag, ← one_mul (minObjValue f), ← sum_diag_re_eq_one hρ, Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left (minObjValue_le f z) (diag_re_nonneg_of_posSemidef hρ.posSemidef z)
/-- **Rayleigh–Ritz upper bound**: for every density matrix $\rho$, $F(\rho) \le \max_z f(z)$. -/
theorem objectiveFun_le_maxObjValue (f : BitString N → ℝ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    objectiveFun f ρ ≤ maxObjValue f := by
  rw [objectiveFun_eq_sum_diag, ← one_mul (maxObjValue f), ← sum_diag_re_eq_one hρ, Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left (le_maxObjValue f z) (diag_re_nonneg_of_posSemidef hρ.posSemidef z)

/-- A pure state $\omega$ is an eigenstate of $H = \mathrm{objectiveHam}\,f$ if $[\omega,H]=0$. -/
def IsEigenstate (f : BitString N → ℝ) (ω : Matrix (BitString N) (BitString N) ℂ) : Prop :=
  IsPureState ω ∧ ω * objectiveHam f = objectiveHam f * ω
theorem isEigenstate_def (f : BitString N → ℝ) (ω : Matrix (BitString N) (BitString N) ℂ) :
    IsEigenstate f ω = (IsPureState ω ∧ ω * objectiveHam f = objectiveHam f * ω) := by rfl
theorem isEigenstate_iff (f : BitString N → ℝ) {ω : Matrix (BitString N) (BitString N) ℂ} :
    IsEigenstate f ω ↔ IsPureState ω ∧ ω * objectiveHam f = objectiveHam f * ω := by rfl
/-- Eigenstates of $H$ are precisely projectors onto unit eigenvectors with real eigenvalues. -/
theorem isEigenstate_iff_exists_eigenvector (f : BitString N → ℝ)
    {ω : Matrix (BitString N) (BitString N) ℂ} :
    IsEigenstate f ω ↔ ∃ (ψ : EuclideanSpace ℂ (BitString N)) (lam : ℝ),
      ‖ψ‖ = 1 ∧ ω = pureStateMatrix ψ ∧ objectiveHam f *ᵥ ψ.ofLp = (lam : ℂ) • ψ.ofLp := by
  constructor
  · rintro ⟨⟨ψ, hψ, rfl⟩, hcomm⟩; refine ⟨ψ, objectiveFun f (pureStateMatrix ψ), hψ, rfl, ?_⟩
    have hmv := congrArg (fun M : Matrix (BitString N) (BitString N) ℂ ↦ M *ᵥ ψ.ofLp) hcomm
    have hself : pureStateMatrix ψ *ᵥ ψ.ofLp = ψ.ofLp := by
      rw [pureStateMatrix_mulVec, inner_self_eq_norm_sq_to_K, hψ]; simp
    have hinner : ⟪ψ, Matrix.toEuclideanLin (objectiveHam f) ψ⟫_ℂ =
        (objectiveFun f (pureStateMatrix ψ) : ℂ) :=
      (trace_pureStateMatrix_mul ψ _).symm.trans
        (Complex.ext rfl (trace_mul_objectiveHam_im_eq_zero f (pureStateMatrix_isHermitian ψ)))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hself] at hmv
    have hleft := pureStateMatrix_mulVec ψ (Matrix.toEuclideanLin (objectiveHam f) ψ)
    rw [hinner] at hleft
    exact hmv.symm.trans (by simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hleft)
  · rintro ⟨ψ, lam, hψ, rfl, heig⟩; refine ⟨⟨ψ, hψ, rfl⟩, ?_⟩
    have hmul (z : BitString N) : (f z : ℂ) * ψ.ofLp z = (lam : ℂ) * ψ.ofLp z := by
      simpa [objectiveHam_def, Matrix.mulVec_diagonal] using congrFun heig z
    have hstar (z : BitString N) : star (ψ.ofLp z) * (f z : ℂ) = (lam : ℂ) * star (ψ.ofLp z) := by
      simpa [mul_comm, Complex.star_def] using congrArg star (hmul z)
    ext x y; simp only [objectiveHam_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
      pureStateMatrix_apply]
    rw [mul_assoc, hstar y, ← mul_assoc, mul_comm (ψ.ofLp x), ← hmul x, mul_assoc]
theorem isEigenstate_compBasisState (f : BitString N → ℝ) (z : BitString N) :
    IsEigenstate f (compBasisState z) :=
  (isEigenstate_iff_exists_eigenvector f).mpr
    ⟨QuantumInformation.ket z, f z, by simp [QuantumInformation.ket_def], rfl,
      objectiveHam_mulVec_ket f z⟩
/-- When $f$ is injective, the eigenstates of $H$ are precisely the computational basis states. -/
theorem isEigenstate_iff_exists_compBasisState_of_injective {f : BitString N → ℝ}
    (hf : Function.Injective f) {ω : Matrix (BitString N) (BitString N) ℂ} :
    IsEigenstate f ω ↔ ∃ z : BitString N, ω = compBasisState z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hEq⟩ ↦ hEq ▸ isEigenstate_compBasisState f z⟩
  obtain ⟨ψ, lam, hψ, rfl, heig⟩ := (isEigenstate_iff_exists_eigenvector f).mp h
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : BitString N, ψ.ofLp z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ψ = 0 := WithLp.ofLp_injective 2 (funext hall); simp [this] at hψ
  have hentry (z : BitString N) : (f z : ℂ) * ψ.ofLp z = (lam : ℂ) * ψ.ofLp z := by
    simpa [objectiveHam_def, Matrix.mulVec_diagonal] using congrFun heig z
  have hlam : f z₀ = lam := Complex.ofReal_injective (mul_right_cancel₀ hz₀ (hentry z₀))
  have hψ_eq : ψ = ψ.ofLp z₀ • QuantumInformation.ket z₀ := by
    apply WithLp.ofLp_injective 2; ext z; by_cases hz : z = z₀
    · subst hz; simp
    · have h0 : ψ.ofLp z = 0 := (mul_eq_zero.mp (show ((f z - lam : ℝ) : ℂ) * ψ.ofLp z = 0 by
        rw [Complex.ofReal_sub, sub_mul, hentry z, sub_self])).resolve_left <|
        hlam ▸ Complex.ofReal_eq_zero.not.mpr (sub_ne_zero.mpr fun hEq ↦ hz (hf hEq))
      simp [hz, h0]
  have hc : ‖ψ.ofLp z₀‖ = 1 := by
    simpa [hψ, norm_smul, QuantumInformation.ket_def] using (congrArg norm hψ_eq).symm
  exact ⟨z₀, by rw [hψ_eq, pureStateMatrix_smul_circle hc, compBasisState_def]⟩

/-- A pure state $\omega$ is a ground state of $H$ if it attains `minObjValue f`. -/
def IsGroundState (f : BitString N → ℝ) (ω : Matrix (BitString N) (BitString N) ℂ) : Prop :=
  IsPureState ω ∧ objectiveFun f ω = minObjValue f
theorem isGroundState_def (f : BitString N → ℝ) (ω : Matrix (BitString N) (BitString N) ℂ) :
    IsGroundState f ω = (IsPureState ω ∧ objectiveFun f ω = minObjValue f) := by rfl
theorem isGroundState_iff (f : BitString N → ℝ) {ω : Matrix (BitString N) (BitString N) ℂ} :
    IsGroundState f ω ↔ IsPureState ω ∧ objectiveFun f ω = minObjValue f := by rfl
/-- Ground states of $H$ are precisely projectors onto unit `minObjValue f`-eigenvectors. -/
theorem isGroundState_iff_eigenvector_min (f : BitString N → ℝ)
    {ω : Matrix (BitString N) (BitString N) ℂ} :
    IsGroundState f ω ↔ ∃ ψ : EuclideanSpace ℂ (BitString N),
      ‖ψ‖ = 1 ∧ ω = pureStateMatrix ψ ∧
        objectiveHam f *ᵥ ψ.ofLp = (minObjValue f : ℂ) • ψ.ofLp := by
  constructor
  · rintro ⟨⟨ψ, hψ, rfl⟩, hmin⟩; refine ⟨ψ, hψ, rfl, ?_⟩
    have hzero : ∑ z : BitString N, ‖ψ.ofLp z‖ ^ 2 * (f z - minObjValue f) = 0 := by
      have hnorm : ∑ z : BitString N, ‖ψ.ofLp z‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul,
        ← objectiveFun_pureStateMatrix, hmin, sub_self]
    have hterm (z : BitString N) : ‖ψ.ofLp z‖ ^ 2 * (f z - minObjValue f) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (minObjValue_le f x))).mp hzero z
          (Finset.mem_univ z)
    ext z; simp only [objectiveHam_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm z) with hψz | hfz
    · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hψz)]
    · rw [sub_eq_zero.mp hfz]
  · rintro ⟨ψ, hψ, rfl, heig⟩; refine ⟨⟨ψ, hψ, rfl⟩, ?_⟩
    rw [objectiveFun_def, trace_pureStateMatrix_mul,
      show Matrix.toEuclideanLin (objectiveHam f) ψ = (minObjValue f : ℂ) • ψ from
        WithLp.ofLp_injective 2 heig,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp
/-- Every ground state of $H$ is an eigenstate of $H$. -/
theorem IsGroundState.isEigenstate {f : BitString N → ℝ}
    {ω : Matrix (BitString N) (BitString N) ℂ} (hω : IsGroundState f ω) : IsEigenstate f ω :=
  let ⟨ψ, hψ, hEq, heig⟩ := (isGroundState_iff_eigenvector_min f).mp hω
  (isEigenstate_iff_exists_eigenvector f).mpr ⟨ψ, minObjValue f, hψ, hEq, heig⟩
theorem isGroundState_compBasisState_iff (f : BitString N → ℝ) (z : BitString N) :
    IsGroundState f (compBasisState z) ↔ f z = minObjValue f := by
  simp [isGroundState_iff, isPureState_compBasisState]

/-- A classical objective $f$ is *severing* if it is injective with non-degenerate differences. -/
def IsSevering (f : BitString N → ℝ) : Prop :=
  Function.Injective f ∧
    ∀ z z' t t' : BitString N, z ≠ z' → t ≠ t' → f z - f z' = f t - f t' → z = t ∧ z' = t'
theorem isSevering_def (f : BitString N → ℝ) :
    IsSevering f = (Function.Injective f ∧ ∀ z z' t t' : BitString N,
      z ≠ z' → t ≠ t' → f z - f z' = f t - f t' → z = t ∧ z' = t') := by rfl
theorem isSevering_iff {f : BitString N → ℝ} :
    IsSevering f ↔ Function.Injective f ∧ ∀ z z' t t' : BitString N,
      z ≠ z' → t ≠ t' → f z - f z' = f t - f t' → z = t ∧ z' = t' := by rfl

/-! ### Mixer Hamiltonian and Hypercube Geometry -/

/-- The multi-qubit Pauli-$X$ matrix $\sigma_x^{(n)}$ acting on qubit $n$. -/
def pauliXMatrix (n : Fin N) : Matrix (BitString N) (BitString N) ℂ :=
  Matrix.of fun z z' ↦ if z' = QuantumInformation.bitFlip n z then 1 else 0
theorem pauliXMatrix_def (n : Fin N) : pauliXMatrix n =
    Matrix.of fun z z' ↦ if z' = QuantumInformation.bitFlip n z then 1 else 0 := by rfl
@[simp, grind =] theorem pauliXMatrix_apply (n : Fin N) (z z' : BitString N) :
    pauliXMatrix n z z' = if z' = QuantumInformation.bitFlip n z then 1 else 0 := by rfl
private lemma pauliXMatrix_mulVec (n : Fin N) (v : BitString N → ℂ) (z : BitString N) :
    (pauliXMatrix n *ᵥ v) z = v (QuantumInformation.bitFlip n z) := by
  simp [Matrix.mulVec, dotProduct]
theorem pauliXMatrix_isHermitian (n : Fin N) : (pauliXMatrix n).IsHermitian := by
  ext z z'
  have hiff : z = QuantumInformation.bitFlip n z' ↔ z' = QuantumInformation.bitFlip n z :=
    ⟨fun h ↦ by rw [h, QuantumInformation.bitFlip_bitFlip],
     fun h ↦ by rw [h, QuantumInformation.bitFlip_bitFlip]⟩
  simp only [Matrix.conjTranspose_apply, pauliXMatrix_apply, hiff]; split_ifs <;> simp
/-- Each Pauli-$X$ matrix squares to the identity: $(\sigma_x^{(n)})^2 = \mathbf{1}$. -/
theorem pauliXMatrix_mul_self (n : Fin N) : pauliXMatrix n * pauliXMatrix n = 1 := by
  ext z z'; simp only [Matrix.mul_apply, pauliXMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (QuantumInformation.bitFlip n z)]
  · simp [QuantumInformation.bitFlip_bitFlip, eq_comm]
  · intro _ _ hw; simp [hw]
  · intro h; exact (h (Finset.mem_univ _)).elim
theorem pauliXMatrix_mem_unitaryGroup (n : Fin N) :
    pauliXMatrix n ∈ Matrix.unitaryGroup (BitString N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliXMatrix_isHermitian n).eq,
    pauliXMatrix_mul_self]
/-- The L2 operator norm of each Pauli-$X$ matrix equals $1$. -/
theorem l2OpNorm_pauliXMatrix (n : Fin N) : ‖pauliXMatrix n‖ = 1 := by
  have hsq : ‖pauliXMatrix n‖ * ‖pauliXMatrix n‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, (pauliXMatrix_isHermitian n).eq,
      pauliXMatrix_mul_self, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; exact norm_one
  nlinarith [norm_nonneg (pauliXMatrix n)]
theorem pauliXMatrix_mulVec_plusVec (n : Fin N) :
    pauliXMatrix n *ᵥ (plusVec N).ofLp = (plusVec N).ofLp := by
  ext z; rw [pauliXMatrix_mulVec]; rfl

private lemma bitFlip_injective (z : BitString N) :
    Function.Injective (fun n : Fin N ↦ QuantumInformation.bitFlip n z) := by
  intro n m hnm; by_contra hne
  have hval : QuantumInformation.bitFlip n z n = QuantumInformation.bitFlip m z n := congrFun hnm n
  rw [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne z hne] at hval
  exact Bool.not_ne_self (z n) hval
/-- Two bit strings are at Hamming distance $1$ iff they differ by a single coordinate flip. -/
theorem hammingDist_eq_one_iff_exists_bitFlip (z z' : BitString N) :
    hammingDist z z' = 1 ↔ ∃ n : Fin N, z' = QuantumInformation.bitFlip n z := by
  constructor
  · intro h; obtain ⟨n, hn⟩ := Finset.card_eq_one.mp h; refine ⟨n, funext fun i ↦ ?_⟩
    have hmem : i ∈ Finset.univ.filter (fun j : Fin N ↦ z j ≠ z' j) ↔ i = n := by
      rw [hn, Finset.mem_singleton]
    by_cases hi : i = n
    · subst hi; have hne : z i ≠ z' i := (Finset.mem_filter.mp (hmem.mpr rfl)).2
      rw [QuantumInformation.bitFlip_same]; cases h1 : z i <;> cases h2 : z' i <;> simp_all
    · rw [QuantumInformation.bitFlip_ne z hi]
      exact of_not_not fun hne ↦
        hi (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩))
  · rintro ⟨n, rfl⟩
    have hfilt :
        Finset.univ.filter (fun i : Fin N ↦ z i ≠ QuantumInformation.bitFlip n z i) = {n} := by
      ext i; by_cases hi : i = n
      · subst hi; simp [QuantumInformation.bitFlip_same, Ne.symm (Bool.not_ne_self (z i))]
      · simp [QuantumInformation.bitFlip_ne z hi, hi]
    rw [hammingDist, hfilt, Finset.card_singleton]
private lemma filter_hammingDist_one_eq_image (z₀ : BitString N) :
    Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1) =
      Finset.univ.image (fun n : Fin N ↦ QuantumInformation.bitFlip n z₀) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    hammingDist_eq_one_iff_exists_bitFlip]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩, fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩⟩
/-- Every bit string of length $N$ has exactly $N$ Hamming-distance-$1$ neighbors. -/
theorem card_hammingDist_one (z₀ : BitString N) :
    (Finset.univ.filter fun z : BitString N ↦ hammingDist z₀ z = 1).card = N := by
  rw [filter_hammingDist_one_eq_image, Finset.card_image_of_injective _ (bitFlip_injective z₀),
    Finset.card_univ, Fintype.card_fin]
/-- Summing over Hamming-distance-$1$ neighbors equals summing over single-bit flips. -/
theorem sum_hammingDist_one_eq_sum_bitFlip {M : Type*} [AddCommMonoid M]
    (z₀ : BitString N) (g : BitString N → M) :
    ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1), g z =
      ∑ n : Fin N, g (QuantumInformation.bitFlip n z₀) := by
  rw [filter_hammingDist_one_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ bitFlip_injective z₀ h)]

/-- The real symmetric negative adjacency matrix of the $N$-hypercube. -/
def mixerHamReal (N : ℕ) : Matrix (BitString N) (BitString N) ℝ :=
  Matrix.of fun z z' ↦ if hammingDist z z' = 1 then (-1 : ℝ) else 0
theorem mixerHamReal_def (N : ℕ) :
    mixerHamReal N = Matrix.of fun z z' ↦ if hammingDist z z' = 1 then (-1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem mixerHamReal_apply (N : ℕ) (z z' : BitString N) :
    mixerHamReal N z z' = if hammingDist z z' = 1 then (-1 : ℝ) else 0 := by rfl
theorem mixerHamReal_transpose (N : ℕ) : (mixerHamReal N)ᵀ = mixerHamReal N := by
  ext z z'; simp [Matrix.transpose_apply, hammingDist_comm]
theorem mixerHamReal_diag (N : ℕ) (z : BitString N) : mixerHamReal N z z = 0 := by simp

/-- The QAOA mixer Hamiltonian $B = -\sum_{n=1}^N \sigma_x^{(n)}$. -/
def mixerHam (N : ℕ) : Matrix (BitString N) (BitString N) ℂ := -∑ n : Fin N, pauliXMatrix n
theorem mixerHam_def (N : ℕ) : mixerHam N = -∑ n : Fin N, pauliXMatrix n := by rfl
@[simp, grind =] theorem mixerHam_apply (N : ℕ) (z z' : BitString N) :
    mixerHam N z z' = if hammingDist z z' = 1 then (-1 : ℂ) else 0 := by
  rw [mixerHam_def, Matrix.neg_apply, Matrix.sum_apply]
  by_cases h : hammingDist z z' = 1
  · obtain ⟨n₀, hn₀⟩ := (hammingDist_eq_one_iff_exists_bitFlip z z').mp h
    rw [ite_eq_left_iff.mpr fun nh ↦ (nh h).elim, Finset.sum_eq_single n₀]
    · simp [hn₀]
    · intro n _ hn
      have hne : z' ≠ QuantumInformation.bitFlip n z :=
        fun heq ↦ hn (bitFlip_injective z (heq.symm.trans hn₀))
      simp [pauliXMatrix_apply, hne]
    · intro hm; exact (hm (Finset.mem_univ n₀)).elim
  · rw [ite_eq_right_iff.mpr fun hh ↦ (h hh).elim, Finset.sum_eq_zero, neg_zero]
    intro n _
    have hne : z' ≠ QuantumInformation.bitFlip n z :=
      fun heq ↦ h ((hammingDist_eq_one_iff_exists_bitFlip z z').mpr ⟨n, heq⟩)
    simp [pauliXMatrix_apply, hne]
/-- Bridge identifying `mixerHam N` with the complexification of `mixerHamReal N`. -/
theorem mixerHam_eq_map_real (N : ℕ) : mixerHam N = (mixerHamReal N).map (algebraMap ℝ ℂ) := by
  ext z z'; simp only [mixerHam_apply, Matrix.map_apply, mixerHamReal_apply]; split_ifs <;> simp
theorem mixerHam_isHermitian (N : ℕ) : (mixerHam N).IsHermitian := by
  ext z z'; simp only [Matrix.conjTranspose_apply, mixerHam_apply, hammingDist_comm z' z]
  split_ifs <;> simp
@[simp] theorem trace_mixerHam (N : ℕ) : (mixerHam N).trace = 0 := by simp [Matrix.trace]
theorem I_smul_mixerHam_mem_su (N : ℕ) :
    Complex.I • mixerHam N ∈ LieAlgebra.Unitary.su (BitString N) :=
  I_smul_mem_su_of_isHermitian (mixerHam_isHermitian N) (trace_mixerHam N)
theorem neg_I_smul_mixerHam_mem_su (N : ℕ) :
    (-Complex.I) • mixerHam N ∈ LieAlgebra.Unitary.su (BitString N) := by
  simpa [neg_smul] using (LieAlgebra.Unitary.su (BitString N)).neg_mem (I_smul_mixerHam_mem_su N)
/-- The uniform superposition $|+\rangle$ is an eigenvector of $B$ with eigenvalue $-N$. -/
theorem mixerHam_mulVec_plusVec (N : ℕ) :
    mixerHam N *ᵥ (plusVec N).ofLp = (-(N : ℂ)) • (plusVec N).ofLp := by
  rw [mixerHam_def, Matrix.neg_mulVec, Matrix.sum_mulVec]
  simp only [pauliXMatrix_mulVec_plusVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext z; simp
/-- $|+\rangle\langle +|$ is the unique ground state of the mixer $B$, with energy $-N$. -/
theorem plusVec_isUniqueGroundState_mixerHam {ψ : EuclideanSpace ℂ (BitString N)}
    (hψ : ‖ψ‖ = 1) :
    -(N : ℝ) ≤ ((pureStateMatrix ψ * mixerHam N).trace).re ∧
      (((pureStateMatrix ψ * mixerHam N).trace).re = -(N : ℝ) ↔
        pureStateMatrix ψ = plusState N) := by
  let P (n : Fin N) := Matrix.toEuclideanLin (pauliXMatrix n)
  have hsq (n : Fin N) : ‖ψ - P n ψ‖ ^ 2 = 2 - 2 * (⟪ψ, P n ψ⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_toEuclideanLin_unitary (pauliXMatrix_mem_unitaryGroup n), hψ]
    simp; ring
  have hgap : ((pureStateMatrix ψ * mixerHam N).trace).re + (N : ℝ) =
      (1 / 2 : ℝ) * ∑ n : Fin N, ‖ψ - P n ψ‖ ^ 2 := by
    rw [trace_pureStateMatrix_mul, mixerHam_def, map_neg, map_sum, LinearMap.neg_apply,
      LinearMap.sum_apply, inner_neg_right, inner_sum, Complex.neg_re, Complex.re_sum]
    simp_rw [hsq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hnn : 0 ≤ ∑ n : Fin N, ‖ψ - P n ψ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hEq ↦ ?_⟩⟩
  · have hsum0 : ∑ k : Fin N, ‖ψ - P k ψ‖ ^ 2 = 0 := by linarith
    have hflip_eq (n : Fin N) (z : BitString N) :
        ψ.ofLp z = ψ.ofLp (QuantumInformation.bitFlip n z) := by
      have hn := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 n
        (Finset.mem_univ n)
      simpa [P, pauliXMatrix_mulVec] using
        congrFun (congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn)))) z
    have hconst (z z' : BitString N) : ψ.ofLp z = ψ.ofLp z' := by
      obtain ⟨p⟩ := (SimpleGraph.connected_hypercubeGraph N).preconnected z z'; induction p with
      | nil => rfl
      | cons hadj _ ih =>
        obtain ⟨n, rfl⟩ := (hammingDist_eq_one_iff_exists_bitFlip _ _).mp
          (SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj)
        exact (hflip_eq n _).trans ih
    set c : ℂ := ψ.ofLp (fun _ ↦ false) * (Real.sqrt (2 ^ N) : ℂ)
    have hne : (Real.sqrt (2 ^ N) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 ^ N)).ne'
    have hvec : ψ = c • plusVec N := by
      apply WithLp.ofLp_injective 2; ext z; rw [hconst z (fun _ ↦ false)]
      simp [c, hne]
    have hc : ‖c‖ = 1 := by simpa [hψ, norm_smul] using (congrArg norm hvec).symm
    exact (pureStateMatrix_eq_iff hψ (norm_plusVec N)).mpr ⟨c, hc, hvec⟩
  · rw [hEq, plusState_def, trace_pureStateMatrix_mul,
      show Matrix.toEuclideanLin (mixerHam N) (plusVec N) = (-(N : ℂ)) • plusVec N from
        WithLp.ofLp_injective 2 (mixerHam_mulVec_plusVec N),
      inner_smul_right, inner_self_eq_norm_sq_to_K, norm_plusVec]; simp
/-- The exact L2 operator norm of the mixer Hamiltonian $B$ equals $N$. -/
theorem l2OpNorm_mixerHam (N : ℕ) : ‖mixerHam N‖ = (N : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [mixerHam_def, norm_neg]
    exact (norm_sum_le _ _).trans_eq (by simp [l2OpNorm_pauliXMatrix])
  · have hmul := Matrix.l2_opNorm_mulVec (mixerHam N) (plusVec N)
    rw [mixerHam_mulVec_plusVec, norm_plusVec, mul_one] at hmul
    simpa [norm_smul, norm_plusVec] using hmul

end QAOA

/-! ### Complex Matrix Trace–Operator Hölder Inequality and Hermitian Duality -/

section TraceOperatorDuality
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Matrix trace–operator Hölder inequality**: $|\mathrm{tr}(KA)| \le \|K\|_1 \|A\|_\infty$. -/
theorem norm_trace_mul_le_schattenNorm_one_mul_l2OpNorm (K A : Matrix V V ℂ) :
    ‖(K * A).trace‖ ≤ Matrix.schattenNorm 1 K * ‖A‖ := by
  let T := Matrix.toEuclideanLin K; let v := T.rightSingularBasis
  have htr : (K * A).trace =
      LinearMap.trace ℂ (EuclideanSpace ℂ V) (Matrix.toEuclideanLin A ∘ₗ T) := by
    rw [Matrix.trace_mul_comm K A,
      show Matrix.toEuclideanLin A ∘ₗ T = Matrix.toEuclideanLin (A * K) from
        (Matrix.toLpLin_mul_same (p := 2) A K).symm,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (A * K) (EuclideanSpace.basisFun V ℂ).toBasis).symm
  rw [htr, LinearMap.trace_eq_sum_inner _ v]; refine (norm_sum_le _ _).trans ?_
  have hterm (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ V))) :
      ‖⟪v i, (Matrix.toEuclideanLin A ∘ₗ T) (v i)⟫_ℂ‖ ≤ T.singularValues i * ‖A‖ :=
    (norm_inner_le_norm _ _).trans <| by
      rw [v.norm_eq_one, one_mul]
      exact ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A).le_opNorm (T (v i))).trans_eq
        (by rw [Matrix.l2_opNorm_toEuclideanCLM, LinearMap.norm_apply_rightSingularBasis, mul_comm])
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [← Finset.sum_mul, Matrix.schattenNorm_one]; congr 1
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun _ ↦ rfl

/-- **Hermitian trace–operator duality (supremum)**: for Hermitian $A$ on nonempty finite $V$,
$\max\{\mathrm{Re}\,\mathrm{tr}(KA) : K = K^\dagger,\, \|K\|_1 \le 1\} = \|A\|_\infty$. -/
theorem isGreatest_re_trace_mul_hermitian_unitBall [Nonempty V] {A : Matrix V V ℂ}
    (hA : A.IsHermitian) :
    IsGreatest
      {t : ℝ | ∃ K : Matrix V V ℂ, K.IsHermitian ∧ Matrix.schattenNorm 1 K ≤ 1 ∧
        t = (K * A).trace.re} ‖A‖ := by
  refine ⟨?_, fun _ ⟨K, _, hK1, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_trace_mul_le_schattenNorm_one_mul_l2OpNorm K A).trans
      (by simpa using mul_le_mul_of_nonneg_right hK1 (norm_nonneg A))))⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : V ↦ |hA.eigenvalues i|) Finset.univ_nonempty
  have hnormA : ‖A‖ = |hA.eigenvalues i₀| := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦
      by simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i))
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i₀)
  let v := hA.eigenvectorBasis i₀; let s : ℝ := if 0 ≤ hA.eigenvalues i₀ then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : s * hA.eigenvalues i₀ = |hA.eigenvalues i₀| := by
    dsimp [s]; split_ifs with h0 <;> simp [abs_of_nonneg, abs_of_neg, h0, lt_of_not_ge]
  refine ⟨s • pureStateMatrix v, (pureStateMatrix_isHermitian v).smul (IsSelfAdjoint.all s), ?_, ?_⟩
  · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.schattenNorm_smul zero_lt_one,
      schattenNorm_one_pureStateMatrix, hA.eigenvectorBasis.norm_eq_one i₀]
    simp [Complex.norm_real, hs_abs]
  · have hv_eig : Matrix.toEuclideanLin A v = (hA.eigenvalues i₀ : ℂ) • v := by
      apply WithLp.ofLp_injective 2; ext k
      simpa [v, Matrix.toLpLin_apply, Complex.real_smul] using
        congrFun (hA.mulVec_eigenvectorBasis i₀) k
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_pureStateMatrix_mul, hv_eig,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.norm_eq_one i₀]
    simpa [hnormA] using hs_mul.symm

/-- **Hermitian trace–operator duality (infimum)**: for Hermitian $A$ on nonempty finite $V$,
$\min\{\mathrm{Re}\,\mathrm{tr}(KA) : K = K^\dagger,\, \|K\|_1 \le 1\} = -\|A\|_\infty$. -/
theorem isLeast_re_trace_mul_hermitian_unitBall [Nonempty V] {A : Matrix V V ℂ}
    (hA : A.IsHermitian) :
    IsLeast
      {t : ℝ | ∃ K : Matrix V V ℂ, K.IsHermitian ∧ Matrix.schattenNorm 1 K ≤ 1 ∧
        t = (K * A).trace.re} (-‖A‖) := by
  have hG := isGreatest_re_trace_mul_hermitian_unitBall hA
  have hneg (K : Matrix V V ℂ) : Matrix.schattenNorm 1 (-K) = Matrix.schattenNorm 1 K := by
    simpa using Matrix.schattenNorm_smul (p := 1) zero_lt_one (-1 : ℂ) K
  refine ⟨let ⟨K, hK, hK1, hKA⟩ := hG.1; ⟨-K, hK.neg, by rwa [hneg], by simp [hKA]⟩, ?_⟩
  rintro _ ⟨K, hK, hK1, rfl⟩
  have hle : ((-K) * A).trace.re ≤ ‖A‖ := hG.2 ⟨-K, hK.neg, by rwa [hneg], rfl⟩
  simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hle; linarith

end TraceOperatorDuality

end Papers.arxiv_2210_12406

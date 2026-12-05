module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for the Fixed-Node CTMC Quantum-to-Classical Mapping

Core definitions and foundational spectral, locality, and Pauli-operator API for the
formalization of Bravyi, Carleo, Gosset, and Liu, *"A rapidly mixing Markov chain from any
gapped quantum many-body system"* (`arXiv:2207.07044`, `main.tex`).

## Main definitions

- `BitString n`: $n$-qubit computational basis strings $\{0,1\}^n$ (`Fin n → Bool`), matching
  `Cslib.Quantum.Qubits n = EuclideanSpace ℂ (Fin n → Bool)`.
- `groundStateDist`, `realGroundStateDist`: Born probability distribution
  $\pi(x) = |\langle x|\psi\rangle|^2$ (Eq. `(pi(x))`), linked to `Cslib.Quantum.measure`.
- `sortedEigenvalue`, `groundEnergy`, `secondEigenvalue`, `spectralGap`, `IsUniqueGroundState`,
  `HasPositiveSupport`: ascending eigenvalues $\lambda_1 \le \lambda_2 \le \dots$, spectral gap
  $\gamma = \lambda_2 - \lambda_1$, unique ground-state predicate, and Eq. `(eq:pos)`.
- `hammingDist`, `ActsOnSubset`, `IsKLocalTerm`, `IsKLocalHamiltonian`: $k$-local $n$-qubit
  Hamiltonians $H = \sum_{a=1}^m H_a$ with $\|H_a\| \le 1$, together with exact off-diagonal
  Hamming-ball sparsity $\sum_{j=1}^k \binom{n}{j} \le n^k$.
- `signPosSet`, `signNonposSet`, `fixedNodeHamiltonian`, `fixedNodeOffDiag`,
  `fixedNodeGenerator`: $S^+$, $S^-$, the fixed-node Hamiltonian $F$ (Eq. `(fixed_node_def)`),
  its off-diagonal part $F_{\mathsf{od}}$, and the CTMC generator $G$ (Eq. `(G)` / `(Gxy)`).
- `IsStoquastic`: sign-problem-free (stoquastic) Hamiltonians (Appendix B).
- `pauliX`, `pauliY`, `pauliZ`, `singleQubitOp`, `twoQubitOp`, `heisenbergHamiltonian`,
  `haldaneShastryCoeff`, `haldaneShastryHamiltonian`, `haldaneShastryState`: Pauli operators,
  general positive Heisenberg Hamiltonians (Eq. `(XYZ)`), and the Haldane-Shastry model
  (Eqs. `(eq:hsh)`, `(eq:hsground)`, `(HSeq1)`).
-/

public section

namespace Papers.arxiv_2207_07044

open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Matrix

/-! ### 1. Computational Basis Strings and Ground-State Distributions -/

/-- An $n$-qubit computational basis bit string $x \in \{0,1\}^n$, matching
`Cslib.Quantum.Qubits n`. -/
abbrev BitString (n : ℕ) := Fin n → Bool

theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-- Hamming weight $|x|$ of a bit string $x \in \{0,1\}^n$, i.e., the number of `true` (`1`)
entries. -/
def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

theorem hammingWeight_eq {n : ℕ} (x : BitString n) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  simp [hammingWeight]

/-- Hamming distance between two bit strings $x, y \in \{0,1\}^n$. -/
def hammingDist {n : ℕ} (x y : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card

theorem hammingDist_eq {n : ℕ} (x y : BitString n) :
    hammingDist x y = (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card := by
  simp [hammingDist]

@[simp]
theorem hammingDist_self {n : ℕ} (x : BitString n) : hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {n : ℕ} (x y : BitString n) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDist_eq_zero_iff {n : ℕ} {x y : BitString n} :
    hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · rintro rfl i _
    exact not_not.mpr rfl

theorem hammingDist_le {n : ℕ} (x y : BitString n) : hammingDist x y ≤ n := by
  unfold hammingDist
  simpa [Fintype.card_fin] using
    (Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i))

/-- Ground-state probability distribution $\pi(x) = |\langle x|\psi\rangle|^2$ for a complex
state vector $\psi \in \mathrm{EuclideanSpace}\ \mathbb{C}\ \iota$ (Eq. `(pi(x))`). -/
noncomputable def groundStateDist {ι : Type*} (ψ : EuclideanSpace ℂ ι) (x : ι) : ℝ :=
  ‖ψ.ofLp x‖ ^ 2

/-- Real ground-state probability distribution $\pi(x) = \psi(x)^2$ for a real state vector
$\psi : \iota \to \mathbb{R}$. -/
def realGroundStateDist {ι : Type*} (ψ : ι → ℝ) (x : ι) : ℝ :=
  (ψ x) ^ 2

/-- Strict positivity of every basis amplitude, $\pi(x) > 0$ for all $x$ (Eq. `(eq:pos)`). -/
def HasPositiveSupport {ι 𝕜 : Type*} [Zero 𝕜] (ψ : ι → 𝕜) : Prop :=
  ∀ x : ι, ψ x ≠ 0

theorem groundStateDist_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (x : ι) :
    groundStateDist ψ x = ‖ψ.ofLp x‖ ^ 2 := by
  simp [groundStateDist]

theorem realGroundStateDist_apply {ι : Type*} (ψ : ι → ℝ) (x : ι) :
    realGroundStateDist ψ x = (ψ x) ^ 2 := by
  simp [realGroundStateDist]

theorem HasPositiveSupport.apply {ι 𝕜 : Type*} [Zero 𝕜] {ψ : ι → 𝕜}
    (h : HasPositiveSupport ψ) (x : ι) : ψ x ≠ 0 :=
  h x

theorem hasPositiveSupport_iff {ι 𝕜 : Type*} [Zero 𝕜] {ψ : ι → 𝕜} :
    HasPositiveSupport ψ ↔ ∀ x : ι, ψ x ≠ 0 := by
  simp [HasPositiveSupport]

theorem groundStateDist_nonneg {ι : Type*} (ψ : EuclideanSpace ℂ ι) (x : ι) :
    0 ≤ groundStateDist ψ x :=
  sq_nonneg _

theorem realGroundStateDist_nonneg {ι : Type*} (ψ : ι → ℝ) (x : ι) :
    0 ≤ realGroundStateDist ψ x :=
  sq_nonneg _

theorem realGroundStateDist_pos {ι : Type*} {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) (x : ι) :
    0 < realGroundStateDist ψ x :=
  sq_pos_of_ne_zero (hpos x)

theorem sum_groundStateDist {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ∑ x : ι, groundStateDist ψ x = ‖ψ‖ ^ 2 := by
  simpa [groundStateDist] using (EuclideanSpace.norm_sq_eq ψ).symm

theorem sum_groundStateDist_eq_one {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : ∑ x : ι, groundStateDist ψ x = 1 := by
  rw [sum_groundStateDist, hψ, one_pow]

theorem sum_realGroundStateDist_eq_one {ι : Type*} [Fintype ι] {ψ : ι → ℝ}
    (hψ : ∑ x : ι, (ψ x) ^ 2 = 1) : ∑ x : ι, realGroundStateDist ψ x = 1 :=
  hψ

/-- Bridge between `groundStateDist` and `Cslib.Quantum.measure`. -/
theorem cslib_measure_apply_eq {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (x : ι) :
    Cslib.Quantum.measure ψ hψ x = ENNReal.ofReal (groundStateDist ψ x) :=
  Cslib.Quantum.measure_apply ψ hψ x

/-- Minimum probability $\pi^* = \min_x \pi(x)$ over a finite nonempty state space. -/
noncomputable def minProb {ι : Type*} [Fintype ι] [Nonempty ι] (π : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty π

theorem minProb_le {ι : Type*} [Fintype ι] [Nonempty ι] (π : ι → ℝ) (x : ι) :
    minProb π ≤ π x :=
  Finset.inf'_le π (Finset.mem_univ x)

theorem minProb_pos {ι : Type*} [Fintype ι] [Nonempty ι] {π : ι → ℝ}
    (hπ : ∀ x, 0 < π x) : 0 < minProb π := by
  rw [minProb, Finset.lt_inf'_iff]
  intro x _
  exact hπ x

theorem minProb_le_inv_card {ι : Type*} [Fintype ι] [Nonempty ι] {π : ι → ℝ}
    (hsum : ∑ x : ι, π x = 1) :
    minProb π ≤ (Fintype.card ι : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : minProb π * (Fintype.card ι : ℝ) ≤ 1 := by
    calc minProb π * (Fintype.card ι : ℝ)
        = ∑ _x : ι, minProb π := by simp [mul_comm]
      _ ≤ ∑ x : ι, π x := Finset.sum_le_sum fun x _ ↦ minProb_le π x
      _ = 1 := hsum
  rw [← one_div, le_div_iff₀ hcard_pos]
  exact hmul

/-! ### 2. Ascending Eigenvalues, Spectral Gap, and Unique Ground States -/

section Spectral

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Eigenvalues of a Hermitian matrix `H` sorted in ascending order
$\lambda_0(H) \le \lambda_1(H) \le \dots \le \lambda_{N-1}(H)$ (corresponding to
$\lambda_1 \le \lambda_2 \le \dots \le \lambda_{2^n}$ in `main.tex`). -/
noncomputable def sortedEigenvalue {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (i : Fin (Fintype.card ι)) : ℝ :=
  hH.eigenvalues₀ (Fin.rev i)

theorem sortedEigenvalue_monotone {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) :
    Monotone (sortedEigenvalue hH) := fun _ _ hij ↦
  hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- The smallest eigenvalue (ground energy) $\lambda_1(H)$ of a Hermitian matrix on a nonempty
index type. -/
noncomputable def groundEnergy [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) : ℝ :=
  sortedEigenvalue hH ⟨0, Fintype.card_pos⟩

/-- The second-smallest eigenvalue $\lambda_2(H)$ of a Hermitian matrix on an index type of
cardinality at least $2$. -/
noncomputable def secondEigenvalue {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : ℝ :=
  sortedEigenvalue hH ⟨1, by omega⟩

/-- The spectral gap $\gamma(H) = \lambda_2(H) - \lambda_1(H)$ of a Hermitian matrix on an index
type of cardinality at least $2$. -/
noncomputable def spectralGap [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : ℝ :=
  secondEigenvalue hH hcard - groundEnergy hH

theorem groundEnergy_eq_sortedEigenvalue [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) :
    groundEnergy hH = sortedEigenvalue hH ⟨0, Fintype.card_pos⟩ := by
  simp [groundEnergy]

theorem secondEigenvalue_eq_sortedEigenvalue {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    secondEigenvalue hH hcard = sortedEigenvalue hH ⟨1, by omega⟩ := by
  simp [secondEigenvalue]

theorem spectralGap_eq [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    spectralGap hH hcard = secondEigenvalue hH hcard - groundEnergy hH := by
  simp [spectralGap]

theorem groundEnergy_le_secondEigenvalue [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    groundEnergy hH ≤ secondEigenvalue hH hcard :=
  sortedEigenvalue_monotone hH (by simp)

theorem spectralGap_nonneg [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : 0 ≤ spectralGap hH hcard :=
  sub_nonneg.mpr (groundEnergy_le_secondEigenvalue hH hcard)

end Spectral

/-- Equivalence indexing `hH.eigenvalues` in ascending order. -/
noncomputable def ascendingEigIndex (ι : Type*) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  (Equiv.refl (Fin (Fintype.card ι))).trans
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))))

section Spectral2

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

theorem eigenvalues_ascendingEigIndex {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    hH.eigenvalues (ascendingEigIndex ι i) = sortedEigenvalue hH i := by
  simp only [ascendingEigIndex, Equiv.refl_trans, Equiv.trans_apply, Fin.revPerm_apply,
    sortedEigenvalue]
  exact hH.eigenvalues_apply_equivOfCardEq (Fin.rev i)

theorem groundEnergy_le_eigenvalues [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (j : ι) : groundEnergy hH ≤ hH.eigenvalues j := by
  let i := (ascendingEigIndex ι).symm j
  have hi : hH.eigenvalues j = sortedEigenvalue hH i := by
    rw [← eigenvalues_ascendingEigIndex hH i, Equiv.apply_symm_apply]
  rw [hi]
  exact sortedEigenvalue_monotone hH (Fin.zero_le i)

theorem secondEigenvalue_le_eigenvalues_of_ne_ground {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) {j : ι}
    (hj : j ≠ ascendingEigIndex ι ⟨0, by omega⟩) :
    secondEigenvalue hH hcard ≤ hH.eigenvalues j := by
  let i := (ascendingEigIndex ι).symm j
  have hi_ne : i ≠ ⟨0, by omega⟩ := by
    intro h0
    apply hj
    simpa [i, h0] using ((ascendingEigIndex ι).apply_symm_apply j).symm
  have hval : i.val ≠ 0 := fun hv ↦ hi_ne (Fin.ext hv)
  have hi_ge : (⟨1, by omega⟩ : Fin (Fintype.card ι)) ≤ i := by
    change 1 ≤ i.val
    omega
  have hij : hH.eigenvalues j = sortedEigenvalue hH i := by
    rw [← eigenvalues_ascendingEigIndex hH i, Equiv.apply_symm_apply]
  rw [hij]
  exact sortedEigenvalue_monotone hH hi_ge

/-- Rayleigh-quotient lower bound: for any Hermitian matrix `H` and any vector `v`,
`groundEnergy hH * ‖v‖^2 ≤ Re ⟨v, H v⟩`. -/
theorem groundEnergy_mul_norm_sq_le_re_inner [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (v : EuclideanSpace 𝕜 ι) :
    groundEnergy hH * ‖v‖ ^ 2 ≤ RCLike.re (inner 𝕜 v (H.toEuclideanLin v)) := by
  classical
  let b := hH.eigenvectorBasis
  let c : ι → 𝕜 := fun j ↦ inner 𝕜 (b j) v
  have hv_eq : v = ∑ j, c j • b j := (b.sum_repr' v).symm
  have hnorm_sq : ‖v‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    have h1 := b.repr.norm_map v
    rw [← h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, OrthonormalBasis.repr_apply_apply]
  have hinner : inner 𝕜 v (H.toEuclideanLin v) = ∑ j, (hH.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2 := by
    conv_lhs => rw [hv_eq]
    exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  rw [hinner, map_sum, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hterm : RCLike.re ((hH.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2) =
      hH.eigenvalues j * ‖c j‖ ^ 2 := by
    have hofReal : ((hH.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2) =
        ((hH.eigenvalues j * ‖c j‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
    rw [hofReal, RCLike.ofReal_re]
  rw [hterm]
  exact mul_le_mul_of_nonneg_right (groundEnergy_le_eigenvalues hH j) (sq_nonneg _)

end Spectral2

/-- Predicate expressing that `ψ` is the unique (non-degenerate) unit ground state of a
Hermitian matrix `H` on a space of dimension at least `2`. -/
structure IsUniqueGroundState {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι 𝕜) (ψ : EuclideanSpace 𝕜 ι) : Prop where
  isHermitian : H.IsHermitian
  card_ge_two : 2 ≤ Fintype.card ι
  norm_eq_one : ‖ψ‖ = 1
  isEigenvector : H.toEuclideanLin ψ = (groundEnergy isHermitian : 𝕜) • ψ
  spectralGap_pos : 0 < spectralGap isHermitian card_ge_two

section Spectral

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Any vector `φ` orthogonal to the unique ground state `ψ` satisfies the Rayleigh lower bound
`secondEigenvalue * ‖φ‖^2 ≤ Re ⟨φ, H φ⟩`. -/
theorem IsUniqueGroundState.secondEigenvalue_mul_norm_sq_le_re_inner [Nonempty ι]
    {H : Matrix ι ι 𝕜} {ψ : EuclideanSpace 𝕜 ι} (hgs : IsUniqueGroundState H ψ)
    {φ : EuclideanSpace 𝕜 ι} (horth : inner 𝕜 ψ φ = 0) :
    secondEigenvalue hgs.isHermitian hgs.card_ge_two * ‖φ‖ ^ 2 ≤
      RCLike.re (inner 𝕜 φ (H.toEuclideanLin φ)) := by
  classical
  let hH := hgs.isHermitian
  let b := hH.eigenvectorBasis
  let j₀ := ascendingEigIndex ι ⟨0, Fintype.card_pos⟩
  have hψ_other_zero : ∀ j : ι, j ≠ j₀ → inner 𝕜 (b j) ψ = 0 := by
    intro j hj
    have hdiff : hH.eigenvalues j ≠ groundEnergy hH := by
      have hge := secondEigenvalue_le_eigenvalues_of_ne_ground hH hgs.card_ge_two hj
      have hgap := hgs.spectralGap_pos
      unfold spectralGap at hgap
      linarith
    have hsym : inner 𝕜 (H.toEuclideanLin (b j)) ψ = inner 𝕜 (b j) (H.toEuclideanLin ψ) :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (b j) ψ
    rw [hH.toEuclideanLin_eigenvectorBasis j, hgs.isEigenvector, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal] at hsym
    have hmul : ((hH.eigenvalues j - groundEnergy hH : ℝ) : 𝕜) * inner 𝕜 (b j) ψ = 0 := by
      push_cast
      linear_combination hsym
    have hne : ((hH.eigenvalues j - groundEnergy hH : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hdiff
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hψ_eq : ψ = inner 𝕜 (b j₀) ψ • b j₀ := by
    have hsum := (b.sum_repr' ψ).symm
    rw [Finset.sum_eq_single j₀] at hsum
    · exact hsum
    · intro j _ hj
      simp [hψ_other_zero j hj]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  have hcoeff_ne : inner 𝕜 (b j₀) ψ ≠ 0 := by
    intro hz
    have hψ0 : ψ = 0 := by rw [hψ_eq, hz, zero_smul]
    have := hgs.norm_eq_one
    rw [hψ0, norm_zero] at this
    norm_num at this
  have hφ_j₀_zero : inner 𝕜 (b j₀) φ = 0 := by
    rw [hψ_eq, inner_smul_left] at horth
    exact (mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr hcoeff_ne)
  let c : ι → 𝕜 := fun j ↦ inner 𝕜 (b j) φ
  have hφ_eq : φ = ∑ j, c j • b j := (b.sum_repr' φ).symm
  have hnorm_sq : ‖φ‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    have h1 := b.repr.norm_map φ
    rw [← h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, OrthonormalBasis.repr_apply_apply]
  have hinner : inner 𝕜 φ (H.toEuclideanLin φ) = ∑ j, (hH.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2 := by
    conv_lhs => rw [hφ_eq]
    exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  rw [hinner, map_sum, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hterm : RCLike.re ((hH.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2) =
      hH.eigenvalues j * ‖c j‖ ^ 2 := by
    have hofReal : ((hH.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2) =
        ((hH.eigenvalues j * ‖c j‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
    rw [hofReal, RCLike.ofReal_re]
  rw [hterm]
  by_cases hj : j = j₀
  · subst hj
    have hc0 : c j₀ = 0 := hφ_j₀_zero
    simp [hc0]
  · exact mul_le_mul_of_nonneg_right
      (secondEigenvalue_le_eigenvalues_of_ne_ground hH hgs.card_ge_two hj) (sq_nonneg _)

/-- Every ground-state eigenvector of `H` is a scalar multiple of the unique ground state `ψ`. -/
theorem IsUniqueGroundState.eq_smul_of_isEigenvector [Nonempty ι]
    {H : Matrix ι ι 𝕜} {ψ : EuclideanSpace 𝕜 ι} (hgs : IsUniqueGroundState H ψ)
    {φ : EuclideanSpace 𝕜 ι}
    (hφ : H.toEuclideanLin φ = (groundEnergy hgs.isHermitian : 𝕜) • φ) :
    φ = inner 𝕜 ψ φ • ψ := by
  let r : EuclideanSpace 𝕜 ι := φ - inner 𝕜 ψ φ • ψ
  have horth : inner 𝕜 ψ r = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hgs.norm_eq_one]
    simp
  have hr_eig : H.toEuclideanLin r = (groundEnergy hgs.isHermitian : 𝕜) • r := by
    dsimp only [r]
    rw [map_sub, map_smul, hφ, hgs.isEigenvector, smul_sub, smul_comm]
  have hlb := hgs.secondEigenvalue_mul_norm_sq_le_re_inner horth
  have hinner_r : RCLike.re (inner 𝕜 r (H.toEuclideanLin r)) =
      groundEnergy hgs.isHermitian * ‖r‖ ^ 2 := by
    rw [hr_eig, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hofReal : ((groundEnergy hgs.isHermitian : 𝕜) * (‖r‖ : 𝕜) ^ 2) =
        ((groundEnergy hgs.isHermitian * ‖r‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
    rw [hofReal, RCLike.ofReal_re]
  rw [hinner_r] at hlb
  have hgap := hgs.spectralGap_pos
  unfold spectralGap at hgap
  have hr_sq : ‖r‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖r‖]
  have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hr_sq)
  exact sub_eq_zero.mp hr0

/-- Operator norm lower bound from the spectral gap: `spectralGap hH hcard ≤ 2 * ‖H‖`. -/
theorem spectralGap_le_two_mul_norm [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    spectralGap hH hcard ≤ 2 * ‖H‖ := by
  have hbound : ∀ i : Fin (Fintype.card ι), |sortedEigenvalue hH i| ≤ ‖H‖ := by
    intro i
    rw [← eigenvalues_ascendingEigIndex hH i, Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hH]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues (ascendingEigIndex ι i)
  have h1 := hbound ⟨0, Fintype.card_pos⟩
  have h2 := hbound ⟨1, by omega⟩
  rw [abs_le] at h1 h2
  unfold spectralGap groundEnergy secondEigenvalue
  linarith

/-- A gapped Hamiltonian has strictly positive operator norm. -/
theorem norm_pos_of_spectralGap_pos [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) (hgap : 0 < spectralGap hH hcard) : 0 < ‖H‖ := by
  linarith [spectralGap_le_two_mul_norm hH hcard]

end Spectral

/-! ### 3. $k$-Local $n$-Qubit Hamiltonians and Exact Sparsity Bounds -/

section KLocal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A matrix `M` on $n$-qubit bit strings acts nontrivially only on a qubit subset
`S : Finset (Fin n)` if `M x y = 0` whenever `x` and `y` disagree outside `S`, and `M x y`
depends only on the restrictions of `x` and `y` to `S`. -/
def ActsOnSubset {n : ℕ} (S : Finset (Fin n)) (M : Matrix (BitString n) (BitString n) 𝕜) : Prop :=
  (∀ x y : BitString n, (∃ i : Fin n, i ∉ S ∧ x i ≠ y i) → M x y = 0) ∧
  (∀ x y x' y' : BitString n,
    (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i ∉ S, x i = y i) →
    (∀ i ∉ S, x' i = y' i) →
    M x y = M x' y')

/-- A single $k$-local Hermitian interaction term acting on at most $k$ qubits with operator norm
at most $1$ (`main.tex` L132–134). -/
def IsKLocalTerm {n : ℕ} (k : ℕ) (M : Matrix (BitString n) (BitString n) 𝕜) : Prop :=
  M.IsHermitian ∧ ‖M‖ ≤ 1 ∧ ∃ S : Finset (Fin n), S.card ≤ k ∧ ActsOnSubset S M

/-- A $k$-local $n$-qubit Hamiltonian $H = \sum_{a=1}^m H_a$ where each $H_a$ is a $k$-local
Hermitian term with $\|H_a\| \le 1$ (`main.tex` L131–134). -/
def IsKLocalHamiltonian {n : ℕ} (k : ℕ) (H : Matrix (BitString n) (BitString n) 𝕜) : Prop :=
  ∃ (m : ℕ) (terms : Fin m → Matrix (BitString n) (BitString n) 𝕜),
    (∀ a : Fin m, IsKLocalTerm k (terms a)) ∧ H = ∑ a : Fin m, terms a

theorem actsOnSubset_iff {n : ℕ} {S : Finset (Fin n)}
    {M : Matrix (BitString n) (BitString n) 𝕜} :
    ActsOnSubset S M ↔
      (∀ x y : BitString n, (∃ i : Fin n, i ∉ S ∧ x i ≠ y i) → M x y = 0) ∧
      (∀ x y x' y' : BitString n,
        (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
        (∀ i ∉ S, x i = y i) →
        (∀ i ∉ S, x' i = y' i) →
        M x y = M x' y') :=
  Iff.rfl

theorem isKLocalTerm_iff {n k : ℕ} {M : Matrix (BitString n) (BitString n) 𝕜} :
    IsKLocalTerm k M ↔
      M.IsHermitian ∧ ‖M‖ ≤ 1 ∧ ∃ S : Finset (Fin n), S.card ≤ k ∧ ActsOnSubset S M :=
  Iff.rfl

theorem isKLocalHamiltonian_iff {n k : ℕ} {H : Matrix (BitString n) (BitString n) 𝕜} :
    IsKLocalHamiltonian k H ↔
      ∃ (m : ℕ) (terms : Fin m → Matrix (BitString n) (BitString n) 𝕜),
        (∀ a : Fin m, IsKLocalTerm k (terms a)) ∧ H = ∑ a : Fin m, terms a :=
  Iff.rfl

theorem IsKLocalTerm.apply_eq_zero_of_hammingDist_gt {n k : ℕ}
    {M : Matrix (BitString n) (BitString n) 𝕜} (hM : IsKLocalTerm k M)
    {x y : BitString n} (hdist : k < hammingDist x y) : M x y = 0 := by
  rcases hM with ⟨_, _, S, hScard, hzero, _⟩
  have hex : ∃ i : Fin n, i ∉ S ∧ x i ≠ y i := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hni
      exact hi (hall i hni)
    have hle : hammingDist x y ≤ S.card := Finset.card_le_card hsub
    omega
  exact hzero x y hex

theorem IsKLocalHamiltonian.isHermitian {n k : ℕ}
    {H : Matrix (BitString n) (BitString n) 𝕜} (hH : IsKLocalHamiltonian k H) :
    H.IsHermitian := by
  rcases hH with ⟨m, terms, hterms, rfl⟩
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (hterms a).1

theorem IsKLocalHamiltonian.apply_eq_zero_of_hammingDist_gt {n k : ℕ}
    {H : Matrix (BitString n) (BitString n) 𝕜} (hH : IsKLocalHamiltonian k H)
    {x y : BitString n} (hdist : k < hammingDist x y) : H x y = 0 := by
  rcases hH with ⟨m, terms, hterms, rfl⟩
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a _ ↦ (hterms a).apply_eq_zero_of_hammingDist_gt hdist

/-- The set of bit strings at Hamming distance in `[1, k]` from `x`. -/
def offDiagHammingBall {n : ℕ} (k : ℕ) (x : BitString n) : Finset (BitString n) :=
  Finset.univ.filter fun y : BitString n ↦ y ≠ x ∧ hammingDist x y ≤ k

/-- The set of bit strings at Hamming distance at most `k` from `x`. -/
def closedHammingBall {n : ℕ} (k : ℕ) (x : BitString n) : Finset (BitString n) :=
  Finset.univ.filter fun y : BitString n ↦ hammingDist x y ≤ k

theorem mem_offDiagHammingBall {n : ℕ} {k : ℕ} {x y : BitString n} :
    y ∈ offDiagHammingBall k x ↔ y ≠ x ∧ hammingDist x y ≤ k := by
  simp [offDiagHammingBall]

theorem mem_closedHammingBall {n : ℕ} {k : ℕ} {x y : BitString n} :
    y ∈ closedHammingBall k x ↔ hammingDist x y ≤ k := by
  simp [closedHammingBall]

/-- Bijection between bit strings at Hamming distance `j` from `x` and `j`-element subsets of
`Fin n`. -/
theorem card_filter_hammingDist_eq {n : ℕ} (x : BitString n) (j : ℕ) :
    (Finset.univ.filter fun y : BitString n ↦ hammingDist x y = j).card = n.choose j := by
  have hbij : (Finset.univ.filter fun y : BitString n ↦ hammingDist x y = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun y _ ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hy⟩
    · intro y₁ _ y₂ _ hEq
      funext i
      have hiff : (x i ≠ y₁ i) ↔ (x i ≠ y₂ i) := by
        have hmem := Finset.ext_iff.mp hEq i
        simpa using hmem
      cases hx : x i <;> cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i ↦ if i ∈ S then !(x i) else x i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : (Finset.univ.filter fun i : Fin n ↦
            x i ≠ (if i ∈ S then !(x i) else x i)) = S := by
          ext i
          by_cases hi : i ∈ S <;> simp [hi]
        unfold hammingDist
        rw [hfilt, hS.2]
      · ext i
        by_cases hi : i ∈ S <;> simp [hi]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_offDiagHammingBall {n : ℕ} (k : ℕ) (x : BitString n) :
    (offDiagHammingBall k x).card = ∑ j ∈ Finset.Icc 1 k, n.choose j := by
  have hdisj : offDiagHammingBall k x =
      (Finset.Icc 1 k).biUnion (fun j ↦ Finset.univ.filter fun y : BitString n ↦
        hammingDist x y = j) := by
    ext y
    simp only [offDiagHammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hle⟩
      have hpos : 1 ≤ hammingDist x y := by
        have h0 : hammingDist x y ≠ 0 := by
          intro h
          exact hne (hammingDist_eq_zero_iff.mp h).symm
        omega
      exact ⟨hammingDist x y, ⟨hpos, hle⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjk⟩, hEq⟩
      refine ⟨?_, hEq ▸ hjk⟩
      intro heq
      rw [heq, hammingDist_self] at hEq
      omega
  rw [hdisj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ card_filter_hammingDist_eq x j
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
    exact hij (hyi.symm.trans hyj)

private lemma factorial_mul_choose_le_pow (n m : ℕ) :
    m.factorial * n.choose m ≤ n ^ m := by
  have h1 : m.factorial * n.choose m = n.descFactorial m :=
    (Nat.descFactorial_eq_factorial_mul_choose n m).symm
  rw [h1]
  exact Nat.descFactorial_le_pow n m

/-- Elementary binomial inequality: for every $n \ge 1$ and $k \ge 0$,
$\sum_{j=1}^k \binom{n}{j} \le n^k$. -/
theorem sum_choose_Icc_one_le_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, n.choose j ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hn1 : n = 1
      · subst hn1
        have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), (1 : ℕ).choose j = 1 := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro j hj hne
            simp only [Finset.mem_Icc] at hj
            exact Nat.choose_eq_zero_of_lt (by omega)
          · intro h1
            simp only [Finset.mem_Icc] at h1
            omega
        simp [hsum]
      · have hn2 : 2 ≤ n := by omega
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
          simp
        rw [hIcc, Finset.sum_insert hnotmem]
        have hchoose_le : 2 * n.choose (k + 1) ≤ n ^ (k + 1) := by
          have hfac : (k + 1).factorial * n.choose (k + 1) ≤ n ^ (k + 1) :=
            factorial_mul_choose_le_pow n (k + 1)
          have h2le : 2 ≤ (k + 1).factorial := by
            have h2fac : Nat.factorial 2 ≤ (k + 1).factorial := Nat.factorial_le (by omega)
            simpa using h2fac
          calc 2 * n.choose (k + 1)
              ≤ (k + 1).factorial * n.choose (k + 1) := Nat.mul_le_mul_right _ h2le
            _ ≤ n ^ (k + 1) := hfac
        have hpow_le : 2 * n ^ k ≤ n ^ (k + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hn2
        omega

/-- Exact off-diagonal sparsity bound: for any $n \ge 1$, the number of off-diagonal bit strings
within Hamming distance $k$ of $x$ is at most $n^k$. -/
theorem card_offDiagHammingBall_le_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : BitString n) :
    (offDiagHammingBall k x).card ≤ n ^ k := by
  rw [card_offDiagHammingBall]
  exact sum_choose_Icc_one_le_pow hn k

theorem card_closedHammingBall_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : BitString n) :
    (closedHammingBall k x).card ≤ 1 + n ^ k := by
  have hunion : closedHammingBall k x = insert x (offDiagHammingBall k x) := by
    ext y
    simp only [closedHammingBall, offDiagHammingBall, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  rw [hunion]
  calc (insert x (offDiagHammingBall k x)).card
      ≤ (offDiagHammingBall k x).card + 1 := Finset.card_insert_le _ _
    _ ≤ n ^ k + 1 := Nat.add_le_add_right (card_offDiagHammingBall_le_pow hn k x) 1
    _ = 1 + n ^ k := Nat.add_comm _ _

end KLocal

/-! ### 4. Fixed-Node Hamiltonian and CTMC Generator Matrix -/

section L1Dist

variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$ distance $\|p - q\|_1 = \sum_x |p(x) - q(x)|$ between two real-valued functions
on a finite state space (`main.tex` L231, L545, L738). -/
def l1Dist (p q : ι → ℝ) : ℝ :=
  ∑ x : ι, |p x - q x|

theorem l1Dist_eq (p q : ι → ℝ) : l1Dist p q = ∑ x : ι, |p x - q x| := by
  simp [l1Dist]

theorem l1Dist_nonneg (p q : ι → ℝ) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Dist_comm (p q : ι → ℝ) : l1Dist p q = l1Dist q p := by
  unfold l1Dist
  refine Finset.sum_congr rfl fun x _ ↦ abs_sub_comm (p x) (q x)

theorem l1Dist_triangle (p q r : ι → ℝ) : l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ abs_sub_le (p x) (q x) (r x)

end L1Dist

section FixedNodeDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set $S^+$ of off-diagonal pairs $(x, y)$ with $\psi(x) H_{xy} \psi(y) > 0$
(Eq. `(eq:fnode1)`). -/
def signPosSet (H : Matrix ι ι ℝ) (ψ : ι → ℝ) : Set (ι × ι) :=
  { p | p.1 ≠ p.2 ∧ 0 < ψ p.1 * H p.1 p.2 * ψ p.2 }

/-- The set $S^-$ of off-diagonal pairs $(x, y)$ with $\psi(x) H_{xy} \psi(y) \le 0$
(Eq. `(eq:fnode2)`). -/
def signNonposSet (H : Matrix ι ι ℝ) (ψ : ι → ℝ) : Set (ι × ι) :=
  { p | p.1 ≠ p.2 ∧ ψ p.1 * H p.1 p.2 * ψ p.2 ≤ 0 }

/-- The fixed-node Hamiltonian $F$ associated with a real symmetric Hamiltonian $H$ and ground
state $\psi$ (Eq. `(fixed_node_def)`). -/
noncomputable def fixedNodeHamiltonian (H : Matrix ι ι ℝ) (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦
    if x = y then
      H x x + ∑ z ∈ Finset.univ.filter (fun z ↦ z ≠ x ∧ 0 < ψ x * H x z * ψ z),
        H x z * (ψ z / ψ x)
    else if 0 < ψ x * H x y * ψ y then
      0
    else
      H x y

/-- The off-diagonal part $F_{\mathsf{od}}$ of the fixed-node Hamiltonian $F$, obtained by setting
all diagonal entries to zero (Lemma 4, `main.tex` L670–671). -/
noncomputable def fixedNodeOffDiag (H : Matrix ι ι ℝ) (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦
    if x = y then 0 else fixedNodeHamiltonian H ψ x y

/-- The CTMC generator matrix $G$ defined directly from $H$ and $\psi$ via Eq. `(Gxy)` with zero
column sums (`main.tex` L213, L220). -/
noncomputable def fixedNodeGenerator (H : Matrix ι ι ℝ) (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦
    if x = y then
      -(∑ z ∈ Finset.univ.filter (· ≠ y), max 0 (-(H z y * (ψ z / ψ y))))
    else
      max 0 (-(H x y * (ψ x / ψ y)))

/-- The probability distribution $\pi_t(x) = \langle x | e^{Gt} | x_{in} \rangle$ reached by the
CTMC at time $t$ starting from $x_{in}$ (`main.tex` L205, L236). -/
noncomputable def ctmcDist (G : Matrix ι ι ℝ) (x_in : ι) (t : ℝ) (x : ι) : ℝ :=
  NormedSpace.exp (t • G) x x_in

theorem ctmcDist_apply (G : Matrix ι ι ℝ) (x_in : ι) (t : ℝ) (x : ι) :
    ctmcDist G x_in t x = NormedSpace.exp (t • G) x x_in := by
  simp [ctmcDist]

theorem fixedNodeOffDiag_apply (H : Matrix ι ι ℝ) (ψ : ι → ℝ) (x y : ι) :
    fixedNodeOffDiag H ψ x y = if x = y then 0 else fixedNodeHamiltonian H ψ x y := by
  simp [fixedNodeOffDiag]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_signPosSet {H : Matrix ι ι ℝ} {ψ : ι → ℝ} {p : ι × ι} :
    p ∈ signPosSet H ψ ↔ p.1 ≠ p.2 ∧ 0 < ψ p.1 * H p.1 p.2 * ψ p.2 := by
  simp [signPosSet]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_signNonposSet {H : Matrix ι ι ℝ} {ψ : ι → ℝ} {p : ι × ι} :
    p ∈ signNonposSet H ψ ↔ p.1 ≠ p.2 ∧ ψ p.1 * H p.1 p.2 * ψ p.2 ≤ 0 := by
  simp [signNonposSet]

theorem fixedNodeHamiltonian_apply_eq (H : Matrix ι ι ℝ) (ψ : ι → ℝ) (x : ι) :
    fixedNodeHamiltonian H ψ x x =
      H x x + ∑ z ∈ Finset.univ.filter (fun z ↦ z ≠ x ∧ 0 < ψ x * H x z * ψ z),
        H x z * (ψ z / ψ x) := by
  simp [fixedNodeHamiltonian]

theorem fixedNodeHamiltonian_apply_of_signPos {H : Matrix ι ι ℝ} {ψ : ι → ℝ} {x y : ι}
    (hne : x ≠ y) (hpos : 0 < ψ x * H x y * ψ y) :
    fixedNodeHamiltonian H ψ x y = 0 := by
  simp [fixedNodeHamiltonian, hne, hpos]

theorem fixedNodeHamiltonian_apply_of_signNonpos {H : Matrix ι ι ℝ} {ψ : ι → ℝ} {x y : ι}
    (hne : x ≠ y) (hnp : ψ x * H x y * ψ y ≤ 0) :
    fixedNodeHamiltonian H ψ x y = H x y := by
  simp [fixedNodeHamiltonian, hne, not_lt.mpr hnp]

theorem fixedNodeGenerator_apply_ne (H : Matrix ι ι ℝ) (ψ : ι → ℝ) {x y : ι} (hne : x ≠ y) :
    fixedNodeGenerator H ψ x y = max 0 (-(H x y * (ψ x / ψ y))) := by
  simp [fixedNodeGenerator, hne]

theorem fixedNodeGenerator_apply_eq (H : Matrix ι ι ℝ) (ψ : ι → ℝ) (y : ι) :
    fixedNodeGenerator H ψ y y =
      -(∑ z ∈ Finset.univ.filter (· ≠ y), max 0 (-(H z y * (ψ z / ψ y)))) := by
  simp [fixedNodeGenerator]

/-- Column sums of `fixedNodeGenerator` vanish identically. -/
theorem sum_col_fixedNodeGenerator (H : Matrix ι ι ℝ) (ψ : ι → ℝ) (y : ι) :
    ∑ x : ι, fixedNodeGenerator H ψ x y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  rw [fixedNodeGenerator_apply_eq]
  have herase : Finset.univ.erase y = Finset.univ.filter (· ≠ y) := by
    ext z; simp
  rw [herase]
  have hsum : ∑ x ∈ Finset.univ.filter (· ≠ y), fixedNodeGenerator H ψ x y =
      ∑ x ∈ Finset.univ.filter (· ≠ y), max 0 (-(H x y * (ψ x / ψ y))) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact fixedNodeGenerator_apply_ne H ψ (Finset.mem_filter.mp hx).2
  rw [hsum, neg_add_cancel]

/-- `fixedNodeGenerator` is Metzler (all off-diagonal entries are nonnegative). -/
theorem isMetzler_fixedNodeGenerator (H : Matrix ι ι ℝ) (ψ : ι → ℝ) :
    (fixedNodeGenerator H ψ).IsMetzler := by
  intro x y hne
  rw [fixedNodeGenerator_apply_ne H ψ hne]
  exact le_max_left 0 _

end FixedNodeDefs

/-! ### 5. Stoquasticity, Pauli Operators, and the Haldane-Shastry Model -/

section PauliAndHS

/-- A complex matrix is stoquastic (sign-problem free) if all entries are real and all off-diagonal
entries are nonpositive (`main.tex` L158 footnote, Appendix B L1033–1034). -/
def IsStoquastic {ι : Type*} (H : Matrix ι ι ℂ) : Prop :=
  (∀ x y : ι, (H x y).im = 0) ∧ (∀ x y : ι, x ≠ y → (H x y).re ≤ 0)

theorem isStoquastic_iff {ι : Type*} {H : Matrix ι ι ℂ} :
    IsStoquastic H ↔ (∀ x y : ι, (H x y).im = 0) ∧ (∀ x y : ι, x ≠ y → (H x y).re ≤ 0) := by
  simp [IsStoquastic]

/-- Single-qubit Pauli $X$ matrix on `Bool`, matching `Cslib.Quantum.pauliX`. -/
noncomputable abbrev pauliX : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- Single-qubit Pauli $Z$ matrix on `Bool`, matching `Cslib.Quantum.pauliZ`. -/
noncomputable abbrev pauliZ : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

theorem pauliX_apply (b c : Bool) : pauliX b c = if b = !c then 1 else 0 :=
  Cslib.Quantum.pauliX_apply b c

theorem pauliZ_apply (b c : Bool) :
    pauliZ b c = if b = c then if b = true then -1 else 1 else 0 :=
  Cslib.Quantum.pauliZ_apply b c

/-- Single-qubit Pauli $Y$ matrix on `Bool`: `Y false true = -i`, `Y true false = i`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then 0 else if b = false then -Complex.I else Complex.I

theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = c then 0 else if b = false then -Complex.I else Complex.I := by
  simp [pauliY]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [pauliY]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [pauliY, Matrix.mul_apply]

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [pauliX, pauliY, pauliZ, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.mul_apply]

theorem pauliY_mul_pauliX : pauliY * pauliX = -(Complex.I • pauliZ) := by
  ext b c
  cases b <;> cases c <;>
    simp [pauliX, pauliY, pauliZ, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.mul_apply]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [pauliX, pauliY, pauliZ, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.mul_apply]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(Complex.I • pauliX) := by
  ext b c
  cases b <;> cases c <;>
    simp [pauliX, pauliY, pauliZ, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.mul_apply]

/-- Embed a single-qubit operator `A` acting on qubit `i` of an $n$-qubit system. -/
def singleQubitOp {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun x y ↦
    if ∀ j : Fin n, j ≠ i → x j = y j then A (x i) (y i) else 0

theorem singleQubitOp_apply {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : BitString n) :
    singleQubitOp i A x y = if ∀ j : Fin n, j ≠ i → x j = y j then A (x i) (y i) else 0 := by
  simp [singleQubitOp]

/-- Tensor product of $n$ single-qubit operators $U_0 \otimes U_1 \otimes \dots \otimes U_{n-1}$. -/
def productOp {n : ℕ} (U : Fin n → Matrix Bool Bool ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, U i (x i) (y i)

theorem productOp_apply {n : ℕ} (U : Fin n → Matrix Bool Bool ℂ) (x y : BitString n) :
    productOp U x y = ∏ i : Fin n, U i (x i) (y i) := by
  simp [productOp]

theorem productOp_mul {n : ℕ} (U V : Fin n → Matrix Bool Bool ℂ) :
    productOp U * productOp V = productOp (fun i ↦ U i * V i) := by
  ext x y
  simp only [Matrix.mul_apply, productOp_apply]
  have hprod : (∏ i : Fin n, ∑ b : Bool, U i (x i) b * V i b (y i)) =
      ∑ z : BitString n, ∏ i : Fin n, (U i (x i) (z i) * V i (z i) (y i)) := by
    simpa using (Fintype.prod_sum (fun i b ↦ U i (x i) b * V i b (y i)))
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

theorem productOp_conjTranspose {n : ℕ} (U : Fin n → Matrix Bool Bool ℂ) :
    (productOp U)ᴴ = productOp (fun i ↦ (U i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, productOp_apply]
  exact star_prod _ _

theorem productOp_one {n : ℕ} :
    productOp (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [productOp_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem singleQubitOp_eq_productOp {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    singleQubitOp i A = productOp (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [singleQubitOp_apply, productOp_apply]
  by_cases hall : ∀ j : Fin n, j ≠ i → x j = y j
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hall).elim, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp only [hji, ↓reduceIte, Matrix.one_apply, hall j hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
    push Not at hall
    obtain ⟨j, hji, hne⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hne])).symm

theorem singleQubitOp_mul_singleQubitOp_same {n : ℕ} (i : Fin n)
    (A B : Matrix Bool Bool ℂ) :
    singleQubitOp i A * singleQubitOp i B = singleQubitOp i (A * B) := by
  rw [singleQubitOp_eq_productOp, singleQubitOp_eq_productOp, productOp_mul,
    singleQubitOp_eq_productOp]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem singleQubitOp_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    singleQubitOp i A * singleQubitOp j B = singleQubitOp j B * singleQubitOp i A := by
  rw [singleQubitOp_eq_productOp, singleQubitOp_eq_productOp, productOp_mul, productOp_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- Two-qubit interaction operator $A_i B_j$ acting on distinct qubits $i, j$. -/
def twoQubitOp {n : ℕ} (i j : Fin n) (A B : Matrix Bool Bool ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  singleQubitOp i A * singleQubitOp j B

/-- The isotropic Heisenberg exchange term $X_i X_j + Y_i Y_j + Z_i Z_j$ on qubits $i, j$. -/
noncomputable def heisenbergPair {n : ℕ} (i j : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  twoQubitOp i j pauliX pauliX + twoQubitOp i j pauliY pauliY + twoQubitOp i j pauliZ pauliZ

/-- General all-to-all Heisenberg Hamiltonian
$H = \sum_{1 \le i < j \le n} J_{i,j}(X_i X_j + Y_i Y_j + Z_i Z_j)$ (Eq. `(XYZ)`). -/
noncomputable def heisenbergHamiltonian {n : ℕ} (J : Fin n → Fin n → ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
    (J i j : ℂ) • heisenbergPair i j

/-- Haldane-Shastry coupling coefficient
$J_{i,j} = \frac{1}{4 \left(\frac{L}{\pi} \sin \frac{\pi(i-j)}{L}\right)^2}$ (Eq. `(eq:hsh)`). -/
noncomputable def haldaneShastryCoeff (L : ℕ) (i j : Fin L) : ℝ :=
  (4 * (((L : ℝ) / Real.pi) * Real.sin (Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (L : ℝ))) ^ 2)⁻¹

/-- The Haldane-Shastry Hamiltonian on $L$ qubits (Eq. `(eq:hsh)`). -/
noncomputable def haldaneShastryHamiltonian (L : ℕ) :
    Matrix (BitString L) (BitString L) ℂ :=
  heisenbergHamiltonian (haldaneShastryCoeff L)

/-- The Haldane-Shastry family of states $|\psi_n\rangle$ with arbitrary phases
$\theta_x \in \mathbb{R}$ (Eq. `(HSeq1)`, Appendix A). -/
noncomputable def haldaneShastryState (n : ℕ) (θ : BitString n → ℝ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x : BitString n ↦
    if 2 * hammingWeight x = n then
      Complex.exp (Complex.I * (θ x : ℂ)) *
        ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b),
          if x a = true ∧ x b = true then
            ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)
          else 1
    else 0

theorem twoQubitOp_eq {n : ℕ} (i j : Fin n) (A B : Matrix Bool Bool ℂ) :
    twoQubitOp i j A B = singleQubitOp i A * singleQubitOp j B := by
  simp [twoQubitOp]

theorem heisenbergPair_eq {n : ℕ} (i j : Fin n) :
    heisenbergPair i j =
      twoQubitOp i j pauliX pauliX + twoQubitOp i j pauliY pauliY +
        twoQubitOp i j pauliZ pauliZ := by
  simp [heisenbergPair]

theorem heisenbergHamiltonian_eq {n : ℕ} (J : Fin n → Fin n → ℝ) :
    heisenbergHamiltonian J =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (J i j : ℂ) • heisenbergPair i j := by
  simp [heisenbergHamiltonian]

theorem haldaneShastryCoeff_eq (L : ℕ) (i j : Fin L) :
    haldaneShastryCoeff L i j =
      (4 * (((L : ℝ) / Real.pi) *
        Real.sin (Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (L : ℝ))) ^ 2)⁻¹ := by
  simp [haldaneShastryCoeff]

theorem haldaneShastryHamiltonian_eq (L : ℕ) :
    haldaneShastryHamiltonian L = heisenbergHamiltonian (haldaneShastryCoeff L) := by
  simp [haldaneShastryHamiltonian]

theorem haldaneShastryState_apply (n : ℕ) (θ : BitString n → ℝ) (x : BitString n) :
    (haldaneShastryState n θ).ofLp x =
      if 2 * hammingWeight x = n then
        Complex.exp (Complex.I * (θ x : ℂ)) *
          ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b),
            if x a = true ∧ x b = true then
              ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)
            else 1
      else 0 := by
  simp [haldaneShastryState]

end PauliAndHS

end Papers.arxiv_2207_07044

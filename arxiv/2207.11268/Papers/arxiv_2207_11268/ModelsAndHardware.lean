module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2207_11268.ExtrapolationWeights
public import Papers.arxiv_2207_11268.MultiProductError
public import Papers.arxiv_2207_11268.ProductFormula

import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical Hamiltonians, Hardware Error-Mitigation Identities, LCU Cost, and Joint Witnesses

This module formalizes the physical Hamiltonians, hardware-transpilation algebraic identities,
LCU gate-count comparison, and unconditional non-degenerate physical witnesses of
`arXiv:2207.11268`:

- **Section 1 & Section 2.2 (`\label{eqn:ising}`, `main.tex:176, 339-340`)**: $n$-spin
  transverse-field Ising chain
  $H = H_1 + H_2 = -J \sum_{i=1}^{n-1} Z_i Z_{i+1} - h \sum_{i=1}^n X_i$, built on
  `Cslib.Quantum.pauliXPow` and `Cslib.Quantum.pauliZPow`, with Hermiticity, pairwise commutation
  inside each Trotter layer, exact circuit-layer exponential factorizations, and a non-commutation
  proof at $(n, J, h) = (2, 1/2, 1)$.
- **Section 3 (`main.tex:379`)**: truncated $M$-mode spin–boson Hamiltonian
  $H = \sum_{k=1}^M \omega_k a_k^\dagger a_k + \frac{\omega_s}{2} Z + \Delta X
  + \sum_{k=1}^M g_k X (a_k^\dagger + a_k)$ on `Bool × (Fin M → Fin (nMax + 1))`, with exact
  diagonal number-operator spectrum and full Hermiticity.
- **Section 4.1 (`main.tex:453-458`)**: Pauli twirling group $\mathbb{G}_{ZZ}$ of 8 two-qubit
  Pauli strings commuting with $R_{ZZ}(\theta)$, exact characterization of $\mathbb{G}_{ZZ}$
  inside the 16-element two-qubit Pauli group, invariance
  $P R_{ZZ}(\theta) P^\dagger = R_{ZZ}(\theta)$, and direct bridge to
  `Cslib.Quantum.sum_pauliTwirl`.
- **Section 4.3 (`main.tex:483`)**: zero-noise extrapolation (ZNE) scaled cross-resonance
  identity $R_{ZX}(-\theta_c) R_{ZX}(\theta_c) = I$.
- **Appendix B (`\label{Appendix:comparison_lcu}`,
  `main.tex:286, 606-637`)**: recursive 3-term LCU identity and exact 5-spin Ising CNOT counts
  $108(k_1 + k_2) + 40 k_3 + 4$ vs. $4 k_3$ (ratio $152/7 \approx 21.71$ at $\vec{k} = [1, 2, 7]$).
- **Non-degenerate joint physical witness**: simultaneous instantiation of all main MPF,
  condition-number, and cross-term-free expectation-value extrapolation theorems on the
  non-commuting 2-spin Ising Hamiltonian at $(J, h, t) = (1/2, 1, 1/2)$ with geometric sequence
  $[1, 2, 4]$.

## Main definitions

- `Papers.arxiv_2207_11268.isingH1`, `Papers.arxiv_2207_11268.isingH2`,
  `Papers.arxiv_2207_11268.isingHamiltonian`: transverse-field Ising model and its two-layer
  Trotter splitting.
- `Papers.arxiv_2207_11268.bosonAnnihilation`, `Papers.arxiv_2207_11268.bosonCreation`,
  `Papers.arxiv_2207_11268.bosonNumber`, `Papers.arxiv_2207_11268.spinBosonHamiltonian`:
  truncated spin–boson model on `Bool × (Fin M → Fin (nMax + 1))`.
- `Papers.arxiv_2207_11268.rzzGate`, `Papers.arxiv_2207_11268.rzxGate`,
  `Papers.arxiv_2207_11268.pauliTwirlGZZ`: hardware two-qubit rotation gates and the 8-element
  Pauli twirling set $\mathbb{G}_{ZZ}$.
- `Papers.arxiv_2207_11268.lcuFiveSpinCNOTs` and
  `Papers.arxiv_2207_11268.classicalFiveSpinCNOTs`: Appendix B five-spin CNOT gate counts.

## Main results

- `Papers.arxiv_2207_11268.isingH1_isHermitian`,
  `Papers.arxiv_2207_11268.isingH2_isHermitian`,
  `Papers.arxiv_2207_11268.exp_isingH1_eq_list_prod`,
  `Papers.arxiv_2207_11268.exp_isingH2_eq_list_prod`,
  `Papers.arxiv_2207_11268.isingH1_not_commute_isingH2_two`.
- `Papers.arxiv_2207_11268.bosonNumber_apply` and
  `Papers.arxiv_2207_11268.spinBosonHamiltonian_isHermitian`.
- `Papers.arxiv_2207_11268.pauliString_commute_zz_iff`,
  `Papers.arxiv_2207_11268.card_pauliTwirlGZZ`,
  `Papers.arxiv_2207_11268.mem_pauliTwirlGZZ_conj_rzz`,
  `Papers.arxiv_2207_11268.pauliTwirl_twoQubit_depolarizes`,
  `Papers.arxiv_2207_11268.rzxGate_neg_mul_self`.
- `Papers.arxiv_2207_11268.lcu_three_term_recursive`,
  `Papers.arxiv_2207_11268.lcuFiveSpinCNOTs_eq`,
  `Papers.arxiv_2207_11268.lcu_vs_classical_ratio_1_2_7`.
- `Papers.arxiv_2207_11268.ising2_mpf_joint_witness`.
-/

public section

namespace Papers.arxiv_2207_11268

open Finset Matrix Cslib.Quantum Cslib.BitString Asymptotics Filter

section TransverseFieldIsing

/-- Single-site indicator bitstring on `n` qubits (`true` at site `i`, `false` elsewhere). -/
@[expose]
def singleBit {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun k ↦ decide (k = i)

/-- Nearest-neighbor bond indicator bitstring on `n` qubits (`true` at sites `i` and `i + 1`). -/
@[expose]
def pairBit {n : ℕ} (i : Fin (n - 1)) : Fin n → Bool :=
  fun k ↦ decide (k.1 = i.1 ∨ k.1 = i.1 + 1)

/-- Nearest-neighbor Pauli interaction `Z_i Z_{i+1}` on `n` qubits via
`Cslib.Quantum.pauliZPow`. -/
@[expose]
noncomputable def isingZTerm {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (pairBit i)

/-- Single-site transverse-field Pauli operator `X_i` on `n` qubits via
`Cslib.Quantum.pauliXPow`. -/
@[expose]
noncomputable def isingXTerm {n : ℕ} (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (singleBit i)

/-- Interaction layer `H₁ = -J ∑_{i=1}^{n-1} Z_i Z_{i+1}` of the `n`-spin transverse-field Ising
chain (`\label{eqn:ising}`, `main.tex:176, 339`). -/
@[expose]
noncomputable def isingH1 (n : ℕ) (J : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-J : ℂ) • ∑ i : Fin (n - 1), isingZTerm i

/-- Transverse-field layer `H₂ = -h ∑_{i=1}^n X_i` of the `n`-spin transverse-field Ising chain
(`\label{eqn:ising}`, `main.tex:176, 340`). -/
@[expose]
noncomputable def isingH2 (n : ℕ) (h : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-h : ℂ) • ∑ i : Fin n, isingXTerm i

/-- Full `n`-spin transverse-field Ising Hamiltonian `H = H₁ + H₂`. -/
@[expose]
noncomputable def isingHamiltonian (n : ℕ) (J h : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  isingH1 n J + isingH2 n h

private lemma isHermitian_real_smul {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq, RCLike.star_def, Complex.conj_ofReal]

private lemma isHermitian_finset_sum {ι κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).eq

/-- `isingH1 n J` is Hermitian for every `n : ℕ` and `J : ℝ`. -/
theorem isingH1_isHermitian (n : ℕ) (J : ℝ) : (isingH1 n J).IsHermitian := by
  have hsum : (∑ i : Fin (n - 1), isingZTerm i).IsHermitian :=
    isHermitian_finset_sum _ _ fun i _ ↦ pauliZPow_isHermitian (pairBit i)
  simpa only [isingH1, Complex.ofReal_neg] using isHermitian_real_smul hsum (-J)

/-- `isingH2 n h` is Hermitian for every `n : ℕ` and `h : ℝ`. -/
theorem isingH2_isHermitian (n : ℕ) (h : ℝ) : (isingH2 n h).IsHermitian := by
  have hsum : (∑ i : Fin n, isingXTerm i).IsHermitian :=
    isHermitian_finset_sum _ _ fun i _ ↦ pauliXPow_isHermitian (singleBit i)
  simpa only [isingH2, Complex.ofReal_neg] using isHermitian_real_smul hsum (-h)

/-- The full transverse-field Ising Hamiltonian `isingHamiltonian n J h` is Hermitian. -/
theorem isingHamiltonian_isHermitian (n : ℕ) (J h : ℝ) :
    (isingHamiltonian n J h).IsHermitian :=
  (isingH1_isHermitian n J).add (isingH2_isHermitian n h)

/-- All nearest-neighbor `Z_i Z_{i+1}` interaction terms pairwise commute. -/
theorem isingZTerm_commute {n : ℕ} (i j : Fin (n - 1)) :
    Commute (isingZTerm i) (isingZTerm j) := by
  dsimp only [Commute, SemiconjBy, isingZTerm]
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- All single-site transverse-field `X_i` terms pairwise commute. -/
theorem isingXTerm_commute {n : ℕ} (i j : Fin n) :
    Commute (isingXTerm i) (isingXTerm j) := by
  dsimp only [Commute, SemiconjBy, isingXTerm]
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

private lemma exp_list_sum_of_pairwise_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ))
    (hcomm : ∀ X ∈ L, ∀ Y ∈ L, Commute X Y) :
    NormedSpace.exp L.sum = (L.map NormedSpace.exp).prod := by
  induction L with
  | nil => simp
  | cons X L ih =>
    rw [List.sum_cons, List.map_cons, List.prod_cons]
    have hXL : Commute X L.sum := by
      have hmem : ∀ Y ∈ L, Commute X Y := fun Y hY ↦
        hcomm X List.mem_cons_self Y (List.mem_cons_of_mem X hY)
      clear ih hcomm
      induction L with
      | nil => simp [Commute, SemiconjBy]
      | cons Y L' ih' =>
        rw [List.sum_cons]
        exact (hmem Y List.mem_cons_self).add_right
          (ih' fun Z hZ ↦ hmem Z (List.mem_cons_of_mem Y hZ))
    rw [Matrix.exp_add_of_commute X L.sum hXL, ih]
    intro A hA B hB
    exact hcomm A (List.mem_cons_of_mem X hA) B (List.mem_cons_of_mem X hB)

private lemma sum_fin_eq_list_sum_finRange {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin m → M) : ∑ i : Fin m, f i = ((List.finRange m).map f).sum := by
  rw [Fin.sum_univ_def]

/-- Exact circuit-layer factorization of `exp(-i t H₁)` into commuting two-qubit `R_{ZZ}`
rotations (`main.tex:436`). -/
theorem exp_isingH1_eq_list_prod (n : ℕ) (J : ℝ) (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • isingH1 n J) =
      ((List.finRange (n - 1)).map fun i ↦
        NormedSpace.exp ((Complex.I * t * (J : ℂ)) • isingZTerm i)).prod := by
  have hsum : (-Complex.I * t) • isingH1 n J =
      ((List.finRange (n - 1)).map fun i ↦ (Complex.I * t * (J : ℂ)) • isingZTerm i).sum := by
    unfold isingH1
    rw [smul_smul, Finset.smul_sum, sum_fin_eq_list_sum_finRange]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    congr 1
    ring
  rw [hsum, exp_list_sum_of_pairwise_commute]
  · rw [List.map_map]
    rfl
  · intro X hX Y hY
    rcases List.mem_map.mp hX with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hY with ⟨j, _, rfl⟩
    exact ((isingZTerm_commute i j).smul_left _).smul_right _

/-- Exact circuit-layer factorization of `exp(-i t H₂)` into commuting single-qubit `R_X`
rotations (`main.tex:436`). -/
theorem exp_isingH2_eq_list_prod (n : ℕ) (h : ℝ) (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • isingH2 n h) =
      ((List.finRange n).map fun i ↦
        NormedSpace.exp ((Complex.I * t * (h : ℂ)) • isingXTerm i)).prod := by
  have hsum : (-Complex.I * t) • isingH2 n h =
      ((List.finRange n).map fun i ↦ (Complex.I * t * (h : ℂ)) • isingXTerm i).sum := by
    unfold isingH2
    rw [smul_smul, Finset.smul_sum, sum_fin_eq_list_sum_finRange]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    congr 1
    ring
  rw [hsum, exp_list_sum_of_pairwise_commute]
  · rw [List.map_map]
    rfl
  · intro X hX Y hY
    rcases List.mem_map.mp hX with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hY with ⟨j, _, rfl⟩
    exact ((isingXTerm_commute i j).smul_left _).smul_right _

/-- Non-commutation of the two Ising Trotter layers `H₁` and `H₂` at the paper's benchmark
couplings `J = 1/2, h = 1` (`main.tex:339-340`) already for `n = 2` spins. -/
theorem isingH1_not_commute_isingH2_two :
    isingH1 2 (1 / 2) * isingH2 2 1 ≠ isingH2 2 1 * isingH1 2 (1 / 2) := by
  intro hcomm
  let x0 : Fin 2 → Bool := fun _ ↦ false
  let x1 : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let p0 : Fin 2 → Bool := pairBit (n := 2) (0 : Fin 1)
  have hent := congrFun (congrFun hcomm x0) x1
  have hZ : isingH1 2 (1 / 2) = (-(1 / 2 : ℂ)) • pauliZPow p0 := by
    change (-(1 / 2 : ℝ) : ℂ) • ∑ i : Fin 1, pauliZPow (pairBit (n := 2) i) =
      (-(1 / 2 : ℂ)) • pauliZPow p0
    rw [Fin.sum_univ_one]
    push_cast; rfl
  have hX : isingH2 2 1 =
      (-(1 : ℂ)) • (pauliXPow (singleBit (0 : Fin 2)) + pauliXPow (singleBit (1 : Fin 2))) := by
    unfold isingH2 isingXTerm
    rw [Fin.sum_univ_two]
    push_cast; rfl
  rw [hZ, hX] at hent
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_add, add_mul] at hent
  have hcomm0 : pauliZPow p0 * pauliXPow (singleBit (0 : Fin 2)) =
      -(pauliXPow (singleBit (0 : Fin 2)) * pauliZPow p0) := by
    rw [pauliZPow_mul_pauliXPow]
    have hdot : singleBit (0 : Fin 2) ⬝ᵥ p0 = true := by decide
    rw [hdot, signVal_true]
    simp
  have hcomm1 : pauliZPow p0 * pauliXPow (singleBit (1 : Fin 2)) =
      -(pauliXPow (singleBit (1 : Fin 2)) * pauliZPow p0) := by
    rw [pauliZPow_mul_pauliXPow]
    have hdot : singleBit (1 : Fin 2) ⬝ᵥ p0 = true := by decide
    rw [hdot, signVal_true]
    simp
  rw [hcomm0, hcomm1] at hent
  have hval : (pauliXPow (singleBit (0 : Fin 2)) * pauliZPow p0 +
      pauliXPow (singleBit (1 : Fin 2)) * pauliZPow p0) x0 x1 = -1 := by
    have hmul0 : (pauliXPow (singleBit (0 : Fin 2)) * pauliZPow p0) x0 x1 = -1 := by
      change (pauliString (singleBit (0 : Fin 2)) p0) x0 x1 = -1
      rw [pauliString_apply]
      have heq : x1 = x0 + singleBit (0 : Fin 2) := by
        funext i; fin_cases i <;> decide
      have hdot : p0 ⬝ᵥ x1 = true := by decide
      rw [hdot, signVal_true]
      simp only [heq, ↓reduceIte]
      norm_num
    have hmul1 : (pauliXPow (singleBit (1 : Fin 2)) * pauliZPow p0) x0 x1 = 0 := by
      change (pauliString (singleBit (1 : Fin 2)) p0) x0 x1 = 0
      rw [pauliString_apply]
      have hne : x1 ≠ x0 + singleBit (1 : Fin 2) := by
        intro h
        have := congrFun h 0
        revert this; decide
      simp only [hne, ↓reduceIte]
    rw [Matrix.add_apply, hmul0, hmul1, add_zero]
  have hneg : ((-(pauliXPow (singleBit (0 : Fin 2)) * pauliZPow p0) +
      -(pauliXPow (singleBit (1 : Fin 2)) * pauliZPow p0)) x0 x1) = 1 := by
    have : -(pauliXPow (singleBit (0 : Fin 2)) * pauliZPow p0) +
        -(pauliXPow (singleBit (1 : Fin 2)) * pauliZPow p0) =
        -(pauliXPow (singleBit (0 : Fin 2)) * pauliZPow p0 +
          pauliXPow (singleBit (1 : Fin 2)) * pauliZPow p0) := by abel
    rw [this, Matrix.neg_apply, hval, neg_neg]
  simp only [Matrix.smul_apply, smul_eq_mul] at hent
  rw [hneg, hval] at hent
  norm_num at hent

end TransverseFieldIsing

section SpinBosonModel

/-- Truncated bosonic annihilation operator `a` on Fock states `{0, ..., nMax}`:
`a_{p, q} = √q` when `q = p + 1` and `0` otherwise (`main.tex:379, 382`). -/
@[expose]
noncomputable def bosonAnnihilation (nMax : ℕ) : Matrix (Fin (nMax + 1)) (Fin (nMax + 1)) ℂ :=
  fun p q ↦ if q.1 = p.1 + 1 then (Real.sqrt (q.1 : ℝ) : ℂ) else 0

/-- Truncated bosonic creation operator `a†` on Fock states `{0, ..., nMax}`. -/
@[expose]
noncomputable def bosonCreation (nMax : ℕ) : Matrix (Fin (nMax + 1)) (Fin (nMax + 1)) ℂ :=
  (bosonAnnihilation nMax)ᴴ

/-- Truncated bosonic number operator `N = a† a` (`main.tex:379`). -/
@[expose]
noncomputable def bosonNumber (nMax : ℕ) : Matrix (Fin (nMax + 1)) (Fin (nMax + 1)) ℂ :=
  bosonCreation nMax * bosonAnnihilation nMax

/-- Explicit matrix entries of `bosonCreation`: `(a†)_{p, q} = √p` when `p = q + 1`. -/
theorem bosonCreation_apply (nMax : ℕ) (p q : Fin (nMax + 1)) :
    bosonCreation nMax p q = if p.1 = q.1 + 1 then (Real.sqrt (p.1 : ℝ) : ℂ) else 0 := by
  unfold bosonCreation
  rw [Matrix.conjTranspose_apply]
  unfold bosonAnnihilation
  simp only [RCLike.star_def]
  split_ifs with h
  · exact Complex.conj_ofReal _
  · exact map_zero _

/-- Exact diagonal harmonic-oscillator spectrum of `bosonNumber = a† a`:
`(a† a)_{p, q} = p` if `p = q` and `0` otherwise. -/
theorem bosonNumber_apply (nMax : ℕ) (p q : Fin (nMax + 1)) :
    bosonNumber nMax p q = if p = q then (p.1 : ℂ) else 0 := by
  unfold bosonNumber
  rw [Matrix.mul_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    by_cases hp0 : p.1 = 0
    · rw [hp0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [bosonCreation_apply]
      have hne : p.1 ≠ r.1 + 1 := by omega
      simp [hne]
    · let r0 : Fin (nMax + 1) := ⟨p.1 - 1, by omega⟩
      rw [Finset.sum_eq_single r0]
      · rw [bosonCreation_apply, bosonAnnihilation]
        have hr0 : p.1 = r0.1 + 1 := by dsimp [r0]; omega
        simp only [hr0, ↓reduceIte]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        norm_cast
      · intro r _ hr_ne
        rw [bosonCreation_apply]
        have hne : p.1 ≠ r.1 + 1 := by
          intro h
          apply hr_ne
          exact Fin.ext (by dsimp [r0]; omega)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ r0) hnot
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [bosonCreation_apply, bosonAnnihilation]
    by_cases h1 : p.1 = r.1 + 1
    · have h2 : q.1 ≠ r.1 + 1 := by
        intro h2
        apply hpq
        exact Fin.ext (by omega)
      simp [h1, h2]
    · simp [h1]

/-- The bosonic number operator `a† a` is Hermitian. -/
theorem bosonNumber_isHermitian (nMax : ℕ) : (bosonNumber nMax).IsHermitian := by
  unfold bosonNumber bosonCreation
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The bosonic quadrature `a† + a` is Hermitian. -/
theorem bosonQuadrature_isHermitian (nMax : ℕ) :
    (bosonCreation nMax + bosonAnnihilation nMax).IsHermitian := by
  unfold bosonCreation
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  exact add_comm _ _

/-- Lift a single-mode bosonic operator `B` acting on mode `k : Fin M` with spin operator `S`
onto the spin–boson Hilbert space `Bool × (Fin M → Fin (nMax + 1))`. -/
@[expose]
def spinBosonTerm {M nMax : ℕ} (S : Matrix Bool Bool ℂ) (k : Fin M)
    (B : Matrix (Fin (nMax + 1)) (Fin (nMax + 1)) ℂ) :
    Matrix (Bool × (Fin M → Fin (nMax + 1))) (Bool × (Fin M → Fin (nMax + 1))) ℂ :=
  fun x y ↦ if ∀ j : Fin M, j ≠ k → x.2 j = y.2 j then S x.1 y.1 * B (x.2 k) (y.2 k) else 0

/-- Lift a pure spin operator `S` onto the spin–boson Hilbert space
`Bool × (Fin M → Fin (nMax + 1))`. -/
@[expose]
def spinOnlyTerm {M nMax : ℕ} (S : Matrix Bool Bool ℂ) :
    Matrix (Bool × (Fin M → Fin (nMax + 1))) (Bool × (Fin M → Fin (nMax + 1))) ℂ :=
  fun x y ↦ if x.2 = y.2 then S x.1 y.1 else 0

/-- Truncated `M`-mode spin–boson Hamiltonian (`main.tex:379`):
`H = ∑_{k=1}^M ω_k a_k† a_k + (ω_s / 2) Z + Δ X + ∑_{k=1}^M g_k X (a_k† + a_k)`. -/
@[expose]
noncomputable def spinBosonHamiltonian (M nMax : ℕ) (ω g : Fin M → ℝ) (ωs Δ : ℝ) :
    Matrix (Bool × (Fin M → Fin (nMax + 1))) (Bool × (Fin M → Fin (nMax + 1))) ℂ :=
  (∑ k : Fin M, (ω k : ℂ) • spinBosonTerm (1 : Matrix Bool Bool ℂ) k (bosonNumber nMax)) +
    ((ωs / 2 : ℝ) : ℂ) • spinOnlyTerm pauliZ +
    (Δ : ℂ) • spinOnlyTerm pauliX +
    ∑ k : Fin M, (g k : ℂ) •
      spinBosonTerm pauliX k (bosonCreation nMax + bosonAnnihilation nMax)

private lemma spinBosonTerm_isHermitian {M nMax : ℕ} {S : Matrix Bool Bool ℂ}
    (hS : S.IsHermitian) (k : Fin M) {B : Matrix (Fin (nMax + 1)) (Fin (nMax + 1)) ℂ}
    (hB : B.IsHermitian) : (spinBosonTerm S k B).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold spinBosonTerm
  split_ifs with h1 h2 h3
  · rw [star_mul']
    have hSxy : star (S y.1 x.1) = S x.1 y.1 := congrFun (congrFun hS.eq x.1) y.1
    have hBxy : star (B (y.2 k) (x.2 k)) = B (x.2 k) (y.2 k) :=
      congrFun (congrFun hB.eq (x.2 k)) (y.2 k)
    rw [hSxy, hBxy]
  · exact absurd (fun j hj ↦ (h1 j hj).symm) h2
  · exact absurd (fun j hj ↦ (h3 j hj).symm) h1
  · exact star_zero _

private lemma spinOnlyTerm_isHermitian {M nMax : ℕ} {S : Matrix Bool Bool ℂ}
    (hS : S.IsHermitian) : (spinOnlyTerm (M := M) (nMax := nMax) S).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold spinOnlyTerm
  split_ifs with h1 h2 h3
  · exact congrFun (congrFun hS.eq x.1) y.1
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · exact star_zero _

/-- The truncated `M`-mode spin–boson Hamiltonian (`main.tex:379`) is Hermitian for all real
parameters `ω, g, ωs, Δ` and every truncation cutoff `nMax`. -/
theorem spinBosonHamiltonian_isHermitian (M nMax : ℕ) (ω g : Fin M → ℝ) (ωs Δ : ℝ) :
    (spinBosonHamiltonian M nMax ω g ωs Δ).IsHermitian := by
  unfold spinBosonHamiltonian
  refine (((isHermitian_finset_sum _ _ fun k _ ↦ ?_).add ?_).add ?_).add
    (isHermitian_finset_sum _ _ fun k _ ↦ ?_)
  · exact isHermitian_real_smul
      (spinBosonTerm_isHermitian Matrix.isHermitian_one k (bosonNumber_isHermitian nMax)) (ω k)
  · exact isHermitian_real_smul (spinOnlyTerm_isHermitian pauliZ_isHermitian) (ωs / 2)
  · exact isHermitian_real_smul (spinOnlyTerm_isHermitian pauliX_isHermitian) Δ
  · exact isHermitian_real_smul
      (spinBosonTerm_isHermitian pauliX_isHermitian k (bosonQuadrature_isHermitian nMax)) (g k)

end SpinBosonModel

section PauliTwirlingAndZNE

/-- Two-qubit Pauli `Z ⊗ Z` operator on `Fin 2 → Bool`. -/
@[expose]
noncomputable def zzOp : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pauliZPow (fun _ : Fin 2 ↦ true)

/-- Two-qubit Pauli `Z ⊗ X` operator on `Fin 2 → Bool` (`Z` on qubit 0, `X` on qubit 1). -/
@[expose]
noncomputable def zxOp : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pauliString (fun i : Fin 2 ↦ decide (i = 1)) (fun i : Fin 2 ↦ decide (i = 0))

/-- Two-qubit Ising rotation gate `R_{ZZ}(θ) = exp(-i (θ / 2) (Z ⊗ Z))` (`main.tex:457`). -/
@[expose]
noncomputable def rzzGate (θ : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp)

/-- Two-qubit cross-resonance rotation gate `R_{ZX}(θ) = exp(-i (θ / 2) (Z ⊗ X))`
(`main.tex:465, 483`). -/
@[expose]
noncomputable def rzxGate (θ : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zxOp)

/-- The 8-element Pauli twirling set `𝔾_{ZZ}` (`main.tex:457`) represented by `(a, b)` bitstring
pairs of two-qubit Pauli strings `X^a Z^b` with `a 0 = a 1`, corresponding precisely to
`{I⊗I, Z⊗I, I⊗Z, Z⊗Z, X⊗X, X⊗Y, Y⊗X, Y⊗Y}` (up to global phase `±i` cancelling under
conjugation `P · Pᴴ`). -/
@[expose]
def pauliTwirlGZZ : Finset ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  Finset.univ.filter fun p ↦ p.1 0 = p.1 1

/-- Exact cardinality `|𝔾_{ZZ}| = 8` (`main.tex:457`). -/
theorem card_pauliTwirlGZZ : pauliTwirlGZZ.card = 8 := by
  decide

/-- Exact characterization of the two-qubit Pauli strings commuting with `Z ⊗ Z`:
`pauliString a b` commutes with `Z ⊗ Z` if and only if `a 0 = a 1`, i.e., `(a, b) ∈ 𝔾_{ZZ}`. -/
theorem pauliString_commute_zz_iff (a b : Fin 2 → Bool) :
    Commute (pauliString a b) zzOp ↔ (a, b) ∈ pauliTwirlGZZ := by
  unfold Commute SemiconjBy pauliString zzOp pauliTwirlGZZ
  rw [Finset.mem_filter]
  have hlhs : pauliXPow a * pauliZPow b * pauliZPow (fun _ : Fin 2 ↦ true) =
      pauliXPow a * pauliZPow (b + fun _ : Fin 2 ↦ true) := by
    rw [Matrix.mul_assoc, pauliZPow_mul]
  have hrhs : pauliZPow (fun _ : Fin 2 ↦ true) * (pauliXPow a * pauliZPow b) =
      ((signVal (a ⬝ᵥ fun _ : Fin 2 ↦ true) : ℝ) : ℂ) •
        (pauliXPow a * pauliZPow (b + fun _ : Fin 2 ↦ true)) := by
    rw [← Matrix.mul_assoc, pauliZPow_mul_pauliXPow, smul_mul_assoc, Matrix.mul_assoc,
      pauliZPow_mul, add_comm (fun _ : Fin 2 ↦ true) b]
  rw [hlhs, hrhs]
  have hdot : a ⬝ᵥ (fun _ : Fin 2 ↦ true) = xor (a 0) (a 1) := by
    simp only [dotProduct, Fin.sum_univ_two]
    cases a 0 <;> cases a 1 <;> rfl
  have hne : pauliXPow a * pauliZPow (b + fun _ : Fin 2 ↦ true) ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 0) a
    have hval : (pauliString a (b + fun _ : Fin 2 ↦ true)) 0 a ≠ 0 := by
      rw [pauliString_apply, zero_add]
      simp only [↓reduceIte]
      cases ((b + fun _ : Fin 2 ↦ true) ⬝ᵥ a) <;> simp [signVal_true, signVal_false]
    exact hval hent
  constructor
  · intro heq
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hneq
    have hxor : xor (a 0) (a 1) = true := by
      cases h0 : a 0 <;> cases h1 : a 1 <;> simp [h0, h1] at hneq ⊢
    rw [hdot, hxor, signVal_true] at heq
    have h2 : (2 : ℂ) • (pauliXPow a * pauliZPow (b + fun _ : Fin 2 ↦ true)) = 0 := by
      rw [two_smul]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at heq
      exact eq_neg_iff_add_eq_zero.mp heq
    have := congrArg ((2 : ℂ)⁻¹ • ·) h2
    simp only [smul_smul, smul_zero] at this
    norm_num at this
    exact hne this
  · rintro ⟨_, hsame⟩
    dsimp only at hsame
    have hxor : xor (a 0) (a 1) = false := by rw [hsame]; simp
    rw [hdot, hxor, signVal_false]
    simp

/-- Every Pauli string `P ∈ 𝔾_{ZZ}` commutes with `R_{ZZ}(θ)` for every angle `θ ∈ ℝ`
(`main.tex:457`). -/
theorem mem_pauliTwirlGZZ_commute_rzz {p : (Fin 2 → Bool) × (Fin 2 → Bool)}
    (hp : p ∈ pauliTwirlGZZ) (θ : ℝ) :
    Commute (pauliString p.1 p.2) (rzzGate θ) := by
  have hcomm : Commute (pauliString p.1 p.2) zzOp := (pauliString_commute_zz_iff p.1 p.2).mpr hp
  have hmem := pauliString_mem_unitaryGroup p.1 p.2
  have hmul : pauliString p.1 p.2 * (pauliString p.1 p.2)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  have hmul' : (pauliString p.1 p.2)ᴴ * pauliString p.1 p.2 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hmem
  let u : (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ˣ :=
    ⟨pauliString p.1 p.2, (pauliString p.1 p.2)ᴴ, hmul, hmul'⟩
  have hconj_gen : (u : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp) *
      (↑(u⁻¹) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp := by
    change pauliString p.1 p.2 * ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp) *
      (pauliString p.1 p.2)ᴴ = (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp
    rw [mul_smul_comm, smul_mul_assoc, hcomm.eq, Matrix.mul_assoc, hmul, mul_one]
  have hconj_exp : pauliString p.1 p.2 * rzzGate θ * (pauliString p.1 p.2)ᴴ = rzzGate θ := by
    unfold rzzGate
    change (u : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp) *
      (↑(u⁻¹) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zzOp)
    rw [← Matrix.exp_units_conj, hconj_gen]
  dsimp only [Commute, SemiconjBy]
  calc
    pauliString p.1 p.2 * rzzGate θ
        = pauliString p.1 p.2 * rzzGate θ * 1 := (mul_one _).symm
    _ = (pauliString p.1 p.2 * rzzGate θ * (pauliString p.1 p.2)ᴴ) * pauliString p.1 p.2 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hmul', Matrix.mul_assoc]
    _ = rzzGate θ * pauliString p.1 p.2 := by rw [hconj_exp]

/-- Logical equivalence of Pauli-twirled `R_{ZZ}(θ)` circuits (`main.tex:455-458`): sandwiching
`R_{ZZ}(θ)` between any `P ∈ 𝔾_{ZZ}` and `Pᴴ` leaves the ideal gate strictly unchanged. -/
theorem mem_pauliTwirlGZZ_conj_rzz {p : (Fin 2 → Bool) × (Fin 2 → Bool)}
    (hp : p ∈ pauliTwirlGZZ) (θ : ℝ) :
    pauliString p.1 p.2 * rzzGate θ * (pauliString p.1 p.2)ᴴ = rzzGate θ := by
  have hcomm := mem_pauliTwirlGZZ_commute_rzz hp θ
  have hunit : pauliString p.1 p.2 * (pauliString p.1 p.2)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (pauliString_mem_unitaryGroup p.1 p.2)
  rw [hcomm.eq, Matrix.mul_assoc, hunit, mul_one]

/-- Direct bridge to `Cslib.Quantum.sum_pauliTwirl`: uniform Pauli twirling over the 16-element
two-qubit Pauli group projects any two-qubit operator `ρ` onto the completely depolarized scalar
multiple `(tr ρ / 4) • I` (`main.tex:453`). -/
theorem pauliTwirl_twoQubit_depolarizes (ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    ((16 : ℂ)⁻¹) • ∑ a : Fin 2 → Bool, ∑ b : Fin 2 → Bool,
        pauliString a b * ρ * (pauliString a b)ᴴ =
      (ρ.trace / 4) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  rw [sum_pauliTwirl, smul_smul]
  congr 1
  simp only [Fintype.card_fin]
  ring

/-- Zero-noise extrapolation (ZNE) scaled cross-resonance identity (Section 4.3, `main.tex:483`):
appending `R_{ZX}(-θ_c) R_{ZX}(θ_c)` acts as the identity in the absence of hardware noise. -/
theorem rzxGate_neg_mul_self (θ : ℝ) : rzxGate (-θ) * rzxGate θ = 1 := by
  unfold rzxGate
  have hcomm : Commute ((-Complex.I * ((-θ / 2 : ℝ) : ℂ)) • zxOp)
      ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • zxOp) :=
    ((Commute.refl zxOp).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  have hzero : -Complex.I * ((-θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, zero_smul, NormedSpace.exp_zero]

end PauliTwirlingAndZNE

section AppendixBLCUComparison

/-- Recursive 3-term LCU decomposition identity (`main.tex:610`):
`α₁ (α₂ U₁ + U₂) + U₃ = (α₁ α₂) U₁ + α₁ U₂ + U₃`. -/
theorem lcu_three_term_recursive {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α₁ α₂ : R) (U₁ U₂ U₃ : M) :
    α₁ • (α₂ • U₁ + U₂) + U₃ = (α₁ * α₂) • U₁ + α₁ • U₂ + U₃ := by
  rw [smul_add, smul_smul]

/-- Total CNOT gate count of the `l = 3` LCU implementation on a 5-spin Ising chain from
Table `tab:gate_decompositions` (`main.tex:622-633`):
`4(k₁ + k₂) * (20 + 7) + 4 k₃ * (8 + 2) + 2 * 2`. -/
@[expose]
def lcuFiveSpinCNOTs (k₁ k₂ k₃ : ℕ) : ℕ :=
  4 * (k₁ + k₂) * (20 + 7) + 4 * k₃ * (8 + 2) + 2 * 2

/-- Deepest-circuit CNOT count of the classical expectation-value MPF on a 5-spin Ising chain
(`main.tex:634`): `4 k₃`. -/
@[expose]
def classicalFiveSpinCNOTs (k₃ : ℕ) : ℕ :=
  4 * k₃

/-- Closed-form five-spin LCU CNOT count `108 (k₁ + k₂) + 40 k₃ + 4` (`main.tex:286, 633`). -/
theorem lcuFiveSpinCNOTs_eq (k₁ k₂ k₃ : ℕ) :
    lcuFiveSpinCNOTs k₁ k₂ k₃ = 108 * (k₁ + k₂) + 40 * k₃ + 4 := by
  unfold lcuFiveSpinCNOTs; ring

/-- Exact CNOT reduction factor for `k = [1, 2, 7]` (`main.tex:636`): `608 / 28 = 152 / 7`
(rounded to `22×` in the paper; `21 < 152 / 7 < 22`). -/
theorem lcu_vs_classical_ratio_1_2_7 :
    (lcuFiveSpinCNOTs 1 2 7 : ℚ) / (classicalFiveSpinCNOTs 7 : ℚ) = 152 / 7 ∧
      (21 : ℚ) < (152 : ℚ) / 7 ∧ (152 : ℚ) / 7 < 22 := by
  unfold lcuFiveSpinCNOTs classicalFiveSpinCNOTs
  norm_num

end AppendixBLCUComparison

section JointPhysicalWitness

open scoped Matrix.Norms.L2Operator

/-- Computational basis state `|00⟩` on 2 qubits (`Fin 2 → Bool`). -/
@[expose]
noncomputable def ketZeroTwo : EuclideanSpace ℂ (Fin 2 → Bool) :=
  (WithLp.equiv 2 ((Fin 2 → Bool) → ℂ)).symm (fun x ↦ if x = 0 then 1 else 0)

/-- Unconditional non-degenerate joint physical witness on the 2-spin transverse-field Ising
model (`J = 1/2, h = 1, t = 1/2`, observable `Z₀`, state `|00⟩`, dyadic sequence `k = [1, 2, 4]`,
second-order symmetric Suzuki formula `S₂`): simultaneously inhabits Hermiticity, genuine
non-commutation of Trotter layers, unitarity, valid MPF weights, uniform conditioning `‖a‖₁ < 2`,
and 6th-order cross-term-free expectation-value extrapolation `O((α · 1)^{-6})`. -/
theorem ising2_mpf_joint_witness :
    let H : List (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := [isingH1 2 (1 / 2), isingH2 2 1]
    let k : Fin 3 → ℕ := geometricSeq 3
    let a : Fin 3 → ℝ := mpfWeightSecondOrder k
    let O : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := pauliZPow (singleBit (0 : Fin 2))
    (∀ A ∈ H, A.IsHermitian) ∧
      isingH1 2 (1 / 2) * isingH2 2 1 ≠ isingH2 2 1 * isingH1 2 (1 / 2) ∧
      O.IsHermitian ∧
      IsMPFWeights true 1 k a ∧
      conditionNumber a < 2 ∧
      (fun α : ℕ ↦ classicalMPFExpectation a (fun j ↦ α * k j) (suzukiFormula H 1)
          ketZeroTwo O (1 / 2 : ℂ) -
        expectationValue ketZeroTwo O (NormedSpace.exp ((-Complex.I * (1 / 2 : ℂ)) • H.sum)))
        =O[atTop] fun α : ℕ ↦ (((α * 1 : ℕ) : ℝ) ^ 6)⁻¹ := by
  intro H k a O
  have hH : ∀ A ∈ H, A.IsHermitian := by
    intro A hA
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact isingH1_isHermitian 2 (1 / 2)
    · exact isingH2_isHermitian 2 1
  have hk_pos : ∀ j : Fin 3, 1 ≤ k j := fun j ↦ Nat.one_le_two_pow
  have hk_inj : Function.Injective k := by
    intro i j hij
    exact Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hij)
  have ha : IsMPFWeights true 1 k a := isMPFWeights_mpfWeightSecondOrder (by omega) hk_pos hk_inj
  have hcond : conditionNumber a < 2 := conditionNumber_geometric_secondOrder_lt_two (by omega)
  have hO := classicalMPFExpectation_suzuki_error_isBigO H (χ := 1) (l := 3) le_rfl (by omega)
    ketZeroTwo O (1 / 2 : ℂ) (k₁ := 1) le_rfl hk_pos ha
  exact ⟨hH, isingH1_not_commute_isingH2_two, pauliZPow_isHermitian _, ha, hcond, hO⟩

end JointPhysicalWitness

end Papers.arxiv_2207_11268

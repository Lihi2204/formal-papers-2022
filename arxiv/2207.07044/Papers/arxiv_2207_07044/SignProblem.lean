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

public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.FixedNodeAndMixing
public import Papers.arxiv_2207_07044.FreeFermionFacts
public import Papers.arxiv_2207_07044.Gillespie
public import Papers.arxiv_2207_07044.HaldaneShastry
public import Papers.arxiv_2207_07044.RealReduction
public import Papers.arxiv_2207_07044.Sampling

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Appendix B, Section 3 Haldane-Shastry Properties, and Non-Vacuity Witnesses

Formalizes unconditionally under standard Lean axioms:

1. **Appendix B (Sign problem in all-to-all Heisenberg and Haldane-Shastry Hamiltonians,
   `main.tex` L756–784, L1030–1065)**:
   - `heisenbergHamiltonian_not_stoquastic` ($n \ge 2$) and
     `heisenbergHamiltonian_local_unitary_not_stoquastic` (sharp threshold: **every** $n \ge 3$ and
     every single-qubit product unitary $U = U_0 \otimes \cdots \otimes U_{n-1}$, proved via
     `TauCeti.pauli` and `TauCeti.pauliCoord`).
   - Sharp $n = 2$ witness `heisenbergHamiltonian_two_qubit_stoquastic_witness` showing that
     $U = I \otimes Y$ makes the $2$-qubit Heisenberg and Haldane-Shastry Hamiltonians stoquastic.
2. **Section 3 Haldane-Shastry & Metropolis-Hastings properties (`main.tex` L756–858)**:
   - Positivity of couplings (`haldaneShastryCoeff_pos`), Hermiticity, sign problem, translation
     invariance of the Haldane-Shastry distribution, Eq. `(eq:md)`
     (`haldaneShastry_avg_correlator_eq`), proposal-neighborhood cardinality $(L/2)^2$, and
     Metropolis-Hastings detailed balance (`metropolisHastings_detailed_balance`).
3. **Unconditional non-degenerate joint-hypothesis non-vacuity witnesses**:
   - Concrete 2-qubit non-stoquastic real 2-local Hamiltonian with mixed-sign positive-support
     unique ground state jointly instantiating Lemma 2, Lemma 3, Theorem 1, Fact 1, Lemma 4,
     and Theorem 2.
   - Concrete 2-qubit genuinely complex 2-local Hamiltonian instantiating Lemma 1.
   - Concrete 4-qubit entangled free-fermion state witnessing Fact 2 (`IsFreeFermionState`).
-/

public section

namespace Papers.arxiv_2207_07044

open scoped Matrix.Norms.L2Operator BigOperators Matrix

/-! ### 1. Appendix B: Uncurable Sign Problem for All-to-All Heisenberg Hamiltonians -/

section SignProblem

private noncomputable def pauliByIdx : Fin 3 → Matrix Bool Bool ℂ
  | 0 => pauliX
  | 1 => pauliY
  | 2 => pauliZ

private theorem pauliByIdx_isHermitian (a : Fin 3) : (pauliByIdx a).IsHermitian := by
  fin_cases a
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

private theorem heisenbergPair_eq_sum {n : ℕ} (i j : Fin n) :
    heisenbergPair i j = ∑ a : Fin 3, twoQubitOp i j (pauliByIdx a) (pauliByIdx a) := by
  rw [heisenbergPair_eq, Fin.sum_univ_three]
  rfl

private theorem twoQubitOp_eq_productOp {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    twoQubitOp i j A B =
      productOp (fun k ↦ if k = i then A else if k = j then B else 1) := by
  rw [twoQubitOp_eq, singleQubitOp_eq_productOp, singleQubitOp_eq_productOp, productOp_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

theorem heisenbergPair_isHermitian {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (heisenbergPair i j).IsHermitian := by
  rw [heisenbergPair_eq_sum]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [twoQubitOp_eq_productOp hij, productOp_conjTranspose]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [(pauliByIdx_isHermitian a).eq]
  · by_cases hkj : k = j
    · subst hkj; simp [hki, (pauliByIdx_isHermitian a).eq]
    · simp [hki, hkj]

theorem heisenbergHamiltonian_isHermitian {n : ℕ} (J : Fin n → Fin n → ℝ) :
    (heisenbergHamiltonian J).IsHermitian := by
  rw [heisenbergHamiltonian_eq]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (heisenbergPair_isHermitian hij).eq]

private theorem conj_productOp_twoQubitOp {n : ℕ} (U : Fin n → Matrix.unitaryGroup Bool ℂ)
    {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    (productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * twoQubitOp i j A B *
      productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)) =
    productOp (fun k ↦
      if k = i then (U i : Matrix Bool Bool ℂ)ᴴ * A * (U i : Matrix Bool Bool ℂ)
      else if k = j then (U j : Matrix Bool Bool ℂ)ᴴ * B * (U j : Matrix Bool Bool ℂ)
      else 1) := by
  rw [twoQubitOp_eq_productOp hij, productOp_conjTranspose, productOp_mul, productOp_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp only [hki, hkj, ↓reduceIte, Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff'.mp (U k).2)

private theorem conj_heisenbergHamiltonian_pair_apply {n : ℕ} (J : Fin n → Fin n → ℝ)
    (U : Fin n → Matrix.unitaryGroup Bool ℂ) {i j : Fin n} (hij : i < j)
    {x y : BitString n} (hxi : x i ≠ y i) (hxj : x j ≠ y j)
    (hother : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) :
    ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * heisenbergHamiltonian J *
        productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) x y =
      (J i j : ℂ) * ∑ a : Fin 3,
        ((U i : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U i : Matrix Bool Bool ℂ)) (x i) (y i) *
        ((U j : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U j : Matrix Bool Bool ℂ)) (x j) (y j) := by
  let PU := productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))
  have hexpand : PUᴴ * heisenbergHamiltonian J * PU =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ p < q),
        (J p q : ℂ) • ∑ a : Fin 3,
          (PUᴴ * twoQubitOp p q (pauliByIdx a) (pauliByIdx a) * PU) := by
    rw [heisenbergHamiltonian_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, heisenbergPair_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  change (PUᴴ * heisenbergHamiltonian J * PU) x y = _
  rw [hexpand]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [conj_productOp_twoQubitOp U hij.ne, productOp_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n ↦ k = i ∨ k = j)]
      have hpair_set : (Finset.univ.filter fun k : Fin n ↦ k = i ∨ k = j) = {i, j} := by
        ext k; simp
      have hrest : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k = i ∨ k = j)),
          (if k = i then (U i : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U i : Matrix Bool Bool ℂ)
            else if k = j then
              (U j : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U j : Matrix Bool Bool ℂ)
            else 1) (x k) (y k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hnot := (Finset.mem_filter.mp hk).2
        push Not at hnot
        simp [hnot.1, hnot.2, Matrix.one_apply, hother k hnot.1 hnot.2]
      rw [hpair_set, Finset.prod_pair hij.ne, hrest, mul_one]
      simp [hij.ne.symm]
    · intro q hq hqj
      have hpq : i < q := (Finset.mem_filter.mp hq).2
      have hsum0 : ∑ a : Fin 3,
          (PUᴴ * twoQubitOp i q (pauliByIdx a) (pauliByIdx a) * PU) x y = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [conj_productOp_twoQubitOp U hpq.ne, productOp_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hij.ne.symm, Ne.symm hqj, hxj]
      rw [hsum0, mul_zero]
    · intro hj'; exact (hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)).elim
  · intro p _ hpi
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hpq : p < q := (Finset.mem_filter.mp hq).2
    have hsum0 : ∑ a : Fin 3,
        (PUᴴ * twoQubitOp p q (pauliByIdx a) (pauliByIdx a) * PU) x y = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [conj_productOp_twoQubitOp U hpq.ne, productOp_apply]
      by_cases hqi : q = i
      · subst hqi
        have hpj : p ≠ j := (lt_trans hpq hij).ne
        have hqj : q ≠ j := hij.ne
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hpj.symm, hqj.symm, hxj]
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Ne.symm hpi, Ne.symm hqi, hxi]
    rw [hsum0, mul_zero]
  · intro hi'; exact (hi' (Finset.mem_univ i)).elim

/-- Exact positive off-diagonal matrix element $\langle x | H | y \rangle = 2 J_{i,j} > 0$
(`main.tex` L1041–1044): every all-to-all Heisenberg Hamiltonian with positive couplings on
$n \ge 2$ qubits has a sign problem (is not stoquastic). -/
theorem heisenbergHamiltonian_not_stoquastic {n : ℕ} (hn : 2 ≤ n)
    {J : Fin n → Fin n → ℝ} (hJ : ∀ i j : Fin n, i < j → 0 < J i j) :
    ¬ IsStoquastic (heisenbergHamiltonian J) := by
  intro hstoq
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i < j := by change (0 : ℕ) < 1; omega
  let x : BitString n := fun k ↦ decide (k = i)
  let y : BitString n := fun k ↦ decide (k = j)
  have hxy : x ≠ y := by
    intro h
    have h0 := congrFun h i
    simp [x, y, hij.ne] at h0
  have hxi : x i ≠ y i := by simp [x, y, hij.ne]
  have hxj : x j ≠ y j := by simp [x, y, hij.ne.symm]
  have hother : ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k := fun k h1 h2 ↦ by
    simp [x, y, h1, h2]
  have hentry := conj_heisenbergHamiltonian_pair_apply J (fun _ ↦ 1) hij hxi hxj hother
  have hprod1 :
      productOp (fun _ : Fin n ↦ ((1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) = 1 :=
    productOp_one
  rw [hprod1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hentry
  have hval : heisenbergHamiltonian J x y = (2 * J i j : ℂ) := by
    rw [hentry, Fin.sum_univ_three]
    have hxi' : x i = true := by simp [x]
    have hyi' : y i = false := by simp [y, hij.ne]
    have hxj' : x j = false := by simp [x, hij.ne.symm]
    have hyj' : y j = true := by simp [y]
    simp only [Submonoid.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      hxi', hyi', hxj', hyj', pauliByIdx, pauliX_apply, pauliZ_apply, pauliY_apply,
      Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre_le := (isStoquastic_iff.mp hstoq).2 x y hxy
  rw [hval] at hre_le
  have hre_eq : ((2 * J i j : ℂ)).re = 2 * J i j := by simp
  rw [hre_eq] at hre_le
  linarith [hJ i j hij]

/-! #### Bridge between `Matrix Bool Bool ℂ` and `TauCeti.pauliRotation` -/

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun k := k.val = 1
  left_inv b := by cases b <;> decide
  right_inv k := by fin_cases k <;> decide

private def toFin2Mat (A : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.submatrix boolEquivFin2.symm boolEquivFin2.symm

private theorem toFin2Mat_mul (A B : Matrix Bool Bool ℂ) :
    toFin2Mat (A * B) = toFin2Mat A * toFin2Mat B := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [toFin2Mat, Matrix.mul_apply, Fin.sum_univ_two, boolEquivFin2]; ring)

private theorem toFin2Mat_conjTranspose (A : Matrix Bool Bool ℂ) :
    toFin2Mat Aᴴ = (toFin2Mat A)ᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [toFin2Mat, Matrix.conjTranspose_apply, boolEquivFin2]

private theorem toFin2Mat_one : toFin2Mat 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [toFin2Mat, boolEquivFin2]

private theorem toFin2Mat_pauliByIdx (a : Fin 3) :
    toFin2Mat (pauliByIdx a) = TauCeti.pauli (Pi.single a 1) := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [toFin2Mat, pauliByIdx, pauliY_apply, boolEquivFin2, TauCeti.pauli_apply])

private noncomputable def singleQubitRot (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun b a ↦
    TauCeti.pauliCoord
      (toFin2Mat ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U : Matrix Bool Bool ℂ))) b

private theorem pauli_singleQubitRot_col (U : Matrix.unitaryGroup Bool ℂ) (a : Fin 3) :
    TauCeti.pauli (fun b ↦ singleQubitRot U b a) =
      toFin2Mat ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U : Matrix Bool Bool ℂ)) := by
  have hM_herm :
      (toFin2Mat ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a *
        (U : Matrix Bool Bool ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← toFin2Mat_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, pauliByIdx_isHermitian a, Matrix.mul_assoc]
  have hM_tr :
      (toFin2Mat ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a *
        (U : Matrix Bool Bool ℂ))).trace = 0 := by
    have hU : (U : Matrix Bool Bool ℂ) * (U : Matrix Bool Bool ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [toFin2Mat_mul, toFin2Mat_mul, Matrix.trace_mul_cycle, ← toFin2Mat_mul, hU,
      toFin2Mat_one, Matrix.one_mul, toFin2Mat_pauliByIdx, TauCeti.trace_pauli]
  simpa [singleQubitRot] using TauCeti.pauli_pauliCoord hM_herm hM_tr

private theorem singleQubitRot_mul_transpose (U : Matrix.unitaryGroup Bool ℂ) :
    singleQubitRot U * (singleQubitRot U)ᵀ = 1 := by
  have hU : (U : Matrix Bool Bool ℂ) * (U : Matrix Bool Bool ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have htr_orth : (singleQubitRot U)ᵀ * singleQubitRot U = 1 := by
    ext a b
    have h2 : (2 : ℂ) * ((((singleQubitRot U)ᵀ * singleQubitRot U) a b : ℝ) : ℂ) =
        (2 : ℂ) * (((1 : Matrix (Fin 3) (Fin 3) ℝ) a b : ℝ) : ℂ) := by
      have hlhs :
          (2 : ℂ) * ((((singleQubitRot U)ᵀ * singleQubitRot U) a b : ℝ) : ℂ) =
          (TauCeti.pauli (fun k ↦ singleQubitRot U k a) *
            TauCeti.pauli (fun k ↦ singleQubitRot U k b)).trace := by
        rw [TauCeti.trace_pauli_mul_pauli]
        rfl
      rw [hlhs, pauli_singleQubitRot_col, pauli_singleQubitRot_col, ← toFin2Mat_mul]
      have hconj_mul :
          ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U : Matrix Bool Bool ℂ)) *
            ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx b * (U : Matrix Bool Bool ℂ)) =
          (U : Matrix Bool Bool ℂ)ᴴ * (pauliByIdx a * pauliByIdx b) *
            (U : Matrix Bool Bool ℂ) := by
        calc _ = (U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a *
                ((U : Matrix Bool Bool ℂ) * (U : Matrix Bool Bool ℂ)ᴴ) *
                pauliByIdx b * (U : Matrix Bool Bool ℂ) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [hconj_mul, toFin2Mat_mul, toFin2Mat_mul, Matrix.trace_mul_cycle,
        ← toFin2Mat_mul, hU, toFin2Mat_one, Matrix.one_mul,
        toFin2Mat_mul, toFin2Mat_pauliByIdx, toFin2Mat_pauliByIdx, TauCeti.trace_pauli_mul_pauli]
      congr 1
      by_cases hab : a = b
      · subst hab; simp [dotProduct, Pi.single_apply]
      · simp [dotProduct, hab, Ne.symm hab, Pi.single_apply]
    exact Complex.ofReal_injective ((mul_left_cancel₀ two_ne_zero h2))
  exact mul_eq_one_comm.mp htr_orth

private theorem conj_pauliByIdx_entries (U : Matrix.unitaryGroup Bool ℂ) (a : Fin 3) :
    ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U : Matrix Bool Bool ℂ)) false true =
      (singleQubitRot U 0 a : ℂ) - (singleQubitRot U 1 a : ℂ) * Complex.I ∧
    ((U : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U : Matrix Bool Bool ℂ)) true false =
      (singleQubitRot U 0 a : ℂ) + (singleQubitRot U 1 a : ℂ) * Complex.I := by
  have hto := (pauli_singleQubitRot_col U a).symm
  constructor
  · have h01 := congrFun (congrFun hto 0) 1
    simpa [toFin2Mat, boolEquivFin2, TauCeti.pauli_apply] using h01
  · have h10 := congrFun (congrFun hto 1) 0
    simpa [toFin2Mat, boolEquivFin2, TauCeti.pauli_apply] using h10

private theorem binet_cauchy_fin3 (a b c d : Fin 3 → ℝ) :
    (a ⨯₃ b) ⬝ᵥ (c ⨯₃ d) = (a ⬝ᵥ c) * (b ⬝ᵥ d) - (a ⬝ᵥ d) * (b ⬝ᵥ c) := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private theorem bac_cab_fin3 (a b c : Fin 3 → ℝ) :
    a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  ext k
  fin_cases k <;> (simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring)

/-- **Appendix B (Sharp local-unitary sign problem, `main.tex` L781–784, L1044–1065)**:
For **every** $n \ge 3$, every all-to-all Heisenberg Hamiltonian $H$ with strictly positive
couplings $J_{i,j} > 0$, and every product of single-qubit unitaries
$U = U_0 \otimes \cdots \otimes U_{n-1}$, the transformed Hamiltonian $H_U = U^\dagger H U$ is
never stoquastic. (This strengthens Appendix B's "sufficiently large $n$" to the exact sharp
threshold $n \ge 3$; see `heisenbergHamiltonian_two_qubit_stoquastic_witness` for $n = 2$.) -/
theorem heisenbergHamiltonian_local_unitary_not_stoquastic {n : ℕ} (hn : 3 ≤ n)
    {J : Fin n → Fin n → ℝ} (hJ : ∀ i j : Fin n, i < j → 0 < J i j)
    (U : Fin n → Matrix.unitaryGroup Bool ℂ) :
    ¬ IsStoquastic
      ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * heisenbergHamiltonian J *
        productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) := by
  intro hstoq
  let R : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦ singleQubitRot (U k)
  let u : Fin n → Fin 3 → ℝ := fun k a ↦ R k 0 a
  let v : Fin n → Fin 3 → ℝ := fun k a ↦ R k 1 a
  have hRR : ∀ k : Fin n, R k * (R k)ᵀ = 1 := fun k ↦
    singleQubitRot_mul_transpose (U k)
  have hu_norm : ∀ k : Fin n, u k ⬝ᵥ u k = 1 := fun k ↦ by
    have h := congrFun (congrFun (hRR k) 0) 0
    simpa [u, Matrix.mul_apply, dotProduct] using h
  have hv_norm : ∀ k : Fin n, v k ⬝ᵥ v k = 1 := fun k ↦ by
    have h := congrFun (congrFun (hRR k) 1) 1
    simpa [v, Matrix.mul_apply, dotProduct] using h
  have huv_same : ∀ k : Fin n, u k ⬝ᵥ v k = 0 := fun k ↦ by
    have h := congrFun (congrFun (hRR k) 0) 1
    simpa [u, v, Matrix.mul_apply, dotProduct] using h
  have hpair_conds : ∀ {i j : Fin n}, i < j →
      u i ⬝ᵥ v j = 0 ∧ v i ⬝ᵥ u j = 0 ∧
      u i ⬝ᵥ u j - v i ⬝ᵥ v j ≤ 0 ∧ u i ⬝ᵥ u j + v i ⬝ᵥ v j ≤ 0 := by
    intro i j hij
    -- Evaluate at `x00 = 0...0`, `y11` (1 at i, j) and `x01` (1 at j), `y10` (1 at i).
    let x00 : BitString n := fun _ ↦ false
    let y11 : BitString n := fun k ↦ decide (k = i ∨ k = j)
    let x01 : BitString n := fun k ↦ decide (k = j)
    let y10 : BitString n := fun k ↦ decide (k = i)
    have hne1 : x00 ≠ y11 := fun h ↦ by
      have := congrFun h i; simp [x00, y11] at this
    have hne2 : x01 ≠ y10 := fun h ↦ by
      have := congrFun h i; simp [x01, y10, hij.ne] at this
    have h1 := conj_heisenbergHamiltonian_pair_apply J U hij
      (x := x00) (y := y11) (by simp [x00, y11]) (by simp [x00, y11])
      (fun k h1 h2 ↦ by simp [x00, y11, h1, h2])
    have h2 := conj_heisenbergHamiltonian_pair_apply J U hij
      (x := x01) (y := y10) (by simp [x01, y10, hij.ne]) (by simp [x01, y10, hij.ne.symm])
      (fun k h1 h2 ↦ by simp [x01, y10, h1, h2])
    have h1_val :
        ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * heisenbergHamiltonian J *
          productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) x00 y11 =
        (J i j : ℂ) * (((u i ⬝ᵥ u j - v i ⬝ᵥ v j : ℝ) : ℂ) -
          ((u i ⬝ᵥ v j + v i ⬝ᵥ u j : ℝ) : ℂ) * Complex.I) := by
      rw [h1]
      congr 1
      have hterm : ∀ a : Fin 3,
          ((U i : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U i : Matrix Bool Bool ℂ))
              (x00 i) (y11 i) *
          ((U j : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U j : Matrix Bool Bool ℂ))
              (x00 j) (y11 j) =
          (((u i a * u j a - v i a * v j a : ℝ) : ℂ) -
            ((u i a * v j a + v i a * u j a : ℝ) : ℂ) * Complex.I) := fun a ↦ by
        have hy11i : y11 i = true := by simp [y11]
        have hy11j : y11 j = true := by simp [y11]
        dsimp only [x00]
        rw [hy11i, hy11j, (conj_pauliByIdx_entries (U i) a).1,
          (conj_pauliByIdx_entries (U j) a).1]
        dsimp [u, v, R]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2_val :
        ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * heisenbergHamiltonian J *
          productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) x01 y10 =
        (J i j : ℂ) * (((u i ⬝ᵥ u j + v i ⬝ᵥ v j : ℝ) : ℂ) +
          ((u i ⬝ᵥ v j - v i ⬝ᵥ u j : ℝ) : ℂ) * Complex.I) := by
      rw [h2]
      congr 1
      have hterm : ∀ a : Fin 3,
          ((U i : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U i : Matrix Bool Bool ℂ))
              (x01 i) (y10 i) *
          ((U j : Matrix Bool Bool ℂ)ᴴ * pauliByIdx a * (U j : Matrix Bool Bool ℂ))
              (x01 j) (y10 j) =
          (((u i a * u j a + v i a * v j a : ℝ) : ℂ) +
            ((u i a * v j a - v i a * u j a : ℝ) : ℂ) * Complex.I) := fun a ↦ by
        have hx01i : x01 i = false := by simp [x01, hij.ne]
        have hy10i : y10 i = true := by simp [y10]
        have hx01j : x01 j = true := by simp [x01]
        have hy10j : y10 j = false := by simp [y10, hij.ne.symm]
        rw [hx01i, hy10i, hx01j, hy10j, (conj_pauliByIdx_entries (U i) a).1,
          (conj_pauliByIdx_entries (U j) a).2]
        dsimp [u, v, R]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hJpos : 0 < J i j := hJ i j hij
    have him1 := (isStoquastic_iff.mp hstoq).1 x00 y11
    have him2 := (isStoquastic_iff.mp hstoq).1 x01 y10
    have hre1 := (isStoquastic_iff.mp hstoq).2 x00 y11 hne1
    have hre2 := (isStoquastic_iff.mp hstoq).2 x01 y10 hne2
    rw [h1_val] at him1 hre1
    rw [h2_val] at him2 hre2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, zero_sub, add_zero, zero_add] at him1 him2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero, zero_add] at hre1 hre2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have huv_all : ∀ p q : Fin n, u p ⬝ᵥ v q = 0 := by
    intro p q
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact (hpair_conds hlt).1
    · exact huv_same p
    · rw [dotProduct_comm]; exact (hpair_conds hgt).2.1
  have hu_le : ∀ {p q : Fin n}, p ≠ q → u p ⬝ᵥ u q ≤ -|v p ⬝ᵥ v q| := by
    intro p q hpq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · obtain ⟨_, _, hsub, hadd⟩ := hpair_conds hlt
      rw [le_neg, abs_le]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨_, _, hsub, hadd⟩ := hpair_conds hgt
      rw [dotProduct_comm (u p), dotProduct_comm (v p), le_neg, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hu_nonpos : ∀ {p q : Fin n}, p ≠ q → u p ⬝ᵥ u q ≤ 0 := fun hpq ↦
    (hu_le hpq).trans (neg_nonpos.mpr (abs_nonneg _))
  -- Take three distinct qubits `q0, q1, q2 : Fin n`.
  let q0 : Fin n := ⟨0, by omega⟩
  let q1 : Fin n := ⟨1, by omega⟩
  let q2 : Fin n := ⟨2, by omega⟩
  have h01 : q0 ≠ q1 := by intro h; have := congrArg Fin.val h; simp [q0, q1] at this
  have h02 : q0 ≠ q2 := by intro h; have := congrArg Fin.val h; simp [q0, q2] at this
  have h12 : q1 ≠ q2 := by intro h; have := congrArg Fin.val h; simp [q1, q2] at this
  -- Helper: if some pair `(a, b)` has `v a ⨯₃ v b ≠ 0`, then `u q0, u q1, u q2` are collinear
  -- unit vectors, so two have dot product `+1 > 0`, contradiction.
  have hcollinear_contra : ∀ a b : Fin n, v a ⨯₃ v b ≠ 0 → False := by
    intro a b hw_ne
    let w := v a ⨯₃ v b
    have hw_pos : 0 < w ⬝ᵥ w := by
      have hex : ∃ k : Fin 3, w k ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      obtain ⟨k, hk⟩ := hex
      have hsq_pos : 0 < w k * w k := mul_self_pos.mpr hk
      have hle : w k * w k ≤ ∑ j : Fin 3, w j * w j :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ k)
      exact lt_of_lt_of_le hsq_pos hle
    have hcross0 : ∀ c : Fin n, u c ⨯₃ w = 0 := fun c ↦ by
      dsimp [w]
      rw [bac_cab_fin3, huv_all c b, huv_all c a, zero_smul, zero_smul, sub_self]
    have hdot_w : ∀ c₁ c₂ : Fin n, (w ⬝ᵥ w) * (u c₁ ⬝ᵥ u c₂) = (u c₁ ⬝ᵥ w) * (u c₂ ⬝ᵥ w) := by
      intro c₁ c₂
      have hbc := binet_cauchy_fin3 (u c₁) w (u c₂) w
      rw [hcross0 c₁, zero_dotProduct, dotProduct_comm w (u c₂)] at hbc
      linarith
    have hne_w : ∀ c : Fin n, u c ⬝ᵥ w ≠ 0 := by
      intro c hc
      have h := hdot_w c c
      rw [hu_norm c, mul_one, hc, mul_zero] at h
      linarith
    have h0 := lt_or_gt_of_ne (hne_w q0)
    have h1 := lt_or_gt_of_ne (hne_w q1)
    have h2 := lt_or_gt_of_ne (hne_w q2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := hdot_w q0 q1; nlinarith [hu_nonpos h01]
    · have := hdot_w q0 q1; nlinarith [hu_nonpos h01]
    · have := hdot_w q0 q2; nlinarith [hu_nonpos h02]
    · have := hdot_w q1 q2; nlinarith [hu_nonpos h12]
    · have := hdot_w q1 q2; nlinarith [hu_nonpos h12]
    · have := hdot_w q0 q2; nlinarith [hu_nonpos h02]
    · have := hdot_w q0 q1; nlinarith [hu_nonpos h01]
    · have := hdot_w q0 q1; nlinarith [hu_nonpos h01]
  by_cases hc01 : v q0 ⨯₃ v q1 ≠ 0
  · exact hcollinear_contra q0 q1 hc01
  by_cases hc02 : v q0 ⨯₃ v q2 ≠ 0
  · exact hcollinear_contra q0 q2 hc02
  by_cases hc12 : v q1 ⨯₃ v q2 ≠ 0
  · exact hcollinear_contra q1 q2 hc12
  push Not at hc01 hc02 hc12
  -- All three `v q0, v q1, v q2` are pairwise parallel unit vectors, so `|v p ⬝ᵥ v q| = 1`,
  -- hence `u p ⬝ᵥ u q ≤ -1` for all pairs in `{q0, q1, q2}`, contradicting `‖u0 + u1 + u2‖² ≥ 0`.
  have habs_one : ∀ a b : Fin n, v a ⨯₃ v b = 0 → |v a ⬝ᵥ v b| = 1 := by
    intro a b h0
    have hbc := binet_cauchy_fin3 (v a) (v b) (v a) (v b)
    rw [h0, zero_dotProduct, hv_norm a, hv_norm b, mul_one, dotProduct_comm (v b) (v a), ← sq]
      at hbc
    have hsq : |v a ⬝ᵥ v b| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (v a ⬝ᵥ v b)]
  have hu01 : u q0 ⬝ᵥ u q1 ≤ -1 := by linarith [hu_le h01, habs_one q0 q1 hc01]
  have hu02 : u q0 ⬝ᵥ u q2 ≤ -1 := by linarith [hu_le h02, habs_one q0 q2 hc02]
  have hu12 : u q1 ⬝ᵥ u q2 ≤ -1 := by linarith [hu_le h12, habs_one q1 q2 hc12]
  have hsum_nn : 0 ≤ (u q0 + u q1 + u q2) ⬝ᵥ (u q0 + u q1 + u q2) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hexp : (u q0 + u q1 + u q2) ⬝ᵥ (u q0 + u q1 + u q2) =
      u q0 ⬝ᵥ u q0 + u q1 ⬝ᵥ u q1 + u q2 ⬝ᵥ u q2 +
        2 * (u q0 ⬝ᵥ u q1 + u q0 ⬝ᵥ u q2 + u q1 ⬝ᵥ u q2) := by
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm (u q1) (u q0), dotProduct_comm (u q2) (u q0),
      dotProduct_comm (u q2) (u q1)]
    ring
  rw [hexp, hu_norm q0, hu_norm q1, hu_norm q2] at hsum_nn
  linarith

/-- **Sharp $n = 2$ stoquasticity witness (`## Formalization Notes`)**:
For $n = 2$ qubits and any $J_{0,1} \ge 0$, the local single-qubit unitary $U = I \otimes Y$
transforms $H = J_{0,1}(X_0 X_1 + Y_0 Y_1 + Z_0 Z_1)$ into
$U^\dagger H U = J_{0,1}(-X_0 X_1 + Y_0 Y_1 - Z_0 Z_1)$, which **is** stoquastic (off-diagonal
entries $-2 J_{0,1} \le 0$ and $0$). This proves that the threshold $n \ge 3$ in
`heisenbergHamiltonian_local_unitary_not_stoquastic` is exact. -/
theorem heisenbergHamiltonian_two_qubit_stoquastic_witness {J : Fin 2 → Fin 2 → ℝ}
    (hJ : 0 ≤ J 0 1) :
    ∃ U : Fin 2 → Matrix.unitaryGroup Bool ℂ,
      IsStoquastic
        ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * heisenbergHamiltonian J *
          productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) := by
  let uY : Matrix.unitaryGroup Bool ℂ :=
    ⟨pauliY, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq,
        pauliY_mul_self]⟩
  let U : Fin 2 → Matrix.unitaryGroup Bool ℂ := ![1, uY]
  refine ⟨U, ?_⟩
  have hY_X : pauliYᴴ * pauliX * pauliY = -pauliX := by
    rw [pauliY_isHermitian.eq, pauliY_mul_pauliX, Matrix.neg_mul, Matrix.smul_mul,
      pauliZ_mul_pauliY, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hY_Y : pauliYᴴ * pauliY * pauliY = pauliY := by
    rw [pauliY_isHermitian.eq, pauliY_mul_self, Matrix.one_mul]
  have hY_Z : pauliYᴴ * pauliZ * pauliY = -pauliZ := by
    rw [pauliY_isHermitian.eq, pauliY_mul_pauliZ, Matrix.smul_mul, pauliX_mul_pauliY,
      smul_smul, Complex.I_mul_I, neg_one_smul]
  have hH2 : heisenbergHamiltonian J = (J 0 1 : ℂ) • heisenbergPair (0 : Fin 2) 1 := by
    rw [heisenbergHamiltonian_eq, Fin.sum_univ_two]
    have hf0 : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have hconj :
      (productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * heisenbergHamiltonian J *
        productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)) =
      (J 0 1 : ℂ) • (twoQubitOp (0 : Fin 2) 1 pauliX (-pauliX) +
        twoQubitOp (0 : Fin 2) 1 pauliY pauliY +
        twoQubitOp (0 : Fin 2) 1 pauliZ (-pauliZ)) := by
    rw [hH2, Matrix.mul_smul, Matrix.smul_mul, heisenbergPair_eq,
      Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    congr 1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [conj_productOp_twoQubitOp U h01, conj_productOp_twoQubitOp U h01,
      conj_productOp_twoQubitOp U h01, twoQubitOp_eq_productOp h01,
      twoQubitOp_eq_productOp h01, twoQubitOp_eq_productOp h01]
    congr 1
    · congr 1
      · congr 1; funext k; fin_cases k
        · simp [U]
        · simp [U, uY, hY_X]
      · congr 1; funext k; fin_cases k
        · simp [U]
        · simp [U, uY, hY_Y]
    · congr 1; funext k; fin_cases k
      · simp [U]
      · simp [U, uY, hY_Z]
  rw [hconj, isStoquastic_iff]
  have hentry : ∀ x y : BitString 2,
      ((J 0 1 : ℂ) • (twoQubitOp (0 : Fin 2) 1 pauliX (-pauliX) +
        twoQubitOp (0 : Fin 2) 1 pauliY pauliY +
        twoQubitOp (0 : Fin 2) 1 pauliZ (-pauliZ))) x y =
      (J 0 1 : ℂ) *
        (pauliX (x 0) (y 0) * (-pauliX (x 1) (y 1)) +
         pauliY (x 0) (y 0) * pauliY (x 1) (y 1) +
         pauliZ (x 0) (y 0) * (-pauliZ (x 1) (y 1))) := by
    intro x y
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      twoQubitOp_eq_productOp h01, productOp_apply, Fin.prod_univ_two,
      Matrix.neg_apply, ↓reduceIte, h01.symm]
  constructor
  · intro x y
    rw [hentry x y]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      simp [pauliY_apply]
  · intro x y hxy
    rw [hentry x y]
    have hdiff : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
      by_contra hall; push Not at hall
      exact hxy (funext fun k ↦ by fin_cases k <;> [exact hall.1; exact hall.2])
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1
    all_goals
      simp only [hx0, hx1, hy0, hy1, ne_eq, not_true_eq_false, or_self] at hdiff
    all_goals simp [pauliY_apply]
    all_goals linarith

end SignProblem

/-! ### 2. Section 3: Haldane-Shastry Model and Metropolis-Hastings Properties -/

section Section3HaldaneShastry

/-- Strict positivity of every Haldane-Shastry coupling $J_{i,j} > 0$ for $L \ge 2$ and $i < j$
(`main.tex` Eq. `(eq:hsh)`). -/
theorem haldaneShastryCoeff_pos {L : ℕ} (hL : 2 ≤ L) {i j : Fin L} (hij : i < j) :
    0 < haldaneShastryCoeff L i j := by
  rw [haldaneShastryCoeff_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have harg_pos : 0 < Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (L : ℝ) := by
    have hsub : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
      have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      linarith
    positivity
  have harg_lt : Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hL_pos]
    have hsub : (j.val : ℝ) - (i.val : ℝ) < (L : ℝ) := by
      have hj : (j.val : ℝ) < (L : ℝ) := by exact_mod_cast j.isLt
      have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (L : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hneg : Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (L : ℝ) =
      -(Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (L : ℝ)) := by ring
  rw [hneg, Real.sin_neg, mul_neg, neg_sq]
  have hprod_pos : 0 < ((L : ℝ) / Real.pi) *
      Real.sin (Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (L : ℝ)) := by
    have := Real.pi_pos
    positivity
  positivity

theorem haldaneShastryHamiltonian_isHermitian (L : ℕ) :
    (haldaneShastryHamiltonian L).IsHermitian := by
  rw [haldaneShastryHamiltonian_eq]
  exact heisenbergHamiltonian_isHermitian (haldaneShastryCoeff L)

/-- The Haldane-Shastry Hamiltonian on $L \ge 2$ qubits is not stoquastic (`main.tex` L775–778). -/
theorem haldaneShastryHamiltonian_not_stoquastic {L : ℕ} (hL : 2 ≤ L) :
    ¬ IsStoquastic (haldaneShastryHamiltonian L) := by
  rw [haldaneShastryHamiltonian_eq]
  exact heisenbergHamiltonian_not_stoquastic hL (fun _ _ hij ↦ haldaneShastryCoeff_pos hL hij)

/-- The sign problem of the Haldane-Shastry Hamiltonian cannot be cured by any single-qubit
product unitary for every $L \ge 3$ (`main.tex` L779–784, Appendix B). -/
theorem haldaneShastryHamiltonian_local_unitary_not_stoquastic {L : ℕ} (hL : 3 ≤ L)
    (U : Fin L → Matrix.unitaryGroup Bool ℂ) :
    ¬ IsStoquastic
      ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * haldaneShastryHamiltonian L *
        productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) := by
  rw [haldaneShastryHamiltonian_eq]
  exact heisenbergHamiltonian_local_unitary_not_stoquastic hL
    (fun _ _ hij ↦ haldaneShastryCoeff_pos (by omega) hij) U

/-- Sharp $L = 2$ witness for Haldane-Shastry: $U = I \otimes Y$ makes
`haldaneShastryHamiltonian 2` stoquastic (`## Formalization Notes`). -/
theorem haldaneShastryHamiltonian_two_qubit_stoquastic_witness :
    ∃ U : Fin 2 → Matrix.unitaryGroup Bool ℂ,
      IsStoquastic
        ((productOp (fun k ↦ (U k : Matrix Bool Bool ℂ)))ᴴ * haldaneShastryHamiltonian 2 *
          productOp (fun k ↦ (U k : Matrix Bool Bool ℂ))) := by
  rw [haldaneShastryHamiltonian_eq]
  exact heisenbergHamiltonian_two_qubit_stoquastic_witness
    (haldaneShastryCoeff_pos (L := 2) le_rfl (by decide : (0 : Fin 2) < 1)).le

/-- Cyclic shift by $s \in \mathrm{Fin}\, L$ on $L$-qubit bit strings. -/
def cyclicShift {L : ℕ} (s : Fin L) (x : BitString L) : BitString L :=
  fun i ↦ x (i + s)

theorem cyclicShift_apply {L : ℕ} (s : Fin L) (x : BitString L) (i : Fin L) :
    cyclicShift s x i = x (i + s) := by
  rfl

private theorem sin_sq_pi_diff_shift {L : ℕ} [NeZero L] (s a b : Fin L) :
    Real.sin (Real.pi * (((a + s).val : ℝ) - ((b + s).val : ℝ)) / (L : ℝ)) ^ 2 =
      Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 := by
  have hL_pos : 0 < L := NeZero.pos L
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hmod : ∀ u : Fin L,
      (u + s).val = if u.val + s.val < L then u.val + s.val else u.val + s.val - L := by
    intro u
    change (u.val + s.val) % L = _
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hge : L ≤ u.val + s.val := not_lt.mp hlt
      have hlt2 : u.val + s.val - L < L := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
  have hdiff_cases :
      ∃ k : ℤ, (((a + s).val : ℝ) - ((b + s).val : ℝ)) =
        ((a.val : ℝ) - (b.val : ℝ)) + (k : ℝ) * (L : ℝ) := by
    rw [hmod a, hmod b]
    split_ifs with ha hb hb
    · refine ⟨0, ?_⟩; push_cast; ring
    · have hge : L ≤ b.val + s.val := not_lt.mp hb
      refine ⟨1, ?_⟩; rw [Nat.cast_sub hge]; push_cast; ring
    · have hge : L ≤ a.val + s.val := not_lt.mp ha
      refine ⟨-1, ?_⟩; rw [Nat.cast_sub hge]; push_cast; ring
    · have hgea : L ≤ a.val + s.val := not_lt.mp ha
      have hgeb : L ≤ b.val + s.val := not_lt.mp hb
      refine ⟨0, ?_⟩; rw [Nat.cast_sub hgea, Nat.cast_sub hgeb]; push_cast; ring
  obtain ⟨k, hk⟩ := hdiff_cases
  have harg : Real.pi * (((a + s).val : ℝ) - ((b + s).val : ℝ)) / (L : ℝ) =
      Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ) + (k : ℝ) * Real.pi := by
    rw [hk]; field_simp [hL_ne]
  have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    norm_num
  rw [harg, Real.sin_add_int_mul_pi, mul_pow, hneg1, one_mul]

/-- Cyclic translation invariance of the Haldane-Shastry squared amplitudes
$|\langle x | \psi \rangle|^2$ for any phase assignment $\theta$ (`main.tex` L809–813). -/
theorem haldaneShastryState_shift_norm_sq {L : ℕ} [NeZero L] (θ : BitString L → ℝ)
    (s : Fin L) (x : BitString L) :
    ‖(haldaneShastryState L θ).ofLp (cyclicShift s x)‖ ^ 2 =
      ‖(haldaneShastryState L θ).ofLp x‖ ^ 2 := by
  have hw : hammingWeight (cyclicShift s x) = hammingWeight x := by
    rw [hammingWeight_eq, hammingWeight_eq]
    refine Finset.card_bij (fun i _ ↦ i + s) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ hEq; exact add_right_cancel hEq
    · intro j hj
      refine ⟨j - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel j s⟩
      simpa [cyclicShift, sub_add_cancel] using (Finset.mem_filter.mp hj).2
  rw [haldaneShastryState_apply, haldaneShastryState_apply, hw]
  by_cases h2 : 2 * hammingWeight x = L
  · simp only [h2, ↓reduceIte, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    congr 1
    -- Square of unordered-pair product equals the full ordered-pair product over `a ≠ b`.
    have hsq_full : ∀ y : BitString L,
        ‖∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b),
          if y a = true ∧ y b = true then
            ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 : ℝ) : ℂ)
          else 1‖ ^ 2 =
        ∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a ≠ b),
          if y a = true ∧ y b = true then
            Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2
          else 1 := by
      intro y
      let f : Fin L → Fin L → ℝ := fun a b ↦
        if y a = true ∧ y b = true then
          Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2
        else 1
      have hf_nn : ∀ a b, 0 ≤ f a b := fun a b ↦ by
        dsimp [f]; split_ifs <;> positivity
      have hf_symm : ∀ a b, f a b = f b a := fun a b ↦ by
        dsimp [f]
        have hneg : Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ) =
            -(Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (L : ℝ)) := by ring
        rw [hneg, Real.sin_neg, neg_sq]
        by_cases ha : y a = true <;> by_cases hb : y b = true <;> simp [ha, hb]
      have hnorm_eq :
          ‖∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b),
            if y a = true ∧ y b = true then
              ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 : ℝ) : ℂ)
            else 1‖ =
          ∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b), f a b := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [norm_prod]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        dsimp [f]
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        · simp
      rw [hnorm_eq, sq]
      have hgt :
          (∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b), f a b) =
          ∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ b < a), f a b := by
        have h1 : ∀ a : Fin L,
            (∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b), f a b) =
            ∏ b : Fin L, if a < b then f a b else 1 := fun a ↦ by
          conv_rhs => rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        have h2 : ∀ a : Fin L,
            (∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ b < a), f a b) =
            ∏ b : Fin L, if b < a then f a b else 1 := fun a ↦ by
          conv_rhs => rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        simp_rw [h1, h2]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
        split_ifs <;> simp [hf_symm]
      conv_lhs => arg 2; rw [hgt]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hdisj : Disjoint (Finset.univ.filter fun b : Fin L ↦ a < b)
          (Finset.univ.filter fun b : Fin L ↦ b < a) := by
        rw [Finset.disjoint_filter]; intro b _ h1 h2; exact (lt_trans h1 h2).false
      have hunion : (Finset.univ.filter fun b : Fin L ↦ a < b) ∪
          (Finset.univ.filter fun b : Fin L ↦ b < a) =
          Finset.univ.filter fun b : Fin L ↦ a ≠ b := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
      rw [← Finset.prod_union hdisj, hunion]
    have hnn1 : 0 ≤ ‖∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b),
        if cyclicShift s x a = true ∧ cyclicShift s x b = true then
          ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 : ℝ) : ℂ)
        else 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b),
        if x a = true ∧ x b = true then
          ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 : ℝ) : ℂ)
        else 1‖ := norm_nonneg _
    have hsq_eq :
        ‖∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b),
          if cyclicShift s x a = true ∧ cyclicShift s x b = true then
            ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 : ℝ) : ℂ)
          else 1‖ ^ 2 =
        ‖∏ a : Fin L, ∏ b ∈ Finset.univ.filter (fun b : Fin L ↦ a < b),
          if x a = true ∧ x b = true then
            ((Real.sin (Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (L : ℝ)) ^ 2 : ℝ) : ℂ)
          else 1‖ ^ 2 := by
      rw [hsq_full (cyclicShift s x), hsq_full x]
      refine Finset.prod_bij (fun a _ ↦ a + s) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun a' _ ↦ ⟨a' - s, Finset.mem_univ _, sub_add_cancel _ _⟩) (fun a _ ↦ ?_)
      refine Finset.prod_bij (fun b _ ↦ b + s) ?_
        (fun _ _ _ _ h ↦ add_right_cancel h) ?_ (fun b _ ↦ ?_)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact fun h ↦ hb (add_right_cancel h)
      · intro b' hb'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        refine ⟨b' - s, ?_, sub_add_cancel _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; apply hb'; rw [h, sub_add_cancel]
      · dsimp only [cyclicShift]
        rw [sin_sq_pi_diff_shift]
        by_cases h : x (a + s) = true ∧ x (b + s) = true <;> simp [h]
    nlinarith
  · simp [h2]

/-- Averaged distance-$d$ $ZZ$ correlator
$M_d = L^{-1} \sum_{i=0}^{L-1} Z_i Z_{i + d \bmod L}$ (`main.tex` Eq. `(eq:md)`, L809–813). -/
noncomputable def avgZZCorrelator {L : ℕ} (d : Fin L) :
    Matrix (BitString L) (BitString L) ℂ :=
  ((L : ℂ)⁻¹) • ∑ i : Fin L, twoQubitOp i (i + d) pauliZ pauliZ

theorem avgZZCorrelator_eq {L : ℕ} (d : Fin L) :
    avgZZCorrelator d = ((L : ℂ)⁻¹) • ∑ i : Fin L, twoQubitOp i (i + d) pauliZ pauliZ := by
  rfl

/-- **Eq. `(eq:md)` (`main.tex` L809–813)**:
For any state $|\psi\rangle = c |\psi_L(\theta)\rangle$ proportional to the Haldane-Shastry
state, the averaged distance-$d$ correlator equals the single-pair correlator:
$\langle \psi | M_d | \psi \rangle = \langle \psi | Z_0 Z_d | \psi \rangle$. -/
theorem haldaneShastry_avg_correlator_eq {L : ℕ} [NeZero L] {d : Fin L} (hd : d ≠ 0)
    (θ : BitString L → ℝ) (c : ℂ) :
    let ψ := c • haldaneShastryState L θ
    inner ℂ ψ ((avgZZCorrelator d).toEuclideanLin ψ) =
      inner ℂ ψ ((twoQubitOp (0 : Fin L) d pauliZ pauliZ).toEuclideanLin ψ) := by
  intro ψ
  have hZZ_diag : ∀ (i j : Fin L), i ≠ j →
      inner ℂ ψ ((twoQubitOp i j pauliZ pauliZ).toEuclideanLin ψ) =
        ∑ x : BitString L,
          ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) * (if x i = x j then (1 : ℂ) else -1) := by
    intro i j hij
    have hdiag : ∀ k : Fin L,
        IsDiagMatrix (if k = i then pauliZ else if k = j then pauliZ else 1) := fun k ↦ by
      rw [isDiagMatrix_iff]
      split_ifs <;> simp
    rw [twoQubitOp_eq_productOp hij, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, productOp_diag_mulVec hdiag]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hprod_val :
        ∏ k : Fin L, (if k = i then pauliZ else if k = j then pauliZ else 1) (x k) (x k) =
        if x i = x j then (1 : ℂ) else -1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin L ↦ k = i ∨ k = j)]
      have hpair : (Finset.univ.filter fun k : Fin L ↦ k = i ∨ k = j) = {i, j} := by ext k; simp
      have hrest : ∏ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ (k = i ∨ k = j)),
          (if k = i then pauliZ else if k = j then pauliZ else 1) (x k) (x k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hnot := (Finset.mem_filter.mp hk).2; push Not at hnot; simp [hnot.1, hnot.2]
      rw [hpair, Finset.prod_pair hij, hrest, mul_one]
      simp only [↓reduceIte, hij.symm]
      cases x i <;> cases x j <;> simp
    rw [hprod_val]
    have hsq : starRingEnd ℂ (ψ.ofLp x) * ψ.ofLp x = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    calc (if x i = x j then (1 : ℂ) else -1) * ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x)
        = (starRingEnd ℂ (ψ.ofLp x) * ψ.ofLp x) * (if x i = x j then (1 : ℂ) else -1) := by ring
      _ = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) * (if x i = x j then (1 : ℂ) else -1) := by rw [hsq]
  have hshift_eq : ∀ i : Fin L,
      inner ℂ ψ ((twoQubitOp i (i + d) pauliZ pauliZ).toEuclideanLin ψ) =
        inner ℂ ψ ((twoQubitOp (0 : Fin L) d pauliZ pauliZ).toEuclideanLin ψ) := by
    intro i
    have hid : i ≠ i + d := fun h ↦ hd (by have := eq_sub_of_add_eq' h.symm; simpa using this)
    have h0d : (0 : Fin L) ≠ d := hd.symm
    rw [hZZ_diag i (i + d) hid, hZZ_diag 0 d h0d]
    refine Finset.sum_bij (fun x _ ↦ cyclicShift i x) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ hEq ↦ funext fun k ↦ by
        have := congrFun hEq (k - i); simpa [cyclicShift, sub_add_cancel] using this)
      (fun y _ ↦ ⟨cyclicShift (-i) y, Finset.mem_univ _, funext fun k ↦ by
        simp [cyclicShift, add_assoc]⟩)
      (fun x _ ↦ ?_)
    have hnorm_s : ‖ψ.ofLp (cyclicShift i x)‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2 := by
      simp only [ψ, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
        haldaneShastryState_shift_norm_sq θ i x]
    have h0 : cyclicShift i x 0 = x i := by simp [cyclicShift]
    have hd' : cyclicShift i x d = x (i + d) := by simp [cyclicShift, add_comm]
    rw [hnorm_s, h0, hd']
  have hlin : (avgZZCorrelator d).toEuclideanLin ψ =
      ((L : ℂ)⁻¹) • ∑ i : Fin L, (twoQubitOp i (i + d) pauliZ pauliZ).toEuclideanLin ψ := by
    unfold avgZZCorrelator
    rw [LinearEquiv.map_smul, LinearMap.smul_apply]
    congr 1
    rw [map_sum, LinearMap.sum_apply]
  rw [hlin, inner_smul_right, inner_sum]
  simp_rw [hshift_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [← mul_assoc, inv_mul_cancel₀ hL_ne, one_mul]

/-- Metropolis-Hastings acceptance probability
$A(y \mid x) = \min\{1, \frac{\pi(y) Q(x \mid y)}{\pi(x) Q(y \mid x)}\}$ (`main.tex` L855). -/
noncomputable def mhAccept {ι : Type*} (π : ι → ℝ) (Q : ι → ι → ℝ) (y x : ι) : ℝ :=
  min 1 ((π y * Q x y) / (π x * Q y x))

theorem mhAccept_eq {ι : Type*} (π : ι → ℝ) (Q : ι → ι → ℝ) (y x : ι) :
    mhAccept π Q y x = min 1 ((π y * Q x y) / (π x * Q y x)) := by
  rfl

/-- **Metropolis-Hastings detailed balance (`main.tex` L855)**:
For any strictly positive target distribution $\pi$ and proposal kernel $Q$ with symmetric support,
$\pi(x) Q(y \mid x) A(y \mid x) = \pi(y) Q(x \mid y) A(x \mid y)$. -/
theorem metropolisHastings_detailed_balance {ι : Type*} {π : ι → ℝ} {Q : ι → ι → ℝ}
    (hπ : ∀ x, 0 < π x) (hQ_nn : ∀ y x, 0 ≤ Q y x)
    (hQ_symm : ∀ x y, 0 < Q y x ↔ 0 < Q x y) (x y : ι) :
    π x * (Q y x * mhAccept π Q y x) = π y * (Q x y * mhAccept π Q x y) := by
  by_cases hpos : 0 < Q y x
  · have hpos' : 0 < Q x y := (hQ_symm x y).mp hpos
    have hden1 : 0 < π x * Q y x := mul_pos (hπ x) hpos
    have hden2 : 0 < π y * Q x y := mul_pos (hπ y) hpos'
    unfold mhAccept
    rw [← mul_assoc, ← mul_assoc, mul_min_of_nonneg _ _ hden1.le, mul_min_of_nonneg _ _ hden2.le,
      mul_one, mul_one, mul_div_cancel₀ _ hden1.ne', mul_div_cancel₀ _ hden2.ne', min_comm]
  · have h0 : Q y x = 0 := le_antisymm (not_lt.mp hpos) (hQ_nn y x)
    have h0' : Q x y = 0 :=
      le_antisymm (not_lt.mp (fun h ↦ hpos ((hQ_symm x y).mpr h))) (hQ_nn x y)
    simp [h0, h0']

/-- Proposal neighborhood cardinality in the half-filling sector (`main.tex` L855):
for $L = 2m$ and any $x \in \{0, 1\}^{2m}$ with $|x| = m$, there are exactly $m^2 = (L/2)^2$
bit strings $y$ with $|y| = m$ and $d_H(x, y) = 2$ (yielding $Q(y \mid x) = 4 / L^2$). -/
theorem card_half_filling_two_flips {m : ℕ} {x : BitString (2 * m)} (hx : hammingWeight x = m) :
    (Finset.univ.filter fun y : BitString (2 * m) ↦
      hammingWeight y = m ∧ hammingDist x y = 2).card = m ^ 2 := by
  let S1 := Finset.univ.filter fun i : Fin (2 * m) ↦ x i = true
  let S0 := Finset.univ.filter fun i : Fin (2 * m) ↦ x i = false
  have hS1 : S1.card = m := by rwa [← hammingWeight_eq]
  have hS0 : S0.card = m := by
    have hcompl : S0 = S1ᶜ := by ext i; simp [S0, S1]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hS1]; omega
  have hcard_eq : (S1 ×ˢ S0).card =
      (Finset.univ.filter fun y : BitString (2 * m) ↦
        hammingWeight y = m ∧ hammingDist x y = 2).card := by
    refine Finset.card_bij (fun pq _ ↦ flipBit (flipBit x pq.1) pq.2) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S1, S0] at hpq
      have hpq_ne : p ≠ q := fun h ↦ by subst h; simp [hpq.1] at hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hset1 : (Finset.univ.filter fun i : Fin (2 * m) ↦ flipBit (flipBit x p) q i = true) =
          insert q (S1.erase p) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, S1, flipBit_apply]
        by_cases hiq : i = q
        · subst hiq; simp [hpq_ne.symm, hpq.2]
        · by_cases hip : i = p
          · subst hip; simp [hiq, hpq.1]
          · simp [hiq, hip]
      have hq_not : q ∉ S1.erase p := by simp [S1, hpq.2]
      have hp_mem : p ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq.1⟩
      have hsetd : (Finset.univ.filter fun i : Fin (2 * m) ↦ x i ≠ flipBit (flipBit x p) q i) =
          {p, q} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, flipBit_apply]
        by_cases hiq : i = q
        · subst hiq; simp [hpq_ne.symm, hpq.2]
        · by_cases hip : i = p
          · subst hip; simp [hiq, hpq.1]
          · simp [hiq, hip]
      constructor
      · rw [hammingWeight_eq, hset1, Finset.card_insert_of_notMem hq_not,
          Finset.card_erase_of_mem hp_mem, hS1]
        have hpos : 1 ≤ m := by
          rw [← hS1]; exact Finset.card_pos.mpr ⟨p, hp_mem⟩
        omega
      · rw [hammingDist_eq, hsetd, Finset.card_pair hpq_ne]
    · rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hEq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S1, S0] at h1 h2
      have h1_ne : p₁ ≠ q₁ := fun h ↦ by subst h; simp [h1.1] at h1
      have h2_ne : p₂ ≠ q₂ := fun h ↦ by subst h; simp [h2.1] at h2
      have hp : p₁ = p₂ := by
        have hv := congrFun hEq p₁
        by_contra hne
        have hp1q2 : p₁ ≠ q₂ := fun h ↦ by subst h; simp [h1.1] at h2
        simp [flipBit_apply, h1_ne, hp1q2, hne, h1.1] at hv
      have hq : q₁ = q₂ := by
        have hv := congrFun hEq q₁
        by_contra hne
        have hq1p2 : q₁ ≠ p₂ := fun h ↦ by subst h; simp [h1.2] at h2
        simp [flipBit_apply, h1_ne.symm, hq1p2, hne, h1.2] at hv
      exact Prod.ext hp hq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let D10 := Finset.univ.filter fun i : Fin (2 * m) ↦ x i = true ∧ y i = false
      let D01 := Finset.univ.filter fun i : Fin (2 * m) ↦ x i = false ∧ y i = true
      let D11 := Finset.univ.filter fun i : Fin (2 * m) ↦ x i = true ∧ y i = true
      have hdisj_d : Disjoint D10 D01 := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1.1] at h2
      have hdisj_x : Disjoint D10 D11 := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1.2] at h2
      have hdisj_y : Disjoint D01 D11 := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; simp [h1.1] at h2
      have hunion_d : D10 ∪ D01 = Finset.univ.filter fun i : Fin (2 * m) ↦ x i ≠ y i := by
        ext i; cases hxi : x i <;> cases hyi : y i <;> simp [D10, D01, hxi, hyi]
      have hunion_x : D10 ∪ D11 = Finset.univ.filter fun i : Fin (2 * m) ↦ x i = true := by
        ext i; cases hxi : x i <;> cases hyi : y i <;> simp [D10, D11, hxi, hyi]
      have hunion_y : D01 ∪ D11 = Finset.univ.filter fun i : Fin (2 * m) ↦ y i = true := by
        ext i; cases hxi : x i <;> cases hyi : y i <;> simp [D01, D11, hxi, hyi]
      have hcd : D10.card + D01.card = 2 := by
        rw [← Finset.card_union_of_disjoint hdisj_d, hunion_d, ← hammingDist_eq, hy.2]
      have hcx : D10.card + D11.card = m := by
        rw [← Finset.card_union_of_disjoint hdisj_x, hunion_x, ← hammingWeight_eq, hx]
      have hcy : D01.card + D11.card = m := by
        rw [← Finset.card_union_of_disjoint hdisj_y, hunion_y, ← hammingWeight_eq, hy.1]
      have h10_one : D10.card = 1 := by omega
      have h01_one : D01.card = 1 := by omega
      obtain ⟨p, hpD⟩ := Finset.card_eq_one.mp h10_one
      obtain ⟨q, hqD⟩ := Finset.card_eq_one.mp h01_one
      have hpmem : p ∈ D10 := by rw [hpD]; exact Finset.mem_singleton_self p
      have hqmem : q ∈ D01 := by rw [hqD]; exact Finset.mem_singleton_self q
      have hp_prop := (Finset.mem_filter.mp hpmem).2
      have hq_prop := (Finset.mem_filter.mp hqmem).2
      have hpq_ne : p ≠ q := fun h ↦ by subst h; simp [hp_prop.1] at hq_prop
      refine ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_prop.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_prop.1⟩⟩, ?_⟩
      funext i
      simp only [flipBit_apply]
      by_cases hiq : i = q
      · subst hiq; simp [hpq_ne.symm, hq_prop.1, hq_prop.2]
      · by_cases hip : i = p
        · subst hip; simp [hiq, hp_prop.1, hp_prop.2]
        · simp only [hiq, hip, ↓reduceIte]
          by_contra hne
          cases hxi : x i <;> cases hyi : y i
          · exact hne (hxi.trans hyi.symm)
          · have : i ∈ D01 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi, hyi⟩
            rw [hqD, Finset.mem_singleton] at this; exact hiq this
          · have : i ∈ D10 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi, hyi⟩
            rw [hpD, Finset.mem_singleton] at this; exact hip this
          · exact hne (hxi.trans hyi.symm)
  rw [← hcard_eq, Finset.card_product, hS1, hS0, sq]

end Section3HaldaneShastry

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Generic spectral + norm characterization of the rank-$(d-1)$ orthogonal projector
$P = I - |\psi\rangle\langle\psi|$ on an $RCLike$ inner product space of dimension $\ge 2$. -/
private theorem projector_compl_isUniqueGroundState {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    {ψ : EuclideanSpace 𝕜 ι} (hnorm : ‖ψ‖ = 1) :
    let P : Matrix ι ι 𝕜 := 1 - Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
    ∃ hP : P.IsHermitian,
      IsUniqueGroundState P ψ ∧ groundEnergy hP = 0 ∧ secondEigenvalue hP hcard = 1 ∧ ‖P‖ ≤ 1 := by
  intro P
  have hP_lin : ∀ w : EuclideanSpace 𝕜 ι, P.toEuclideanLin w = w - (inner 𝕜 ψ w) • ψ := by
    intro w
    ext x
    change ((1 - Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)) *ᵥ w.ofLp) x =
      w.ofLp x - inner 𝕜 ψ w * ψ.ofLp x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hP : P.IsHermitian := by
    ext x y
    simp only [P, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, star_sub, star_mul', star_star]
    by_cases hxy : y = x
    · subst hxy; simp [mul_comm]
    · simp [hxy, Ne.symm hxy, mul_comm]
  have hPψ : P.toEuclideanLin ψ = 0 := by
    rw [hP_lin ψ, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hP_idem : ∀ w : EuclideanSpace 𝕜 ι,
      P.toEuclideanLin (P.toEuclideanLin w) = P.toEuclideanLin w := by
    intro w
    rw [hP_lin (P.toEuclideanLin w), hP_lin w]
    have horth : inner 𝕜 ψ (w - (inner 𝕜 ψ w) • ψ) = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [horth, zero_smul, sub_zero]
  have heig01 : ∀ j : ι, hP.eigenvalues j = 0 ∨ hP.eigenvalues j = 1 := by
    intro j
    let e := hP.eigenvectorBasis j
    have he : P.toEuclideanLin e = (hP.eigenvalues j : 𝕜) • e :=
      hP.toEuclideanLin_eigenvectorBasis j
    have hsq := hP_idem e
    rw [he, map_smul, he, smul_smul] at hsq
    have he_ne : e ≠ 0 := by
      intro h0
      have := hP.eigenvectorBasis.orthonormal.1 j
      rw [show hP.eigenvectorBasis j = e from rfl, h0, norm_zero] at this
      norm_num at this
    have hval : ((hP.eigenvalues j : 𝕜) * (hP.eigenvalues j : 𝕜)) = (hP.eigenvalues j : 𝕜) := by
      have hsub :
          ((hP.eigenvalues j : 𝕜) * (hP.eigenvalues j : 𝕜) - (hP.eigenvalues j : 𝕜)) • e = 0 := by
        rw [sub_smul, hsq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he_ne)
    have hvalR : hP.eigenvalues j * hP.eigenvalues j = hP.eigenvalues j :=
      RCLike.ofReal_injective (K := 𝕜) (by rw [RCLike.ofReal_mul]; exact hval)
    rcases mul_eq_zero.mp (show hP.eigenvalues j * (hP.eigenvalues j - 1) = 0 by linarith) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hnormP : ‖P‖ ≤ 1 := by
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hP, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rcases heig01 j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hE0 : groundEnergy hP = 0 := by
    apply le_antisymm
    · have hle := groundEnergy_mul_norm_sq_le_re_inner hP ψ
      rw [hnorm, one_pow, mul_one, hPψ, inner_zero_right, map_zero] at hle
      exact hle
    · rw [groundEnergy_eq_sortedEigenvalue hP, ← eigenvalues_ascendingEigIndex hP]
      rcases heig01 (ascendingEigIndex ι ⟨0, Fintype.card_pos⟩) with h0 | h1 <;> linarith
  have hE1 : secondEigenvalue hP hcard = 1 := by
    rw [secondEigenvalue_eq_sortedEigenvalue hP hcard, ← eigenvalues_ascendingEigIndex hP]
    rcases heig01 (ascendingEigIndex ι ⟨1, by omega⟩) with h0 | h1
    · exfalso
      let j0 := ascendingEigIndex ι ⟨0, Fintype.card_pos⟩
      let j1 := ascendingEigIndex ι ⟨1, by omega⟩
      have hj01 : j0 ≠ j1 := by
        intro h
        have := (ascendingEigIndex ι).injective h
        have hv := congrArg Fin.val this
        simp at hv
      have hlam0 : hP.eigenvalues j0 = 0 := by
        rw [eigenvalues_ascendingEigIndex hP, ← groundEnergy_eq_sortedEigenvalue hP, hE0]
      have he0 : hP.eigenvectorBasis j0 = inner 𝕜 ψ (hP.eigenvectorBasis j0) • ψ := by
        have hlin : P.toEuclideanLin (hP.eigenvectorBasis j0) = 0 := by
          rw [hP.toEuclideanLin_eigenvectorBasis, hlam0, RCLike.ofReal_zero, zero_smul]
        rw [hP_lin] at hlin
        exact sub_eq_zero.mp hlin
      have he1 : hP.eigenvectorBasis j1 = inner 𝕜 ψ (hP.eigenvectorBasis j1) • ψ := by
        have hlam1 : hP.eigenvalues j1 = 0 := h0
        have hlin : P.toEuclideanLin (hP.eigenvectorBasis j1) = 0 := by
          rw [hP.toEuclideanLin_eigenvectorBasis, hlam1, RCLike.ofReal_zero, zero_smul]
        rw [hP_lin] at hlin
        exact sub_eq_zero.mp hlin
      have hc0 : ‖inner 𝕜 ψ (hP.eigenvectorBasis j0)‖ = 1 := by
        have hn := hP.eigenvectorBasis.orthonormal.1 j0
        rw [he0, norm_smul, hnorm, mul_one] at hn
        exact hn
      have hc1 : ‖inner 𝕜 ψ (hP.eigenvectorBasis j1)‖ = 1 := by
        have hn := hP.eigenvectorBasis.orthonormal.1 j1
        rw [he1, norm_smul, hnorm, mul_one] at hn
        exact hn
      have horth : inner 𝕜 (hP.eigenvectorBasis j0) (hP.eigenvectorBasis j1) = 0 :=
        hP.eigenvectorBasis.orthonormal.2 hj01
      rw [he0, he1, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at horth
      simp only [one_pow, map_one, mul_one] at horth
      have hnorm0 := congrArg norm horth
      rw [norm_mul, norm_zero, RCLike.norm_conj, hc0, hc1, mul_one] at hnorm0
      norm_num at hnorm0
    · exact h1
  refine ⟨hP, ⟨hP, hcard, hnorm, ?_, ?_⟩, hE0, hE1, hnormP⟩
  · rw [hPψ, hE0, RCLike.ofReal_zero, zero_smul]
  · rw [spectralGap_eq hP hcard, hE0, hE1]; norm_num

/-- **Unconditional non-degenerate real 2-qubit witness**:
Constructs a concrete 2-qubit real symmetric 2-local **non-stoquastic** Hamiltonian $H_2$ with
unique ground state $\psi_2 = \frac{1}{2}(|00\rangle + |01\rangle + |10\rangle - |11\rangle)$
having mixed signs and strictly positive support on all $4$ basis states, spectral gap $1$,
jointly satisfying ALL hypotheses of Lemma 2 (`lemma_fixed_node`), Lemma 3
(`lemma_generator_matrix`), Theorem 1 (`theorem_rapid_mixing`), Fact 1 (`fact_gillespie_output`),
Lemma 4 (`lemma_average_flips`), and Theorem 2 (`theorem_ground_state_sampling`,
$\epsilon = 1/2$). -/
theorem witness_real_two_qubit_sampling :
    ∃ (H : Matrix (BitString 2) (BitString 2) ℝ) (ψ : EuclideanSpace ℝ (BitString 2)),
      IsKLocalHamiltonian 2 H ∧
      IsUniqueGroundState H ψ ∧
      HasPositiveSupport ψ.ofLp ∧
      (0 < H ![false, false] ![true, true]) ∧
      (0 < ψ.ofLp ![false, false] ∧ ψ.ofLp ![true, true] < 0) := by
  let ψ : EuclideanSpace ℝ (BitString 2) :=
    WithLp.toLp 2 fun x : BitString 2 ↦ if x = ![true, true] then -(1 / 2 : ℝ) else 1 / 2
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h4 : ∑ x : BitString 2, ‖ψ.ofLp x‖ ^ 2 =
          ∑ x : BitString 2, (1 / 4 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [ψ]
        split_ifs <;> norm_num
      rw [h4, Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card (BitString 2) = 4 := by decide
      rw [hcard]; norm_num
    nlinarith [norm_nonneg ψ]
  have hcard : 2 ≤ Fintype.card (BitString 2) := by
    have : Fintype.card (BitString 2) = 4 := by decide
    omega
  obtain ⟨hP, hgs, _, _, hnormP⟩ := projector_compl_isUniqueGroundState hcard hnorm
  let H : Matrix (BitString 2) (BitString 2) ℝ := 1 - Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
  have hloc : IsKLocalHamiltonian 2 H := by
    rw [isKLocalHamiltonian_iff]
    refine ⟨1, fun _ ↦ H, fun _ ↦ ?_, by simp⟩
    rw [isKLocalTerm_iff]
    refine ⟨hP, hnormP, Finset.univ, by simp, ?_⟩
    rw [actsOnSubset_iff]
    refine ⟨?_, ?_⟩
    · rintro x y ⟨i, hi, _⟩; exact (hi (Finset.mem_univ i)).elim
    · intro x y x' y' hS _ _
      have hx : x = x' := funext fun i ↦ (hS i (Finset.mem_univ i)).1
      have hy : y = y' := funext fun i ↦ (hS i (Finset.mem_univ i)).2
      rw [hx, hy]
  have hpos : HasPositiveSupport ψ.ofLp := by
    rw [hasPositiveSupport_iff]
    intro x
    dsimp [ψ]
    split_ifs <;> norm_num
  have hnonstoq : 0 < H ![false, false] ![true, true] := by
    have hne : (![false, false] : BitString 2) ≠ ![true, true] := by decide
    simp only [H, Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, Matrix.vecMulVec_apply,
      star_trivial, ψ]
    norm_num
  have hsigns : 0 < ψ.ofLp ![false, false] ∧ ψ.ofLp ![true, true] < 0 := by
    have hne : (![false, false] : BitString 2) ≠ ![true, true] := by decide
    simp only [ψ, hne, ↓reduceIte]
    norm_num
  exact ⟨H, ψ, hloc, hgs, hpos, hnonstoq, hsigns⟩

/-- **Unconditional non-degenerate complex 2-qubit witness for Lemma 1**:
Constructs a concrete genuinely complex (non-real) 2-qubit 2-local Hamiltonian $H_{2,\mathbb{C}}$
with unique ground state $\psi_{2,\mathbb{C}} = \frac{1}{2}(|00\rangle + |01\rangle + |10\rangle +
i|11\rangle)$ satisfying ALL hypotheses of Lemma 1 (`lemma_reduction_to_real`) and
`exists_phase_realLift0_posSupport`. -/
theorem witness_complex_two_qubit_reduction :
    ∃ (H : Matrix (BitString 2) (BitString 2) ℂ) (ψ : Cslib.Quantum.Qubits 2),
      IsKLocalHamiltonian 2 H ∧
      IsUniqueGroundState H ψ ∧
      HasPositiveSupport ψ.ofLp ∧
      (H ![false, false] ![true, true]).im ≠ 0 := by
  let ψ : Cslib.Quantum.Qubits 2 :=
    WithLp.toLp 2 fun x : BitString 2 ↦ if x = ![true, true] then Complex.I / 2 else (1 / 2 : ℂ)
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h4 : ∑ x : BitString 2, ‖ψ.ofLp x‖ ^ 2 = ∑ x : BitString 2, (1 / 4 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [ψ]
        split_ifs <;> simp <;> norm_num
      rw [h4, Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card (BitString 2) = 4 := by decide
      rw [hcard]; norm_num
    nlinarith [norm_nonneg ψ]
  have hcard : 2 ≤ Fintype.card (BitString 2) := by
    have : Fintype.card (BitString 2) = 4 := by decide
    omega
  obtain ⟨hP, hgs, _, _, hnormP⟩ := projector_compl_isUniqueGroundState hcard hnorm
  let H : Matrix (BitString 2) (BitString 2) ℂ := 1 - Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
  have hloc : IsKLocalHamiltonian 2 H := by
    rw [isKLocalHamiltonian_iff]
    refine ⟨1, fun _ ↦ H, fun _ ↦ ?_, by simp⟩
    rw [isKLocalTerm_iff]
    refine ⟨hP, hnormP, Finset.univ, by simp, ?_⟩
    rw [actsOnSubset_iff]
    refine ⟨?_, ?_⟩
    · rintro x y ⟨i, hi, _⟩; exact (hi (Finset.mem_univ i)).elim
    · intro x y x' y' hS _ _
      have hx : x = x' := funext fun i ↦ (hS i (Finset.mem_univ i)).1
      have hy : y = y' := funext fun i ↦ (hS i (Finset.mem_univ i)).2
      rw [hx, hy]
  have hpos : HasPositiveSupport ψ.ofLp := by
    rw [hasPositiveSupport_iff]
    intro x
    dsimp [ψ]
    split_ifs
    · exact div_ne_zero Complex.I_ne_zero two_ne_zero
    · norm_num
  have hcomplex : (H ![false, false] ![true, true]).im ≠ 0 := by
    have hne : (![false, false] : BitString 2) ≠ ![true, true] := by decide
    simp only [H, Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, Matrix.vecMulVec_apply,
      Pi.star_apply, ψ, RCLike.star_def, map_div₀, Complex.conj_I, map_ofNat]
    norm_num
  exact ⟨H, ψ, hloc, hgs, hpos, hcomplex⟩

/-- **Unconditional non-degenerate 4-qubit entangled free-fermion witness for Fact 2**:
The normalized 4-qubit even-weight state
$|\phi_{\mathrm{ff}}\rangle = \frac{1}{2}(|0000\rangle + |1100\rangle + |0011\rangle +
|1111\rangle)$ satisfies `IsFreeFermionState` via `fact_free_fermion_four_qubit` (contrast with
`lemma_haldane_shastry_not_free_fermion` showing `haldaneShastryState 4 θ` is not free fermion). -/
theorem witness_four_qubit_free_fermion :
    ∃ φ : Cslib.Quantum.Qubits 4,
      IsFreeFermionState φ ∧
      φ.ofLp ![false, false, false, false] ≠ 0 ∧
      φ.ofLp ![true, true, true, true] ≠ 0 := by
  let S : Finset (BitString 4) :=
    {![false, false, false, false], ![true, true, false, false],
     ![false, false, true, true], ![true, true, true, true]}
  let φ : Cslib.Quantum.Qubits 4 :=
    WithLp.toLp 2 fun x : BitString 4 ↦ if x ∈ S then (1 / 2 : ℂ) else 0
  have hScard : S.card = 4 := by decide
  have hnorm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ x : BitString 4, ‖φ.ofLp x‖ ^ 2 = ∑ _x ∈ S, (1 / 4 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [φ, hx, ↓reduceIte]; norm_num
        · intro x _ hx; simp only [φ, hx, ↓reduceIte, norm_zero]; norm_num
      rw [hsum, Finset.sum_const, hScard]; norm_num
    nlinarith [norm_nonneg φ]
  have heven : ∀ x : BitString 4, hammingWeight x % 2 = 1 → φ.ofLp x = 0 := by
    intro x hx
    have hnot : x ∉ S := by
      intro hmem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (rw [hammingWeight_eq] at hx; revert hx; decide)
    simp [φ, hnot]
  have hquart : freeFermionQuartic4 φ = 0 := by
    rw [freeFermionQuartic4_eq]
    have h0000 : (![false, false, false, false] : BitString 4) ∈ S := by decide
    have h1111 : (![true, true, true, true] : BitString 4) ∈ S := by decide
    have h1100 : (![true, true, false, false] : BitString 4) ∈ S := by decide
    have h0011 : (![false, false, true, true] : BitString 4) ∈ S := by decide
    have h1010 : (![true, false, true, false] : BitString 4) ∉ S := by decide
    have h1001 : (![true, false, false, true] : BitString 4) ∉ S := by decide
    simp only [φ, h0000, h1111, h1100, h0011, h1010, h1001, ↓reduceIte]
    ring
  refine ⟨φ, (fact_free_fermion_four_qubit hnorm heven).mpr hquart, ?_, ?_⟩
  · have h0000 : (![false, false, false, false] : BitString 4) ∈ S := by decide
    simp only [φ, h0000, ↓reduceIte]; norm_num
  · have h1111 : (![true, true, true, true] : BitString 4) ∈ S := by decide
    simp only [φ, h1111, ↓reduceIte]; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2207_07044

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Order.Partition.Finpartition

/-!
# Multi-Time Thermal Correlation Functions, Ladder Shifts, and Loop Cumulants

This module formalizes the energy-eigenbasis setup, multi-time thermal correlation functions,
regularized Gibbs correlators with complex-time ladder shifts, and index-kernel partition
decompositions from Pappalardi, Foini, and Kurchan (*Eigenstate Thermalization Hypothesis and
Free Probability*, `arXiv:2204.11679v2`):

1. **Energy Eigenbasis & Heisenberg Evolution**: Bohr frequencies $\omega_{ij} = E_i - E_j$,
   average loop energies $E^+ = \frac{1}{q}\sum_{r=0}^{q-1} E_{i_r}$, the canonical partition
   function $Z(\beta) = \sum_i e^{-\beta E_i}$, and Heisenberg-picture time evolution
   $A(t)_{ij} = e^{i \omega_{ij} t} A_{ij}$.
2. **Multi-Time Thermal Correlators & Gibbs State Bridge**: The $q$-point thermal correlator
   $S_\beta^{(q)}(\vec{t}) = Z(\beta)^{-1} \mathrm{Tr}(e^{-\beta H} A(t_0)\cdots A(t_{q-1}))$,
   its identification with `Matrix.gibbsState` on the diagonal energy matrix, and its cyclic
   energy-eigenbasis sum expansion.
3. **Ladder Shift & Regularized Correlators**: The $q$-th ladder shift vector
   $\vec{\ell}_q = ((q-1)/q, \dots, 1/q)$, the exact telescoping identity
   $E_{i_0} = E^+ + \sum_{m=0}^{q-2} \ell_{q,m} \omega_{i_m, i_{m+1}}$, the symmetrically
   regularized correlator
   $\overline{S}_\beta^{(q)}(\vec{t}) = Z(\beta)^{-1} \mathrm{Tr}(\rho^{1/q} A(t_0)\cdots)$,
   and the analytic continuation identity
   $\overline{S}_\beta^{(q)}(\vec{t}) = S_\beta^{(q)}(\vec{t} - i \beta \vec{\ell}_q)$.
4. **Index-Kernel Partition Decomposition & Loop Cumulants**: Decomposition of
   $S_\beta^{(q)}(\vec{t})$ over `Finpartition (Finset.univ : Finset (Fin q))` via index-kernel
   equivalence classes, identification of the discrete partition `⊥` with injective-index ETH
   loop cumulants $k_q^{\mathrm{ETH}}(\vec{t})$, vanishing of adjacent-equality partitions for
   zero-diagonal observables, and local unitary phase-averaging invariance and cancellation.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open scoped BigOperators Finset

/-! ### 1. Energy Eigenbasis, Bohr Frequencies, and Heisenberg Evolution -/

/-- The Bohr transition frequency $\omega_{ij} = E_i - E_j$ between energy levels $i$ and $j$. -/
@[expose]
def omega {ι : Type*} (E : ι → ℝ) (i j : ι) : ℝ :=
  E i - E j

theorem omega_def {ι : Type*} (E : ι → ℝ) :
    omega E = fun i j => E i - E j :=
  rfl

@[simp]
theorem omega_apply {ι : Type*} (E : ι → ℝ) (i j : ι) :
    omega E i j = E i - E j :=
  rfl

theorem omega_self {ι : Type*} (E : ι → ℝ) (i : ι) :
    omega E i i = 0 :=
  sub_self (E i)

theorem omega_antisymm {ι : Type*} (E : ι → ℝ) (i j : ι) :
    omega E i j = -omega E j i :=
  (neg_sub (E j) (E i)).symm

theorem omega_add_cycle {ι : Type*} (E : ι → ℝ) (i j k : ι) :
    omega E i j + omega E j k = omega E i k :=
  sub_add_sub_cancel (E i) (E j) (E k)

theorem sum_omega_cycle {ι : Type*} {q : ℕ} [NeZero q] (E : ι → ℝ) (idx : Fin q → ι) :
    ∑ r : Fin q, omega E (idx r) (idx (r + 1)) = 0 := by
  simp only [omega_apply, Finset.sum_sub_distrib]
  have hshift : ∑ r : Fin q, E (idx (r + 1)) = ∑ r : Fin q, E (idx r) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin q)) (fun r => E (idx r))
  rw [hshift, sub_self]

/-- The average energy $E^+ = \frac{1}{q} \sum_{r=0}^{q-1} E_{i_r}$ of a $q$-tuple of levels. -/
@[expose]
noncomputable def avgEnergy {ι : Type*} {q : ℕ} (E : ι → ℝ) (idx : Fin q → ι) : ℝ :=
  (∑ r : Fin q, E (idx r)) / q

theorem avgEnergy_def {ι : Type*} {q : ℕ} (E : ι → ℝ) :
    avgEnergy (q := q) E = fun idx => (∑ r : Fin q, E (idx r)) / q :=
  rfl

@[simp]
theorem avgEnergy_apply {ι : Type*} {q : ℕ} (E : ι → ℝ) (idx : Fin q → ι) :
    avgEnergy E idx = (∑ r : Fin q, E (idx r)) / q :=
  rfl

theorem avgEnergy_two {ι : Type*} (E : ι → ℝ) (i j : ι) :
    avgEnergy E ![i, j] = (E i + E j) / 2 := by
  simp [avgEnergy, Fin.sum_univ_two]

/-- The canonical partition function $Z(\beta) = \sum_{i \in \iota} e^{-\beta E_i}$. -/
@[expose]
noncomputable def partitionFunction {ι : Type*} [Fintype ι] (E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i : ι, Real.exp (-β * E i)

theorem partitionFunction_def {ι : Type*} [Fintype ι] (E : ι → ℝ) :
    partitionFunction E = fun β => ∑ i : ι, Real.exp (-β * E i) :=
  rfl

@[simp]
theorem partitionFunction_apply {ι : Type*} [Fintype ι] (E : ι → ℝ) (β : ℝ) :
    partitionFunction E β = ∑ i : ι, Real.exp (-β * E i) :=
  rfl

theorem partitionFunction_pos {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    0 < partitionFunction E β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem partitionFunction_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    partitionFunction E β ≠ 0 :=
  (partitionFunction_pos E β).ne'

/-- Heisenberg time evolution $A(t)_{ij} = e^{i \omega_{ij} t} A_{ij}$ in the energy eigenbasis
($\hbar = 1$). -/
@[expose]
noncomputable def heisenbergEvolve {ι : Type*} (E : ι → ℝ) (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  fun i j => Complex.exp (Complex.I * ((omega E i j * t : ℝ) : ℂ)) * A i j

theorem heisenbergEvolve_def {ι : Type*} (E : ι → ℝ) (A : Matrix ι ι ℂ) :
    heisenbergEvolve E A = fun t i j =>
      Complex.exp (Complex.I * ((omega E i j * t : ℝ) : ℂ)) * A i j :=
  rfl

@[simp]
theorem heisenbergEvolve_apply {ι : Type*} (E : ι → ℝ) (A : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    heisenbergEvolve E A t i j =
      Complex.exp (Complex.I * ((omega E i j * t : ℝ) : ℂ)) * A i j :=
  rfl

@[simp]
theorem heisenbergEvolve_zero {ι : Type*} (E : ι → ℝ) (A : Matrix ι ι ℂ) :
    heisenbergEvolve E A 0 = A := by
  ext i j
  simp

theorem heisenbergEvolve_add {ι : Type*} (E : ι → ℝ) (A : Matrix ι ι ℂ) (s t : ℝ) :
    heisenbergEvolve E A (s + t) = heisenbergEvolve E (heisenbergEvolve E A t) s := by
  ext i j
  simp only [heisenbergEvolve_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem heisenbergEvolve_eq_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (t : ℝ) :
    heisenbergEvolve E A t =
      Matrix.diagonal (fun i => Complex.exp (Complex.I * ((E i * t : ℝ) : ℂ))) * A *
        Matrix.diagonal (fun j => Complex.exp (-Complex.I * ((E j * t : ℝ) : ℂ))) := by
  ext i j
  simp only [heisenbergEvolve_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hmul :
          Complex.exp (Complex.I * ((E i * t : ℝ) : ℂ)) * A i j *
            Complex.exp (-Complex.I * ((E j * t : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((E i * t : ℝ) : ℂ) +
            -Complex.I * ((E j * t : ℝ) : ℂ)) * A i j := by
        rw [Complex.exp_add]
        ring
      rw [hmul]
      congr 2
      simp only [omega_apply]
      push_cast
      ring
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-! ### 2. Multi-Time Thermal Correlation Functions and Gibbs State Bridge -/

/-- The diagonal Hamiltonian matrix $H = \mathrm{diag}(E_i)$ in its energy eigenbasis. -/
@[expose]
def hamiltonianMatrix {ι : Type*} [DecidableEq ι] (E : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (E i : ℂ))

theorem hamiltonianMatrix_def {ι : Type*} [DecidableEq ι] (E : ι → ℝ) :
    hamiltonianMatrix E = Matrix.diagonal (fun i => (E i : ℂ)) :=
  rfl

@[simp]
theorem hamiltonianMatrix_apply {ι : Type*} [DecidableEq ι] (E : ι → ℝ) (i j : ι) :
    hamiltonianMatrix E i j = if i = j then (E i : ℂ) else 0 := by
  simp [hamiltonianMatrix, Matrix.diagonal_apply]

theorem isHermitian_hamiltonianMatrix {ι : Type*} [DecidableEq ι] (E : ι → ℝ) :
    (hamiltonianMatrix E).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hamiltonianMatrix_apply, eq_comm]
  split_ifs with h
  · subst h
    simp
  · simp

/-- The $q$-point thermal correlation function
$S_\beta^{(q)}(\vec{t}) = \mathrm{Tr}(\rho A(t_0) \cdots A(t_{q-1}))$ where
$\rho = e^{-\beta H} / Z(\beta)$. -/
noncomputable def thermalCorrelator {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) *
    (List.ofFn (fun r : Fin q => heisenbergEvolve E A (t r))).prod).trace /
    (partitionFunction E β : ℂ)

theorem thermalCorrelator_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    thermalCorrelator (q := q) E A β = fun t =>
      (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) *
        (List.ofFn (fun r : Fin q => heisenbergEvolve E A (t r))).prod).trace /
        (partitionFunction E β : ℂ) := by
  rfl

@[simp]
theorem thermalCorrelator_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    thermalCorrelator E A β t =
      (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) *
        (List.ofFn (fun r : Fin q => heisenbergEvolve E A (t r))).prod).trace /
        (partitionFunction E β : ℂ) := by
  rfl

private lemma exp_neg_smul_hamiltonianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (β : ℝ) :
    NormedSpace.exp (-(β • hamiltonianMatrix E)) =
      Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) := by
  have hdiag : -(β • hamiltonianMatrix E) =
      Matrix.diagonal (fun i => ((-β * E i : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [hamiltonianMatrix_apply, Algebra.smul_def]
    · simp [hamiltonianMatrix_apply, hij]
  rw [hdiag, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private lemma trace_exp_neg_smul_hamiltonianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (β : ℝ) :
    (NormedSpace.exp (-(β • hamiltonianMatrix E))).trace = (partitionFunction E β : ℂ) := by
  rw [exp_neg_smul_hamiltonianMatrix]
  simp [Matrix.trace, partitionFunction]

theorem thermalCorrelator_eq_gibbsState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    thermalCorrelator E A β t =
      Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β
        (List.ofFn (fun r : Fin q => heisenbergEvolve E A (t r))).prod := by
  rw [Matrix.IsHermitian.gibbsState_apply, trace_exp_neg_smul_hamiltonianMatrix,
    exp_neg_smul_hamiltonianMatrix, thermalCorrelator_apply]

private lemma list_ofFn_prod_apply {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (q : ℕ) (M : Fin q → Matrix ι ι ℂ) (i j : ι),
      (List.ofFn M).prod i j =
        ∑ p : {p : Fin (q + 1) → ι // p 0 = i ∧ p (Fin.last q) = j},
          ∏ r : Fin q, M r (p.1 r.castSucc) (p.1 r.succ)
  | 0, M, i, j => by
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hunique : Unique {p : Fin 1 → ι // p 0 = i ∧ p (Fin.last 0) = i} :=
        { default := ⟨fun _ => i, rfl, rfl⟩
          uniq := fun ⟨p, hp0, _⟩ => by
            ext x
            rw [Fin.eq_zero x]
            exact hp0 }
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Fintype.sum_unique]
      simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
      have hempty : IsEmpty {p : Fin 1 → ι // p 0 = i ∧ p (Fin.last 0) = j} :=
        ⟨fun ⟨p, hp0, hplast⟩ => hij (hp0.symm.trans hplast)⟩
      rw [Fintype.sum_empty]
  | q + 1, M, i, j => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_ofFn_prod_apply q (fun r => M r.succ), Finset.mul_sum]
    let e : (Σ k : ι, {p : Fin (q + 1) → ι // p 0 = k ∧ p (Fin.last q) = j}) ≃
        {p : Fin (q + 2) → ι // p 0 = i ∧ p (Fin.last (q + 1)) = j} :=
      { toFun := fun ⟨k, p, hp0, hplast⟩ =>
          ⟨Fin.cons i p, by simp, by simpa using hplast⟩
        invFun := fun ⟨p, hp0, hplast⟩ =>
          ⟨p 1, ⟨Fin.tail p, rfl, by
            change p (Fin.last q).succ = j
            rw [Fin.succ_last]
            exact hplast⟩⟩
        left_inv := fun ⟨k, p, hp0, hplast⟩ => by
          ext
          · simp [hp0]
          · simp
        right_inv := fun ⟨p, hp0, hplast⟩ => by
          ext x
          refine Fin.cases ?_ ?_ x
          · simpa using hp0.symm
          · intro r
            simp [Fin.tail] }
    rw [← Fintype.sum_sigma
      (f := fun x : Σ k : ι, {p : Fin (q + 1) → ι // p 0 = k ∧ p (Fin.last q) = j} =>
        M 0 i x.1 * ∏ r : Fin q, M r.succ (x.2.1 r.castSucc) (x.2.1 r.succ))]
    refine Fintype.sum_equiv e _ _ (fun ⟨k, p, hp0, hplast⟩ => ?_)
    rw [Fin.prod_univ_succ]
    simp [e, hp0]

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} {b₁ : {b // P a₁ b}} {b₂ : {b // P a₂ b}}
    (ha : a₁ = a₂) (hb : b₁.1 = b₂.1) :
    (⟨a₁, b₁⟩ : Σ a, {b // P a b}) = ⟨a₂, b₂⟩ := by
  cases ha
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hb))

private lemma trace_diagonal_mul_list_ofFn_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (d : ι → ℂ) (M : Fin q → Matrix ι ι ℂ) :
    (Matrix.diagonal d * (List.ofFn M).prod).trace =
      ∑ idx : Fin q → ι, d (idx 0) * ∏ r : Fin q, M r (idx r) (idx (r + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hdiag : ∀ i : ι,
      (∑ j : ι, (if i = j then d i else 0) * (List.ofFn M).prod j i) =
        d i * (List.ofFn M).prod i i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      simp [Ne.symm hli]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, list_ofFn_prod_apply (k + 1) M, Finset.mul_sum]
  let e :
      (Σ i : ι, {p : Fin (k + 2) → ι // p 0 = i ∧ p (Fin.last (k + 1)) = i}) ≃
        (Fin (k + 1) → ι) :=
    { toFun := fun ⟨_, p, _, _⟩ r => p r.castSucc
      invFun := fun idx =>
        ⟨idx 0, ⟨Fin.snoc idx (idx 0), by simp, by simp⟩⟩
      left_inv := fun ⟨i, ⟨p, hp0, hplast⟩⟩ => by
        dsimp only
        refine sigma_subtype_ext
          (P := fun j (q : Fin (k + 2) → ι) => q 0 = j ∧ q (Fin.last (k + 1)) = j) ?_ ?_
        · rw [Fin.castSucc_zero, hp0]
        · ext x
          dsimp only
          refine Fin.lastCases ?_ ?_ x
          · rw [Fin.snoc_last, Fin.castSucc_zero, hp0, hplast]
          · intro r
            rw [Fin.snoc_castSucc]
      right_inv := fun idx => by
        ext r
        dsimp only
        rw [Fin.snoc_castSucc] }
  rw [← Fintype.sum_sigma
    (f := fun x : Σ i : ι,
        {p : Fin (k + 2) → ι // p 0 = i ∧ p (Fin.last (k + 1)) = i} =>
      d x.1 * ∏ r : Fin (k + 1), M r (x.2.1 r.castSucc) (x.2.1 r.succ))]
  refine Fintype.sum_equiv e _ _ (fun ⟨i, ⟨p, hp0, hplast⟩⟩ => ?_)
  have he0 : e ⟨i, ⟨p, hp0, hplast⟩⟩ 0 = i := by
    simpa [e] using hp0
  rw [he0]
  congr 1
  refine Finset.prod_congr rfl (fun r _ => ?_)
  have hsucc : e ⟨i, ⟨p, hp0, hplast⟩⟩ (r + 1) = p r.succ := by
    by_cases hlast : r.val + 1 = k + 1
    · have hr : r.succ = Fin.last (k + 1) := Fin.ext hlast
      have hr0 : r + 1 = 0 := by
        ext
        simp [Fin.val_add, hlast]
      simp [e, hr0, hr, hp0, hplast]
    · have hlt : r.val + 1 < k + 1 := lt_of_le_of_ne (Nat.succ_le_of_lt r.isLt) hlast
      have hk1 : 1 < k + 1 := by omega
      have hr1 : (r + 1).val = r.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hlt]
      have hcast : (r + 1).castSucc = r.succ := Fin.ext hr1
      simp [e, hcast]
  simp [e, hsucc]

theorem thermalCorrelator_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    thermalCorrelator E A β t =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι, (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ r : Fin q,
            Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
              A (idx r) (idx (r + 1)) := by
  rw [thermalCorrelator_apply, trace_diagonal_mul_list_ofFn_prod, div_eq_inv_mul, one_div]
  rfl

/-- The multi-operator $q$-point thermal correlation function
$\mathrm{Tr}(\rho A_0(t_0) \cdots A_{q-1}(t_{q-1}))$ where $\rho = e^{-\beta H} / Z(\beta)$. -/
noncomputable def multiThermalCorrelator {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Fin q → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) *
    (List.ofFn (fun r : Fin q => heisenbergEvolve E (A r) (t r))).prod).trace /
    (partitionFunction E β : ℂ)

theorem multiThermalCorrelator_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Fin q → Matrix ι ι ℂ) (β : ℝ) :
    multiThermalCorrelator (q := q) E A β = fun t =>
      (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) *
        (List.ofFn (fun r : Fin q => heisenbergEvolve E (A r) (t r))).prod).trace /
        (partitionFunction E β : ℂ) := by
  rfl

@[simp]
theorem multiThermalCorrelator_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Fin q → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    multiThermalCorrelator E A β t =
      (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) *
        (List.ofFn (fun r : Fin q => heisenbergEvolve E (A r) (t r))).prod).trace /
        (partitionFunction E β : ℂ) := by
  rfl

theorem multiThermalCorrelator_const {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    multiThermalCorrelator E (fun _ => A) β t = thermalCorrelator E A β t := by
  rw [multiThermalCorrelator_apply, thermalCorrelator_apply]

theorem multiThermalCorrelator_eq_gibbsState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ℕ} (E : ι → ℝ) (A : Fin q → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    multiThermalCorrelator E A β t =
      Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β
        (List.ofFn (fun r : Fin q => heisenbergEvolve E (A r) (t r))).prod := by
  rw [Matrix.IsHermitian.gibbsState_apply, trace_exp_neg_smul_hamiltonianMatrix,
    exp_neg_smul_hamiltonianMatrix, multiThermalCorrelator_apply]

theorem multiThermalCorrelator_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Fin q → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    multiThermalCorrelator E A β t =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι, (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ r : Fin q,
            Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
              A r (idx r) (idx (r + 1)) := by
  rw [multiThermalCorrelator_apply, trace_diagonal_mul_list_ofFn_prod, div_eq_inv_mul, one_div]
  rfl

/-! ### 3. Ladder Shift and Regularized Thermal Correlators -/

/-- The $q$-th ladder shift vector $\vec{\ell}_q = ((q-1)/q, (q-2)/q, \dots, 1/q)$. -/
@[expose]
noncomputable def ladderShift (q : ℕ) (m : Fin (q - 1)) : ℝ :=
  ((q - 1 - m.val : ℕ) : ℝ) / (q : ℝ)

theorem ladderShift_def (q : ℕ) :
    ladderShift q = fun m : Fin (q - 1) => ((q - 1 - m.val : ℕ) : ℝ) / (q : ℝ) :=
  rfl

@[simp]
theorem ladderShift_apply (q : ℕ) (m : Fin (q - 1)) :
    ladderShift q m = ((q - 1 - m.val : ℕ) : ℝ) / (q : ℝ) :=
  rfl

theorem ladderShift_eq_sub (q : ℕ) (m : Fin (q - 1)) :
    ladderShift q m = ((q : ℝ) - 1 - (m.val : ℝ)) / (q : ℝ) := by
  have hm : m.val < q - 1 := m.isLt
  have h1 : 1 ≤ q := by omega
  have hmle : m.val ≤ q - 1 := hm.le
  rw [ladderShift_apply, Nat.cast_sub hmle, Nat.cast_sub h1]
  push_cast
  rfl

private lemma nat_telescoping_energy :
    ∀ (k : ℕ) (f : ℕ → ℝ),
      (∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * (f m - f (m + 1))) =
        (k : ℝ) * f 0 - ∑ m ∈ Finset.range k, f (m + 1)
  | 0, _ => by simp
  | k + 1, f => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hcoeff : ∀ m ∈ Finset.range k,
        (((k + 1 - (m + 1) : ℕ) : ℝ) * (f (m + 1) - f (m + 1 + 1))) =
          ((k - m : ℕ) : ℝ) * (f (m + 1) - f (m + 1 + 1)) := by
      intro m _
      simp [Nat.succ_sub_succ]
    rw [Finset.sum_congr rfl hcoeff, nat_telescoping_energy k (fun m => f (m + 1))]
    push_cast
    ring

/-- Exact energy decomposition $E_{i_0} = E^+ + \vec{\ell}_q \cdot \vec{\omega}$ for $q \ge 1$. -/
theorem energy_zero_eq_avg_add_ladderShift {q : ℕ} [NeZero q] (e : Fin q → ℝ) :
    e 0 = (∑ r : Fin q, e r) / q +
      ∑ m : Fin (q - 1), ladderShift q m *
        (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let f : ℕ → ℝ := fun n => if h : n < q then e ⟨n, h⟩ else 0
  have hsum_q : (∑ r : Fin q, e r) = f 0 + ∑ m ∈ Finset.range (q - 1), f (m + 1) := by
    have hfin : (∑ r : Fin q, f r.val) = f 0 + ∑ m ∈ Finset.range (q - 1), f (m + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
      rw [Fin.sum_univ_succ, Nat.succ_sub_one, ← Fin.sum_univ_eq_sum_range (fun m => f (m + 1))]
      simp
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hfin
    simp [f, r.isLt]
  have hsum_ladder :
      (∑ m : Fin (q - 1), ladderShift q m *
        (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) =
      (∑ m ∈ Finset.range (q - 1),
        (((q - 1) - m : ℕ) : ℝ) * (f m - f (m + 1))) / (q : ℝ) := by
    rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm1 : m.val < q := Nat.lt_of_lt_pred m.isLt
    have hm2 : m.val + 1 < q := Nat.add_lt_of_lt_sub m.isLt
    have hf1 : f m.val = e ⟨m.val, hm1⟩ := by simp [f, hm1]
    have hf2 : f (m.val + 1) = e ⟨m.val + 1, hm2⟩ := by simp [f, hm2]
    rw [hf1, hf2, ladderShift_apply]
    ring
  rw [hsum_ladder, nat_telescoping_energy (q - 1) f, hsum_q]
  have hf0 : f 0 = e 0 := by simp [f, hq_pos]
  rw [hf0]
  have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq_pos, Nat.cast_one]
  rw [hq_sub]
  field_simp [hq_ne]
  ring

theorem energy_idx_zero_eq_avgEnergy_add_ladderShift {ι : Type*} {q : ℕ} [NeZero q]
    (E : ι → ℝ) (idx : Fin q → ι) :
    E (idx 0) = avgEnergy E idx +
      ∑ m : Fin (q - 1), ladderShift q m *
        omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
          (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) :=
  energy_zero_eq_avg_add_ladderShift (fun r => E (idx r))

/-- The symmetrically regularized thermal correlation function
$\overline{S}_\beta^{(q)}(\vec{t}) =
\mathrm{Tr}(\rho^{1/q} A(t_0) \rho^{1/q} A(t_1) \cdots \rho^{1/q} A(t_{q-1}))$. -/
noncomputable def regularizedCorrelator {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (List.ofFn (fun r : Fin q =>
    Matrix.diagonal (fun i => (Real.exp (-(β / q) * E i) : ℂ)) *
      heisenbergEvolve E A (t r))).prod.trace / (partitionFunction E β : ℂ)

theorem regularizedCorrelator_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    regularizedCorrelator (q := q) E A β = fun t =>
      (List.ofFn (fun r : Fin q =>
        Matrix.diagonal (fun i => (Real.exp (-(β / q) * E i) : ℂ)) *
          heisenbergEvolve E A (t r))).prod.trace / (partitionFunction E β : ℂ) := by
  rfl

@[simp]
theorem regularizedCorrelator_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    regularizedCorrelator E A β t =
      (List.ofFn (fun r : Fin q =>
        Matrix.diagonal (fun i => (Real.exp (-(β / q) * E i) : ℂ)) *
          heisenbergEvolve E A (t r))).prod.trace / (partitionFunction E β : ℂ) := by
  rfl

private lemma trace_list_ofFn_diagonal_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (d : ι → ℂ) (M : Fin q → Matrix ι ι ℂ) :
    (List.ofFn (fun r : Fin q => Matrix.diagonal d * M r)).prod.trace =
      ∑ idx : Fin q → ι,
        (∏ r : Fin q, d (idx r)) * ∏ r : Fin q, M r (idx r) (idx (r + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have h1 : (List.ofFn (fun r : Fin (k + 1) => Matrix.diagonal d * M r)).prod.trace =
      (Matrix.diagonal d *
        (M 0 * (List.ofFn (fun r : Fin k => Matrix.diagonal d * M r.succ)).prod)).trace := by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc]
  rw [h1]
  let N : Fin (k + 1) → Matrix ι ι ℂ := fun r =>
    if r.val = 0 then M 0 else Matrix.diagonal d * M r
  have hN : M 0 * (List.ofFn (fun r : Fin k => Matrix.diagonal d * M r.succ)).prod =
      (List.ofFn N).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    simp [N]
  rw [hN, trace_diagonal_mul_list_ofFn_prod]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := fun r => d (idx r))]
  simp only [Fin.val_zero, ↓reduceIte, Matrix.mul_apply, Matrix.diagonal_apply, N,
    Fin.val_succ, Nat.succ_ne_zero]
  have htail :
      (∏ x : Fin k,
        (∑ l : ι, (if idx x.succ = l then d (idx x.succ) else 0) *
          M x.succ l (idx (x.succ + 1)))) =
      (∏ x : Fin k, d (idx x.succ)) * ∏ x : Fin k, M x.succ (idx x.succ) (idx (x.succ + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (idx x.succ)]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [htail, Fin.prod_univ_succ (f := fun r => M r (idx r) (idx (r + 1)))]
  ring

theorem regularizedCorrelator_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    regularizedCorrelator E A β t =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι,
          (Real.exp (-β * avgEnergy E idx) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) := by
  rw [regularizedCorrelator_apply, trace_list_ofFn_diagonal_mul_prod, div_eq_inv_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  simp only [avgEnergy_apply, ← Finset.mul_sum]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp [hq]

/-- Analytic continuation of $S_\beta^{(q)}$ to complex time arguments $z \in \mathbb{C}^q$. -/
noncomputable def complexTimeThermalCorrelator {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (z : Fin q → ℂ) : ℂ :=
  (1 / (partitionFunction E β : ℂ)) *
    ∑ idx : Fin q → ι, (Real.exp (-β * E (idx 0)) : ℂ) *
      ∏ r : Fin q,
        Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) * z r) *
          A (idx r) (idx (r + 1))

theorem complexTimeThermalCorrelator_def {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    complexTimeThermalCorrelator (q := q) E A β = fun z =>
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι, (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ r : Fin q,
            Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) * z r) *
              A (idx r) (idx (r + 1)) := by
  rfl

@[simp]
theorem complexTimeThermalCorrelator_apply {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (z : Fin q → ℂ) :
    complexTimeThermalCorrelator E A β z =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι, (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ r : Fin q,
            Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) * z r) *
              A (idx r) (idx (r + 1)) := by
  rfl

theorem complexTimeThermalCorrelator_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    complexTimeThermalCorrelator E A β (fun r => (t r : ℂ)) = thermalCorrelator E A β t := by
  rw [complexTimeThermalCorrelator_apply, thermalCorrelator_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 2
  push_cast
  ring

/-- The complex-time ladder shift $(t_0 - i\beta\ell_{q,0}, \dots, t_{q-2} - i\beta\ell_{q,q-2},
t_{q-1})$. -/
@[expose]
noncomputable def ladderComplexShift (q : ℕ) (β : ℝ) (t : Fin q → ℝ) (r : Fin q) : ℂ :=
  if h : r.val < q - 1 then
    (t r : ℂ) - Complex.I * (β : ℂ) * (ladderShift q ⟨r.val, h⟩ : ℂ)
  else
    (t r : ℂ)

theorem ladderComplexShift_def (q : ℕ) (β : ℝ) (t : Fin q → ℝ) :
    ladderComplexShift q β t = fun r : Fin q =>
      if h : r.val < q - 1 then
        (t r : ℂ) - Complex.I * (β : ℂ) * (ladderShift q ⟨r.val, h⟩ : ℂ)
      else
        (t r : ℂ) :=
  rfl

@[simp]
theorem ladderComplexShift_apply (q : ℕ) (β : ℝ) (t : Fin q → ℝ) (r : Fin q) :
    ladderComplexShift q β t r =
      if h : r.val < q - 1 then
        (t r : ℂ) - Complex.I * (β : ℂ) * (ladderShift q ⟨r.val, h⟩ : ℂ)
      else
        (t r : ℂ) :=
  rfl

private lemma complexShift_summand_eq {ι : Type*} {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) (idx : Fin q → ι) :
    (Real.exp (-β * avgEnergy E idx) : ℂ) *
      ∏ r : Fin q,
        Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
          A (idx r) (idx (r + 1)) =
    (Real.exp (-β * E (idx 0)) : ℂ) *
      ∏ r : Fin q,
        Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) *
          ladderComplexShift q β t r) * A (idx r) (idx (r + 1)) := by
  have hshift_prod :
      (∏ r : Fin q,
        Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) *
          ladderComplexShift q β t r) * A (idx r) (idx (r + 1))) =
      ((Real.exp (β * ∑ m : Fin (q - 1), ladderShift q m *
        omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
          (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) : ℝ) : ℂ) *
        ∏ r : Fin q,
          Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
            A (idx r) (idx (r + 1)) := by
    have hterm : ∀ r : Fin q,
        Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) *
          ladderComplexShift q β t r) * A (idx r) (idx (r + 1)) =
        Complex.exp (if h : r.val < q - 1 then
          ((β * (ladderShift q ⟨r.val, h⟩ * omega E (idx r) (idx (r + 1))) : ℝ) : ℂ) else 0) *
          (Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
            A (idx r) (idx (r + 1))) := by
      intro r
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [ladderComplexShift_apply]
      split_ifs with h
      · push_cast
        have hI : Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) *
            ((t r : ℂ) - Complex.I * (β : ℂ) * (ladderShift q ⟨r.val, h⟩ : ℂ)) =
            Complex.I * ((omega E (idx r) (idx (r + 1)) : ℂ) * (t r : ℂ)) -
              (Complex.I * Complex.I) * ((β : ℂ) *
                ((ladderShift q ⟨r.val, h⟩ : ℂ) * (omega E (idx r) (idx (r + 1)) : ℂ))) := by
          ring
        rw [hI, Complex.I_mul_I]
        ring
      · push_cast
        ring
    simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_exp]
    congr 2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last k).val < k + 1 - 1 := by simp
    have hdlast :
        (if h : (Fin.last k).val < k + 1 - 1 then
          ((β * (ladderShift (k + 1) ⟨(Fin.last k).val, h⟩ *
            omega E (idx (Fin.last k)) (idx (Fin.last k + 1))) : ℝ) : ℂ) else 0) = 0 :=
      dite_eq_right_iff.mpr (fun h => absurd h hlast)
    rw [hdlast, add_zero, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm_lt : m.castSucc.val < k + 1 - 1 := m.isLt
    have hdm :
        (if h : m.castSucc.val < k + 1 - 1 then
          ((β * (ladderShift (k + 1) ⟨m.castSucc.val, h⟩ *
            omega E (idx m.castSucc) (idx (m.castSucc + 1))) : ℝ) : ℂ) else 0) =
        ((β * (ladderShift (k + 1) ⟨m.val, m.isLt⟩ *
          omega E (idx m.castSucc) (idx (m.castSucc + 1))) : ℝ) : ℂ) := by
      split_ifs
      rfl
    rw [hdm, Complex.ofReal_mul, Complex.ofReal_mul]
    have hsucc : m.castSucc + 1 = m.succ := by
      have hm1 : m.val + 1 < k + 1 := Nat.succ_lt_succ m.isLt
      have hk1 : 1 < k + 1 := by omega
      ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk1, Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt hm1
    have hm_eq : (⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ : Fin (k + 1)) = m.castSucc := rfl
    have hm1_eq : (⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ : Fin (k + 1)) = m.succ := rfl
    have hm_fin : (⟨m.val, m.isLt⟩ : Fin (k + 1 - 1)) = m := rfl
    rw [hsucc, hm_eq, hm1_eq, hm_fin]
    push_cast
    rfl
  rw [hshift_prod, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [energy_idx_zero_eq_avgEnergy_add_ladderShift E idx]
  have hreal :
      -β * (avgEnergy E idx +
        ∑ m : Fin (q - 1), ladderShift q m *
          omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
            (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) +
      β * ∑ m : Fin (q - 1), ladderShift q m *
        omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
          (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) =
      -β * avgEnergy E idx := by
    ring
  rw [hreal]

theorem regularizedCorrelator_eq_complex_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    regularizedCorrelator E A β t =
      complexTimeThermalCorrelator E A β (ladderComplexShift q β t) := by
  rw [regularizedCorrelator_eq_sum, complexTimeThermalCorrelator_apply]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact complexShift_summand_eq E A β t idx

/-! ### 4. Index-Kernel Partition Decomposition, Loop Cumulants, and Phase Averaging -/

/-- The set partition of $\{0, \dots, q-1\}$ induced by equality of indices in `idx : Fin q → ι`. -/
@[expose]
def kernelPartition {ι : Type*} [DecidableEq ι] {q : ℕ} (idx : Fin q → ι) :
    Finpartition (Finset.univ : Finset (Fin q)) :=
  Finpartition.ofSetoid (Setoid.ker idx)

theorem kernelPartition_def {ι : Type*} [DecidableEq ι] {q : ℕ} :
    kernelPartition (ι := ι) (q := q) = fun idx => Finpartition.ofSetoid (Setoid.ker idx) :=
  rfl

@[simp]
theorem kernelPartition_apply {ι : Type*} [DecidableEq ι] {q : ℕ} (idx : Fin q → ι) :
    kernelPartition idx = Finpartition.ofSetoid (Setoid.ker idx) :=
  rfl

theorem mem_part_kernelPartition_iff {ι : Type*} [DecidableEq ι] {q : ℕ}
    (idx : Fin q → ι) (a b : Fin q) :
    b ∈ (kernelPartition idx).part a ↔ idx a = idx b :=
  Finpartition.mem_part_ofSetoid_iff_rel

theorem kernelPartition_eq_bot_iff_injective {ι : Type*} [DecidableEq ι] {q : ℕ}
    (idx : Fin q → ι) :
    kernelPartition idx = ⊥ ↔ Function.Injective idx := by
  rw [Finpartition.eq_bot_iff_forall_card_eq_one]
  constructor
  · intro h a b hab
    have hmem_a : a ∈ (kernelPartition idx).part a :=
      (mem_part_kernelPartition_iff idx a a).mpr rfl
    have hmem_b : b ∈ (kernelPartition idx).part a :=
      (mem_part_kernelPartition_iff idx a b).mpr hab
    have hpart_mem : (kernelPartition idx).part a ∈ (kernelPartition idx).parts :=
      (Finpartition.part_mem (kernelPartition idx)).mpr (Finset.mem_univ a)
    have hcard : #((kernelPartition idx).part a) = 1 := h _ hpart_mem
    rw [Finset.card_eq_one] at hcard
    obtain ⟨c, hc⟩ := hcard
    rw [hc, Finset.mem_singleton] at hmem_a hmem_b
    exact hmem_a.trans hmem_b.symm
  · intro hinj B hB
    set a := (Finpartition.nonempty_of_mem_parts _ hB).choose
    have haB : a ∈ B := (Finpartition.nonempty_of_mem_parts _ hB).choose_spec
    have hB_eq : (kernelPartition idx).part a = B :=
      (kernelPartition idx).part_eq_of_mem hB haB
    have hpart : (kernelPartition idx).part a = {a} := by
      ext b
      rw [mem_part_kernelPartition_iff, Finset.mem_singleton]
      exact ⟨fun hab => hinj hab.symm, fun hba => hba ▸ rfl⟩
    rw [← hB_eq, hpart, Finset.card_singleton]

/-- The ETH loop cumulant $k_q^{\mathrm{ETH}}(\vec{t})$, summing over $q$-tuples of pairwise
distinct energy eigenstates. -/
noncomputable def ethLoopCumulant {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (1 / (partitionFunction E β : ℂ)) *
    ∑ idx : Fin q → ι with Function.Injective idx,
      (Real.exp (-β * E (idx 0)) : ℂ) *
        ∏ r : Fin q,
          Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
            A (idx r) (idx (r + 1))

theorem ethLoopCumulant_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    ethLoopCumulant (q := q) E A β = fun t =>
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) := by
  rfl

@[simp]
theorem ethLoopCumulant_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    ethLoopCumulant E A β t =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) := by
  rfl

/-- The regularized ETH loop cumulant $\bar{k}_q(\vec{t})$ with symmetric Boltzmann weight
$e^{-(\beta/q)(E_{i_0} + \cdots + E_{i_{q-1}})}$. -/
noncomputable def regLoopCumulant {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) : ℂ :=
  (1 / (partitionFunction E β : ℂ)) *
    ∑ idx : Fin q → ι with Function.Injective idx,
      (Real.exp (-β * avgEnergy E idx) : ℂ) *
        ∏ r : Fin q,
          Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
            A (idx r) (idx (r + 1))

theorem regLoopCumulant_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    regLoopCumulant (q := q) E A β = fun t =>
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * avgEnergy E idx) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) := by
  rfl

@[simp]
theorem regLoopCumulant_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    regLoopCumulant E A β t =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * avgEnergy E idx) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) := by
  rfl

/-- Analytic continuation of $k_q^{\mathrm{ETH}}$ to complex time arguments $z \in \mathbb{C}^q$. -/
noncomputable def complexTimeEthLoopCumulant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (z : Fin q → ℂ) : ℂ :=
  (1 / (partitionFunction E β : ℂ)) *
    ∑ idx : Fin q → ι with Function.Injective idx,
      (Real.exp (-β * E (idx 0)) : ℂ) *
        ∏ r : Fin q,
          Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) * z r) *
            A (idx r) (idx (r + 1))

theorem complexTimeEthLoopCumulant_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    complexTimeEthLoopCumulant (q := q) E A β = fun z =>
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) * z r) *
                A (idx r) (idx (r + 1)) := by
  rfl

@[simp]
theorem complexTimeEthLoopCumulant_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (z : Fin q → ℂ) :
    complexTimeEthLoopCumulant E A β z =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin q,
              Complex.exp (Complex.I * (omega E (idx r) (idx (r + 1)) : ℂ) * z r) *
                A (idx r) (idx (r + 1)) := by
  rfl

theorem complexTimeEthLoopCumulant_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    complexTimeEthLoopCumulant E A β (fun r => (t r : ℂ)) = ethLoopCumulant E A β t := by
  rw [complexTimeEthLoopCumulant_apply, ethLoopCumulant_apply]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 2
  push_cast
  ring

theorem regLoopCumulant_eq_complex_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    regLoopCumulant E A β t =
      complexTimeEthLoopCumulant E A β (ladderComplexShift q β t) := by
  rw [regLoopCumulant_apply, complexTimeEthLoopCumulant_apply]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact complexShift_summand_eq E A β t idx

/-- Partition decomposition of $S_\beta^{(q)}(\vec{t})$ over index-kernel partitions
$P \in \mathrm{Finpartition}(\{0, \dots, q-1\})$. -/
theorem thermalCorrelator_eq_sum_finpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    thermalCorrelator E A β t =
      ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
        (1 / (partitionFunction E β : ℂ)) *
          ∑ idx : Fin q → ι with kernelPartition idx = P,
            (Real.exp (-β * E (idx 0)) : ℂ) *
              ∏ r : Fin q,
                Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                  A (idx r) (idx (r + 1)) := by
  rw [thermalCorrelator_eq_sum,
    ← Finset.sum_fiberwise (Finset.univ : Finset (Fin q → ι)) kernelPartition,
    Finset.mul_sum]

theorem bot_finpartition_term_eq_ethLoopCumulant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    ((1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin q → ι with kernelPartition idx = ⊥,
        (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ r : Fin q,
            Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
              A (idx r) (idx (r + 1))) =
      ethLoopCumulant E A β t := by
  rw [ethLoopCumulant_apply]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact kernelPartition_eq_bot_iff_injective idx

theorem partition_term_eq_zero_of_adj_same_part {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (E : ι → ℝ) {A : Matrix ι ι ℂ} (hdiag : ∀ i : ι, A i i = 0)
    (β : ℝ) (t : Fin q → ℝ) {P : Finpartition (Finset.univ : Finset (Fin q))}
    {B : Finset (Fin q)} (hB : B ∈ P.parts) {r : Fin q} (hr : r ∈ B) (hr1 : r + 1 ∈ B) :
    ((1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin q → ι with kernelPartition idx = P,
        (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ s : Fin q,
            Complex.exp (Complex.I * ((omega E (idx s) (idx (s + 1)) * t s : ℝ) : ℂ)) *
              A (idx s) (idx (s + 1))) = 0 := by
  suffices hzero : ∀ idx ∈ Finset.univ.filter (fun idx : Fin q → ι => kernelPartition idx = P),
      (Real.exp (-β * E (idx 0)) : ℂ) *
        ∏ s : Fin q,
          Complex.exp (Complex.I * ((omega E (idx s) (idx (s + 1)) * t s : ℝ) : ℂ)) *
            A (idx s) (idx (s + 1)) = 0 by
    rw [Finset.sum_eq_zero hzero, mul_zero]
  intro idx hidx
  rw [Finset.mem_filter] at hidx
  have hB' : B ∈ (kernelPartition idx).parts := hidx.2.symm ▸ hB
  have hpart : (kernelPartition idx).part r = B :=
    (kernelPartition idx).part_eq_of_mem hB' hr
  have heq : idx r = idx (r + 1) :=
    (mem_part_kernelPartition_iff idx r (r + 1)).mp (hpart ▸ hr1)
  have hprod : (∏ s : Fin q,
      Complex.exp (Complex.I * ((omega E (idx s) (idx (s + 1)) * t s : ℝ) : ℂ)) *
        A (idx s) (idx (s + 1))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) (by simp [heq, hdiag])
  rw [hprod, mul_zero]

/-- The $q = 4$ partition $\{\{0, 2\}, \{1\}, \{3\}\}$ ($i_0 = i_2$). -/
def fin4Pair02 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1}, {3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The $q = 4$ partition $\{\{1, 3\}, \{0\}, \{2\}\}$ ($i_1 = i_3$). -/
def fin4Pair13 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{1, 3}, {0}, {2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The $q = 4$ crossing partition $\{\{0, 2\}, \{1, 3\}\}$ ($i_0 = i_2$, $i_1 = i_3$). -/
def fin4Cross0213 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1, 3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp]
theorem fin4Pair02_parts : fin4Pair02.parts = {{0, 2}, {1}, {3}} := by
  rfl

@[simp]
theorem fin4Pair13_parts : fin4Pair13.parts = {{1, 3}, {0}, {2}} := by
  rfl

@[simp]
theorem fin4Cross0213_parts : fin4Cross0213.parts = {{0, 2}, {1, 3}} := by
  rfl

private lemma fin4_forall_iff (p : Fin 4 → Prop) :
    (∀ a : Fin 4, p a) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ ⟨a, ha⟩
    rcases a with _ | _ | _ | _ | _
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · omega

/-- Any `Finpartition` of `Fin 4` either contains a cyclic-adjacent pair `{r, r + 1}` in a single
part or is one of the 4 surviving partitions `⊥`, `fin4Pair02`, `fin4Pair13`, `fin4Cross0213`. -/
theorem fin4_finpartition_adj_or_mem_surviving
    (P : Finpartition (Finset.univ : Finset (Fin 4))) :
    (∃ B ∈ P.parts, ∃ r : Fin 4, r ∈ B ∧ r + 1 ∈ B) ∨
      P ∈ ({⊥, fin4Pair02, fin4Pair13, fin4Cross0213} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))) := by
  classical
  by_cases hadj : ∃ B ∈ P.parts, ∃ r : Fin 4, r ∈ B ∧ r + 1 ∈ B
  · exact Or.inl hadj
  · right
    have hnot : ∀ a r : Fin 4, r ∈ P.part a → r + 1 ∉ P.part a := fun a r hr hr1 =>
      hadj ⟨P.part a, (Finpartition.part_mem P).mpr (Finset.mem_univ a), r, hr, hr1⟩
    have h00 : (0 : Fin 4) ∈ P.part 0 := P.mem_part_self.mpr (Finset.mem_univ 0)
    have h11 : (1 : Fin 4) ∈ P.part 1 := P.mem_part_self.mpr (Finset.mem_univ 1)
    have h22 : (2 : Fin 4) ∈ P.part 2 := P.mem_part_self.mpr (Finset.mem_univ 2)
    have h33 : (3 : Fin 4) ∈ P.part 3 := P.mem_part_self.mpr (Finset.mem_univ 3)
    have h01 : (1 : Fin 4) ∉ P.part 0 := hnot 0 0 h00
    have h03 : (3 : Fin 4) ∉ P.part 0 := fun h => hnot 0 3 h h00
    have h12 : (2 : Fin 4) ∉ P.part 1 := hnot 1 1 h11
    have h10 : (0 : Fin 4) ∉ P.part 1 := fun h => hnot 1 0 h h11
    have h23 : (3 : Fin 4) ∉ P.part 2 := hnot 2 2 h22
    have h21 : (1 : Fin 4) ∉ P.part 2 := fun h => hnot 2 1 h h22
    have h30 : (0 : Fin 4) ∉ P.part 3 := hnot 3 3 h33
    have h32 : (2 : Fin 4) ∉ P.part 3 := fun h => hnot 3 2 h h33
    have hp0 : ∀ b : Fin 4, b ∈ P.part 0 ↔ b = 0 ∨ (b = 2 ∧ (2 : Fin 4) ∈ P.part 0) := by
      intro b
      rcases b with ⟨_ | _ | _ | _ | _, hb⟩
      · simp [h00]
      · simp [h01]
      · simp
      · simp [h03]
      · omega
    have hp1 : ∀ b : Fin 4, b ∈ P.part 1 ↔ b = 1 ∨ (b = 3 ∧ (3 : Fin 4) ∈ P.part 1) := by
      intro b
      rcases b with ⟨_ | _ | _ | _ | _, hb⟩
      · simp [h10]
      · simp [h11]
      · simp [h12]
      · simp
      · omega
    have hp2 : ∀ b : Fin 4, b ∈ P.part 2 ↔ b = 2 ∨ (b = 0 ∧ (2 : Fin 4) ∈ P.part 0) := by
      intro b
      rcases b with ⟨_ | _ | _ | _ | _, hb⟩
      · simp [Finpartition.mem_part_comm]
      · simp [h21]
      · simp [h22]
      · simp [h23]
      · omega
    have hp3 : ∀ b : Fin 4, b ∈ P.part 3 ↔ b = 3 ∨ (b = 1 ∧ (3 : Fin 4) ∈ P.part 1) := by
      intro b
      rcases b with ⟨_ | _ | _ | _ | _, hb⟩
      · simp [h30]
      · simp [Finpartition.mem_part_comm]
      · simp [h32]
      · simp [h33]
      · omega
    have hpart_ext : ∀ Q : Finpartition (Finset.univ : Finset (Fin 4)),
        (∀ a : Fin 4, P.part a = Q.part a) → P = Q := fun Q hQ =>
      Finpartition.ext_of_part (fun a _ => hQ a)
    by_cases h02 : (2 : Fin 4) ∈ P.part 0 <;> by_cases h13 : (3 : Fin 4) ∈ P.part 1
    · have hEq : P = fin4Cross0213 := by
        refine hpart_ext _ ((fin4_forall_iff _).mpr ⟨?_, ?_, ?_, ?_⟩)
        · ext b; rw [hp0, fin4Cross0213.part_eq_of_mem (t := {0, 2}) (by simp) (by decide)]
          simp [h02]
        · ext b; rw [hp1, fin4Cross0213.part_eq_of_mem (t := {1, 3}) (by simp) (by decide)]
          simp [h13]
        · ext b; rw [hp2, fin4Cross0213.part_eq_of_mem (t := {0, 2}) (by simp) (by decide)]
          simp [h02, or_comm]
        · ext b; rw [hp3, fin4Cross0213.part_eq_of_mem (t := {1, 3}) (by simp) (by decide)]
          simp [h13, or_comm]
      simp [hEq]
    · have hEq : P = fin4Pair02 := by
        refine hpart_ext _ ((fin4_forall_iff _).mpr ⟨?_, ?_, ?_, ?_⟩)
        · ext b; rw [hp0, fin4Pair02.part_eq_of_mem (t := {0, 2}) (by simp) (by decide)]
          simp [h02]
        · ext b; rw [hp1, fin4Pair02.part_eq_of_mem (t := {1}) (by simp) (by decide)]
          simp [h13]
        · ext b; rw [hp2, fin4Pair02.part_eq_of_mem (t := {0, 2}) (by simp) (by decide)]
          simp [h02, or_comm]
        · ext b; rw [hp3, fin4Pair02.part_eq_of_mem (t := {3}) (by simp) (by decide)]
          simp [h13]
      simp [hEq]
    · have hEq : P = fin4Pair13 := by
        refine hpart_ext _ ((fin4_forall_iff _).mpr ⟨?_, ?_, ?_, ?_⟩)
        · ext b; rw [hp0, fin4Pair13.part_eq_of_mem (t := {0}) (by simp) (by decide)]
          simp [h02]
        · ext b; rw [hp1, fin4Pair13.part_eq_of_mem (t := {1, 3}) (by simp) (by decide)]
          simp [h13]
        · ext b; rw [hp2, fin4Pair13.part_eq_of_mem (t := {2}) (by simp) (by decide)]
          simp [h02]
        · ext b; rw [hp3, fin4Pair13.part_eq_of_mem (t := {1, 3}) (by simp) (by decide)]
          simp [h13, or_comm]
      simp [hEq]
    · have hEq : P = ⊥ := by
        refine hpart_ext _ ((fin4_forall_iff _).mpr ⟨?_, ?_, ?_, ?_⟩)
        · ext b; rw [hp0, Finpartition.part_bot (Finset.mem_univ 0)]; simp [h02]
        · ext b; rw [hp1, Finpartition.part_bot (Finset.mem_univ 1)]; simp [h13]
        · ext b; rw [hp2, Finpartition.part_bot (Finset.mem_univ 2)]; simp [h02]
        · ext b; rw [hp3, Finpartition.part_bot (Finset.mem_univ 3)]; simp [h13]
      simp [hEq]

/-- For zero-diagonal observables ($A_{ii} = 0$), the $4$-point thermal correlator reduces
exactly to the sum over the 4 surviving partitions `⊥`, `fin4Pair02`, `fin4Pair13`, and
`fin4Cross0213`, as all other 11 partitions vanish identically. -/
theorem thermalCorrelator_fin4_eq_sum_surviving_partitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) {A : Matrix ι ι ℂ} (hdiag : ∀ i : ι, A i i = 0) (β : ℝ) (t : Fin 4 → ℝ) :
    thermalCorrelator E A β t =
      ethLoopCumulant E A β t +
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin 4 → ι with kernelPartition idx = fin4Pair02,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin 4,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) +
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin 4 → ι with kernelPartition idx = fin4Pair13,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin 4,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) +
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin 4 → ι with kernelPartition idx = fin4Cross0213,
          (Real.exp (-β * E (idx 0)) : ℂ) *
            ∏ r : Fin 4,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
                A (idx r) (idx (r + 1)) := by
  let S : Finset (Finpartition (Finset.univ : Finset (Fin 4))) :=
    {⊥, fin4Pair02, fin4Pair13, fin4Cross0213}
  let term : Finpartition (Finset.univ : Finset (Fin 4)) → ℂ := fun P =>
    (1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin 4 → ι with kernelPartition idx = P,
        (Real.exp (-β * E (idx 0)) : ℂ) *
          ∏ r : Fin 4,
            Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
              A (idx r) (idx (r + 1))
  rw [thermalCorrelator_eq_sum_finpartition]
  have hsub :
      (∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))), term P) =
        ∑ P ∈ S, term P := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro P _ hPS
    rcases fin4_finpartition_adj_or_mem_surviving P with ⟨B, hB, r, hr, hr1⟩ | hmem
    · exact partition_term_eq_zero_of_adj_same_part E hdiag β t hB hr hr1
    · exact absurd hmem hPS
  rw [hsub]
  have hne_bot_02 : (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ≠ fin4Pair02 := fun h =>
    absurd (congr_arg (fun P : Finpartition _ => (2 : Fin 4) ∈ P.part 0) h) (by
      rw [Finpartition.part_bot (Finset.mem_univ 0),
        fin4Pair02.part_eq_of_mem (t := {0, 2}) (by simp) (by decide)]
      decide)
  have hne_bot_13 : (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ≠ fin4Pair13 := fun h =>
    absurd (congr_arg (fun P : Finpartition _ => (3 : Fin 4) ∈ P.part 1) h) (by
      rw [Finpartition.part_bot (Finset.mem_univ 1),
        fin4Pair13.part_eq_of_mem (t := {1, 3}) (by simp) (by decide)]
      decide)
  have hne_bot_c : (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ≠ fin4Cross0213 := fun h =>
    absurd (congr_arg (fun P : Finpartition _ => (2 : Fin 4) ∈ P.part 0) h) (by
      rw [Finpartition.part_bot (Finset.mem_univ 0),
        fin4Cross0213.part_eq_of_mem (t := {0, 2}) (by simp) (by decide)]
      decide)
  have hne_02_13 : fin4Pair02 ≠ fin4Pair13 := fun h =>
    absurd (congr_arg (fun P => P.parts) h) (by rw [fin4Pair02_parts, fin4Pair13_parts]; decide)
  have hne_02_c : fin4Pair02 ≠ fin4Cross0213 := fun h =>
    absurd (congr_arg (fun P => P.parts) h) (by rw [fin4Pair02_parts, fin4Cross0213_parts]; decide)
  have hne_13_c : fin4Pair13 ≠ fin4Cross0213 := fun h =>
    absurd (congr_arg (fun P => P.parts) h) (by rw [fin4Pair13_parts, fin4Cross0213_parts]; decide)
  dsimp only [S]
  rw [Finset.sum_insert (by simp [hne_bot_02, hne_bot_13, hne_bot_c]),
    Finset.sum_insert (by simp [hne_02_13, hne_02_c]),
    Finset.sum_insert (Finset.mem_singleton.not.mpr hne_13_c),
    Finset.sum_singleton]
  dsimp only [term]
  rw [bot_finpartition_term_eq_ethLoopCumulant]
  ring

/-- Diagonal unitary phase matrix $U(\theta) = \mathrm{diag}(e^{i \theta_i})$ representing
local eigenbasis phase rotations. -/
@[expose]
noncomputable def phaseDiagonal {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => Complex.exp (Complex.I * (θ i : ℂ)))

theorem phaseDiagonal_def {ι : Type*} [DecidableEq ι] :
    phaseDiagonal (ι := ι) = fun θ =>
      Matrix.diagonal (fun i => Complex.exp (Complex.I * (θ i : ℂ))) :=
  rfl

@[simp]
theorem phaseDiagonal_apply {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) (i j : ι) :
    phaseDiagonal θ i j = if i = j then Complex.exp (Complex.I * (θ i : ℂ)) else 0 := by
  simp [phaseDiagonal, Matrix.diagonal_apply]

theorem phaseDiagonal_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    phaseDiagonal θ * star (phaseDiagonal θ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, phaseDiagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : Complex.I * (θ i : ℂ) + -Complex.I * (θ i : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    · simp [hij, Ne.symm hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem phaseDiagonal_conj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (A : Matrix ι ι ℂ) (i j : ι) :
    (phaseDiagonal θ * A * star (phaseDiagonal θ)) i j =
      Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) * A i j := by
  simp only [Matrix.mul_apply, Matrix.star_apply, phaseDiagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hmul :
          Complex.exp (Complex.I * (θ i : ℂ)) * A i j *
            Complex.exp (-Complex.I * (θ j : ℂ)) =
          Complex.exp (Complex.I * (θ i : ℂ) + -Complex.I * (θ j : ℂ)) * A i j := by
        rw [Complex.exp_add]
        ring
      rw [hmul]
      congr 2
      push_cast
      ring
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Closed-loop invariance under local diagonal phase rotations: on any closed loop
$i_0 \to i_1 \to \cdots \to i_{q-1} \to i_0$, the local phases cancel identically. -/
theorem prod_phaseDiagonal_conj_cycle_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (θ : ι → ℝ) (A : Matrix ι ι ℂ) (idx : Fin q → ι) :
    (∏ r : Fin q,
      (phaseDiagonal θ * A * star (phaseDiagonal θ)) (idx r) (idx (r + 1))) =
      ∏ r : Fin q, A (idx r) (idx (r + 1)) := by
  simp_rw [phaseDiagonal_conj_apply, Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hsum : (∑ r : Fin q, Complex.I * ((θ (idx r) - θ (idx (r + 1)) : ℝ) : ℂ)) = 0 := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    have h0 : ∑ r : Fin q, omega θ (idx r) (idx (r + 1)) = 0 := sum_omega_cycle θ idx
    simp only [omega_apply] at h0
    rw [h0, Complex.ofReal_zero, mul_zero]
  rw [hsum, Complex.exp_zero, one_mul]

private lemma integral_exp_I_mul_int {k : ℤ} (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) = 0 := by
  let c : ℂ := (k : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hfn : ∀ x : ℝ, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) = Complex.exp (c * (x : ℂ)) := by
    intro x
    dsimp only [c]
    ring_nf
  simp_rw [hfn]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul c
    rw [mul_one] at h1
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pi : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    dsimp only [c]
    push_cast
    ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I k, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_self]

/-- Local unitary phase-averaging cancellation: for any sequence of matrix-element index pairs
$(a_0, b_0), \dots, (a_{q-1}, b_{q-1})$, if some index $v$ appears with unequal incoming and
outgoing multiplicities, averaging the local phase $\theta_v \in [0, 2\pi]$ annihilates the
product. -/
theorem integral_prod_phaseDiagonal_conj_eq_zero_of_unbalanced
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (θ : ι → ℝ) (A : Matrix ι ι ℂ) (a b : Fin q → ι) (v : ι)
    (hunbal : #{r : Fin q | a r = v} ≠ #{r : Fin q | b r = v}) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      ∏ r : Fin q,
        (phaseDiagonal (Function.update θ v x) * A *
          star (phaseDiagonal (Function.update θ v x))) (a r) (b r)) = 0 := by
  classical
  let k : ℤ := (#{r : Fin q | a r = v} : ℤ) - (#{r : Fin q | b r = v} : ℤ)
  have hk_ne : k ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hunbal)
  let c : ℂ :=
    Complex.exp (Complex.I *
      ((∑ r : Fin q, ((if a r = v then 0 else θ (a r)) -
        (if b r = v then 0 else θ (b r))) : ℝ) : ℂ)) *
      ∏ r : Fin q, A (a r) (b r)
  have hfn : ∀ x : ℝ,
      (∏ r : Fin q,
        (phaseDiagonal (Function.update θ v x) * A *
          star (phaseDiagonal (Function.update θ v x))) (a r) (b r)) =
      c * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) := by
    intro x
    simp_rw [phaseDiagonal_conj_apply, Finset.prod_mul_distrib, ← Complex.exp_sum]
    dsimp only [c]
    have hmul :
        (Complex.exp (Complex.I *
          ((∑ r : Fin q, ((if a r = v then 0 else θ (a r)) -
            (if b r = v then 0 else θ (b r))) : ℝ) : ℂ)) *
          ∏ r : Fin q, A (a r) (b r)) *
          Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp (Complex.I *
          ((∑ r : Fin q, ((if a r = v then 0 else θ (a r)) -
            (if b r = v then 0 else θ (b r))) : ℝ) : ℂ) +
          (k : ℂ) * (x : ℂ) * Complex.I) *
          ∏ r : Fin q, A (a r) (b r) := by
      rw [Complex.exp_add]
      ring
    rw [hmul]
    congr 2
    have hsplit : ∀ r : Fin q,
        Complex.I * (((Function.update θ v x (a r) - Function.update θ v x (b r) : ℝ)) : ℂ) =
        Complex.I * (((if a r = v then 0 else θ (a r)) -
          (if b r = v then 0 else θ (b r)) : ℝ) : ℂ) +
        (((if a r = v then (1 : ℤ) else 0) - (if b r = v then (1 : ℤ) else 0) : ℤ) : ℂ) *
          ((x : ℂ) * Complex.I) := by
      intro r
      by_cases ha : a r = v <;> by_cases hb : b r = v
      · simp [ha, hb]
      · simp only [ha, hb, Function.update_self, Function.update_of_ne hb, ↓reduceIte]
        push_cast
        ring
      · simp only [ha, hb, Function.update_of_ne ha, Function.update_self, ↓reduceIte]
        push_cast
        ring
      · simp only [ha, hb, Function.update_of_ne ha, Function.update_of_ne hb, ↓reduceIte]
        push_cast
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hk_sum :
        (∑ r : Fin q,
          (((if a r = v then (1 : ℤ) else 0) -
            (if b r = v then (1 : ℤ) else 0) : ℤ) : ℂ)) = (k : ℂ) := by
      have h1 : ∀ r : Fin q,
          (((if a r = v then (1 : ℤ) else 0) -
            (if b r = v then (1 : ℤ) else 0) : ℤ) : ℂ) =
          (if a r = v then (1 : ℂ) else 0) - (if b r = v then (1 : ℂ) else 0) := by
        intro r
        by_cases ha : a r = v <;> by_cases hb : b r = v <;> simp [ha, hb]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]
      dsimp only [k]
      push_cast
      rfl
    rw [hk_sum, Complex.ofReal_sum, Finset.mul_sum]
    ring
  simp_rw [hfn]
  rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int hk_ne, mul_zero]

end Papers.arxiv_2204_11679

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04637.QuantumCircuit
public import Papers.arxiv_2211_04637.SolutionBijection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Gate-Level Decomposition of Gilliam's State Preparation Circuit

Formalizes the elementary gate decomposition of `ctrlPhaseMatrix` and `gilliamStatePrepMatrix`
into Hadamard ($\mathbf{H}$), single-qubit phase ($\mathbf{R}$), 1-controlled phase
($\mathrm{1\text{-}CR}$), 2-controlled phase ($\mathrm{2\text{-}CR}$), and $\mathrm{IQFT}$ gates
from Sections II-B and III-D (Table II, eqs. `(56)`–`(59)`) of Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`):

1. **Elementary gate unitaries**:
   - `Papers.arxiv_2211_04637.singleHadamardMatrix`: single-qubit $\mathbf{H}$ on qubit `b`.
   - `Papers.arxiv_2211_04637.elemPhaseMatrix`: single-qubit $\mathbf{R}(\theta)$ on objective
     qubit `j`.
   - `Papers.arxiv_2211_04637.ctrl1PhaseMatrix`: 1-controlled phase gate $\mathrm{1\text{-}CR}$
     controlled on variable qubit `r` and targeting objective qubit `j`.
   - `Papers.arxiv_2211_04637.ctrl2PhaseMatrix`: 2-controlled phase gate $\mathrm{2\text{-}CR}$
     controlled on variable qubits `r < r'` and targeting objective qubit `j`.
2. **Circuit AST and exact decomposition (`GilliamGate`, `quboPhaseCircuit`,
   `quboStatePrepCircuit`)**:
   - `evalCircuit_quboPhaseCircuit_eq_ctrlPhaseMatrix`: exact equality with `ctrlPhaseMatrix`.
   - `evalCircuit_quboStatePrepCircuit_eq_gilliamStatePrepMatrix`: exact equality with
     `gilliamStatePrepMatrix`.
   - `evalCircuit_fastQuboStatePrepCircuit_eq`: specialization to the fast QUBO objective
     `quboObjFastInt n w M d`.
3. **Table II gate-count bridge**:
   - `countH_quboStatePrepCircuit_eq`, `countR_quboStatePrepCircuit_eq`,
     `count1CR_quboStatePrepCircuit_eq`, `count2CR_quboStatePrepCircuit_eq`,
     `countIQFT_quboStatePrepCircuit_eq`, `countElem_quboStatePrepCircuit_eq`,
     `countH_fastQuboStatePrepCircuit_eq`, `countR_fastQuboStatePrepCircuit_eq`,
     `count1CR_fastQuboStatePrepCircuit_eq`, `count2CR_fastQuboStatePrepCircuit_eq`,
     `countIQFT_fastQuboStatePrepCircuit_eq`, `countElem_fastQuboStatePrepCircuit_eq`: exact
     agreement between gate counts of the decomposed circuits and `gateCountH`, `gateCountR`,
     `gateCount1CR`, `gateCount2CR`, `gateCountIQFT`, `gateCountTotal`.
-/

public section

namespace Papers.arxiv_2211_04637

open Complex Finset Matrix
open scoped Kronecker Matrix

/-! ### Elementary Single-Qubit and Controlled Phase Gate Matrices -/

section ElementaryGates

private lemma submatrix_mul_equiv {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    A.submatrix e.symm e.symm * B.submatrix e.symm e.symm = (A * B).submatrix e.symm e.symm := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun j ↦ A (e.symm i) j * B j (e.symm k))

private lemma kronecker_mul_kronecker {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (A C : Matrix α α R) (B D : Matrix β β R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma tensorGate_mul : ∀ {q : ℕ} (U V : Fin q → Matrix (Fin 2) (Fin 2) ℂ),
    tensorGate U * tensorGate V = tensorGate (fun b ↦ U b * V b)
  | 0, _, _ => by simp [tensorGate]
  | q + 1, U, V => by
    rw [tensorGate, tensorGate, submatrix_mul_equiv (headTailQubitEquiv q),
      kronecker_mul_kronecker, tensorGate_mul]
    rfl

private lemma tensorGate_one (q : ℕ) :
    tensorGate (fun _ : Fin q ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext i k
  rw [tensorGate_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp only [hik, ↓reduceIte]
    have hbit : ∃ b : Fin q, qubitBit q i b ≠ qubitBit q k b := by
      by_contra hnot
      push Not at hnot
      apply hik
      have hi_eq := (bitsToFin q).right_inv i
      have hk_eq := (bitsToFin q).right_inv k
      have hfn : (fun b : Fin q ↦ ((qubitBit q i b).val : ZMod 2)) =
          (fun b : Fin q ↦ ((qubitBit q k b).val : ZMod 2)) := by
        ext b; rw [hnot b]
      have h1 : bitsToFin q ((bitsToFin q).symm i) = bitsToFin q ((bitsToFin q).symm k) := by
        congr 1
      simpa only [Equiv.apply_symm_apply] using h1
    obtain ⟨b₀, hb₀⟩ := hbit
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])

/-- Single-qubit Hadamard gate $\mathbf{H}$ acting on qubit `b` of a `q`-qubit register. -/
noncomputable def singleHadamardMatrix (q : ℕ) (b : Fin q) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  tensorGate (fun b' : Fin q ↦ if b' = b then hadamardGate else 1)

lemma singleHadamardMatrix_def (q : ℕ) (b : Fin q) :
    singleHadamardMatrix q b =
      tensorGate (fun b' : Fin q ↦ if b' = b then hadamardGate else 1) := by rfl

/-- Unitarity of `singleHadamardMatrix q b`. -/
theorem singleHadamardMatrix_mem_unitaryGroup (q : ℕ) (b : Fin q) :
    singleHadamardMatrix q b ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
  refine tensorGate_mem_unitaryGroup fun b' ↦ ?_
  split_ifs
  · exact hadamardGate_mem_unitaryGroup
  · exact Submonoid.one_mem _

private lemma list_prod_singleHadamardMatrix_nodup {q : ℕ} :
    ∀ l : List (Fin q), l.Nodup →
      (l.map (singleHadamardMatrix q)).prod =
        tensorGate (fun b : Fin q ↦ if b ∈ l then hadamardGate else 1)
  | [], _ => by simp [tensorGate_one]
  | a :: l, hnodup => by
    have ha_not : a ∉ l := (List.nodup_cons.mp hnodup).1
    have hl_nodup : l.Nodup := (List.nodup_cons.mp hnodup).2
    rw [List.map_cons, List.prod_cons, list_prod_singleHadamardMatrix_nodup l hl_nodup,
      singleHadamardMatrix_def, tensorGate_mul]
    congr 1
    ext b
    by_cases hba : b = a
    · subst hba; simp [ha_not]
    · by_cases hbl : b ∈ l <;> simp [hba, hbl]

/-- Product decomposition of `hadamardTensor q` into `q` single-qubit Hadamard gates. -/
theorem prod_singleHadamardMatrix_eq_hadamardTensor (q : ℕ) :
    ((List.finRange q).map (singleHadamardMatrix q)).prod = hadamardTensor q := by
  rw [list_prod_singleHadamardMatrix_nodup (List.finRange q) (List.nodup_finRange q),
    hadamardTensor_def]
  congr 1
  ext b
  simp

/-- Uncontrolled single-qubit phase gate $\mathbf{R}(\theta)$ acting on objective qubit `j` of
a `(q₁ + q₂)`-qubit register. -/
noncomputable def elemPhaseMatrix (q₁ q₂ : ℕ) (j : Fin q₂) (θ : ℝ) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  ((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ
      tensorGate (fun b : Fin q₂ ↦ if b = j then phaseGate θ else 1)).submatrix
    (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm

lemma elemPhaseMatrix_def (q₁ q₂ : ℕ) (j : Fin q₂) (θ : ℝ) :
    elemPhaseMatrix q₁ q₂ j θ =
      ((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ
          tensorGate (fun b : Fin q₂ ↦ if b = j then phaseGate θ else 1)).submatrix
        (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm := by rfl

/-- Unitarity of `elemPhaseMatrix`. -/
theorem elemPhaseMatrix_mem_unitaryGroup (q₁ q₂ : ℕ) (j : Fin q₂) (θ : ℝ) :
    elemPhaseMatrix q₁ q₂ j θ ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change elemPhaseMatrix q₁ q₂ j θ ∈
    unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [elemPhaseMatrix_def, Matrix.submatrix_equiv_mem_unitary]
  refine Matrix.kronecker_mem_unitary (Submonoid.one_mem _) (tensorGate_mem_unitaryGroup fun b ↦ ?_)
  split_ifs
  · exact phaseGate_mem_unitaryGroup θ
  · exact Submonoid.one_mem _

private lemma tensorGate_single_phaseGate_eq_diagonal (q₂ : ℕ) (j : Fin q₂) (θ : ℝ) :
    tensorGate (fun b : Fin q₂ ↦ if b = j then phaseGate θ else 1) =
      Matrix.diagonal fun i : Fin (2 ^ q₂) ↦
        if qubitBit q₂ i j = 1 then Complex.exp (Complex.I * θ) else 1 := by
  ext i k
  rw [tensorGate_apply, Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single j]
    · simp only [↓reduceIte, phaseGate_apply]
      have h01 : qubitBit q₂ i j = 0 ∨ qubitBit q₂ i j = 1 := by
        have hval : (qubitBit q₂ i j).val = 0 ∨ (qubitBit q₂ i j).val = 1 := by omega
        rcases hval with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      rcases h01 with hb | hb <;> simp [hb]
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · simp only [hik, ↓reduceIte]
    have hbit : ∃ b : Fin q₂, qubitBit q₂ i b ≠ qubitBit q₂ k b := by
      by_contra hnot
      push Not at hnot
      apply hik
      have hfn : (fun b : Fin q₂ ↦ ((qubitBit q₂ i b).val : ZMod 2)) =
          (fun b : Fin q₂ ↦ ((qubitBit q₂ k b).val : ZMod 2)) := by
        ext b; rw [hnot b]
      have h1 : bitsToFin q₂ ((bitsToFin q₂).symm i) = bitsToFin q₂ ((bitsToFin q₂).symm k) := by
        congr 1
      simpa only [Equiv.apply_symm_apply] using h1
    obtain ⟨b₀, hb₀⟩ := hbit
    refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
    by_cases hbj : b₀ = j
    · subst hbj; simp [phaseGate_apply, hb₀]
    · simp [hbj, hb₀]

/-- Diagonal characterization of `elemPhaseMatrix`. -/
theorem elemPhaseMatrix_eq_diagonal (q₁ q₂ : ℕ) (j : Fin q₂) (θ : ℝ) :
    elemPhaseMatrix q₁ q₂ j θ =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        if qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm k).2 j = 1 then
          Complex.exp (Complex.I * θ) else 1 := by
  ext k₁ k₂
  rw [elemPhaseMatrix_def, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    tensorGate_single_phaseGate_eq_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, one_mul]
  · simp only [hk, ↓reduceIte]
    have hne : (qubitSplitEquiv q₁ q₂).symm k₁ ≠ (qubitSplitEquiv q₁ q₂).symm k₂ :=
      fun h ↦ hk ((qubitSplitEquiv q₁ q₂).symm.injective h)
    by_cases h1 : ((qubitSplitEquiv q₁ q₂).symm k₁).1 = ((qubitSplitEquiv q₁ q₂).symm k₂).1
    · have h2 : ((qubitSplitEquiv q₁ q₂).symm k₁).2 ≠ ((qubitSplitEquiv q₁ q₂).symm k₂).2 :=
        fun h2' ↦ hne (Prod.ext h1 h2')
      simp [h2]
    · simp [h1]

/-- 1-controlled phase gate $\mathrm{1\text{-}CR}$ applying $\mathbf{R}(\theta)$ to objective
qubit `j` conditioned on variable qubit `x_r = 1`. -/
noncomputable def ctrl1PhaseMatrix (q₁ q₂ : ℕ) (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
    if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
        qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm k).2 j = 1
    then Complex.exp (Complex.I * θ) else 1

lemma ctrl1PhaseMatrix_def (q₁ q₂ : ℕ) (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    ctrl1PhaseMatrix q₁ q₂ r j θ =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
            qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm k).2 j = 1
        then Complex.exp (Complex.I * θ) else 1 := by rfl

/-- Unitarity of `ctrl1PhaseMatrix`. -/
theorem ctrl1PhaseMatrix_mem_unitaryGroup (q₁ q₂ : ℕ) (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    ctrl1PhaseMatrix q₁ q₂ r j θ ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change ctrl1PhaseMatrix q₁ q₂ r j θ ∈
    unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [ctrl1PhaseMatrix_def, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro k
  rw [Unitary.mem_iff, RCLike.star_def]
  split_ifs
  · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp_rw [← Complex.exp_add]
    rw [neg_add_cancel, add_neg_cancel, Complex.exp_zero, and_self]
  · simp

/-- Block-diagonal characterization of `ctrl1PhaseMatrix`: on basis pair `(x, i₁), (x', i₂)`, it
applies `phaseGate θ` on objective qubit `j` when `x_r = 1` and acts as the identity when
`x_r = 0`. -/
theorem ctrl1PhaseMatrix_submatrix_apply (q₁ q₂ : ℕ) (r : Fin q₁) (j : Fin q₂) (θ : ℝ)
    (p₁ p₂ : Fin (2 ^ q₁) × Fin (2 ^ q₂)) :
    ctrl1PhaseMatrix q₁ q₂ r j θ (qubitSplitEquiv q₁ q₂ p₁) (qubitSplitEquiv q₁ q₂ p₂) =
      if p₁.1 = p₂.1 then
        (if (bitsToFin q₁).symm p₁.1 r = 1 then
          tensorGate (fun b : Fin q₂ ↦ if b = j then phaseGate θ else 1)
        else 1) p₁.2 p₂.2
      else 0 := by
  rw [ctrl1PhaseMatrix_def, Matrix.diagonal_apply, tensorGate_single_phaseGate_eq_diagonal]
  simp only [Equiv.symm_apply_apply]
  by_cases hp1 : p₁.1 = p₂.1
  · by_cases hp2 : p₁.2 = p₂.2
    · have hp : p₁ = p₂ := Prod.ext hp1 hp2
      simp only [hp, ↓reduceIte]
      by_cases hctrl : (bitsToFin q₁).symm p₂.1 r = 1
      · simp [hctrl]
      · simp [hctrl]
    · have hne : qubitSplitEquiv q₁ q₂ p₁ ≠ qubitSplitEquiv q₁ q₂ p₂ :=
        fun h ↦ hp2 (congrArg Prod.snd ((qubitSplitEquiv q₁ q₂).injective h))
      simp only [hp1, hne, ↓reduceIte]
      split_ifs <;> simp [hp2]
  · have hne : qubitSplitEquiv q₁ q₂ p₁ ≠ qubitSplitEquiv q₁ q₂ p₂ :=
      fun h ↦ hp1 (congrArg Prod.fst ((qubitSplitEquiv q₁ q₂).injective h))
    simp [hp1, hne]

/-- 2-controlled phase gate $\mathrm{2\text{-}CR}$ applying $\mathbf{R}(\theta)$ to objective
qubit `j` conditioned on variable qubits `x_r = 1` and `x_{r'} = 1`. -/
noncomputable def ctrl2PhaseMatrix (q₁ q₂ : ℕ) (r r' : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ :=
  Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
    if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
        (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r' = 1 ∧
        qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm k).2 j = 1
    then Complex.exp (Complex.I * θ) else 1

lemma ctrl2PhaseMatrix_def (q₁ q₂ : ℕ) (r r' : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    ctrl2PhaseMatrix q₁ q₂ r r' j θ =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
            (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r' = 1 ∧
            qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm k).2 j = 1
        then Complex.exp (Complex.I * θ) else 1 := by rfl

/-- Unitarity of `ctrl2PhaseMatrix`. -/
theorem ctrl2PhaseMatrix_mem_unitaryGroup (q₁ q₂ : ℕ) (r r' : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    ctrl2PhaseMatrix q₁ q₂ r r' j θ ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  change ctrl2PhaseMatrix q₁ q₂ r r' j θ ∈
    unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
  rw [ctrl2PhaseMatrix_def, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro k
  rw [Unitary.mem_iff, RCLike.star_def]
  split_ifs
  · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp_rw [← Complex.exp_add]
    rw [neg_add_cancel, add_neg_cancel, Complex.exp_zero, and_self]
  · simp

/-- Block-diagonal characterization of `ctrl2PhaseMatrix`. -/
theorem ctrl2PhaseMatrix_submatrix_apply (q₁ q₂ : ℕ) (r r' : Fin q₁) (j : Fin q₂) (θ : ℝ)
    (p₁ p₂ : Fin (2 ^ q₁) × Fin (2 ^ q₂)) :
    ctrl2PhaseMatrix q₁ q₂ r r' j θ (qubitSplitEquiv q₁ q₂ p₁) (qubitSplitEquiv q₁ q₂ p₂) =
      if p₁.1 = p₂.1 then
        (if (bitsToFin q₁).symm p₁.1 r = 1 ∧ (bitsToFin q₁).symm p₁.1 r' = 1 then
          tensorGate (fun b : Fin q₂ ↦ if b = j then phaseGate θ else 1)
        else 1) p₁.2 p₂.2
      else 0 := by
  rw [ctrl2PhaseMatrix_def, Matrix.diagonal_apply, tensorGate_single_phaseGate_eq_diagonal]
  simp only [Equiv.symm_apply_apply]
  by_cases hp1 : p₁.1 = p₂.1
  · by_cases hp2 : p₁.2 = p₂.2
    · have hp : p₁ = p₂ := Prod.ext hp1 hp2
      simp only [hp, ↓reduceIte]
      by_cases hctrl : (bitsToFin q₁).symm p₂.1 r = 1 ∧ (bitsToFin q₁).symm p₂.1 r' = 1
      · simp [hctrl]
      · split_ifs with h1
        · exact absurd ⟨h1.1, h1.2.1⟩ hctrl
        · simp
    · have hne : qubitSplitEquiv q₁ q₂ p₁ ≠ qubitSplitEquiv q₁ q₂ p₂ :=
        fun h ↦ hp2 (congrArg Prod.snd ((qubitSplitEquiv q₁ q₂).injective h))
      simp only [hp1, hne, ↓reduceIte]
      split_ifs <;> simp [hp2]
  · have hne : qubitSplitEquiv q₁ q₂ p₁ ≠ qubitSplitEquiv q₁ q₂ p₂ :=
      fun h ↦ hp1 (congrArg Prod.fst ((qubitSplitEquiv q₁ q₂).injective h))
    simp [hp1, hne]

end ElementaryGates

/-! ### Gate-Level Circuit AST, QUBO State-Prep Decomposition, and Table II Counts -/

section CircuitDecomposition

/-- Elementary gate types in Gilliam's state-preparation circuit $\mathbf{A}_y$ (Table II):
`H`, `R`, `1-CR`, `2-CR`, and the `IQFT` block. -/
inductive GilliamGate (q₁ q₂ : ℕ)
  | hGate (b : Fin (q₁ + q₂))
  | rGate (j : Fin q₂) (θ : ℝ)
  | cr1Gate (r : Fin q₁) (j : Fin q₂) (θ : ℝ)
  | cr2Gate (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂) (θ : ℝ)
  | iqftBlock

/-- Unitary matrix semantics of a `GilliamGate`. -/
noncomputable def GilliamGate.toMatrix {q₁ q₂ : ℕ} :
    GilliamGate q₁ q₂ → Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ
  | .hGate b => singleHadamardMatrix (q₁ + q₂) b
  | .rGate j θ => elemPhaseMatrix q₁ q₂ j θ
  | .cr1Gate r j θ => ctrl1PhaseMatrix q₁ q₂ r j θ
  | .cr2Gate r r' _ j θ => ctrl2PhaseMatrix q₁ q₂ r r' j θ
  | .iqftBlock =>
      (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ iqftMatrix q₂).submatrix
        (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm)

@[simp]
lemma GilliamGate.toMatrix_hGate {q₁ q₂ : ℕ} (b : Fin (q₁ + q₂)) :
    (GilliamGate.hGate b : GilliamGate q₁ q₂).toMatrix = singleHadamardMatrix (q₁ + q₂) b := by
  rfl

@[simp]
lemma GilliamGate.toMatrix_rGate {q₁ q₂ : ℕ} (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.rGate j θ : GilliamGate q₁ q₂).toMatrix = elemPhaseMatrix q₁ q₂ j θ := by rfl

@[simp]
lemma GilliamGate.toMatrix_cr1Gate {q₁ q₂ : ℕ} (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.cr1Gate r j θ : GilliamGate q₁ q₂).toMatrix = ctrl1PhaseMatrix q₁ q₂ r j θ := by
  rfl

@[simp]
lemma GilliamGate.toMatrix_cr2Gate {q₁ q₂ : ℕ} (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂)
    (θ : ℝ) :
    (GilliamGate.cr2Gate r r' hrr' j θ : GilliamGate q₁ q₂).toMatrix =
      ctrl2PhaseMatrix q₁ q₂ r r' j θ := by rfl

@[simp]
lemma GilliamGate.toMatrix_iqftBlock {q₁ q₂ : ℕ} :
    (GilliamGate.iqftBlock : GilliamGate q₁ q₂).toMatrix =
      (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ iqftMatrix q₂).submatrix
        (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) := by rfl

/-- Every `GilliamGate` denotes a unitary matrix. -/
theorem GilliamGate.toMatrix_mem_unitaryGroup {q₁ q₂ : ℕ} (g : GilliamGate q₁ q₂) :
    g.toMatrix ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  cases g with
  | hGate b => exact singleHadamardMatrix_mem_unitaryGroup (q₁ + q₂) b
  | rGate j θ => exact elemPhaseMatrix_mem_unitaryGroup q₁ q₂ j θ
  | cr1Gate r j θ => exact ctrl1PhaseMatrix_mem_unitaryGroup q₁ q₂ r j θ
  | cr2Gate r r' _ j θ => exact ctrl2PhaseMatrix_mem_unitaryGroup q₁ q₂ r r' j θ
  | iqftBlock =>
      change (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ iqftMatrix q₂).submatrix
          (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) ∈
        unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
      rw [Matrix.submatrix_equiv_mem_unitary]
      exact Matrix.kronecker_mem_unitary (Submonoid.one_mem _) (iqftMatrix_mem_unitaryGroup q₂)

/-- Matrix semantics of a gate list `[g₀, g₁, ...]` applied in circuit order (`g₀` acts first). -/
noncomputable def evalCircuit {q₁ q₂ : ℕ} :
    List (GilliamGate q₁ q₂) → Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ
  | [] => 1
  | g :: gs => evalCircuit gs * g.toMatrix

@[simp]
lemma evalCircuit_nil (q₁ q₂ : ℕ) : evalCircuit ([] : List (GilliamGate q₁ q₂)) = 1 := by rfl

@[simp]
lemma evalCircuit_cons {q₁ q₂ : ℕ} (g : GilliamGate q₁ q₂) (gs : List (GilliamGate q₁ q₂)) :
    evalCircuit (g :: gs) = evalCircuit gs * g.toMatrix := by rfl

lemma evalCircuit_append {q₁ q₂ : ℕ} (gs₁ gs₂ : List (GilliamGate q₁ q₂)) :
    evalCircuit (gs₁ ++ gs₂) = evalCircuit gs₂ * evalCircuit gs₁ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih => simp [ih, mul_assoc]

/-- Unitarity of any circuit built from `GilliamGate`s. -/
theorem evalCircuit_mem_unitaryGroup {q₁ q₂ : ℕ} (gs : List (GilliamGate q₁ q₂)) :
    evalCircuit gs ∈ Matrix.unitaryGroup (Fin (2 ^ (q₁ + q₂))) ℂ := by
  induction gs with
  | nil => exact Submonoid.one_mem _
  | cons g gs ih =>
      change evalCircuit gs * g.toMatrix ∈
        unitary (Matrix (Fin (2 ^ (q₁ + q₂))) (Fin (2 ^ (q₁ + q₂))) ℂ)
      exact Submonoid.mul_mem _ ih g.toMatrix_mem_unitaryGroup

/-- List of ordered pairs `(r, r')` with `r < r'` in `Fin q₁`. -/
def orderedPairs (q₁ : ℕ) : List {p : Fin q₁ × Fin q₁ // p.1 < p.2} :=
  (List.finRange q₁).flatMap fun r ↦
    (List.finRange q₁).filterMap fun r' ↦
      if h : r < r' then some ⟨(r, r'), h⟩ else none

lemma orderedPairs_def (q₁ : ℕ) :
    orderedPairs q₁ =
      (List.finRange q₁).flatMap fun r ↦
        (List.finRange q₁).filterMap fun r' ↦
          if h : r < r' then some ⟨(r, r'), h⟩ else none := by rfl

private lemma mem_orderedPairs {q₁ : ℕ} (p : {p : Fin q₁ × Fin q₁ // p.1 < p.2}) :
    p ∈ orderedPairs q₁ := by
  rw [orderedPairs, List.mem_flatMap]
  refine ⟨p.1.1, List.mem_finRange p.1.1, List.mem_filterMap.mpr ?_⟩
  refine ⟨p.1.2, List.mem_finRange p.1.2, ?_⟩
  simp [p.2]

private lemma orderedPairs_nodup (q₁ : ℕ) : (orderedPairs q₁).Nodup := by
  rw [orderedPairs, List.nodup_flatMap]
  refine ⟨fun r _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange q₁).filterMap ?_
    intro a b c ha hb
    by_cases h1 : r < a
    · by_cases h2 : r < b
      · simp only [h1, ↓reduceDIte, Option.mem_some] at ha
        simp only [h2, ↓reduceDIte, Option.mem_some] at hb
        exact congrArg (fun x : {p : Fin q₁ × Fin q₁ // p.1 < p.2} ↦ x.1.2)
          (ha.trans hb.symm)
      · simp [h2] at hb
    · simp [h1] at ha
  · refine (List.nodup_finRange q₁).pairwise_of_forall_ne ?_
    intro r₁ _ r₂ _ hne p hp₁ hp₂
    rw [List.mem_filterMap] at hp₁ hp₂
    rcases hp₁ with ⟨a, _, ha⟩
    rcases hp₂ with ⟨b, _, hb⟩
    by_cases h1 : r₁ < a
    · by_cases h2 : r₂ < b
      · simp only [h1, ↓reduceDIte, Option.some.injEq] at ha
        simp only [h2, ↓reduceDIte, Option.some.injEq] at hb
        exact hne (congrArg (fun x : {p : Fin q₁ × Fin q₁ // p.1 < p.2} ↦ x.1.1)
          (ha.trans hb.symm))
      · simp [h2] at hb
    · simp [h1] at ha

private lemma orderedPairs_length (q₁ : ℕ) : (orderedPairs q₁).length = Nat.choose q₁ 2 := by
  classical
  have htoFinset : (orderedPairs q₁).toFinset = Finset.univ := by
    ext p; simp [mem_orderedPairs]
  have hcard : (orderedPairs q₁).length = Fintype.card {p : Fin q₁ × Fin q₁ // p.1 < p.2} := by
    rw [← List.toFinset_card_of_nodup (orderedPairs_nodup q₁), htoFinset, Finset.card_univ]
  let P : Finset (Fin q₁ × Fin q₁) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hP : Fintype.card {p : Fin q₁ × Fin q₁ // p.1 < p.2} = P.card := Fintype.card_subtype _
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.ext_iff] at h1 h2
    rcases h2 with ⟨c, d, hcd, rfl, rfl⟩
    exact lt_asymm h1 hcd
  have hunion : P ∪ P.image Prod.swap = (Finset.univ : Finset (Fin q₁)).offDiag := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.ext_iff, Finset.mem_offDiag]
    constructor
    · rintro (hab | ⟨c, d, hcd, rfl, rfl⟩)
      · exact ne_of_lt hab
      · exact ne_of_gt hcd
    · intro hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨b, a, hgt, rfl, rfl⟩
  have h2 : 2 * P.card = q₁ * (q₁ - 1) := by
    have hu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at hu
    omega
  rw [hcard, hP, Nat.choose_two_right]
  rcases Nat.even_mul_pred_self q₁ with ⟨k, hk⟩
  rw [hk] at h2 ⊢
  omega

/-- Constant-term $\mathbf{R}$ layer implementing $\mathbf{U}_G(\theta)$ on the $q_2$ objective
qubits using `q₂` uncontrolled phase gates. -/
noncomputable def rLayer (q₁ q₂ : ℕ) (θ : ℝ) : List (GilliamGate q₁ q₂) :=
  (List.finRange q₂).map fun j ↦ .rGate j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)

lemma rLayer_def (q₁ q₂ : ℕ) (θ : ℝ) :
    rLayer q₁ q₂ θ =
      (List.finRange q₂).map fun j ↦ .rGate j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ) := by rfl

/-- Linear-term $\mathrm{1\text{-}CR}$ layer implementing controlled-$\mathbf{U}_G(\theta)$
conditioned on variable qubit `r`. -/
noncomputable def cr1Layer (q₁ q₂ : ℕ) (r : Fin q₁) (θ : ℝ) : List (GilliamGate q₁ q₂) :=
  (List.finRange q₂).map fun j ↦ .cr1Gate r j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)

lemma cr1Layer_def (q₁ q₂ : ℕ) (r : Fin q₁) (θ : ℝ) :
    cr1Layer q₁ q₂ r θ =
      (List.finRange q₂).map fun j ↦ .cr1Gate r j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ) := by rfl

/-- Quadratic-term $\mathrm{2\text{-}CR}$ layer implementing 2-controlled-$\mathbf{U}_G(\theta)$
conditioned on variable qubits `r < r'`. -/
noncomputable def cr2Layer (q₁ q₂ : ℕ) (r r' : Fin q₁) (hrr' : r < r') (θ : ℝ) :
    List (GilliamGate q₁ q₂) :=
  (List.finRange q₂).map fun j ↦ .cr2Gate r r' hrr' j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)

lemma cr2Layer_def (q₁ q₂ : ℕ) (r r' : Fin q₁) (hrr' : r < r') (θ : ℝ) :
    cr2Layer q₁ q₂ r r' hrr' θ =
      (List.finRange q₂).map fun j ↦ .cr2Gate r r' hrr' j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ) := by
  rfl

/-- Decomposed phase-encoding circuit for a quadratic QUBO objective
$E(\mathbf{x}) - y = (c - y) + \sum_{r} a_r x_r + \sum_{r < r'} b_{r, r'} x_r x_{r'}$. -/
noncomputable def quboPhaseCircuit (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) : List (GilliamGate q₁ q₂) :=
  rLayer q₁ q₂ (2 * Real.pi * ((c - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)) ++
    ((List.finRange q₁).flatMap fun r ↦
      cr1Layer q₁ q₂ r (2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))) ++
    ((orderedPairs q₁).flatMap fun p ↦
      cr2Layer q₁ q₂ p.1.1 p.1.2 p.2
        (2 * Real.pi * ((b p.1.1 p.1.2 : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))

lemma quboPhaseCircuit_def (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    quboPhaseCircuit q₁ q₂ c a b y =
      rLayer q₁ q₂ (2 * Real.pi * ((c - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)) ++
        ((List.finRange q₁).flatMap fun r ↦
          cr1Layer q₁ q₂ r (2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))) ++
        ((orderedPairs q₁).flatMap fun p ↦
          cr2Layer q₁ q₂ p.1.1 p.1.2 p.2
            (2 * Real.pi * ((b p.1.1 p.1.2 : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))) := by rfl

/-- Complete gate-level decomposition of Gilliam's state-preparation operator $\mathbf{A}_y$
for a quadratic QUBO objective into `H`, `R`, `1-CR`, `2-CR`, and `IQFT` gates. -/
noncomputable def quboStatePrepCircuit (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) : List (GilliamGate q₁ q₂) :=
  ((List.finRange (q₁ + q₂)).map .hGate) ++ quboPhaseCircuit q₁ q₂ c a b y ++ [.iqftBlock]

lemma quboStatePrepCircuit_def (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    quboStatePrepCircuit q₁ q₂ c a b y =
      ((List.finRange (q₁ + q₂)).map .hGate) ++ quboPhaseCircuit q₁ q₂ c a b y ++ [.iqftBlock] := by
  rfl

private lemma evalCircuit_hLayer (q₁ q₂ : ℕ) :
    evalCircuit ((List.finRange (q₁ + q₂)).map (GilliamGate.hGate : Fin (q₁ + q₂) →
      GilliamGate q₁ q₂)) = hadamardTensor (q₁ + q₂) := by
  have hrev : ∀ l : List (Fin (q₁ + q₂)),
      evalCircuit (l.map GilliamGate.hGate) =
        ((l.reverse.map (singleHadamardMatrix (q₁ + q₂))).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, evalCircuit_cons, ih, List.reverse_cons, List.map_append,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        GilliamGate.toMatrix]
  rw [hrev (List.finRange (q₁ + q₂)),
    list_prod_singleHadamardMatrix_nodup _ (List.nodup_reverse.mpr (List.nodup_finRange _)),
    hadamardTensor_def]
  congr 1
  ext b
  simp

private lemma evalCircuit_rLayer_aux {q₁ q₂ : ℕ} (θ : ℝ) :
    ∀ l : List (Fin q₂), l.Nodup →
      evalCircuit (l.map fun j ↦ GilliamGate.rGate (q₁ := q₁) j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) =
        ((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ
          tensorGate (fun b : Fin q₂ ↦
            if b ∈ l then phaseGate ((2 : ℝ) ^ (q₂ - 1 - b.val) * θ) else 1)).submatrix
          (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm
  | [], _ => by
    simp only [List.map_nil, evalCircuit_nil, List.not_mem_nil, ↓reduceIte, tensorGate_one]
    ext k₁ k₂
    rw [Matrix.one_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      have hne : (qubitSplitEquiv q₁ q₂).symm k₁ ≠ (qubitSplitEquiv q₁ q₂).symm k₂ :=
        fun h ↦ hk ((qubitSplitEquiv q₁ q₂).symm.injective h)
      by_cases h1 : ((qubitSplitEquiv q₁ q₂).symm k₁).1 = ((qubitSplitEquiv q₁ q₂).symm k₂).1
      · have h2 : ((qubitSplitEquiv q₁ q₂).symm k₁).2 ≠ ((qubitSplitEquiv q₁ q₂).symm k₂).2 :=
          fun h2' ↦ hne (Prod.ext h1 h2')
        simp [h2]
      · simp [h1]
  | j :: l, hnodup => by
    have hj_not : j ∉ l := (List.nodup_cons.mp hnodup).1
    have hl_nodup : l.Nodup := (List.nodup_cons.mp hnodup).2
    rw [List.map_cons, evalCircuit_cons, evalCircuit_rLayer_aux θ l hl_nodup]
    change (((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ
        tensorGate (fun b : Fin q₂ ↦
          if b ∈ l then phaseGate ((2 : ℝ) ^ (q₂ - 1 - b.val) * θ) else 1)).submatrix
        (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) *
      elemPhaseMatrix q₁ q₂ j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ) = _
    rw [elemPhaseMatrix_def, submatrix_mul_equiv (qubitSplitEquiv q₁ q₂),
      kronecker_mul_kronecker, one_mul, tensorGate_mul]
    refine congrArg (fun T ↦ ((1 : Matrix (Fin (2 ^ q₁)) (Fin (2 ^ q₁)) ℂ) ⊗ₖ
        tensorGate T).submatrix (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) ?_
    ext b
    by_cases hbj : b = j
    · subst hbj; simp [hj_not]
    · by_cases hbl : b ∈ l <;> simp [hbj, hbl]

private lemma evalCircuit_rLayer (q₁ q₂ : ℕ) (θ : ℝ) :
    evalCircuit (rLayer q₁ q₂ θ) =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        Complex.exp (Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) * θ) := by
  rw [rLayer, evalCircuit_rLayer_aux θ (List.finRange q₂) (List.nodup_finRange q₂)]
  have hfin : (fun b : Fin q₂ ↦
      if b ∈ List.finRange q₂ then phaseGate ((2 : ℝ) ^ (q₂ - 1 - b.val) * θ) else 1) =
      fun b : Fin q₂ ↦ phaseGate ((2 : ℝ) ^ (q₂ - 1 - b.val) * θ) := by
    ext b; simp
  rw [hfin, ← gilliamPhaseGate_def]
  ext k₁ k₂
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, gilliamPhaseGate_apply,
    Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hne : (qubitSplitEquiv q₁ q₂).symm k₁ ≠ (qubitSplitEquiv q₁ q₂).symm k₂ :=
      fun h ↦ hk ((qubitSplitEquiv q₁ q₂).symm.injective h)
    by_cases h1 : ((qubitSplitEquiv q₁ q₂).symm k₁).1 = ((qubitSplitEquiv q₁ q₂).symm k₂).1
    · have h2 : ((qubitSplitEquiv q₁ q₂).symm k₁).2 ≠ ((qubitSplitEquiv q₁ q₂).symm k₂).2 :=
        fun h2' ↦ hne (Prod.ext h1 h2')
      simp [h2]
    · simp [h1]

private lemma zmod2_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma ctrl1PhaseMatrix_eq_ite_elem (q₁ q₂ : ℕ) (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    ctrl1PhaseMatrix q₁ q₂ r j θ =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 then
          elemPhaseMatrix q₁ q₂ j θ k k
        else 1 := by
  ext k₁ k₂
  rw [ctrl1PhaseMatrix_def, elemPhaseMatrix_eq_diagonal, Matrix.diagonal_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; split_ifs <;> simp_all
  · simp [hk]

private lemma evalCircuit_cr1Layer (q₁ q₂ : ℕ) (r : Fin q₁) (θ : ℝ) :
    evalCircuit (cr1Layer q₁ q₂ r θ) =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        Complex.exp (Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) *
          ((((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r).val : ℂ) * θ)) := by
  have hdiag : ∀ l : List (Fin q₂),
      evalCircuit (l.map fun j ↦
          GilliamGate.cr1Gate (q₁ := q₁) r j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) =
        Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
          if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 then
            evalCircuit (l.map fun j ↦
              GilliamGate.rGate (q₁ := q₁) j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) k k
          else 1 := by
    intro l
    induction l with
    | nil =>
      ext k₁ k₂
      simp only [List.map_nil, evalCircuit_nil, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hk : k₁ = k₂ <;> simp [hk]
    | cons j l ih =>
      simp only [List.map_cons, evalCircuit_cons, ih]
      change (Matrix.diagonal fun k ↦
          if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 then
            evalCircuit (l.map fun j' ↦
              GilliamGate.rGate (q₁ := q₁) j' ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) k k
          else 1) *
          ctrl1PhaseMatrix q₁ q₂ r j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ) =
        Matrix.diagonal fun k ↦
          if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 then
            (evalCircuit (l.map fun j' ↦
              GilliamGate.rGate (q₁ := q₁) j' ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) *
              elemPhaseMatrix q₁ q₂ j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) k k
          else 1
      rw [ctrl1PhaseMatrix_eq_ite_elem, Matrix.diagonal_mul_diagonal]
      congr 1
      ext k
      rw [elemPhaseMatrix_eq_diagonal]
      have hdiag_l : ∃ d : Fin (2 ^ (q₁ + q₂)) → ℂ,
          evalCircuit (l.map fun j' ↦
            GilliamGate.rGate (q₁ := q₁) j' ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) =
          Matrix.diagonal d := by
        clear ih
        induction l with
        | nil => exact ⟨fun _ ↦ 1, Matrix.diagonal_one.symm⟩
        | cons j' l' ihl =>
          rcases ihl with ⟨d', hd'⟩
          refine ⟨fun m ↦ d' m * (if qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm m).2 j' = 1
            then Complex.exp (Complex.I * ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) else 1), ?_⟩
          rw [List.map_cons, evalCircuit_cons, hd']
          change Matrix.diagonal d' * elemPhaseMatrix q₁ q₂ j' _ = _
          rw [elemPhaseMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
          simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rcases hdiag_l with ⟨d, hd⟩
      rw [hd]
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
  rw [cr1Layer, hdiag (List.finRange q₂)]
  have hr := evalCircuit_rLayer q₁ q₂ θ
  rw [rLayer] at hr
  rw [hr]
  congr 1
  ext k
  rw [Matrix.diagonal_apply_eq]
  rcases zmod2_zero_or_one ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r) with h | h
  · simp [h, ZMod.val_zero]
  · simp [h, ZMod.val_one]

private lemma ctrl2PhaseMatrix_eq_ite_elem (q₁ q₂ : ℕ) (r r' : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    ctrl2PhaseMatrix q₁ q₂ r r' j θ =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
            (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r' = 1 then
          elemPhaseMatrix q₁ q₂ j θ k k
        else 1 := by
  ext k₁ k₂
  rw [ctrl2PhaseMatrix_def, elemPhaseMatrix_eq_diagonal, Matrix.diagonal_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; split_ifs <;> simp_all
  · simp [hk]

private lemma evalCircuit_cr2Layer (q₁ q₂ : ℕ) (r r' : Fin q₁) (hrr' : r < r') (θ : ℝ) :
    evalCircuit (cr2Layer q₁ q₂ r r' hrr' θ) =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        Complex.exp (Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) *
          ((((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r).val : ℂ) *
            (((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r').val : ℂ) * θ)) := by
  have hdiag : ∀ l : List (Fin q₂),
      evalCircuit (l.map fun j ↦
          GilliamGate.cr2Gate (q₁ := q₁) r r' hrr' j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) =
        Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
          if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
              (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r' = 1 then
            evalCircuit (l.map fun j ↦
              GilliamGate.rGate (q₁ := q₁) j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) k k
          else 1 := by
    intro l
    induction l with
    | nil =>
      ext k₁ k₂
      simp only [List.map_nil, evalCircuit_nil, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hk : k₁ = k₂ <;> simp [hk]
    | cons j l ih =>
      simp only [List.map_cons, evalCircuit_cons, ih]
      change (Matrix.diagonal fun k ↦
          if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
              (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r' = 1 then
            evalCircuit (l.map fun j' ↦
              GilliamGate.rGate (q₁ := q₁) j' ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) k k
          else 1) *
          ctrl2PhaseMatrix q₁ q₂ r r' j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ) =
        Matrix.diagonal fun k ↦
          if (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r = 1 ∧
              (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r' = 1 then
            (evalCircuit (l.map fun j' ↦
              GilliamGate.rGate (q₁ := q₁) j' ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) *
              elemPhaseMatrix q₁ q₂ j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) k k
          else 1
      rw [ctrl2PhaseMatrix_eq_ite_elem, Matrix.diagonal_mul_diagonal]
      congr 1
      ext k
      rw [elemPhaseMatrix_eq_diagonal]
      have hdiag_l : ∃ d : Fin (2 ^ (q₁ + q₂)) → ℂ,
          evalCircuit (l.map fun j' ↦
            GilliamGate.rGate (q₁ := q₁) j' ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) =
          Matrix.diagonal d := by
        clear ih
        induction l with
        | nil => exact ⟨fun _ ↦ 1, Matrix.diagonal_one.symm⟩
        | cons j' l' ihl =>
          rcases ihl with ⟨d', hd'⟩
          refine ⟨fun m ↦ d' m * (if qubitBit q₂ ((qubitSplitEquiv q₁ q₂).symm m).2 j' = 1
            then Complex.exp (Complex.I * ((2 : ℝ) ^ (q₂ - 1 - j'.val) * θ)) else 1), ?_⟩
          rw [List.map_cons, evalCircuit_cons, hd']
          change Matrix.diagonal d' * elemPhaseMatrix q₁ q₂ j' _ = _
          rw [elemPhaseMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
          simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rcases hdiag_l with ⟨d, hd⟩
      rw [hd]
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
  rw [cr2Layer, hdiag (List.finRange q₂)]
  have hr := evalCircuit_rLayer q₁ q₂ θ
  rw [rLayer] at hr
  rw [hr]
  congr 1
  ext k
  rw [Matrix.diagonal_apply_eq]
  rcases zmod2_zero_or_one ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r)
      with ha | ha <;>
    rcases zmod2_zero_or_one ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r')
      with hb | hb
  · simp [ha, hb, ZMod.val_zero]
  · simp [ha, hb, ZMod.val_zero, ZMod.val_one]
  · simp [ha, hb, ZMod.val_zero, ZMod.val_one]
  · simp [ha, hb, ZMod.val_one]

private lemma evalCircuit_flatMap_diag {q₁ q₂ : ℕ} {α : Type*}
    (f : α → List (GilliamGate q₁ q₂)) (d : α → Fin (2 ^ (q₁ + q₂)) → ℂ)
    (hf : ∀ a : α, evalCircuit (f a) = Matrix.diagonal fun k ↦ Complex.exp (d a k))
    (l : List α) :
    evalCircuit (l.flatMap f) =
      Matrix.diagonal fun k ↦ Complex.exp ((l.map fun a ↦ d a k).sum) := by
  induction l with
  | nil => simp [Matrix.diagonal_one]
  | cons a l ih =>
    rw [List.flatMap_cons, evalCircuit_append, ih, hf a, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    simp only [List.map_cons, List.sum_cons, ← Complex.exp_add, add_comm]

private lemma list_sum_filterMap_ite {β M : Type*} [AddCommMonoid M]
    (l : List β) (P : β → Prop) [DecidablePred P] (h : β → M) :
    (l.filterMap fun x ↦ if P x then some (h x) else none).sum =
      (l.map fun x ↦ if P x then h x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filterMap_cons, List.map_cons]
    split_ifs <;> simp [ih]

private lemma list_sum_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma sum_finRange {q : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin q → M) :
    ((List.finRange q).map f).sum = ∑ r : Fin q, f r := by
  classical
  have hnodup := List.nodup_finRange q
  have hto : (List.finRange q).toFinset = Finset.univ := by
    ext r; simp
  rw [← hto, List.sum_toFinset f hnodup]

private lemma sum_orderedPairs {q₁ : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin q₁ → Fin q₁ → M) :
    ((orderedPairs q₁).map fun p ↦ g p.1.1 p.1.2).sum =
      ∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'), g r r' := by
  rw [orderedPairs]
  have hfm : ∀ r : Fin q₁,
      ((List.map (fun p : {p : Fin q₁ × Fin q₁ // p.1 < p.2} ↦ g p.1.1 p.1.2))
          ((List.finRange q₁).filterMap fun r' ↦
            if h : r < r' then some (⟨(r, r'), h⟩ : {p : Fin q₁ × Fin q₁ // p.1 < p.2})
            else none)) =
        (List.finRange q₁).filterMap fun r' ↦ if r < r' then some (g r r') else none := by
    intro r
    rw [List.map_filterMap]
    refine List.filterMap_congr fun r' _ ↦ ?_
    by_cases h : r < r' <;> simp [h]
  rw [list_sum_flatMap]
  simp_rw [hfm, list_sum_filterMap_ite, sum_finRange, ← Finset.sum_filter]

private lemma evalCircuit_quboPhaseCircuit_diag (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    evalCircuit (quboPhaseCircuit q₁ q₂ c a b y) =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        Complex.exp (Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) *
          (2 * Real.pi * ((((c - y : ℤ) +
            ∑ r : Fin q₁, a r * (((bitsToFin q₁).symm
              ((qubitSplitEquiv q₁ q₂).symm k).1 r).val : ℤ) +
            ∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
              b r r' *
                (((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r).val : ℤ) *
                (((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r').val : ℤ) : ℤ) : ℝ) /
            ((2 ^ q₂ : ℕ) : ℝ)))) := by
  rw [quboPhaseCircuit, evalCircuit_append, evalCircuit_append, evalCircuit_rLayer]
  have hcr1 := evalCircuit_flatMap_diag
    (fun r : Fin q₁ ↦ cr1Layer q₁ q₂ r (2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))
    (fun r k ↦ Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) *
      ((((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 r).val : ℂ) *
        ((2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ)))
    (fun r ↦ evalCircuit_cr1Layer q₁ q₂ r
      (2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))
    (List.finRange q₁)
  have hcr2 := evalCircuit_flatMap_diag
    (fun p : {p : Fin q₁ × Fin q₁ // p.1 < p.2} ↦
      cr2Layer q₁ q₂ p.1.1 p.1.2 p.2
        (2 * Real.pi * ((b p.1.1 p.1.2 : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))
    (fun p k ↦ Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) *
      ((((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 p.1.1).val : ℂ) *
        (((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1 p.1.2).val : ℂ) *
        ((2 * Real.pi * ((b p.1.1 p.1.2 : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ)))
    (fun p ↦ evalCircuit_cr2Layer q₁ q₂ p.1.1 p.1.2 p.2
      (2 * Real.pi * ((b p.1.1 p.1.2 : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ)))
    (orderedPairs q₁)
  rw [hcr1, hcr2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  set x : Fin q₁ → ZMod 2 := (bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1
  set i₂ : ℂ := (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ)
  set α : ℂ := Complex.I * i₂ * ((2 * Real.pi / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ)
  rw [sum_finRange fun r ↦ Complex.I * i₂ * (((x r).val : ℂ) *
      ((2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ))]
  rw [sum_orderedPairs fun r r' ↦ Complex.I * i₂ *
      (((x r).val : ℂ) * ((x r').val : ℂ) *
        ((2 * Real.pi * ((b r r' : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ))]
  have h1 : (∑ r : Fin q₁, Complex.I * i₂ * (((x r).val : ℂ) *
      ((2 * Real.pi * ((a r : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ))) =
      α * ∑ r : Fin q₁, ((a r : ℤ) : ℂ) * ((x r).val : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [α, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have h2 : (∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      Complex.I * i₂ * (((x r).val : ℂ) * ((x r').val : ℂ) *
        ((2 * Real.pi * ((b r r' : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ) : ℝ) : ℂ))) =
      α * ∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        ((b r r' : ℤ) : ℂ) * ((x r).val : ℂ) * ((x r').val : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    simp only [α, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  rw [h1, h2]
  dsimp only [α]
  push_cast
  ring

private lemma ctrlPhaseMatrix_eq_diagonal (q₁ q₂ : ℕ) (E : (Fin q₁ → ZMod 2) → ℤ) (y : ℤ) :
    ctrlPhaseMatrix q₁ q₂ E y =
      Matrix.diagonal fun k : Fin (2 ^ (q₁ + q₂)) ↦
        Complex.exp (Complex.I * (((qubitSplitEquiv q₁ q₂).symm k).2.val : ℂ) *
          (2 * Real.pi *
            ((E ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1) - y : ℤ) : ℝ) /
            ((2 ^ q₂ : ℕ) : ℝ))) := by
  ext k₁ k₂
  change ((Matrix.of fun (p₁ p₂ : Fin (2 ^ q₁) × Fin (2 ^ q₂)) ↦
      if p₁.1 = p₂.1 then
        gilliamPhaseGate q₂
          (2 * Real.pi * ((E ((bitsToFin q₁).symm p₁.1) - y : ℤ) : ℝ) / ((2 ^ q₂ : ℕ) : ℝ))
          p₁.2 p₂.2
      else 0).submatrix (qubitSplitEquiv q₁ q₂).symm (qubitSplitEquiv q₁ q₂).symm) k₁ k₂ = _
  rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp [gilliamPhaseGate_apply]
  · simp only [hk, ↓reduceIte]
    have hne : (qubitSplitEquiv q₁ q₂).symm k₁ ≠ (qubitSplitEquiv q₁ q₂).symm k₂ :=
      fun h ↦ hk ((qubitSplitEquiv q₁ q₂).symm.injective h)
    by_cases h1 : ((qubitSplitEquiv q₁ q₂).symm k₁).1 = ((qubitSplitEquiv q₁ q₂).symm k₂).1
    · have h2 : ((qubitSplitEquiv q₁ q₂).symm k₁).2 ≠ ((qubitSplitEquiv q₁ q₂).symm k₂).2 :=
        fun h2' ↦ hne (Prod.ext h1 h2')
      simp [h1, gilliamPhaseGate_apply, h2]
    · simp [h1]

/-- **Gate-level decomposition of `ctrlPhaseMatrix`**: `quboPhaseCircuit q₁ q₂ c a b y`
implements `ctrlPhaseMatrix q₁ q₂ E y` for every quadratic QUBO objective
$E(\mathbf{x}) = c + \sum_r a_r x_r + \sum_{r < r'} b_{r, r'} x_r x_{r'}$. -/
theorem evalCircuit_quboPhaseCircuit_eq_ctrlPhaseMatrix (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (E : (Fin q₁ → ZMod 2) → ℤ)
    (hE : ∀ x : Fin q₁ → ZMod 2,
      E x = c + ∑ r : Fin q₁, a r * ((x r).val : ℤ) +
        ∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          b r r' * ((x r).val : ℤ) * ((x r').val : ℤ))
    (y : ℤ) :
    evalCircuit (quboPhaseCircuit q₁ q₂ c a b y) = ctrlPhaseMatrix q₁ q₂ E y := by
  rw [evalCircuit_quboPhaseCircuit_diag, ctrlPhaseMatrix_eq_diagonal]
  congr 1
  ext k
  congr 1
  rw [hE ((bitsToFin q₁).symm ((qubitSplitEquiv q₁ q₂).symm k).1)]
  push_cast
  ring

/-- **Gate-level decomposition of `gilliamStatePrepMatrix`**: `quboStatePrepCircuit q₁ q₂ c a b y`
implements Gilliam's state-preparation unitary $\mathbf{A}_y$ for every quadratic QUBO objective
$E(\mathbf{x}) = c + \sum_r a_r x_r + \sum_{r < r'} b_{r, r'} x_r x_{r'}$. -/
theorem evalCircuit_quboStatePrepCircuit_eq_gilliamStatePrepMatrix (q₁ q₂ : ℕ) (c : ℤ)
    (a : Fin q₁ → ℤ) (b : Fin q₁ → Fin q₁ → ℤ) (E : (Fin q₁ → ZMod 2) → ℤ)
    (hE : ∀ x : Fin q₁ → ZMod 2,
      E x = c + ∑ r : Fin q₁, a r * ((x r).val : ℤ) +
        ∑ r : Fin q₁, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          b r r' * ((x r).val : ℤ) * ((x r').val : ℤ))
    (y : ℤ) :
    evalCircuit (quboStatePrepCircuit q₁ q₂ c a b y) = gilliamStatePrepMatrix q₁ q₂ E y := by
  rw [quboStatePrepCircuit, evalCircuit_append, evalCircuit_append, evalCircuit_hLayer,
    evalCircuit_quboPhaseCircuit_eq_ctrlPhaseMatrix q₁ q₂ c a b E hE y,
    gilliamStatePrepMatrix_def]
  simp [GilliamGate.toMatrix, mul_assoc]

/-- Predicate picking out single-qubit Hadamard gates `H`. -/
def GilliamGate.isH {q₁ q₂ : ℕ} : GilliamGate q₁ q₂ → Bool
  | .hGate _ => true
  | _ => false

/-- Predicate picking out uncontrolled phase gates `R`. -/
def GilliamGate.isR {q₁ q₂ : ℕ} : GilliamGate q₁ q₂ → Bool
  | .rGate _ _ => true
  | _ => false

/-- Predicate picking out 1-controlled phase gates `1-CR`. -/
def GilliamGate.isCR1 {q₁ q₂ : ℕ} : GilliamGate q₁ q₂ → Bool
  | .cr1Gate _ _ _ => true
  | _ => false

/-- Predicate picking out 2-controlled phase gates `2-CR`. -/
def GilliamGate.isCR2 {q₁ q₂ : ℕ} : GilliamGate q₁ q₂ → Bool
  | .cr2Gate _ _ _ _ _ => true
  | _ => false

/-- Predicate picking out the `IQFT` block. -/
def GilliamGate.isIQFT {q₁ q₂ : ℕ} : GilliamGate q₁ q₂ → Bool
  | .iqftBlock => true
  | _ => false

@[simp]
lemma GilliamGate.isH_hGate {q₁ q₂ : ℕ} (b : Fin (q₁ + q₂)) :
    (GilliamGate.hGate b : GilliamGate q₁ q₂).isH = true := by rfl

@[simp]
lemma GilliamGate.isH_rGate {q₁ q₂ : ℕ} (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.rGate j θ : GilliamGate q₁ q₂).isH = false := by rfl

@[simp]
lemma GilliamGate.isH_cr1Gate {q₁ q₂ : ℕ} (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.cr1Gate r j θ : GilliamGate q₁ q₂).isH = false := by rfl

@[simp]
lemma GilliamGate.isH_cr2Gate {q₁ q₂ : ℕ} (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂)
    (θ : ℝ) :
    (GilliamGate.cr2Gate r r' hrr' j θ : GilliamGate q₁ q₂).isH = false := by rfl

@[simp]
lemma GilliamGate.isH_iqftBlock {q₁ q₂ : ℕ} :
    (GilliamGate.iqftBlock : GilliamGate q₁ q₂).isH = false := by rfl

@[simp]
lemma GilliamGate.isR_hGate {q₁ q₂ : ℕ} (b : Fin (q₁ + q₂)) :
    (GilliamGate.hGate b : GilliamGate q₁ q₂).isR = false := by rfl

@[simp]
lemma GilliamGate.isR_rGate {q₁ q₂ : ℕ} (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.rGate j θ : GilliamGate q₁ q₂).isR = true := by rfl

@[simp]
lemma GilliamGate.isR_cr1Gate {q₁ q₂ : ℕ} (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.cr1Gate r j θ : GilliamGate q₁ q₂).isR = false := by rfl

@[simp]
lemma GilliamGate.isR_cr2Gate {q₁ q₂ : ℕ} (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂)
    (θ : ℝ) :
    (GilliamGate.cr2Gate r r' hrr' j θ : GilliamGate q₁ q₂).isR = false := by rfl

@[simp]
lemma GilliamGate.isR_iqftBlock {q₁ q₂ : ℕ} :
    (GilliamGate.iqftBlock : GilliamGate q₁ q₂).isR = false := by rfl

@[simp]
lemma GilliamGate.isCR1_hGate {q₁ q₂ : ℕ} (b : Fin (q₁ + q₂)) :
    (GilliamGate.hGate b : GilliamGate q₁ q₂).isCR1 = false := by rfl

@[simp]
lemma GilliamGate.isCR1_rGate {q₁ q₂ : ℕ} (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.rGate j θ : GilliamGate q₁ q₂).isCR1 = false := by rfl

@[simp]
lemma GilliamGate.isCR1_cr1Gate {q₁ q₂ : ℕ} (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.cr1Gate r j θ : GilliamGate q₁ q₂).isCR1 = true := by rfl

@[simp]
lemma GilliamGate.isCR1_cr2Gate {q₁ q₂ : ℕ} (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂)
    (θ : ℝ) :
    (GilliamGate.cr2Gate r r' hrr' j θ : GilliamGate q₁ q₂).isCR1 = false := by rfl

@[simp]
lemma GilliamGate.isCR1_iqftBlock {q₁ q₂ : ℕ} :
    (GilliamGate.iqftBlock : GilliamGate q₁ q₂).isCR1 = false := by rfl

@[simp]
lemma GilliamGate.isCR2_hGate {q₁ q₂ : ℕ} (b : Fin (q₁ + q₂)) :
    (GilliamGate.hGate b : GilliamGate q₁ q₂).isCR2 = false := by rfl

@[simp]
lemma GilliamGate.isCR2_rGate {q₁ q₂ : ℕ} (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.rGate j θ : GilliamGate q₁ q₂).isCR2 = false := by rfl

@[simp]
lemma GilliamGate.isCR2_cr1Gate {q₁ q₂ : ℕ} (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.cr1Gate r j θ : GilliamGate q₁ q₂).isCR2 = false := by rfl

@[simp]
lemma GilliamGate.isCR2_cr2Gate {q₁ q₂ : ℕ} (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂)
    (θ : ℝ) :
    (GilliamGate.cr2Gate r r' hrr' j θ : GilliamGate q₁ q₂).isCR2 = true := by rfl

@[simp]
lemma GilliamGate.isCR2_iqftBlock {q₁ q₂ : ℕ} :
    (GilliamGate.iqftBlock : GilliamGate q₁ q₂).isCR2 = false := by rfl

@[simp]
lemma GilliamGate.isIQFT_hGate {q₁ q₂ : ℕ} (b : Fin (q₁ + q₂)) :
    (GilliamGate.hGate b : GilliamGate q₁ q₂).isIQFT = false := by rfl

@[simp]
lemma GilliamGate.isIQFT_rGate {q₁ q₂ : ℕ} (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.rGate j θ : GilliamGate q₁ q₂).isIQFT = false := by rfl

@[simp]
lemma GilliamGate.isIQFT_cr1Gate {q₁ q₂ : ℕ} (r : Fin q₁) (j : Fin q₂) (θ : ℝ) :
    (GilliamGate.cr1Gate r j θ : GilliamGate q₁ q₂).isIQFT = false := by rfl

@[simp]
lemma GilliamGate.isIQFT_cr2Gate {q₁ q₂ : ℕ} (r r' : Fin q₁) (hrr' : r < r') (j : Fin q₂)
    (θ : ℝ) :
    (GilliamGate.cr2Gate r r' hrr' j θ : GilliamGate q₁ q₂).isIQFT = false := by rfl

@[simp]
lemma GilliamGate.isIQFT_iqftBlock {q₁ q₂ : ℕ} :
    (GilliamGate.iqftBlock : GilliamGate q₁ q₂).isIQFT = true := by rfl

private lemma countP_flatMap {α β : Type*} (p : β → Bool) (f : α → List β) :
    ∀ l : List α, (l.flatMap f).countP p = (l.map fun a ↦ (f a).countP p).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, List.countP_append, countP_flatMap p f l]

private lemma countP_rLayer {q₁ q₂ : ℕ} (p : GilliamGate q₁ q₂ → Bool) (θ : ℝ) (b : Bool)
    (hp : ∀ j : Fin q₂, p (.rGate j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) = b) :
    (rLayer q₁ q₂ θ).countP p = if b then q₂ else 0 := by
  rw [rLayer, List.countP_map]
  have hcomp : (p ∘ fun j : Fin q₂ ↦ GilliamGate.rGate j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) =
      fun _ ↦ b := by
    ext j; exact hp j
  rw [hcomp]
  cases b <;> simp

private lemma countP_cr1Layer {q₁ q₂ : ℕ} (p : GilliamGate q₁ q₂ → Bool) (r : Fin q₁)
    (θ : ℝ) (b : Bool)
    (hp : ∀ j : Fin q₂, p (.cr1Gate r j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) = b) :
    (cr1Layer q₁ q₂ r θ).countP p = if b then q₂ else 0 := by
  rw [cr1Layer, List.countP_map]
  have hcomp : (p ∘ fun j : Fin q₂ ↦ GilliamGate.cr1Gate r j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) =
      fun _ ↦ b := by
    ext j; exact hp j
  rw [hcomp]
  cases b <;> simp

private lemma countP_cr2Layer {q₁ q₂ : ℕ} (p : GilliamGate q₁ q₂ → Bool)
    (r r' : Fin q₁) (hrr' : r < r') (θ : ℝ) (b : Bool)
    (hp : ∀ j : Fin q₂,
      p (.cr2Gate r r' hrr' j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) = b) :
    (cr2Layer q₁ q₂ r r' hrr' θ).countP p = if b then q₂ else 0 := by
  rw [cr2Layer, List.countP_map]
  have hcomp : (p ∘ fun j : Fin q₂ ↦
      GilliamGate.cr2Gate r r' hrr' j ((2 : ℝ) ^ (q₂ - 1 - j.val) * θ)) = fun _ ↦ b := by
    ext j; exact hp j
  rw [hcomp]
  cases b <;> simp

private lemma sum_map_const_nat {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp [Nat.succ_mul, Nat.add_comm]

/-- Exact Hadamard gate count of `quboStatePrepCircuit`: matches `gateCountH q₁ q₂` (Table II). -/
theorem countH_quboStatePrepCircuit_eq (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    (quboStatePrepCircuit q₁ q₂ c a b y).countP GilliamGate.isH = gateCountH q₁ q₂ := by
  rw [quboStatePrepCircuit, quboPhaseCircuit, List.countP_append, List.countP_append,
    List.countP_append, List.countP_append, List.countP_map, countP_flatMap, countP_flatMap]
  have hh : (GilliamGate.isH (q₁ := q₁) (q₂ := q₂) ∘ GilliamGate.hGate) = fun _ ↦ true := rfl
  rw [hh, countP_rLayer GilliamGate.isH _ false (fun _ ↦ rfl)]
  simp_rw [countP_cr1Layer GilliamGate.isH _ _ false (fun _ ↦ rfl),
    countP_cr2Layer GilliamGate.isH _ _ _ _ false (fun _ ↦ rfl)]
  rw [gateCountH_def]
  simp [GilliamGate.isH]

/-- Exact single-qubit phase gate count of `quboStatePrepCircuit`: matches `gateCountR q₂`
(Table II). -/
theorem countR_quboStatePrepCircuit_eq (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    (quboStatePrepCircuit q₁ q₂ c a b y).countP GilliamGate.isR = gateCountR q₂ := by
  rw [quboStatePrepCircuit, quboPhaseCircuit, List.countP_append, List.countP_append,
    List.countP_append, List.countP_append, List.countP_map, countP_flatMap, countP_flatMap]
  have hh : (GilliamGate.isR (q₁ := q₁) (q₂ := q₂) ∘ GilliamGate.hGate) = fun _ ↦ false := rfl
  rw [hh, countP_rLayer GilliamGate.isR _ true (fun _ ↦ rfl)]
  simp_rw [countP_cr1Layer GilliamGate.isR _ _ false (fun _ ↦ rfl),
    countP_cr2Layer GilliamGate.isR _ _ _ _ false (fun _ ↦ rfl)]
  rw [gateCountR_def]
  simp [GilliamGate.isR]

/-- Exact 1-controlled phase gate count of `quboStatePrepCircuit`: matches `gateCount1CR q₁ q₂`
(Table II). -/
theorem count1CR_quboStatePrepCircuit_eq (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    (quboStatePrepCircuit q₁ q₂ c a b y).countP GilliamGate.isCR1 = gateCount1CR q₁ q₂ := by
  rw [quboStatePrepCircuit, quboPhaseCircuit, List.countP_append, List.countP_append,
    List.countP_append, List.countP_append, List.countP_map, countP_flatMap, countP_flatMap]
  have hh : (GilliamGate.isCR1 (q₁ := q₁) (q₂ := q₂) ∘ GilliamGate.hGate) = fun _ ↦ false := rfl
  rw [hh, countP_rLayer GilliamGate.isCR1 _ false (fun _ ↦ rfl)]
  simp_rw [countP_cr1Layer GilliamGate.isCR1 _ _ true (fun _ ↦ rfl),
    countP_cr2Layer GilliamGate.isCR1 _ _ _ _ false (fun _ ↦ rfl)]
  rw [gateCount1CR_def]
  simp [GilliamGate.isCR1]

/-- Exact 2-controlled phase gate count of `quboStatePrepCircuit`: matches `gateCount2CR q₁ q₂`
(Table II). -/
theorem count2CR_quboStatePrepCircuit_eq (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    (quboStatePrepCircuit q₁ q₂ c a b y).countP GilliamGate.isCR2 = gateCount2CR q₁ q₂ := by
  rw [quboStatePrepCircuit, quboPhaseCircuit, List.countP_append, List.countP_append,
    List.countP_append, List.countP_append, List.countP_map, countP_flatMap, countP_flatMap]
  have hh : (GilliamGate.isCR2 (q₁ := q₁) (q₂ := q₂) ∘ GilliamGate.hGate) = fun _ ↦ false := rfl
  rw [hh, countP_rLayer GilliamGate.isCR2 _ false (fun _ ↦ rfl)]
  simp_rw [countP_cr1Layer GilliamGate.isCR2 _ _ false (fun _ ↦ rfl),
    countP_cr2Layer GilliamGate.isCR2 _ _ _ _ true (fun _ ↦ rfl)]
  rw [gateCount2CR_def]
  simp [orderedPairs_length, GilliamGate.isCR2]

/-- Exact IQFT block count of `quboStatePrepCircuit`: matches `gateCountIQFT` (`1`, Table II). -/
theorem countIQFT_quboStatePrepCircuit_eq (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    (quboStatePrepCircuit q₁ q₂ c a b y).countP GilliamGate.isIQFT = gateCountIQFT := by
  rw [quboStatePrepCircuit, quboPhaseCircuit, List.countP_append, List.countP_append,
    List.countP_append, List.countP_append, List.countP_map, countP_flatMap, countP_flatMap]
  have hh : (GilliamGate.isIQFT (q₁ := q₁) (q₂ := q₂) ∘ GilliamGate.hGate) = fun _ ↦ false := rfl
  rw [hh, countP_rLayer GilliamGate.isIQFT _ false (fun _ ↦ rfl)]
  simp_rw [countP_cr1Layer GilliamGate.isIQFT _ _ false (fun _ ↦ rfl),
    countP_cr2Layer GilliamGate.isIQFT _ _ _ _ false (fun _ ↦ rfl)]
  simp [GilliamGate.isIQFT, gateCountIQFT_eq]

/-- Exact total elementary gate count (excluding the IQFT block) of `quboStatePrepCircuit`:
matches `gateCountTotal q₁ q₂`. -/
theorem countElem_quboStatePrepCircuit_eq (q₁ q₂ : ℕ) (c : ℤ) (a : Fin q₁ → ℤ)
    (b : Fin q₁ → Fin q₁ → ℤ) (y : ℤ) :
    (quboStatePrepCircuit q₁ q₂ c a b y).countP (fun g ↦ !g.isIQFT) = gateCountTotal q₁ q₂ := by
  have hlen : (quboStatePrepCircuit q₁ q₂ c a b y).length =
      gateCountH q₁ q₂ + gateCountR q₂ + gateCount1CR q₁ q₂ + gateCount2CR q₁ q₂ +
        gateCountIQFT := by
    simp only [quboStatePrepCircuit, quboPhaseCircuit, List.length_append, List.length_map,
      List.length_finRange, List.length_flatMap, List.length_cons, List.length_nil]
    have hr : ∀ θ, (rLayer q₁ q₂ θ).length = q₂ := fun _ ↦ by simp [rLayer]
    have hcr1 : ∀ r θ, (cr1Layer q₁ q₂ r θ).length = q₂ := fun _ _ ↦ by simp [cr1Layer]
    have hcr2 : ∀ r r' hrr' θ, (cr2Layer q₁ q₂ r r' hrr' θ).length = q₂ :=
      fun _ _ _ _ ↦ by simp [cr2Layer]
    simp only [hr, hcr1, hcr2, sum_map_const_nat, List.length_finRange, orderedPairs_length,
      gateCountH_def, gateCountR_def, gateCount1CR_def, gateCount2CR_def, gateCountIQFT_eq]
    ring
  have hsplit := List.length_eq_countP_add_countP (l := quboStatePrepCircuit q₁ q₂ c a b y)
    (p := GilliamGate.isIQFT)
  have hpred : (fun a : GilliamGate q₁ q₂ ↦ decide (¬a.isIQFT = true)) = fun g ↦ !g.isIQFT := by
    ext g; cases g <;> rfl
  rw [hpred, countIQFT_quboStatePrepCircuit_eq, hlen] at hsplit
  rw [gateCountTotal_def]
  omega

/-- Penalty integer coefficient $\rho'' = \binom{M - 1}{2}(w - d/2)^l + 1$ for even `d`. -/
noncomputable def quboPenaltyCoeffFastInt (w M d : ℕ) : ℤ :=
  (Nat.choose (M - 1) 2 : ℤ) * ((w - d / 2 : ℕ) : ℤ) ^ quboExp w M d + 1

lemma quboPenaltyCoeffFastInt_def (w M d : ℕ) :
    quboPenaltyCoeffFastInt w M d =
      (Nat.choose (M - 1) 2 : ℤ) * ((w - d / 2 : ℕ) : ℤ) ^ quboExp w M d + 1 := by rfl

/-- Explicit elementary gate-level state-preparation circuit for the integer fast QUBO objective
`quboObjFastInt n w M d`. -/
noncomputable def fastQuboStatePrepCircuit (n w M d : ℕ) (y : ℤ) :
    List (GilliamGate (reducedCombNumVars n w d) (quboBitsFast n w M d)) :=
  let ρ'' := quboPenaltyCoeffFastInt w M d
  quboStatePrepCircuit (reducedCombNumVars n w d) (quboBitsFast n w M d)
    (ρ'' * ((M - 1 : ℕ) : ℤ) ^ 2)
    (fun _ ↦ ρ'' - 2 * ρ'' * ((M - 1 : ℕ) : ℤ))
    (fun r r' ↦
      (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^ quboExp w M d + 2 * ρ'')
    y

lemma fastQuboStatePrepCircuit_def (n w M d : ℕ) (y : ℤ) :
    fastQuboStatePrepCircuit n w M d y =
      let ρ'' := quboPenaltyCoeffFastInt w M d
      quboStatePrepCircuit (reducedCombNumVars n w d) (quboBitsFast n w M d)
        (ρ'' * ((M - 1 : ℕ) : ℤ) ^ 2)
        (fun _ ↦ ρ'' - 2 * ρ'' * ((M - 1 : ℕ) : ℤ))
        (fun r r' ↦
          (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^
            quboExp w M d + 2 * ρ'')
        y := by rfl

private lemma zmod2_val_sq (a : ZMod 2) : (a.val : ℤ) ^ 2 = (a.val : ℤ) := by
  fin_cases a <;> decide

private lemma int_sum_sq_eq_diag_add_two_upper {q : ℕ} (v : Fin q → ℤ) :
    (∑ r : Fin q, v r) ^ 2 = (∑ r : Fin q, v r ^ 2) +
      2 * ∑ r : Fin q, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'), v r * v r' := by
  rw [sq, Finset.sum_mul_sum]
  have hsplit : ∀ r : Fin q, (∑ r' : Fin q, v r * v r') =
      v r ^ 2 + (∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'), v r * v r') +
        (∑ r' ∈ Finset.univ.filter (fun r' ↦ r' < r), v r * v r') := by
    intro r
    have hpart : (Finset.univ : Finset (Fin q)) =
        insert r (Finset.univ.filter (fun r' ↦ r < r') ∪
          Finset.univ.filter (fun r' ↦ r' < r)) := by
      ext r'
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy r r' with h1 | rfl | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)
    have hdisj1 : r ∉ Finset.univ.filter (fun r' ↦ r < r') ∪
        Finset.univ.filter (fun r' ↦ r' < r) := by
      simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun r' ↦ r < r'))
        (Finset.univ.filter (fun r' ↦ r' < r)) := by
      rw [Finset.disjoint_left]
      intro r' h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [hpart, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
    rw [← sq (v r)]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym : (∑ r : Fin q, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' < r), v r * v r') =
      ∑ r : Fin q, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'), v r * v r' := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨r, r'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h; rfl
    · rintro ⟨r', r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨r, r'⟩, by simpa, rfl⟩
    · intro p _; dsimp; ring
  rw [hsym]
  ring

private lemma quboObjFastInt_eq_quadratic (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    let ρ'' := quboPenaltyCoeffFastInt w M d
    quboObjFastInt n w M d x =
      ρ'' * ((M - 1 : ℕ) : ℤ) ^ 2 +
        (∑ r : Fin (reducedCombNumVars n w d),
          (ρ'' - 2 * ρ'' * ((M - 1 : ℕ) : ℤ)) * ((x r).val : ℤ)) +
        ∑ r : Fin (reducedCombNumVars n w d),
          ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
            ((binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^
              quboExp w M d + 2 * ρ'') * ((x r).val : ℤ) * ((x r').val : ℤ) := by
  dsimp only
  rw [quboObjFastInt_def]
  set ρ'' : ℤ := quboPenaltyCoeffFastInt w M d
  set S : ℤ := ∑ r : Fin (reducedCombNumVars n w d), ((x r).val : ℤ)
  have hS_cast : ((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℤ) = S := by
    simp [S]
  have hS_sq : S ^ 2 = S + 2 * ∑ r : Fin (reducedCombNumVars n w d),
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'), ((x r).val : ℤ) * ((x r').val : ℤ) := by
    have h := int_sum_sq_eq_diag_add_two_upper (fun r ↦ ((x r).val : ℤ))
    have hdiag : (∑ r : Fin (reducedCombNumVars n w d), ((x r).val : ℤ) ^ 2) = S := by
      refine Finset.sum_congr rfl fun r _ ↦ zmod2_val_sq (x r)
    rw [hdiag] at h
    exact h
  have hlin : (∑ r : Fin (reducedCombNumVars n w d),
      (ρ'' - 2 * ρ'' * ((M - 1 : ℕ) : ℤ)) * ((x r).val : ℤ)) =
      (ρ'' - 2 * ρ'' * ((M - 1 : ℕ) : ℤ)) * S := by
    rw [← Finset.mul_sum]
  have hquad : (∑ r : Fin (reducedCombNumVars n w d),
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        ((binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^
          quboExp w M d + 2 * ρ'') * ((x r).val : ℤ) * ((x r').val : ℤ)) =
      (∑ r : Fin (reducedCombNumVars n w d),
        ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℤ) ^
            quboExp w M d * ((x r).val : ℤ) * ((x r').val : ℤ)) +
        2 * ρ'' * (∑ r : Fin (reducedCombNumVars n w d),
          ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
            ((x r).val : ℤ) * ((x r').val : ℤ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ by ring
  rw [hS_cast, hlin, hquad]
  have hρ'' : ρ'' = (Nat.choose (M - 1) 2 : ℤ) * ((w - d / 2 : ℕ) : ℤ) ^ quboExp w M d + 1 := rfl
  rw [← hρ'']
  linear_combination ρ'' * hS_sq

/-- **End-to-end elementary circuit decomposition for fast QUBO state preparation**:
`fastQuboStatePrepCircuit n w M d y` evaluates to `gilliamStatePrepMatrix` for `quboObjFastInt`
with exact Table II elementary gate counts. -/
theorem evalCircuit_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    evalCircuit (fastQuboStatePrepCircuit n w M d y) =
      gilliamStatePrepMatrix (reducedCombNumVars n w d) (quboBitsFast n w M d)
        (quboObjFastInt n w M d) y := by
  exact evalCircuit_quboStatePrepCircuit_eq_gilliamStatePrepMatrix _ _ _ _ _
    (quboObjFastInt n w M d) (quboObjFastInt_eq_quadratic n w M d) y

/-- Exact Hadamard gate count of `fastQuboStatePrepCircuit`: matches `gateCountH` (Table II). -/
theorem countH_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    (fastQuboStatePrepCircuit n w M d y).countP GilliamGate.isH =
      gateCountH (reducedCombNumVars n w d) (quboBitsFast n w M d) :=
  countH_quboStatePrepCircuit_eq _ _ _ _ _ y

/-- Exact single-qubit phase gate count of `fastQuboStatePrepCircuit`: matches `gateCountR`
(Table II). -/
theorem countR_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    (fastQuboStatePrepCircuit n w M d y).countP GilliamGate.isR =
      gateCountR (quboBitsFast n w M d) :=
  countR_quboStatePrepCircuit_eq _ _ _ _ _ y

/-- Exact 1-controlled phase gate count of `fastQuboStatePrepCircuit`: matches `gateCount1CR`
(Table II). -/
theorem count1CR_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    (fastQuboStatePrepCircuit n w M d y).countP GilliamGate.isCR1 =
      gateCount1CR (reducedCombNumVars n w d) (quboBitsFast n w M d) :=
  count1CR_quboStatePrepCircuit_eq _ _ _ _ _ y

/-- Exact 2-controlled phase gate count of `fastQuboStatePrepCircuit`: matches `gateCount2CR`
(Table II). -/
theorem count2CR_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    (fastQuboStatePrepCircuit n w M d y).countP GilliamGate.isCR2 =
      gateCount2CR (reducedCombNumVars n w d) (quboBitsFast n w M d) :=
  count2CR_quboStatePrepCircuit_eq _ _ _ _ _ y

/-- Exact IQFT block count of `fastQuboStatePrepCircuit`: matches `gateCountIQFT` (`1`,
Table II). -/
theorem countIQFT_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    (fastQuboStatePrepCircuit n w M d y).countP GilliamGate.isIQFT = gateCountIQFT :=
  countIQFT_quboStatePrepCircuit_eq _ _ _ _ _ y

/-- Exact total elementary gate count (excluding the IQFT block) of `fastQuboStatePrepCircuit`:
matches `gateCountTotal` (Table II). -/
theorem countElem_fastQuboStatePrepCircuit_eq (n w M d : ℕ) (y : ℤ) :
    (fastQuboStatePrepCircuit n w M d y).countP (fun g ↦ !g.isIQFT) =
      gateCountTotal (reducedCombNumVars n w d) (quboBitsFast n w M d) :=
  countElem_quboStatePrepCircuit_eq _ _ _ _ _ y

end CircuitDecomposition

end Papers.arxiv_2211_04637

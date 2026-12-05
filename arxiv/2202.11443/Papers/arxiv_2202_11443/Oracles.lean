module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansis Rosmanis, "Hybrid Quantum-Classical
   Search Algorithms", arXiv:2202.11443, https://arxiv.org/abs/2202.11443. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracles for Hybrid Quantum-Classical Search

Formalizes Definition 1 (Section 3.2, `main.tex:166-195`) of Ansis Rosmanis,
"Hybrid Quantum-Classical Search Algorithms" (`arXiv:2202.11443`):
the classical oracle `𝒪_x`, the pseudo-classical oracle `𝒫_x`, and the quantum oracle `𝒬_x`,
expressed via Kraus operators on the index register `Fin n` and target qubit `Bool`.

## Main definitions

* `Papers.arxiv_2202_11443.zeroInput`: the all-zeros input `x^(0) = 0^n`.
* `Papers.arxiv_2202_11443.classicalKraus` / `classicalOracle`: Kraus operators `O_{x,i}` and
  super-operator `𝒪_x` (`main.tex:169-172`).
* `Papers.arxiv_2202_11443.pseudoClassicalKraus` / `pseudoClassicalOracle`: Kraus operators
  `P_{x,b}` and super-operator `𝒫_x` (`main.tex:175-178`).
* `Papers.arxiv_2202_11443.quantumOracleMatrix` / `quantumOracle`: unitary operator `Q_x` and
  super-operator `𝒬_x` (`main.tex:181-184`).
* `Papers.arxiv_2202_11443.eMinus`: the phase-kickback qubit state `e_- = (|0⟩ - |1⟩) / √2`
  (`main.tex:225`).

## Main results

* `Papers.arxiv_2202_11443.sum_conjTranspose_mul_classicalKraus`: Kraus completeness of `O_{x,i}`.
* `Papers.arxiv_2202_11443.sum_conjTranspose_mul_pseudoClassicalKraus`: Kraus completeness of
  `P_{x,b}`.
* `Papers.arxiv_2202_11443.quantumOracleMatrix_mem_unitaryGroup`: `Q_x` is a `2n × 2n` unitary.
* `Papers.arxiv_2202_11443.isDensityMatrix_classicalOracle`,
  `isDensityMatrix_pseudoClassicalOracle`, `isDensityMatrix_quantumOracle`: all three oracles
  preserve density matrices.
* `Papers.arxiv_2202_11443.pseudoClassicalOracle_dephaseIndex`: `𝒫_x` simulates `𝒪_x` after
  measuring the index register in the standard basis (`main.tex:195`).
-/

public section

namespace Papers.arxiv_2202_11443

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-- The all-zeros `n`-bit input `x^(0) = 0^n` (`main.tex:297`). -/
def zeroInput (n : ℕ) : Fin n → Bool :=
  fun _ ↦ false

@[simp]
theorem zeroInput_apply (n : ℕ) (i : Fin n) : zeroInput n i = false := by
  rfl

/-- Kraus operator `O_{x,i} = |i⟩⟨i| ⊗ |x_i⟩` of the classical oracle (`main.tex:171`),
a `2n × n` matrix from the index register `Fin n` to the joint index-target register
`Fin n × Bool`. -/
def classicalKraus {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Matrix (Fin n × Bool) (Fin n) ℂ :=
  Matrix.of fun p j ↦ if p.1 = i ∧ j = i ∧ p.2 = x i then 1 else 0

/-- Coordinate formula for `classicalKraus`. -/
theorem classicalKraus_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (p : Fin n × Bool) (j : Fin n) :
    classicalKraus x i p j = if p.1 = i ∧ j = i ∧ p.2 = x i then 1 else 0 := by
  rfl

/-- Classical oracle super-operator `𝒪_x(ρ) = ∑_i O_{x,i} ρ O_{x,i}ᴴ` (`main.tex:169`). -/
def classicalOracle {n : ℕ} (x : Fin n → Bool) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℂ :=
  ∑ i : Fin n, classicalKraus x i * ρ * (classicalKraus x i)ᴴ

/-- Kraus operator `P_{x,b} = ∑_{i : x_i = b} |i⟩⟨i| ⊗ |b⟩` of the pseudo-classical oracle
(`main.tex:177`), a `2n × n` matrix from `Fin n` to `Fin n × Bool`. -/
def pseudoClassicalKraus {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    Matrix (Fin n × Bool) (Fin n) ℂ :=
  Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = b ∧ x j = b then 1 else 0

/-- Coordinate formula for `pseudoClassicalKraus`. -/
theorem pseudoClassicalKraus_apply {n : ℕ} (x : Fin n → Bool) (b : Bool)
    (p : Fin n × Bool) (j : Fin n) :
    pseudoClassicalKraus x b p j = if p.1 = j ∧ p.2 = b ∧ x j = b then 1 else 0 := by
  rfl

/-- Pseudo-classical oracle super-operator `𝒫_x(ρ) = ∑_b P_{x,b} ρ P_{x,b}ᴴ` (`main.tex:175`). -/
def pseudoClassicalOracle {n : ℕ} (x : Fin n → Bool) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℂ :=
  ∑ b : Bool, pseudoClassicalKraus x b * ρ * (pseudoClassicalKraus x b)ᴴ

/-- Quantum oracle operator `Q_x = ∑_{i,b} |i⟩⟨i| ⊗ |b ⊕ x_i⟩⟨b|` (`main.tex:183`),
a `2n × 2n` unitary matrix on the joint index-target register `Fin n × Bool`. -/
def quantumOracleMatrix {n : ℕ} (x : Fin n → Bool) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = xor q.2 (x q.1) then 1 else 0

/-- Coordinate formula for `quantumOracleMatrix`. -/
theorem quantumOracleMatrix_apply {n : ℕ} (x : Fin n → Bool) (p q : Fin n × Bool) :
    quantumOracleMatrix x p q = if p.1 = q.1 ∧ p.2 = xor q.2 (x q.1) then 1 else 0 := by
  rfl

/-- Quantum oracle super-operator `𝒬_x(σ) = Q_x σ Q_x` (`main.tex:181`). -/
def quantumOracle {n : ℕ} (x : Fin n → Bool) (σ : Matrix (Fin n × Bool) (Fin n × Bool) ℂ) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℂ :=
  quantumOracleMatrix x * σ * quantumOracleMatrix x

/-- Standard-basis dephasing (projective measurement) on the index register:
`ρ ↦ ∑_i |i⟩⟨i| ρ |i⟩⟨i|`. -/
def dephaseIndex {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i : Fin n, Matrix.single i i 1 * ρ * Matrix.single i i 1

/-- The phase-kickback qubit state `e_- = (|0⟩ - |1⟩) / √2` (`main.tex:225`). -/
noncomputable def eMinus : EuclideanSpace ℂ Bool :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket false - ket true)

/-- Value of `e_-` on `false` (`|0⟩`). -/
theorem eMinus_apply_false : eMinus.ofLp false = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp [eMinus, ket_apply]

/-- Value of `e_-` on `true` (`|1⟩`). -/
theorem eMinus_apply_true : eMinus.ofLp true = -(Real.sqrt 2 : ℂ)⁻¹ := by
  simp [eMinus, ket_apply]

/-- `e_-` is a unit vector. -/
theorem norm_eMinus : ‖eMinus‖ = 1 := by
  have hsq : ‖eMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, eMinus_apply_false, eMinus_apply_true, norm_neg, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg eMinus]

/-! ### Kraus completeness and CPTP properties -/

/-- `O_{x,i}ᴴ O_{x,i} = |i⟩⟨i|`. -/
theorem conjTranspose_mul_classicalKraus {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (classicalKraus x i)ᴴ * classicalKraus x i = Matrix.single i i 1 := by
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, classicalKraus_apply, Matrix.single,
    Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (x i)]
        · simp
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro r _ hr
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [Ne.symm hk, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hk]
  · simp only [Ne.symm hj, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hj]

/-- Kraus completeness `∑_i O_{x,i}ᴴ O_{x,i} = I` for the classical oracle. -/
theorem sum_conjTranspose_mul_classicalKraus {n : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, (classicalKraus x i)ᴴ * classicalKraus x i = 1 := by
  simp_rw [conjTranspose_mul_classicalKraus]
  ext j k
  simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
  by_cases h : j = k
  · subst h
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : ¬(i = j ∧ i = k) := fun hc ↦ h (hc.1.symm.trans hc.2)
    simp [this]

/-- `P_{x,b}ᴴ P_{x,b}` is the diagonal projector onto `{i : x_i = b}`. -/
theorem conjTranspose_mul_pseudoClassicalKraus {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    (pseudoClassicalKraus x b)ᴴ * pseudoClassicalKraus x b =
      Matrix.diagonal (fun i ↦ if x i = b then 1 else 0) := by
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, pseudoClassicalKraus_apply,
    Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : j = k
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single b]
      · by_cases hx : x j = b <;> simp [hx]
      · intro c _ hc; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp [h]
    · simp [hrj]

/-- Kraus completeness `∑_b P_{x,b}ᴴ P_{x,b} = I` for the pseudo-classical oracle. -/
theorem sum_conjTranspose_mul_pseudoClassicalKraus {n : ℕ} (x : Fin n → Bool) :
    ∑ b : Bool, (pseudoClassicalKraus x b)ᴴ * pseudoClassicalKraus x b = 1 := by
  simp_rw [conjTranspose_mul_pseudoClassicalKraus]
  ext j k
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_bool]
  by_cases h : j = k
  · subst h; cases x j <;> simp
  · simp [h]

/-- `Q_x` is Hermitian (`Q_xᴴ = Q_x`). -/
theorem quantumOracleMatrix_isHermitian {n : ℕ} (x : Fin n → Bool) :
    (quantumOracleMatrix x).IsHermitian := by
  ext p q
  cases p with
  | mk i b =>
    cases q with
    | mk j c =>
      simp only [conjTranspose_apply, quantumOracleMatrix_apply]
      by_cases h1 : i = j
      · subst h1
        cases b <;> cases c <;> cases x i <;> simp
      · have h2 : j ≠ i := Ne.symm h1
        simp [h1, h2]

/-- `Q_x` is an involution (`Q_x * Q_x = I`). -/
theorem quantumOracleMatrix_mul_self {n : ℕ} (x : Fin n → Bool) :
    quantumOracleMatrix x * quantumOracleMatrix x = 1 := by
  ext p q
  cases p with
  | mk i b =>
    cases q with
    | mk j c =>
      simp only [Matrix.mul_apply, quantumOracleMatrix_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      by_cases h1 : i = j
      · subst h1
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (xor b (x i))]
          · cases b <;> cases c <;> cases x i <;> simp
          · intro d _ hd
            have hne : b ≠ xor d (x i) := by
              intro h; apply hd; revert h; cases b <;> cases d <;> cases x i <;> decide
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro r _ hr
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          simp [Ne.symm hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hpq : (i, b) ≠ (j, c) := fun hp ↦ h1 (congrArg Prod.fst hp)
        simp only [hpq, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hir : i = r
        · subst hir; simp [h1]
        · simp [hir]

/-- `Q_x` is unitary (`Q_x ∈ unitaryGroup (Fin n × Bool) ℂ`, `main.tex:188`). -/
theorem quantumOracleMatrix_mem_unitaryGroup {n : ℕ} (x : Fin n → Bool) :
    quantumOracleMatrix x ∈ unitaryGroup (Fin n × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, (quantumOracleMatrix_isHermitian x).eq] using
    quantumOracleMatrix_mul_self x

/-- Any Kraus channel `∑_j K_j ρ K_jᴴ` with `∑_j K_jᴴ K_j = 1` preserves density matrices. -/
theorem isDensityMatrix_kraus {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (∑ j ∈ s, K j * ρ * (K j)ᴴ) := by
  refine ⟨?_, ?_⟩
  · refine Finset.sum_induction (fun j ↦ K j * ρ * (K j)ᴴ) Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero ?_
    intro j _
    exact hρ.posSemidef.mul_mul_conjTranspose_same (K j)
  · calc
      (∑ j ∈ s, K j * ρ * (K j)ᴴ).trace
          = ∑ j ∈ s, (K j * ρ * (K j)ᴴ).trace := Matrix.trace_sum _ _
      _ = ∑ j ∈ s, ((K j)ᴴ * K j * ρ).trace := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.trace_mul_cycle]
      _ = ((∑ j ∈ s, (K j)ᴴ * K j) * ρ).trace := by
            rw [← Matrix.trace_sum, Finset.sum_mul]
      _ = ρ.trace := by rw [hK, Matrix.one_mul]
      _ = 1 := hρ.trace_eq_one

/-- The classical oracle `𝒪_x` preserves density matrices. -/
theorem isDensityMatrix_classicalOracle {n : ℕ} (x : Fin n → Bool)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (classicalOracle x ρ) :=
  isDensityMatrix_kraus Finset.univ (classicalKraus x)
    (sum_conjTranspose_mul_classicalKraus x) hρ

/-- The pseudo-classical oracle `𝒫_x` preserves density matrices. -/
theorem isDensityMatrix_pseudoClassicalOracle {n : ℕ} (x : Fin n → Bool)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (pseudoClassicalOracle x ρ) :=
  isDensityMatrix_kraus Finset.univ (pseudoClassicalKraus x)
    (sum_conjTranspose_mul_pseudoClassicalKraus x) hρ

/-- The quantum oracle `𝒬_x` preserves density matrices. -/
theorem isDensityMatrix_quantumOracle {n : ℕ} (x : Fin n → Bool)
    {σ : Matrix (Fin n × Bool) (Fin n × Bool) ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (quantumOracle x σ) := by
  unfold quantumOracle
  rw [← (quantumOracleMatrix_isHermitian x).eq]
  simpa only [(quantumOracleMatrix_isHermitian x).eq] using
    hσ.conj_unitary (quantumOracleMatrix_mem_unitaryGroup x)

/-- Entrywise formula for standard-basis index dephasing. -/
theorem dephaseIndex_apply {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
    dephaseIndex ρ j k = if j = k then ρ j j else 0 := by
  unfold dephaseIndex
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
      · intro s _ hs; simp [Ne.symm hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr; simp [Ne.symm hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h0 : ∑ s : Fin n, (if i = j ∧ i = s then (1 : ℂ) else 0) * ρ s r = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [hi]
    rw [h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Entrywise formula for `O_{x,i} ρ O_{x,i}ᴴ`. -/
private theorem classicalKraus_conj_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Bool) :
    (classicalKraus x i * ρ * (classicalKraus x i)ᴴ) p q =
      if p.1 = i ∧ q.1 = i ∧ p.2 = x i ∧ q.2 = x i then ρ i i else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, classicalKraus_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · by_cases hp1 : p.1 = i <;> by_cases hp2 : p.2 = x i <;>
        by_cases hq1 : q.1 = i <;> by_cases hq2 : q.2 = x i <;>
        simp [hp1, hp2, hq1, hq2]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Entrywise formula for `P_{x,b} ρ P_{x,b}ᴴ`. -/
private theorem pseudoClassicalKraus_conj_apply {n : ℕ} (x : Fin n → Bool) (b : Bool)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Bool) :
    (pseudoClassicalKraus x b * ρ * (pseudoClassicalKraus x b)ᴴ) p q =
      if p.2 = b ∧ x p.1 = b ∧ q.2 = b ∧ x q.1 = b then ρ p.1 q.1 else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, pseudoClassicalKraus_apply]
  rw [Finset.sum_eq_single q.1]
  · rw [Finset.sum_eq_single p.1]
    · by_cases hp2 : p.2 = b <;> by_cases hxp : x p.1 = b <;>
        by_cases hq2 : q.2 = b <;> by_cases hxq : x q.1 = b <;>
        simp [hp2, hxp, hq2, hxq]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro j _ hj; simp [Ne.symm hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Measuring the index register in the standard basis and then applying `𝒫_x`
simulates the classical oracle `𝒪_x` (`main.tex:195`). -/
theorem pseudoClassicalOracle_dephaseIndex {n : ℕ} (x : Fin n → Bool)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    pseudoClassicalOracle x (dephaseIndex ρ) = classicalOracle x ρ := by
  ext p q
  unfold pseudoClassicalOracle classicalOracle
  simp only [Matrix.sum_apply, pseudoClassicalKraus_conj_apply, classicalKraus_conj_apply,
    dephaseIndex_apply]
  rw [Finset.sum_eq_single (x p.1)]
  · rw [Finset.sum_eq_single p.1]
    · by_cases hpq : p.1 = q.1
      · rw [← hpq]
        by_cases h2 : p.2 = x p.1 <;> by_cases h3 : q.2 = x p.1 <;> simp [h2, h3]
      · simp [hpq, Ne.symm hpq]
    · intro i _ hi
      have : ¬(p.1 = i ∧ q.1 = i ∧ p.2 = x i ∧ q.2 = x i) := fun hc ↦ hi hc.1.symm
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro b _ hb
    have : ¬(p.2 = b ∧ x p.1 = b ∧ q.2 = b ∧ x q.1 = b) := fun hc ↦ hb hc.2.1.symm
    simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Specializations on `x^(0)` and `x^(k)` -/

/-- For the all-zeros input `x^(0)`, `P_{0,1} = 0` (`main.tex:331`). -/
theorem pseudoClassicalKraus_zeroInput_true (n : ℕ) :
    pseudoClassicalKraus (zeroInput n) true = 0 := by
  ext p j
  simp [pseudoClassicalKraus_apply, zeroInput_apply]

/-- For the all-zeros input `x^(0)`, `Q_0 = I` (`main.tex:437`). -/
theorem quantumOracleMatrix_zeroInput (n : ℕ) :
    quantumOracleMatrix (zeroInput n) = 1 := by
  ext p q
  simp only [quantumOracleMatrix_apply, zeroInput_apply, Bool.xor_false, Matrix.one_apply,
    Prod.ext_iff]

/-- On `x^(0)`, `𝒫_0(ρ) = P_{0,0} ρ P_{0,0}ᴴ` (single Kraus term, preserving purity;
`main.tex:331`). -/
theorem pseudoClassicalOracle_zeroInput (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    pseudoClassicalOracle (zeroInput n) ρ =
      pseudoClassicalKraus (zeroInput n) false * ρ *
        (pseudoClassicalKraus (zeroInput n) false)ᴴ := by
  simp [pseudoClassicalOracle, pseudoClassicalKraus_zeroInput_true]

end Papers.arxiv_2202_11443

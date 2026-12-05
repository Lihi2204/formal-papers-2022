module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

/-!
# Core Rate Classes, Generators, and Hamiltonians for Birth and Death Processes

Shared rate-positivity predicates, tridiagonal generator and Hamiltonian matrices, semi-infinite
difference operators, and stationary distributions on `Fin (N + 1)` and `ℕ` for `arXiv:2212.10710`
(`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.IsFinBirthDeathRates`,
  `Papers.arxiv_2212_10710.IsNatBirthDeathRates`,
  `Papers.arxiv_2212_10710.IsSummableNatBirthDeathRates`,
  `Papers.arxiv_2212_10710.IsFinDiscreteBirthDeathRates`,
  `Papers.arxiv_2212_10710.IsNatDiscreteBirthDeathRates`: reflecting boundary and positivity
  conditions for finite (`Fin (N + 1)`) and semi-infinite (`ℕ`) continuous- and discrete-time
  birth and death rates.
* `Papers.arxiv_2212_10710.finPhi0`, `Papers.arxiv_2212_10710.natPhi0`,
  `Papers.arxiv_2212_10710.finPhiDiag`, `Papers.arxiv_2212_10710.finBDGenerator`,
  `Papers.arxiv_2212_10710.natBDGeneratorApply`,
  `Papers.arxiv_2212_10710.finQuantumHamiltonian`,
  `Papers.arxiv_2212_10710.natQuantumHamiltonianApply`,
  `Papers.arxiv_2212_10710.finFactorA`, `Papers.arxiv_2212_10710.natFactorAApply`,
  `Papers.arxiv_2212_10710.finDualHamiltonian`,
  `Papers.arxiv_2212_10710.finDiffOp`, `Papers.arxiv_2212_10710.natDiffOp`: ground-state ratio
  root `φ₀`, similarity matrix `Φ`, classical generator `L`, quantum Hamiltonian `ℋ`, bidiagonal
  factor `𝒜`, dual matrix `ℋ̃`, and second-order difference operators.
* `Papers.arxiv_2212_10710.finNormConst0`, `Papers.arxiv_2212_10710.natNormConst0`,
  `Papers.arxiv_2212_10710.finStationaryDist`, `Papers.arxiv_2212_10710.natStationaryDist`:
  normalization constant `d₀` and stationary distribution `π(x) = d₀² φ₀(x)²`.
* `Papers.arxiv_2212_10710.finTransitionMatrix`, `Papers.arxiv_2212_10710.finSymTransition`,
  `Papers.arxiv_2212_10710.finDiscreteHamiltonian`,
  `Papers.arxiv_2212_10710.natTransitionApply`, `Papers.arxiv_2212_10710.natSymTransitionApply`,
  `Papers.arxiv_2212_10710.natDiscreteHamiltonianApply`: discrete-time Markov transition `K`,
  symmetrized `𝒯`, and discrete quantum Hamiltonian `ℋᵈ = 1 - 𝒯`.

## Source correspondence

* `main.tex` (`arXiv:2212.10710`):
  - Section 2: `\eqref{GVx}`, `\eqref{bdcond1}`, `\eqref{BDeq}`,
    `\eqref{LBDdef}`, `\eqref{phi0def}`, `\eqref{Phidef}`, `\eqref{LBDHrel}`–`\eqref{Hdef3}`,
    `\eqref{Adef}`, `\eqref{htdef}`–`\eqref{htdef2}`, `\eqref{hteig2}`, `\eqref{pidef}`.
  - Section 3: `\eqref{bdcond2}`, `\eqref{KBDdef}`, `\eqref{dpidef}`,
    `\eqref{Tdef}`, `\eqref{Hddef}`–`\eqref{Hddef2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset
open scoped ENNReal BigOperators Matrix

/-! ### Section 1: Rate Positivity and Reflecting Boundary Predicates -/

/-- Reflecting boundary and interior positivity conditions on finite state space `Fin (N + 1)`:
`B(x) > 0` for `x < N`, `B(N) = 0`, `D(0) = 0`, and `D(x) > 0` for `0 < x`. -/
def IsFinBirthDeathRates {N : ℕ} (B D : Fin (N + 1) → ℝ) : Prop :=
  (∀ x : Fin (N + 1), x.1 < N → 0 < B x) ∧
    B (Fin.last N) = 0 ∧
    D 0 = 0 ∧
    ∀ x : Fin (N + 1), 0 < x.1 → 0 < D x

@[simp]
theorem isFinBirthDeathRates_iff {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    IsFinBirthDeathRates B D ↔
      (∀ x : Fin (N + 1), x.1 < N → 0 < B x) ∧
        B (Fin.last N) = 0 ∧
        D 0 = 0 ∧
        ∀ x : Fin (N + 1), 0 < x.1 → 0 < D x := by
  rfl

/-- Birth rates are nonnegative everywhere under `IsFinBirthDeathRates`. -/
theorem IsFinBirthDeathRates.B_nonneg {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (h : IsFinBirthDeathRates B D) (x : Fin (N + 1)) : 0 ≤ B x := by
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ x.2) with hlt | heq
  · exact (h.1 x hlt).le
  · rw [show x = Fin.last N from Fin.ext heq, h.2.1]

/-- Death rates are nonnegative everywhere under `IsFinBirthDeathRates`. -/
theorem IsFinBirthDeathRates.D_nonneg {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (h : IsFinBirthDeathRates B D) (x : Fin (N + 1)) : 0 ≤ D x := by
  rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
  · rw [show x = 0 from Fin.ext h0, h.2.2.1]
  · exact (h.2.2.2 x hpos).le

/-- Reflecting boundary and positivity conditions on semi-infinite state space `ℕ`:
`B(x) > 0` for all `x`, `D(0) = 0`, and `D(x) > 0` for all `x > 0`. -/
def IsNatBirthDeathRates (B D : ℕ → ℝ) : Prop :=
  (∀ x : ℕ, 0 < B x) ∧ D 0 = 0 ∧ ∀ x : ℕ, 0 < x → 0 < D x

@[simp]
theorem isNatBirthDeathRates_iff (B D : ℕ → ℝ) :
    IsNatBirthDeathRates B D ↔
      (∀ x : ℕ, 0 < B x) ∧ D 0 = 0 ∧ ∀ x : ℕ, 0 < x → 0 < D x := by
  rfl

/-- Semi-infinite birth rates are nonnegative under `IsNatBirthDeathRates`. -/
theorem IsNatBirthDeathRates.B_nonneg {B D : ℕ → ℝ} (h : IsNatBirthDeathRates B D) (x : ℕ) :
    0 ≤ B x :=
  (h.1 x).le

/-- Semi-infinite death rates are nonnegative under `IsNatBirthDeathRates`. -/
theorem IsNatBirthDeathRates.D_nonneg {B D : ℕ → ℝ} (h : IsNatBirthDeathRates B D) (x : ℕ) :
    0 ≤ D x := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · rw [h.2.1]
  · exact (h.2.2 x hpos).le

/-! ### Section 2: Ground-State Ratio Root `φ₀`, Matrices `Φ`, `L`, `ℋ`, `𝒜`, `ℋ̃`, and `π` -/

/-- Step ratio `B(y) / D(y + 1)` on `Fin (N + 1)` for `y < N` (`1` outside). -/
def finRateRatio {N : ℕ} (B D : Fin (N + 1) → ℝ) (y : ℕ) : ℝ :=
  if hy : y < N then B ⟨y, Nat.lt_succ_of_lt hy⟩ / D ⟨y + 1, Nat.succ_lt_succ hy⟩ else 1

theorem finRateRatio_of_lt {N : ℕ} (B D : Fin (N + 1) → ℝ) {y : ℕ} (hy : y < N) :
    finRateRatio B D y = B ⟨y, Nat.lt_succ_of_lt hy⟩ / D ⟨y + 1, Nat.succ_lt_succ hy⟩ := by
  simp [finRateRatio, hy]

/-- Positive ratio product `φ₀(x) = √(∏_{y=0}^{x-1} B(y) / D(y + 1))` on `Fin (N + 1)`. -/
def finPhi0 {N : ℕ} (B D : Fin (N + 1) → ℝ) (x : Fin (N + 1)) : ℝ :=
  √(∏ y ∈ Finset.range x.1, finRateRatio B D y)

theorem finPhi0_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finPhi0 B D = fun x ↦ √(∏ y ∈ Finset.range x.1, finRateRatio B D y) := by
  rfl

@[simp]
theorem finPhi0_zero {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finPhi0 B D 0 = 1 := by
  simp [finPhi0]

/-- One-step ratio recurrence `φ₀(k + 1) = φ₀(k) √(B(k)) / √(D(k + 1))` on `Fin (N + 1)`. -/
theorem finPhi0_succ {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) {k : ℕ} (hk : k + 1 < N + 1) :
    finPhi0 B D ⟨k + 1, hk⟩ =
      finPhi0 B D ⟨k, Nat.lt_of_succ_lt hk⟩ *
        (√(B ⟨k, Nat.lt_of_succ_lt hk⟩) / √(D ⟨k + 1, hk⟩)) := by
  have hkN : k < N := Nat.lt_of_succ_lt_succ hk
  have hprod : 0 ≤ ∏ y ∈ Finset.range k, finRateRatio B D y := by
    refine Finset.prod_nonneg fun y hy ↦ ?_
    have hyN : y < N := Nat.lt_trans (Finset.mem_range.mp hy) hkN
    rw [finRateRatio_of_lt B D hyN]
    exact div_nonneg (hBD.1 _ hyN).le (hBD.2.2.2 _ (Nat.succ_pos y)).le
  simp only [finPhi0, Finset.prod_range_succ, finRateRatio_of_lt B D hkN]
  rw [Real.sqrt_mul hprod, Real.sqrt_div (hBD.1 _ hkN).le]

/-- Strict positivity of `φ₀(x)` on `Fin (N + 1)`. -/
theorem finPhi0_pos {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    0 < finPhi0 B D x := by
  rcases x with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ m ih =>
    rw [finPhi0_succ B D hBD hk]
    exact mul_pos (ih (Nat.lt_of_succ_lt hk))
      (div_pos (Real.sqrt_pos.mpr (hBD.1 _ (Nat.lt_of_succ_lt_succ hk)))
        (Real.sqrt_pos.mpr (hBD.2.2.2 _ (Nat.succ_pos m))))

/-- Exact square formula `φ₀(x)² = ∏_{y=0}^{x-1} B(y) / D(y + 1)` on `Fin (N + 1)`. -/
theorem finPhi0_sq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    finPhi0 B D x ^ 2 = ∏ y ∈ Finset.range x.1, finRateRatio B D y := by
  rw [finPhi0, Real.sq_sqrt]
  refine Finset.prod_nonneg fun y hy ↦ ?_
  have hyN : y < N := Nat.lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.le_of_lt_succ x.2)
  rw [finRateRatio_of_lt B D hyN]
  exact div_nonneg (hBD.1 _ hyN).le (hBD.2.2.2 _ (Nat.succ_pos y)).le

/-- Positive ratio product `φ₀(x) = √(∏_{y=0}^{x-1} B(y) / D(y + 1))` on `ℕ`. -/
def natPhi0 (B D : ℕ → ℝ) (x : ℕ) : ℝ :=
  √(∏ y ∈ Finset.range x, B y / D (y + 1))

theorem natPhi0_def (B D : ℕ → ℝ) :
    natPhi0 B D = fun x ↦ √(∏ y ∈ Finset.range x, B y / D (y + 1)) := by
  rfl

@[simp]
theorem natPhi0_zero (B D : ℕ → ℝ) : natPhi0 B D 0 = 1 := by
  simp [natPhi0]

/-- One-step ratio recurrence `φ₀(x + 1) = φ₀(x) √(B(x)) / √(D(x + 1))` on `ℕ`. -/
theorem natPhi0_succ (B D : ℕ → ℝ) (hBD : IsNatBirthDeathRates B D) (x : ℕ) :
    natPhi0 B D (x + 1) = natPhi0 B D x * (√(B x) / √(D (x + 1))) := by
  have hprod : 0 ≤ ∏ y ∈ Finset.range x, B y / D (y + 1) :=
    Finset.prod_nonneg fun y _ ↦ div_nonneg (hBD.1 y).le (hBD.2.2 (y + 1) (Nat.succ_pos y)).le
  rw [natPhi0, natPhi0, Finset.prod_range_succ, Real.sqrt_mul hprod, Real.sqrt_div (hBD.1 x).le]

/-- Strict positivity of `φ₀(x)` on `ℕ`. -/
theorem natPhi0_pos {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D) (x : ℕ) :
    0 < natPhi0 B D x := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [natPhi0_succ B D hBD k]
    exact mul_pos ih (div_pos (Real.sqrt_pos.mpr (hBD.1 k))
      (Real.sqrt_pos.mpr (hBD.2.2 (k + 1) (Nat.succ_pos k))))

/-- Exact square formula `φ₀(x)² = ∏_{y=0}^{x-1} B(y) / D(y + 1)` on `ℕ`. -/
theorem natPhi0_sq {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D) (x : ℕ) :
    natPhi0 B D x ^ 2 = ∏ y ∈ Finset.range x, B y / D (y + 1) := by
  rw [natPhi0, Real.sq_sqrt]
  exact Finset.prod_nonneg fun y _ ↦ div_nonneg (hBD.1 y).le (hBD.2.2 (y + 1) (Nat.succ_pos y)).le

/-- Semi-infinite birth and death rates with square-summable `φ₀ ∈ ℓ²(ℕ)`. -/
def IsSummableNatBirthDeathRates (B D : ℕ → ℝ) : Prop :=
  IsNatBirthDeathRates B D ∧ Memℓp (natPhi0 B D) 2

@[simp]
theorem isSummableNatBirthDeathRates_iff (B D : ℕ → ℝ) :
    IsSummableNatBirthDeathRates B D ↔
      IsNatBirthDeathRates B D ∧ Memℓp (natPhi0 B D) 2 := by
  rfl

/-- Diagonal similarity matrix `Φ = diag(φ₀)` on `Fin (N + 1)`. -/
def finPhiDiag {N : ℕ} (B D : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (finPhi0 B D)

theorem finPhiDiag_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finPhiDiag B D = Matrix.diagonal (finPhi0 B D) := by
  rfl

@[simp]
theorem finPhiDiag_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finPhiDiag B D x y = if x = y then finPhi0 B D x else 0 := by
  simp [finPhiDiag, Matrix.diagonal]

/-- Classical continuous-time tridiagonal birth-and-death generator `L` on `Fin (N + 1)`. -/
def finBDGenerator {N : ℕ} (B D : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then -(B x + D x)
    else if x.1 = y.1 + 1 then B y
    else if y.1 = x.1 + 1 then D y
    else 0

theorem finBDGenerator_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finBDGenerator B D = Matrix.of fun x y ↦
      if x.1 = y.1 then -(B x + D x)
      else if x.1 = y.1 + 1 then B y
      else if y.1 = x.1 + 1 then D y
      else 0 := by
  rfl

@[simp]
theorem finBDGenerator_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finBDGenerator B D x y =
      if x.1 = y.1 then -(B x + D x)
      else if x.1 = y.1 + 1 then B y
      else if y.1 = x.1 + 1 then D y
      else 0 := by
  rfl

/-- Semi-infinite classical continuous-time birth-and-death generator action `(L P)(x)` on `ℕ`. -/
def natBDGeneratorApply (B D P : ℕ → ℝ) (x : ℕ) : ℝ :=
  -(B x + D x) * P x + (if x = 0 then 0 else B (x - 1) * P (x - 1)) + D (x + 1) * P (x + 1)

theorem natBDGeneratorApply_def (B D P : ℕ → ℝ) :
    natBDGeneratorApply B D P = fun x ↦
      -(B x + D x) * P x + (if x = 0 then 0 else B (x - 1) * P (x - 1)) +
        D (x + 1) * P (x + 1) := by
  rfl

@[simp]
theorem natBDGeneratorApply_apply (B D P : ℕ → ℝ) (x : ℕ) :
    natBDGeneratorApply B D P x =
      -(B x + D x) * P x + (if x = 0 then 0 else B (x - 1) * P (x - 1)) +
        D (x + 1) * P (x + 1) := by
  rfl

/-- Quantum Hamiltonian matrix `ℋ` of a finite continuous-time birth and death process. -/
def finQuantumHamiltonian {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then B x + D x
    else if x.1 = y.1 + 1 then -√(B y * D x)
    else if y.1 = x.1 + 1 then -√(B x * D y)
    else 0

theorem finQuantumHamiltonian_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finQuantumHamiltonian B D = Matrix.of fun x y ↦
      if x.1 = y.1 then B x + D x
      else if x.1 = y.1 + 1 then -√(B y * D x)
      else if y.1 = x.1 + 1 then -√(B x * D y)
      else 0 := by
  rfl

@[simp]
theorem finQuantumHamiltonian_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finQuantumHamiltonian B D x y =
      if x.1 = y.1 then B x + D x
      else if x.1 = y.1 + 1 then -√(B y * D x)
      else if y.1 = x.1 + 1 then -√(B x * D y)
      else 0 := by
  rfl

/-- Semi-infinite quantum Hamiltonian action `(ℋ u)(x)` on `ℕ`. -/
def natQuantumHamiltonianApply (B D u : ℕ → ℝ) (x : ℕ) : ℝ :=
  (B x + D x) * u x -
    (if x = 0 then 0 else √(B (x - 1) * D x) * u (x - 1)) -
    √(B x * D (x + 1)) * u (x + 1)

theorem natQuantumHamiltonianApply_def (B D u : ℕ → ℝ) :
    natQuantumHamiltonianApply B D u = fun x ↦
      (B x + D x) * u x -
        (if x = 0 then 0 else √(B (x - 1) * D x) * u (x - 1)) -
        √(B x * D (x + 1)) * u (x + 1) := by
  rfl

@[simp]
theorem natQuantumHamiltonianApply_apply (B D u : ℕ → ℝ) (x : ℕ) :
    natQuantumHamiltonianApply B D u x =
      (B x + D x) * u x -
        (if x = 0 then 0 else √(B (x - 1) * D x) * u (x - 1)) -
        √(B x * D (x + 1)) * u (x + 1) := by
  rfl

/-- Upper-bidiagonal factorization matrix `𝒜` satisfying `ℋ = 𝒜ᵀ 𝒜` on `Fin (N + 1)`. -/
def finFactorA {N : ℕ} (B D : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then √(B x)
    else if y.1 = x.1 + 1 then -√(D y)
    else 0

theorem finFactorA_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finFactorA B D = Matrix.of fun x y ↦
      if x.1 = y.1 then √(B x)
      else if y.1 = x.1 + 1 then -√(D y)
      else 0 := by
  rfl

@[simp]
theorem finFactorA_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finFactorA B D x y =
      if x.1 = y.1 then √(B x)
      else if y.1 = x.1 + 1 then -√(D y)
      else 0 := by
  rfl

/-- Semi-infinite bidiagonal operator action `(𝒜 u)(x) = √(B(x)) u(x) - √(D(x + 1)) u(x + 1)`. -/
def natFactorAApply (B D u : ℕ → ℝ) (x : ℕ) : ℝ :=
  √(B x) * u x - √(D (x + 1)) * u (x + 1)

theorem natFactorAApply_def (B D u : ℕ → ℝ) :
    natFactorAApply B D u = fun x ↦ √(B x) * u x - √(D (x + 1)) * u (x + 1) := by
  rfl

@[simp]
theorem natFactorAApply_apply (B D u : ℕ → ℝ) (x : ℕ) :
    natFactorAApply B D u x = √(B x) * u x - √(D (x + 1)) * u (x + 1) := by
  rfl

/-- Dual similarity-transformed tridiagonal matrix `ℋ̃ = Φ⁻¹ ℋ Φ` on `Fin (N + 1)`. -/
def finDualHamiltonian {N : ℕ} (B D : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then B x + D x
    else if y.1 = x.1 + 1 then -B x
    else if x.1 = y.1 + 1 then -D x
    else 0

theorem finDualHamiltonian_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finDualHamiltonian B D = Matrix.of fun x y ↦
      if x.1 = y.1 then B x + D x
      else if y.1 = x.1 + 1 then -B x
      else if x.1 = y.1 + 1 then -D x
      else 0 := by
  rfl

@[simp]
theorem finDualHamiltonian_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finDualHamiltonian B D x y =
      if x.1 = y.1 then B x + D x
      else if y.1 = x.1 + 1 then -B x
      else if x.1 = y.1 + 1 then -D x
      else 0 := by
  rfl

/-- Second-order difference operator `B(x)(v(x) - v(x + 1)) + D(x)(v(x) - v(x - 1))`
on `Fin (N + 1)`. -/
def finDiffOp {N : ℕ} (B D v : Fin (N + 1) → ℝ) (x : Fin (N + 1)) : ℝ :=
  (if hx : x.1 < N then B x * (v x - v ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) else 0) +
    if 0 < x.1 then D x * (v x - v ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩) else 0

theorem finDiffOp_def {N : ℕ} (B D v : Fin (N + 1) → ℝ) :
    finDiffOp B D v = fun x ↦
      (if hx : x.1 < N then B x * (v x - v ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) else 0) +
        if 0 < x.1 then D x * (v x - v ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩)
          else 0 := by
  rfl

@[simp]
theorem finDiffOp_apply {N : ℕ} (B D v : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finDiffOp B D v x =
      (if hx : x.1 < N then B x * (v x - v ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) else 0) +
        if 0 < x.1 then D x * (v x - v ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩)
          else 0 := by
  rfl

/-- Second-order difference operator `B(x)(v(x) - v(x + 1)) + D(x)(v(x) - v(x - 1))` on `ℕ`. -/
def natDiffOp (B D v : ℕ → ℝ) (x : ℕ) : ℝ :=
  B x * (v x - v (x + 1)) + if x = 0 then 0 else D x * (v x - v (x - 1))

theorem natDiffOp_def (B D v : ℕ → ℝ) :
    natDiffOp B D v = fun x ↦
      B x * (v x - v (x + 1)) + if x = 0 then 0 else D x * (v x - v (x - 1)) := by
  rfl

@[simp]
theorem natDiffOp_apply (B D v : ℕ → ℝ) (x : ℕ) :
    natDiffOp B D v x =
      B x * (v x - v (x + 1)) + if x = 0 then 0 else D x * (v x - v (x - 1)) := by
  rfl

/-- Ground-state normalization constant `d₀ = (∑_{x ∈ Fin (N + 1)} φ₀(x)²)⁻¹/²`. -/
def finNormConst0 {N : ℕ} (B D : Fin (N + 1) → ℝ) : ℝ :=
  1 / √(∑ x : Fin (N + 1), finPhi0 B D x ^ 2)

theorem finNormConst0_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finNormConst0 B D = 1 / √(∑ x : Fin (N + 1), finPhi0 B D x ^ 2) := by
  rfl

/-- Stationary probability distribution `π(x) = d₀² φ₀(x)²` on `Fin (N + 1)`. -/
def finStationaryDist {N : ℕ} (B D : Fin (N + 1) → ℝ) (x : Fin (N + 1)) : ℝ :=
  finNormConst0 B D ^ 2 * finPhi0 B D x ^ 2

theorem finStationaryDist_def {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finStationaryDist B D = fun x ↦ finNormConst0 B D ^ 2 * finPhi0 B D x ^ 2 := by
  rfl

@[simp]
theorem finStationaryDist_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finStationaryDist B D x = finNormConst0 B D ^ 2 * finPhi0 B D x ^ 2 := by
  rfl

/-- Semi-infinite ground-state normalization constant `d₀ = (∑'_{x : ℕ} φ₀(x)²)⁻¹/²`. -/
def natNormConst0 (B D : ℕ → ℝ) : ℝ :=
  1 / √(∑' x : ℕ, natPhi0 B D x ^ 2)

theorem natNormConst0_def (B D : ℕ → ℝ) :
    natNormConst0 B D = 1 / √(∑' x : ℕ, natPhi0 B D x ^ 2) := by
  rfl

/-- Semi-infinite stationary probability distribution `π(x) = d₀² φ₀(x)²` on `ℕ`. -/
def natStationaryDist (B D : ℕ → ℝ) (x : ℕ) : ℝ :=
  natNormConst0 B D ^ 2 * natPhi0 B D x ^ 2

theorem natStationaryDist_def (B D : ℕ → ℝ) :
    natStationaryDist B D = fun x ↦ natNormConst0 B D ^ 2 * natPhi0 B D x ^ 2 := by
  rfl

@[simp]
theorem natStationaryDist_apply (B D : ℕ → ℝ) (x : ℕ) :
    natStationaryDist B D x = natNormConst0 B D ^ 2 * natPhi0 B D x ^ 2 := by
  rfl

/-! ### Section 3: Discrete-Time Birth and Death Carriers -/

/-- Discrete-time birth and death probability conditions on `Fin (N + 1)`:
`IsFinBirthDeathRates b d` together with `0 < b(x) + d(x) < 1` for all `x`. -/
def IsFinDiscreteBirthDeathRates {N : ℕ} (b d : Fin (N + 1) → ℝ) : Prop :=
  IsFinBirthDeathRates b d ∧ ∀ x : Fin (N + 1), 0 < b x + d x ∧ b x + d x < 1

@[simp]
theorem isFinDiscreteBirthDeathRates_iff {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    IsFinDiscreteBirthDeathRates b d ↔
      IsFinBirthDeathRates b d ∧ ∀ x : Fin (N + 1), 0 < b x + d x ∧ b x + d x < 1 := by
  rfl

/-- Discrete-time birth and death probability conditions on `ℕ`:
`IsSummableNatBirthDeathRates b d` together with `0 < b(x) + d(x) < 1` for all `x`. -/
def IsNatDiscreteBirthDeathRates (b d : ℕ → ℝ) : Prop :=
  IsSummableNatBirthDeathRates b d ∧ ∀ x : ℕ, 0 < b x + d x ∧ b x + d x < 1

@[simp]
theorem isNatDiscreteBirthDeathRates_iff (b d : ℕ → ℝ) :
    IsNatDiscreteBirthDeathRates b d ↔
      IsSummableNatBirthDeathRates b d ∧ ∀ x : ℕ, 0 < b x + d x ∧ b x + d x < 1 := by
  rfl

/-- One-step Markov transition matrix `K` of a discrete-time BD process on `Fin (N + 1)`. -/
def finTransitionMatrix {N : ℕ} (b d : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then 1 - b x - d x
    else if x.1 = y.1 + 1 then b y
    else if y.1 = x.1 + 1 then d y
    else 0

theorem finTransitionMatrix_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finTransitionMatrix b d = Matrix.of fun x y ↦
      if x.1 = y.1 then 1 - b x - d x
      else if x.1 = y.1 + 1 then b y
      else if y.1 = x.1 + 1 then d y
      else 0 := by
  rfl

@[simp]
theorem finTransitionMatrix_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finTransitionMatrix b d x y =
      if x.1 = y.1 then 1 - b x - d x
      else if x.1 = y.1 + 1 then b y
      else if y.1 = x.1 + 1 then d y
      else 0 := by
  rfl

/-- Symmetrized transition matrix `𝒯 = Φ⁻¹ K Φ` on `Fin (N + 1)`. -/
def finSymTransition {N : ℕ} (b d : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then 1 - b x - d x
    else if x.1 = y.1 + 1 then √(b y * d x)
    else if y.1 = x.1 + 1 then √(b x * d y)
    else 0

theorem finSymTransition_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finSymTransition b d = Matrix.of fun x y ↦
      if x.1 = y.1 then 1 - b x - d x
      else if x.1 = y.1 + 1 then √(b y * d x)
      else if y.1 = x.1 + 1 then √(b x * d y)
      else 0 := by
  rfl

@[simp]
theorem finSymTransition_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finSymTransition b d x y =
      if x.1 = y.1 then 1 - b x - d x
      else if x.1 = y.1 + 1 then √(b y * d x)
      else if y.1 = x.1 + 1 then √(b x * d y)
      else 0 := by
  rfl

/-- Discrete-time quantum Hamiltonian `ℋᵈ = 1 - 𝒯` on `Fin (N + 1)`. -/
def finDiscreteHamiltonian {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  1 - finSymTransition b d

theorem finDiscreteHamiltonian_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteHamiltonian b d = 1 - finSymTransition b d := by
  rfl

@[simp]
theorem finDiscreteHamiltonian_eq_quantumHamiltonian {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteHamiltonian b d = finQuantumHamiltonian b d := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [finDiscreteHamiltonian]
    ring
  · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
    simp only [finDiscreteHamiltonian, Matrix.sub_apply, Matrix.one_apply, hxy, ↓reduceIte,
      finSymTransition_apply, finQuantumHamiltonian_apply, hval]
    split_ifs <;> ring

/-- Semi-infinite one-step Markov transition action `(K P)(x)` on `ℕ`. -/
def natTransitionApply (b d P : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 - b x - d x) * P x + (if x = 0 then 0 else b (x - 1) * P (x - 1)) + d (x + 1) * P (x + 1)

theorem natTransitionApply_def (b d P : ℕ → ℝ) :
    natTransitionApply b d P = fun x ↦
      (1 - b x - d x) * P x + (if x = 0 then 0 else b (x - 1) * P (x - 1)) +
        d (x + 1) * P (x + 1) := by
  rfl

@[simp]
theorem natTransitionApply_apply (b d P : ℕ → ℝ) (x : ℕ) :
    natTransitionApply b d P x =
      (1 - b x - d x) * P x + (if x = 0 then 0 else b (x - 1) * P (x - 1)) +
        d (x + 1) * P (x + 1) := by
  rfl

/-- Semi-infinite symmetrized transition action `(𝒯 u)(x)` on `ℕ`. -/
def natSymTransitionApply (b d u : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 - b x - d x) * u x +
    (if x = 0 then 0 else √(b (x - 1) * d x) * u (x - 1)) +
    √(b x * d (x + 1)) * u (x + 1)

theorem natSymTransitionApply_def (b d u : ℕ → ℝ) :
    natSymTransitionApply b d u = fun x ↦
      (1 - b x - d x) * u x +
        (if x = 0 then 0 else √(b (x - 1) * d x) * u (x - 1)) +
        √(b x * d (x + 1)) * u (x + 1) := by
  rfl

@[simp]
theorem natSymTransitionApply_apply (b d u : ℕ → ℝ) (x : ℕ) :
    natSymTransitionApply b d u x =
      (1 - b x - d x) * u x +
        (if x = 0 then 0 else √(b (x - 1) * d x) * u (x - 1)) +
        √(b x * d (x + 1)) * u (x + 1) := by
  rfl

/-- Semi-infinite discrete-time quantum Hamiltonian action `(ℋᵈ u)(x) = u(x) - (𝒯 u)(x)`. -/
def natDiscreteHamiltonianApply (b d u : ℕ → ℝ) (x : ℕ) : ℝ :=
  u x - natSymTransitionApply b d u x

theorem natDiscreteHamiltonianApply_def (b d u : ℕ → ℝ) :
    natDiscreteHamiltonianApply b d u = fun x ↦ u x - natSymTransitionApply b d u x := by
  rfl

@[simp]
theorem natDiscreteHamiltonianApply_eq_quantumHamiltonianApply (b d u : ℕ → ℝ) (x : ℕ) :
    natDiscreteHamiltonianApply b d u x = natQuantumHamiltonianApply b d u x := by
  simp only [natDiscreteHamiltonianApply, natSymTransitionApply_apply,
    natQuantumHamiltonianApply_apply]
  ring

end Papers.arxiv_2212_10710

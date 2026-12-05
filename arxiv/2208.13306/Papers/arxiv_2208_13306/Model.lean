module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.ReplicatorDynamics
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eco-Evolutionary Bimatrix Game Model and Replicator Equations

Two-player normal-form bimatrix games, affine and periodic square-wave environment switching
between two payoff bimatrices, mixed-strategy expected payoffs on `Convexity.StdSimplex ℝ (Fin 2)`,
the coupled planar replicator differential equations, and the diagonal reduction under `A = Bᵀ` to
the one-dimensional cubic replicator equation, proved under standard Lean axioms.

## Main declarations

* **Bimatrix game and environment switching**: `bimatrix`, `bimatrixPayoff`,
  `isNashEquilibrium_bimatrixPayoff_iff`, `envMatrix`, `envBimatrix`, `periodicSwitch`,
  `periodicSwitch_eq_zero_of_mem_firstHalf`, `periodicSwitch_eq_one_of_mem_secondHalf`,
  `periodic_periodicSwitch`, `twoPhaseSwitch`, `periodic_twoPhaseSwitch`.
* **Mixed strategies and payoffs on `Convexity.StdSimplex ℝ (Fin 2)`**: `binaryStdSimplex`,
  `weights_mem_Icc_and_complement`, `payoffLeft`, `payoffRight`, `expectedPayoff₁`, `payoffCapL`,
  `payoffCapR`, `expectedPayoff₂`, `expectedPayoff₁_eq_mixedPayoff`,
  `expectedPayoff₂_eq_mixedPayoff`.
* **Payoff parameters and replicator equations**: `payoffDiffA`, `payoffThreshA`, `payoffDiffB`,
  `payoffThreshB`, `coexistY`, `coexistX`, `bimatrixReplicatorVec`, `oneDimReplicatorVec`,
  `replicator_excess_eq`, `replicator_player₁_eq_fst`, `replicator_player₂_eq_snd`,
  `hasDerivAt_complement_of_sum_eq_one`, `bimatrixReplicatorVec_transpose_diag`,
  `hasDerivAt_diag_bimatrixReplicator_iff`, `bimatrixReplicatorVec_eq_replicatorParamField`,
  `oneDimReplicatorVec_eq_replicatorField`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v2`):
  - Section 2 (`main.tex:181-274`): canonical bimatrix `M = A ⊕ B` (`main.tex:183-195`),
    environment combination `M(t) = η(t) M_I + (1 - η(t)) M_{II}` (`main.tex:197-215`),
    periodic indicator `q(t)` (`main.tex:217-220`), mixed strategies on the
    probability simplex and replicator equations `\label{l}`, `\label{L}` (`main.tex:230-273`).
  - Section 3 (`main.tex:276-286`): symmetric reduction `A = Bᵀ` to `\label{1d-eq}`.
  - Section 4 (`main.tex:556-585`): reduced planar replicator system and interior coordinates
    `(b^*, a^*)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Matrix Set

/-! ### 1. Two-Player Bimatrix Games and Environment Switching -/

/-- Canonical bimatrix pairing two `2 × 2` real payoff matrices `A` and `B` entrywise as
`(A i j, B i j)`. -/
def bimatrix (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) (ℝ × ℝ) :=
  Matrix.of fun i j ↦ (A i j, B i j)

theorem bimatrix_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    bimatrix A B = Matrix.of fun i j ↦ (A i j, B i j) := by rfl

@[simp, grind =]
theorem bimatrix_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    bimatrix A B i j = (A i j, B i j) := by rfl

/-- Two-player normal-form payoff function induced by payoff matrices `A` (for player `0`) and
`B` (for player `1`) when pure strategy profile `s : Fin 2 → Fin 2` is played. -/
def bimatrixPayoff (A B : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if p = 0 then A (s 0) (s 1) else B (s 0) (s 1)

theorem bimatrixPayoff_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    bimatrixPayoff A B = fun p s ↦ if p = 0 then A (s 0) (s 1) else B (s 0) (s 1) := by rfl

@[simp, grind =]
theorem bimatrixPayoff_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → Fin 2) :
    bimatrixPayoff A B 0 s = A (s 0) (s 1) := by rfl

@[simp, grind =]
theorem bimatrixPayoff_one (A B : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → Fin 2) :
    bimatrixPayoff A B 1 s = B (s 0) (s 1) := by rfl

/-- Characterization of pure-strategy Nash equilibria of `bimatrixPayoff A B` via row and column
best-response inequalities. -/
theorem isNashEquilibrium_bimatrixPayoff_iff (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Fin 2 → Fin 2) :
    GameTheory.IsNashEquilibrium (bimatrixPayoff A B) s ↔
      (∀ i : Fin 2, A i (s 1) ≤ A (s 0) (s 1)) ∧
      (∀ j : Fin 2, B (s 0) j ≤ B (s 0) (s 1)) := by
  rw [GameTheory.isNashEquilibrium_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Function.update] using h 0 i
    · simpa [Function.update] using h 1 j
  · rintro ⟨h₀, h₁⟩ p y
    fin_cases p
    · simpa [Function.update] using h₀ y
    · simpa [Function.update] using h₁ y

/-- Time-varying payoff matrix interpolating between environment I (`M₁`) and environment II (`M₂`)
via indicator `η : ℝ → ℝ`, namely `η(t) • M₁ + (1 - η(t)) • M₂`. -/
def envMatrix (η : ℝ → ℝ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  η t • M₁ + (1 - η t) • M₂

theorem envMatrix_def (η : ℝ → ℝ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    envMatrix η M₁ M₂ t = η t • M₁ + (1 - η t) • M₂ := by rfl

@[simp, grind =]
theorem envMatrix_apply (η : ℝ → ℝ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2) :
    envMatrix η M₁ M₂ t i j = η t * M₁ i j + (1 - η t) * M₂ i j := by
  simp [envMatrix]

@[simp]
theorem envMatrix_of_eq_zero {η : ℝ → ℝ} {t : ℝ} (h : η t = 0)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    envMatrix η M₁ M₂ t = M₂ := by
  simp [envMatrix, h]

@[simp]
theorem envMatrix_of_eq_one {η : ℝ → ℝ} {t : ℝ} (h : η t = 1)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    envMatrix η M₁ M₂ t = M₁ := by
  simp [envMatrix, h]

/-- Time-varying bimatrix interpolating between `(A₁, B₁)` (environment I) and `(A₂, B₂)`
(environment II) via environment indicator `η : ℝ → ℝ`. -/
def envBimatrix (η : ℝ → ℝ) (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) (ℝ × ℝ) :=
  bimatrix (envMatrix η A₁ A₂ t) (envMatrix η B₁ B₂ t)

theorem envBimatrix_def (η : ℝ → ℝ) (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    envBimatrix η A₁ B₁ A₂ B₂ t =
      bimatrix (envMatrix η A₁ A₂ t) (envMatrix η B₁ B₂ t) := by rfl

@[simp, grind =]
theorem envBimatrix_apply (η : ℝ → ℝ) (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) (i j : Fin 2) :
    envBimatrix η A₁ B₁ A₂ B₂ t i j =
      (η t * A₁ i j + (1 - η t) * A₂ i j, η t * B₁ i j + (1 - η t) * B₂ i j) := by
  simp [envBimatrix]

@[simp]
theorem envBimatrix_of_eq_zero {η : ℝ → ℝ} {t : ℝ} (h : η t = 0)
    (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    envBimatrix η A₁ B₁ A₂ B₂ t = bimatrix A₂ B₂ := by
  simp [envBimatrix, h]

@[simp]
theorem envBimatrix_of_eq_one {η : ℝ → ℝ} {t : ℝ} (h : η t = 1)
    (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    envBimatrix η A₁ B₁ A₂ B₂ t = bimatrix A₁ B₁ := by
  simp [envBimatrix, h]

/-- Square-wave `T`-periodic environment switching function `q(t)` taking value `0` on
`[k T, k T + T / 2)` and value `1` on `[k T + T / 2, (k + 1) T)` for `T > 0`. -/
noncomputable def periodicSwitch (T t : ℝ) : ℝ :=
  if 0 < T then (if t - ⌊t / T⌋ * T < T / 2 then 0 else 1) else 0

theorem periodicSwitch_def (T t : ℝ) :
    periodicSwitch T t =
      if 0 < T then (if t - ⌊t / T⌋ * T < T / 2 then 0 else 1) else 0 := by rfl

/-- On the first half `[k T, k T + T / 2)` of each period (`k : ℤ`), `periodicSwitch T` equals
`0`. -/
theorem periodicSwitch_eq_zero_of_mem_firstHalf {T t : ℝ} (hT : 0 < T) (k : ℤ)
    (hlo : (k : ℝ) * T ≤ t) (hhi : t < (k : ℝ) * T + T / 2) :
    periodicSwitch T t = 0 := by
  have hk : ⌊t / T⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hT).mpr hlo, (div_lt_iff₀ hT).mpr (by linarith)⟩
  simp only [periodicSwitch, hT, ↓reduceIte, hk]
  split_ifs with hlt
  · rfl
  · linarith

/-- On the second half `[k T + T / 2, (k + 1) T)` of each period (`k : ℤ`), `periodicSwitch T`
equals `1`. -/
theorem periodicSwitch_eq_one_of_mem_secondHalf {T t : ℝ} (hT : 0 < T) (k : ℤ)
    (hlo : (k : ℝ) * T + T / 2 ≤ t) (hhi : t < ((k : ℝ) + 1) * T) :
    periodicSwitch T t = 1 := by
  have hk : ⌊t / T⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr hhi⟩
  simp only [periodicSwitch, hT, ↓reduceIte, hk]
  split_ifs with hlt
  · linarith
  · rfl

/-- Natural-number cycle specialization: `periodicSwitch T t = 0` on `[k T, k T + T / 2)` for
`k : ℕ`. -/
theorem periodicSwitch_eq_zero_nat {T t : ℝ} (hT : 0 < T) (k : ℕ)
    (hlo : (k : ℝ) * T ≤ t) (hhi : t < (k : ℝ) * T + T / 2) :
    periodicSwitch T t = 0 :=
  periodicSwitch_eq_zero_of_mem_firstHalf hT k (by exact_mod_cast hlo) (by exact_mod_cast hhi)

/-- Natural-number cycle specialization: `periodicSwitch T t = 1` on `[k T + T / 2, (k + 1) T)` for
`k : ℕ`. -/
theorem periodicSwitch_eq_one_nat {T t : ℝ} (hT : 0 < T) (k : ℕ)
    (hlo : (k : ℝ) * T + T / 2 ≤ t) (hhi : t < ((k : ℝ) + 1) * T) :
    periodicSwitch T t = 1 :=
  periodicSwitch_eq_one_of_mem_secondHalf hT k (by exact_mod_cast hlo) (by exact_mod_cast hhi)

/-- `periodicSwitch T` is periodic with period `T` whenever `0 < T`. -/
theorem periodic_periodicSwitch {T : ℝ} (hT : 0 < T) :
    Function.Periodic (periodicSwitch T) T := by
  intro t
  have hdiv : (t + T) / T = t / T + 1 := by
    rw [add_div, div_self hT.ne']
  have hfl : ⌊(t + T) / T⌋ = ⌊t / T⌋ + 1 := by
    rw [hdiv, Int.floor_add_one]
  have hrem : (t + T) - (⌊(t + T) / T⌋ : ℝ) * T = t - (⌊t / T⌋ : ℝ) * T := by
    rw [hfl, Int.cast_add, Int.cast_one]
    ring
  simp only [periodicSwitch, hT, ↓reduceIte, hrem]

/-- `periodicSwitch T t` always takes values in `{0, 1}`. -/
theorem periodicSwitch_eq_zero_or_one (T t : ℝ) :
    periodicSwitch T t = 0 ∨ periodicSwitch T t = 1 := by
  simp only [periodicSwitch]
  split_ifs <;> simp

/-- Under `η = periodicSwitch T` (`0 < T`), `envBimatrix` selects `M_{II} = (A₂, B₂)` on
`[k T, k T + T / 2)` and `M_I = (A₁, B₁)` on `[k T + T / 2, (k + 1) T)`. -/
theorem envBimatrix_periodicSwitch_cases {T : ℝ} (hT : 0 < T)
    (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    (∀ t ∈ Ico ((k : ℝ) * T) ((k : ℝ) * T + T / 2),
      envBimatrix (periodicSwitch T) A₁ B₁ A₂ B₂ t = bimatrix A₂ B₂) ∧
    (∀ t ∈ Ico ((k : ℝ) * T + T / 2) (((k : ℝ) + 1) * T),
      envBimatrix (periodicSwitch T) A₁ B₁ A₂ B₂ t = bimatrix A₁ B₁) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact envBimatrix_of_eq_zero (periodicSwitch_eq_zero_nat hT k ht.1 ht.2) A₁ B₁ A₂ B₂
  · exact envBimatrix_of_eq_one (periodicSwitch_eq_one_nat hT k ht.1 ht.2) A₁ B₁ A₂ B₂

/-- General asymmetric-dwell periodic regime selector alternating between regime `0` (for duration
`t₁ > 0`) and regime `1` (for duration `t₂ > 0`) with full cycle `t₁ + t₂`. -/
noncomputable def twoPhaseSwitch (t₁ t₂ t : ℝ) : Fin 2 :=
  if 0 < t₁ + t₂ then
    if t - ⌊t / (t₁ + t₂)⌋ * (t₁ + t₂) < t₁ then 0 else 1
  else 0

theorem twoPhaseSwitch_def (t₁ t₂ t : ℝ) :
    twoPhaseSwitch t₁ t₂ t =
      if 0 < t₁ + t₂ then
        if t - ⌊t / (t₁ + t₂)⌋ * (t₁ + t₂) < t₁ then 0 else 1
      else 0 := by rfl

/-- On `[k (t₁ + t₂), k (t₁ + t₂) + t₁)` (`0 < t₁`, `0 < t₂`), `twoPhaseSwitch` selects `0`. -/
theorem twoPhaseSwitch_eq_zero_of_mem {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (k : ℤ)
    (hlo : (k : ℝ) * (t₁ + t₂) ≤ t) (hhi : t < (k : ℝ) * (t₁ + t₂) + t₁) :
    twoPhaseSwitch t₁ t₂ t = 0 := by
  have hsum : 0 < t₁ + t₂ := by linarith
  have hk : ⌊t / (t₁ + t₂)⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hsum).mpr hlo, (div_lt_iff₀ hsum).mpr (by linarith)⟩
  simp only [twoPhaseSwitch, hsum, ↓reduceIte, hk]
  split_ifs with hlt
  · rfl
  · linarith

/-- On `[k (t₁ + t₂) + t₁, (k + 1) (t₁ + t₂))` (`0 < t₁`, `0 < t₂`), `twoPhaseSwitch` selects
`1`. -/
theorem twoPhaseSwitch_eq_one_of_mem {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (k : ℤ)
    (hlo : (k : ℝ) * (t₁ + t₂) + t₁ ≤ t) (hhi : t < ((k : ℝ) + 1) * (t₁ + t₂)) :
    twoPhaseSwitch t₁ t₂ t = 1 := by
  have hsum : 0 < t₁ + t₂ := by linarith
  have hk : ⌊t / (t₁ + t₂)⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hsum).mpr (by linarith), (div_lt_iff₀ hsum).mpr hhi⟩
  simp only [twoPhaseSwitch, hsum, ↓reduceIte, hk]
  split_ifs with hlt
  · linarith
  · rfl

/-- `twoPhaseSwitch t₁ t₂` is periodic with period `t₁ + t₂` whenever `0 < t₁ + t₂`. -/
theorem periodic_twoPhaseSwitch {t₁ t₂ : ℝ} (hsum : 0 < t₁ + t₂) :
    Function.Periodic (twoPhaseSwitch t₁ t₂) (t₁ + t₂) := by
  intro t
  have hdiv : (t + (t₁ + t₂)) / (t₁ + t₂) = t / (t₁ + t₂) + 1 := by
    rw [add_div, div_self hsum.ne']
  have hfl : ⌊(t + (t₁ + t₂)) / (t₁ + t₂)⌋ = ⌊t / (t₁ + t₂)⌋ + 1 := by
    rw [hdiv, Int.floor_add_one]
  have hrem :
      (t + (t₁ + t₂)) - (⌊(t + (t₁ + t₂)) / (t₁ + t₂)⌋ : ℝ) * (t₁ + t₂) =
        t - (⌊t / (t₁ + t₂)⌋ : ℝ) * (t₁ + t₂) := by
    rw [hfl, Int.cast_add, Int.cast_one]
    ring
  simp only [twoPhaseSwitch, hsum, ↓reduceIte, hrem]

/-! ### 2. Mixed Strategies on `Convexity.StdSimplex ℝ (Fin 2)` and Expected Payoffs -/

/-- Canonical point in `Convexity.StdSimplex ℝ (Fin 2)` with first-strategy weight `x ∈ Icc 0 1`
and second-strategy weight `1 - x`. -/
noncomputable def binaryStdSimplex (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![x, 1 - x]
  nonneg i := by
    fin_cases i
    · simpa using hx.1
    · change (0 : ℝ) ≤ (Finsupp.equivFunOnFinite.symm ![x, 1 - x]) 1
      have h1 : (Finsupp.equivFunOnFinite.symm ![x, 1 - x]) 1 = 1 - x := by simp
      linarith [hx.2]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp

@[simp, grind =]
theorem binaryStdSimplex_weights_zero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (binaryStdSimplex x hx).weights 0 = x := by
  simp [binaryStdSimplex]

@[simp, grind =]
theorem binaryStdSimplex_weights_one (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (binaryStdSimplex x hx).weights 1 = 1 - x := by
  simp [binaryStdSimplex]

/-- Every mixed strategy `X : Convexity.StdSimplex ℝ (Fin 2)` has `X.weights 0 ∈ Icc 0 1` and
`X.weights 1 = 1 - X.weights 0`. -/
theorem weights_mem_Icc_and_complement (X : Convexity.StdSimplex ℝ (Fin 2)) :
    X.weights 0 ∈ Icc (0 : ℝ) 1 ∧ X.weights 1 = 1 - X.weights 0 := by
  have hsum : X.weights 0 + X.weights 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact X.total_of_fintype
  have h0 : 0 ≤ X.weights 0 := X.weights_nonneg 0
  have h1 : 0 ≤ X.weights 1 := X.weights_nonneg 1
  exact ⟨⟨h0, by linarith⟩, by linarith⟩

/-- Payoff `\pi_l(X, Y) = a_{11} y_1 + a_{12} y_2` to player 1 for pure strategy `0` (`l`) against
player 2's mixed strategy `Y`. -/
def payoffLeft (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ) : ℝ :=
  A 0 0 * Y 0 + A 0 1 * Y 1

theorem payoffLeft_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ) :
    payoffLeft A Y = A 0 0 * Y 0 + A 0 1 * Y 1 := by rfl

@[simp, grind =]
theorem payoffLeft_eq_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ) :
    payoffLeft A Y = (A *ᵥ Y) 0 := by
  simp [payoffLeft, mulVec, dotProduct, Fin.sum_univ_two]

/-- Payoff `\pi_r(X, Y) = a_{21} y_1 + a_{22} y_2` to player 1 for pure strategy `1` (`r`) against
player 2's mixed strategy `Y`. -/
def payoffRight (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ) : ℝ :=
  A 1 0 * Y 0 + A 1 1 * Y 1

theorem payoffRight_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ) :
    payoffRight A Y = A 1 0 * Y 0 + A 1 1 * Y 1 := by rfl

@[simp, grind =]
theorem payoffRight_eq_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (Y : Fin 2 → ℝ) :
    payoffRight A Y = (A *ᵥ Y) 1 := by
  simp [payoffRight, mulVec, dotProduct, Fin.sum_univ_two]

/-- Expected payoff `E(\pi) = x_1 \pi_l + x_2 \pi_r` to player 1 under mixed strategies `(X, Y)`. -/
def expectedPayoff₁ (A : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Fin 2 → ℝ) : ℝ :=
  X 0 * payoffLeft A Y + X 1 * payoffRight A Y

theorem expectedPayoff₁_def (A : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Fin 2 → ℝ) :
    expectedPayoff₁ A X Y = X 0 * payoffLeft A Y + X 1 * payoffRight A Y := by rfl

@[simp]
theorem expectedPayoff₁_eq_dotProduct (A : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Fin 2 → ℝ) :
    expectedPayoff₁ A X Y = X ⬝ᵥ (A *ᵥ Y) := by
  simp [expectedPayoff₁, dotProduct, Fin.sum_univ_two]

/-- Payoff `\pi_L(X, Y) = b_{11} x_1 + b_{21} x_2` to player 2 for pure strategy `0` (`L`) against
player 1's mixed strategy `X`. -/
def payoffCapL (B : Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 2 → ℝ) : ℝ :=
  B 0 0 * X 0 + B 1 0 * X 1

theorem payoffCapL_def (B : Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 2 → ℝ) :
    payoffCapL B X = B 0 0 * X 0 + B 1 0 * X 1 := by rfl

@[simp, grind =]
theorem payoffCapL_eq_transpose_mulVec (B : Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 2 → ℝ) :
    payoffCapL B X = (Bᵀ *ᵥ X) 0 := by
  simp [payoffCapL, mulVec, dotProduct, Fin.sum_univ_two]

/-- Payoff `\pi_R(X, Y) = b_{12} x_1 + b_{22} x_2` to player 2 for pure strategy `1` (`R`) against
player 1's mixed strategy `X`. -/
def payoffCapR (B : Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 2 → ℝ) : ℝ :=
  B 0 1 * X 0 + B 1 1 * X 1

theorem payoffCapR_def (B : Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 2 → ℝ) :
    payoffCapR B X = B 0 1 * X 0 + B 1 1 * X 1 := by rfl

@[simp, grind =]
theorem payoffCapR_eq_transpose_mulVec (B : Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 2 → ℝ) :
    payoffCapR B X = (Bᵀ *ᵥ X) 1 := by
  simp [payoffCapR, mulVec, dotProduct, Fin.sum_univ_two]

/-- Expected payoff `y_1 \pi_L + y_2 \pi_R` to player 2 under mixed strategies `(X, Y)`. -/
def expectedPayoff₂ (B : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Fin 2 → ℝ) : ℝ :=
  Y 0 * payoffCapL B X + Y 1 * payoffCapR B X

theorem expectedPayoff₂_def (B : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Fin 2 → ℝ) :
    expectedPayoff₂ B X Y = Y 0 * payoffCapL B X + Y 1 * payoffCapR B X := by rfl

@[simp]
theorem expectedPayoff₂_eq_dotProduct (B : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Fin 2 → ℝ) :
    expectedPayoff₂ B X Y = Y ⬝ᵥ (Bᵀ *ᵥ X) := by
  simp [expectedPayoff₂, dotProduct, Fin.sum_univ_two]

private lemma mixedPayoff_bimatrix_expand (A B : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2)
    (X Y : Convexity.StdSimplex ℝ (Fin 2)) :
    GameTheory.mixedPayoff (bimatrixPayoff A B) p ![X, Y] =
      X.weights 0 * (Y.weights 0 * bimatrixPayoff A B p ![0, 0] +
        Y.weights 1 * bimatrixPayoff A B p ![0, 1]) +
      X.weights 1 * (Y.weights 0 * bimatrixPayoff A B p ![1, 0] +
        Y.weights 1 * bimatrixPayoff A B p ![1, 1]) := by
  have h₀ : (![X, Y] : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) =
      Function.update ![X, Y] 0 X := by
    ext k c; fin_cases k <;> simp
  rw [h₀, GameTheory.mixedPayoff_update_any_eq_sum (bimatrixPayoff A B) p 0, Fin.sum_univ_two]
  have h₁ (b : Fin 2) :
      Function.update (![X, Y] : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) 0 (.single b) =
        Function.update (Function.update ![X, Y] 0 (.single b)) 1 Y := by
    ext k c; fin_cases k <;> simp
  rw [h₁ 0, h₁ 1, GameTheory.mixedPayoff_update_any_eq_sum (bimatrixPayoff A B) p 1,
    GameTheory.mixedPayoff_update_any_eq_sum (bimatrixPayoff A B) p 1,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hp (b d : Fin 2) :
      Function.update
        (Function.update (![X, Y] : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) 0 (.single b))
        1 (.single d) = fun k ↦ Convexity.StdSimplex.single (![b, d] k) := by
    ext k c; fin_cases k <;> simp
  rw [hp 0 0, hp 0 1, hp 1 0, hp 1 1, GameTheory.mixedPayoff_single,
    GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single]

/-- `expectedPayoff₁` agrees with `GameTheory.mixedPayoff (bimatrixPayoff A B) 0 ![X, Y]`. -/
theorem expectedPayoff₁_eq_mixedPayoff (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : Convexity.StdSimplex ℝ (Fin 2)) :
    expectedPayoff₁ A (⇑X.weights) (⇑Y.weights) =
      GameTheory.mixedPayoff (bimatrixPayoff A B) 0 ![X, Y] := by
  rw [mixedPayoff_bimatrix_expand, expectedPayoff₁_def, payoffLeft_def, payoffRight_def]
  simp only [bimatrixPayoff_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `expectedPayoff₂` agrees with `GameTheory.mixedPayoff (bimatrixPayoff A B) 1 ![X, Y]`. -/
theorem expectedPayoff₂_eq_mixedPayoff (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : Convexity.StdSimplex ℝ (Fin 2)) :
    expectedPayoff₂ B (⇑X.weights) (⇑Y.weights) =
      GameTheory.mixedPayoff (bimatrixPayoff A B) 1 ![X, Y] := by
  rw [mixedPayoff_bimatrix_expand, expectedPayoff₂_def, payoffCapL_def, payoffCapR_def]
  simp only [bimatrixPayoff_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### 3. Structural Payoff Parameters, Replicator Equations, and 1D Reduction -/

/-- Player-1 cross-payoff combination `p = a_{11} + a_{22} - a_{12} - a_{21}`. -/
def payoffDiffA (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 + A 1 1 - A 0 1 - A 1 0

theorem payoffDiffA_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffDiffA A = A 0 0 + A 1 1 - A 0 1 - A 1 0 := by rfl

/-- Player-1 threshold payoff difference `q = a_{22} - a_{12}`. -/
def payoffThreshA (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 1 1 - A 0 1

theorem payoffThreshA_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffThreshA A = A 1 1 - A 0 1 := by rfl

/-- Player-2 cross-payoff combination `u = b_{11} + b_{22} - b_{12} - b_{21}`. -/
def payoffDiffB (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  B 0 0 + B 1 1 - B 0 1 - B 1 0

theorem payoffDiffB_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffDiffB B = B 0 0 + B 1 1 - B 0 1 - B 1 0 := by rfl

/-- Player-2 threshold payoff difference `v = b_{22} - b_{21}`. -/
def payoffThreshB (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  B 1 1 - B 1 0

theorem payoffThreshB_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffThreshB B = B 1 1 - B 1 0 := by rfl

/-- Interior `y₁`-nullcline value
`a^* = (a_{22} - a_{12}) / (a_{11} + a_{22} - a_{12} - a_{21})`. -/
noncomputable def coexistY (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  payoffThreshA A / payoffDiffA A

theorem coexistY_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    coexistY A = payoffThreshA A / payoffDiffA A := by rfl

/-- Interior `x₁`-nullcline value
`b^* = (b_{22} - b_{21}) / (b_{11} + b_{22} - b_{12} - b_{21})`. -/
noncomputable def coexistX (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  payoffThreshB B / payoffDiffB B

theorem coexistX_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    coexistX B = payoffThreshB B / payoffDiffB B := by rfl

@[simp, grind =]
theorem payoffDiffB_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffDiffB Aᵀ = payoffDiffA A := by
  simp only [payoffDiffB, payoffDiffA, transpose_apply]
  ring

@[simp, grind =]
theorem payoffThreshB_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffThreshB Aᵀ = payoffThreshA A := by rfl

@[simp, grind =]
theorem coexistX_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    coexistX Aᵀ = coexistY A := by
  simp [coexistX, coexistY]

/-- Planar replicator vector field `(x₁, y₁) ↦ (x₁(1 - x₁)(p y₁ - q), y₁(1 - y₁)(u x₁ - v))`
for a mixed-strategy bimatrix game `(A, B)`. -/
def bimatrixReplicatorVec (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1) * (payoffDiffA A * z.2 - payoffThreshA A),
   z.2 * (1 - z.2) * (payoffDiffB B * z.1 - payoffThreshB B))

theorem bimatrixReplicatorVec_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    bimatrixReplicatorVec A B z =
      (z.1 * (1 - z.1) * (payoffDiffA A * z.2 - payoffThreshA A),
       z.2 * (1 - z.2) * (payoffDiffB B * z.1 - payoffThreshB B)) := by rfl

@[simp, grind =]
theorem bimatrixReplicatorVec_fst (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    (bimatrixReplicatorVec A B z).1 =
      z.1 * (1 - z.1) * (payoffDiffA A * z.2 - payoffThreshA A) := by rfl

@[simp, grind =]
theorem bimatrixReplicatorVec_snd (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    (bimatrixReplicatorVec A B z).2 =
      z.2 * (1 - z.2) * (payoffDiffB B * z.1 - payoffThreshB B) := by rfl

/-- One-dimensional cubic replicator vector field `x ↦ x (1 - x) (a x - b)`. -/
def oneDimReplicatorVec (a b x : ℝ) : ℝ :=
  x * (1 - x) * (a * x - b)

theorem oneDimReplicatorVec_def (a b x : ℝ) :
    oneDimReplicatorVec a b x = x * (1 - x) * (a * x - b) := by rfl

@[simp, grind =]
theorem oneDimReplicatorVec_apply (a b x : ℝ) :
    oneDimReplicatorVec a b x = x * (1 - x) * (a * x - b) := by rfl

/-- Simplex excess-fitness identity `x₁ (π₁ - (x₁ π₁ + x₂ π₂)) = x₁ (1 - x₁) (π₁ - π₂)`
whenever `x₁ + x₂ = 1`. -/
theorem replicator_excess_eq {x₁ x₂ π₁ π₂ : ℝ} (hsum : x₁ + x₂ = 1) :
    x₁ * (π₁ - (x₁ * π₁ + x₂ * π₂)) = x₁ * (1 - x₁) * (π₁ - π₂) := by
  have hx₂ : x₂ = 1 - x₁ := by linarith
  rw [hx₂]
  ring

/-- For mixed strategies `X, Y : Convexity.StdSimplex ℝ (Fin 2)`, player 1's excess-fitness rate
`X.weights 0 * (payoffLeft A Y.weights - expectedPayoff₁ A X.weights Y.weights)` equals both the
two-strategy difference form and `(bimatrixReplicatorVec A B (X.weights 0, Y.weights 0)).1`. -/
theorem replicator_player₁_eq_fst (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : Convexity.StdSimplex ℝ (Fin 2)) :
    X.weights 0 * (payoffLeft A (⇑Y.weights) - expectedPayoff₁ A (⇑X.weights) (⇑Y.weights)) =
      X.weights 0 * (1 - X.weights 0) *
        ((A 0 0 * Y.weights 0 + A 0 1 * Y.weights 1) -
         (A 1 0 * Y.weights 0 + A 1 1 * Y.weights 1)) ∧
    X.weights 0 * (payoffLeft A (⇑Y.weights) - expectedPayoff₁ A (⇑X.weights) (⇑Y.weights)) =
      (bimatrixReplicatorVec A B (X.weights 0, Y.weights 0)).1 := by
  have hX := weights_mem_Icc_and_complement X
  have hY := weights_mem_Icc_and_complement Y
  have hsumX : X.weights 0 + X.weights 1 = 1 := by linarith [hX.2]
  have hex := replicator_excess_eq
    (π₁ := payoffLeft A (⇑Y.weights)) (π₂ := payoffRight A (⇑Y.weights)) hsumX
  refine ⟨?_, ?_⟩
  · rw [expectedPayoff₁_def]
    simpa only [payoffLeft_def, payoffRight_def] using hex
  · rw [expectedPayoff₁_def, hex, payoffLeft_def, payoffRight_def, hY.2,
      bimatrixReplicatorVec_fst, payoffDiffA_def, payoffThreshA_def]
    ring

/-- For mixed strategies `X, Y : Convexity.StdSimplex ℝ (Fin 2)`, player 2's excess-fitness rate
`Y.weights 0 * (payoffCapL B X.weights - expectedPayoff₂ B X.weights Y.weights)` equals both the
two-strategy difference form and `(bimatrixReplicatorVec A B (X.weights 0, Y.weights 0)).2`. -/
theorem replicator_player₂_eq_snd (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : Convexity.StdSimplex ℝ (Fin 2)) :
    Y.weights 0 * (payoffCapL B (⇑X.weights) - expectedPayoff₂ B (⇑X.weights) (⇑Y.weights)) =
      Y.weights 0 * (1 - Y.weights 0) *
        ((B 0 0 * X.weights 0 + B 1 0 * X.weights 1) -
         (B 0 1 * X.weights 0 + B 1 1 * X.weights 1)) ∧
    Y.weights 0 * (payoffCapL B (⇑X.weights) - expectedPayoff₂ B (⇑X.weights) (⇑Y.weights)) =
      (bimatrixReplicatorVec A B (X.weights 0, Y.weights 0)).2 := by
  have hX := weights_mem_Icc_and_complement X
  have hY := weights_mem_Icc_and_complement Y
  have hsumY : Y.weights 0 + Y.weights 1 = 1 := by linarith [hY.2]
  have hex := replicator_excess_eq
    (π₁ := payoffCapL B (⇑X.weights)) (π₂ := payoffCapR B (⇑X.weights)) hsumY
  refine ⟨?_, ?_⟩
  · rw [expectedPayoff₂_def]
    simpa only [payoffCapL_def, payoffCapR_def] using hex
  · rw [expectedPayoff₂_def, hex, payoffCapL_def, payoffCapR_def, hX.2,
      bimatrixReplicatorVec_snd, payoffDiffB_def, payoffThreshB_def]
    ring

/-- Along any probability-conserving pair `u₁ t + u₂ t = 1`, `HasDerivAt u₁ du t` implies
`HasDerivAt u₂ (-du) t` (`\dot{x}_2 = -\dot{x}_1` and `\dot{y}_2 = -\dot{y}_1`). -/
theorem hasDerivAt_complement_of_sum_eq_one {u₁ u₂ : ℝ → ℝ} {t du : ℝ}
    (hsum : ∀ s, u₁ s + u₂ s = 1) (hu₁ : HasDerivAt u₁ du t) :
    HasDerivAt u₂ (-du) t := by
  have hsub : HasDerivAt (fun s ↦ 1 - u₁ s) (0 - du) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hu₁
  rw [zero_sub] at hsub
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by linarith [hsum s])

/-- Under symmetric game duality `A = Bᵀ` (equivalently `B = Aᵀ`), both components of
`bimatrixReplicatorVec A B` along the diagonal `(x, x)` reduce to `oneDimReplicatorVec`. -/
theorem bimatrixReplicatorVec_transpose_diag {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : A = Bᵀ) (x : ℝ) :
    bimatrixReplicatorVec A B (x, x) =
      (oneDimReplicatorVec (payoffDiffA A) (payoffThreshA A) x,
       oneDimReplicatorVec (payoffDiffA A) (payoffThreshA A) x) := by
  have hBA : B = Aᵀ := by rw [hAB, transpose_transpose]
  subst hBA
  simp [bimatrixReplicatorVec, oneDimReplicatorVec]

/-- Under `A(t) = (B(t))ᵀ`, a scalar trajectory `x : ℝ → ℝ` satisfies the one-dimensional
replicator equation at time `t` if and only if `(x, x)` satisfies the coupled planar bimatrix
replicator system at time `t`. -/
theorem hasDerivAt_diag_bimatrixReplicator_iff {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ → ℝ} {t : ℝ} (hAB : A t = (B t)ᵀ) :
    HasDerivAt x (oneDimReplicatorVec (payoffDiffA (A t)) (payoffThreshA (A t)) (x t)) t ↔
      (HasDerivAt x ((bimatrixReplicatorVec (A t) (B t) (x t, x t)).1) t ∧
       HasDerivAt x ((bimatrixReplicatorVec (A t) (B t) (x t, x t)).2) t) := by
  rw [bimatrixReplicatorVec_transpose_diag hAB (x t)]
  simp

/-- The planar bimatrix replicator vector field `bimatrixReplicatorVec A B` agrees on
`(X.weights 0, Y.weights 0)` with the canonical `GameTheory.replicatorParamField` vector fields
driven by `A *ᵥ Y.weights` and `Bᵀ *ᵥ X.weights`. -/
theorem bimatrixReplicatorVec_eq_replicatorParamField (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : Convexity.StdSimplex ℝ (Fin 2)) :
    bimatrixReplicatorVec A B (X.weights 0, Y.weights 0) =
      (GameTheory.replicatorParamField (fun y : Fin 2 → ℝ ↦ A *ᵥ y) (⇑Y.weights) (⇑X.weights) 0,
       GameTheory.replicatorParamField (fun x : Fin 2 → ℝ ↦ Bᵀ *ᵥ x) (⇑X.weights) (⇑Y.weights) 0)
    := by
  apply Prod.ext
  · dsimp only
    rw [← (replicator_player₁_eq_fst A B X Y).2, GameTheory.replicatorParamField_apply,
      Fin.sum_univ_two, expectedPayoff₁_def, payoffLeft_eq_mulVec, payoffRight_eq_mulVec]
  · dsimp only
    rw [← (replicator_player₂_eq_snd A B X Y).2, GameTheory.replicatorParamField_apply,
      Fin.sum_univ_two, expectedPayoff₂_def, payoffCapL_eq_transpose_mulVec,
      payoffCapR_eq_transpose_mulVec]

/-- The one-dimensional cubic replicator vector field `oneDimReplicatorVec` agrees on
`X.weights 0` with the canonical symmetric `GameTheory.replicatorField` driven by `A *ᵥ X.weights`.
-/
theorem oneDimReplicatorVec_eq_replicatorField (A : Matrix (Fin 2) (Fin 2) ℝ)
    (X : Convexity.StdSimplex ℝ (Fin 2)) :
    oneDimReplicatorVec (payoffDiffA A) (payoffThreshA A) (X.weights 0) =
      GameTheory.replicatorField (fun x : Fin 2 → ℝ ↦ A *ᵥ x) (⇑X.weights) 0 := by
  have hfst :
      oneDimReplicatorVec (payoffDiffA A) (payoffThreshA A) (X.weights 0) =
        (bimatrixReplicatorVec A Aᵀ (X.weights 0, X.weights 0)).1 := by
    simp [bimatrixReplicatorVec_fst, oneDimReplicatorVec_apply]
  rw [hfst, ← (replicator_player₁_eq_fst A Aᵀ X X).2, GameTheory.replicatorField_apply,
    Fin.sum_univ_two, expectedPayoff₁_def, payoffLeft_eq_mulVec, payoffRight_eq_mulVec]

end Papers.arxiv_2208_13306

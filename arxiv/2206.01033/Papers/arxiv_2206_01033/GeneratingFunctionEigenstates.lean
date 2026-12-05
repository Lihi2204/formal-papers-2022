module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   extensions of the Kepler-Coulomb potential on the sphere", arXiv:2206.01033,
   https://arxiv.org/abs/2206.01033, DOI: https://doi.org/10.1016/j.aop.2023.169265. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2206_01033.ConditionalShapeInvarianceOne
public import Papers.arxiv_2206_01033.GeneratingFunctionHierarchy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.LinearCombination

/-!
# General-`m` Generating-Function Superpotentials and Riccati Verification

Formalization under standard Lean axioms of the `m = 1` superpotential/energy bridges,
general-`m` superpotentials `(4.29)`, Coulomb-coupling check `(4.30)`, constant-term energy
identity `(4.32)`–`(4.34)` (with a counterexample refuting the line 949 literal typo), and the
exact general-`m` Riccati potential verification `W² - f W' + E₀ = V` on `(0, 1 / √κ)` from
C. Quesne, *Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*,
Annals of Physics **451** (2023), 169265 (`arXiv:2206.01033v3`), Sections 4.1–4.2.

## Main declarations

* **Section 4.1 (`m = 1`) and Section 4.2 general-`m` superpotentials**: `kcGenSuperpotential₁`,
  `kcGenSuperpotential₁_def`, `kcGenSuperpotential₂`, `kcGenSuperpotential₂_def`,
  `genSuperpotential₁_eq_kcGenSuperpotential₁`, `genSuperpotential₂_eq_kcGenSuperpotential₂`,
  `genSuperpotential₁_one_eq_extOne`, `genSuperpotential₂_one_eq_extOne`,
  `kcGenEnergy₀_one_eq_extOne`, `kcGenEnergy₁_one_eq_extOne`.
* **General-`m` Riccati decomposition and constant-term erratum**: `kcGenPotentialCoeff`,
  `kcGenPotentialCoeff_def`, `kcGenEnergy₀_eq_constantTerm`,
  `kcGenEnergy₀_line949_literal_ne`, `dsusyPartnerPot₁_kcGenSuperpotential₁_eq`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 4.1 (lines
  788–826, 845): `m = 1` bridge to Section 3.1.
- `QES-KC-3.tex`, Section 4.2 (lines 929–966): general-`m`
  superpotential `(4.29)`, Coulomb-coupling check `(4.30)`, and constant-term energy
  `(4.32)`–`(4.34)`.

## Formalization Notes

- **Line 949 literal constant-term typo**: In `QES-KC-3.tex`
  (`arXiv:2206.01033v3`), line 949 prints `- [(2L+3)a_1 - m^2] \kappa` instead of
  `- [(2L+3)a_1 - m]^2 \kappa`. Proven false at `m = 2, κ = 1, L = 1, 𝒬 = 1`,
  `a = kcGenCoeffTwo 1 1` in `kcGenEnergy₀_line949_literal_ne`, and repaired in
  `kcGenEnergy₀_eq_constantTerm`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. General-`m` Superpotentials and the `m = 1` Bridge -/

/-- General `m`-member first superpotential `W(r) = (W_+(r) - W_-(r)) / 2` from Eq. `(4.29)`. -/
noncomputable def kcGenSuperpotential₁ (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(2 * L + 2) * sphereFactor κ r / r + 𝒬 * ((2 * L + 3) * a 0 + 1) +
    κ * ((2 * L + 3) * a 1 - (m : ℝ)) * r / sphereFactor κ r +
    κ * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1) +
    (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k))

/-- Definitional unfolding of `kcGenSuperpotential₁`. -/
theorem kcGenSuperpotential₁_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenSuperpotential₁ κ L 𝒬 m a r =
      (1 / 2 : ℝ) * (-(2 * L + 2) * sphereFactor κ r / r + 𝒬 * ((2 * L + 3) * a 0 + 1) +
        κ * ((2 * L + 3) * a 1 - (m : ℝ)) * r / sphereFactor κ r +
        κ * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1) +
        (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k)) := by
  rfl

/-- General `m`-member partner superpotential `W'(r) = (W_+(r) + W_-(r)) / 2`. -/
noncomputable def kcGenSuperpotential₂ (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(2 * L + 4) * sphereFactor κ r / r + 𝒬 * ((2 * L + 3) * a 0 - 1) +
    κ * ((2 * L + 3) * a 1 + (m : ℝ)) * r / sphereFactor κ r +
    κ * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1) +
    (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k))

/-- Definitional unfolding of `kcGenSuperpotential₂`. -/
theorem kcGenSuperpotential₂_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenSuperpotential₂ κ L 𝒬 m a r =
      (1 / 2 : ℝ) * (-(2 * L + 4) * sphereFactor κ r / r + 𝒬 * ((2 * L + 3) * a 0 - 1) +
        κ * ((2 * L + 3) * a 1 + (m : ℝ)) * r / sphereFactor κ r +
        κ * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1) +
        (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k)) := by
  rfl

private lemma range_succ_eq_insert_Icc' (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- Identification of `genSuperpotential₁ (kcGenWPos ...) (kcGenWNeg ...)` with
`kcGenSuperpotential₁`. -/
theorem genSuperpotential₁_eq_kcGenSuperpotential₁ (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m) r =
      kcGenSuperpotential₁ κ L 𝒬 m a r := by
  rw [genSuperpotential₁_def, kcGenWPos_def, kcGenWNeg_def, kcGenSuperpotential₁_def,
    range_succ_eq_insert_Icc', Finset.sum_insert (by simp)]
  simp only [mul_zero, zero_add, pow_one]
  ring

/-- Identification of `genSuperpotential₂ (kcGenWPos ...) (kcGenWNeg ...)` with
`kcGenSuperpotential₂`. -/
theorem genSuperpotential₂_eq_kcGenSuperpotential₂ (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    genSuperpotential₂ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m) r =
      kcGenSuperpotential₂ κ L 𝒬 m a r := by
  rw [genSuperpotential₂_def, kcGenWPos_def, kcGenWNeg_def, kcGenSuperpotential₂_def,
    range_succ_eq_insert_Icc', Finset.sum_insert (by simp)]
  simp only [mul_zero, zero_add, pow_one]
  ring

/-- Section 4.1 bridge for the `m = 1` first superpotential `W`:
`genSuperpotential₁` at `m = 1` matches `extOneSuperpotential₁`. -/
theorem genSuperpotential₁_one_eq_extOne {κ L Q r : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    genSuperpotential₁ (kcGenWPos κ L (kcReducedCharge L Q) 1 kcGenCoeffOne)
      (kcGenWNeg κ (kcReducedCharge L Q) 1) r = extOneSuperpotential₁ κ L Q r := by
  obtain ⟨_, hW₁, -, -, -⟩ := extOne_reducedCharge_representations (κ := κ) (r := r) hL₁ hL₂
  rw [hW₁, genSuperpotential₁_def, kcGenWPos_one, kcGenWNeg_one]
  ring

/-- Section 4.1 bridge for the `m = 1` partner superpotential `W'`:
`genSuperpotential₂` at `m = 1` matches `extOneSuperpotential₂`. -/
theorem genSuperpotential₂_one_eq_extOne {κ L Q r : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    genSuperpotential₂ (kcGenWPos κ L (kcReducedCharge L Q) 1 kcGenCoeffOne)
      (kcGenWNeg κ (kcReducedCharge L Q) 1) r = extOneSuperpotential₂ κ L Q r := by
  obtain ⟨_, _, hW₂, -, -⟩ := extOne_reducedCharge_representations (κ := κ) (r := r) hL₁ hL₂
  rw [hW₂, genSuperpotential₂_def, kcGenWPos_one, kcGenWNeg_one]
  ring

/-- Section 4.1 bridge for the `m = 1` ground-state energy `E₀`:
`kcGenEnergy₀` at `m = 1` matches `extOneEnergy₀`. -/
theorem kcGenEnergy₀_one_eq_extOne {κ L Q : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    kcGenEnergy₀ κ L (kcReducedCharge L Q) 1 (kcGenCoeffOne 0) = extOneEnergy₀ κ L Q := by
  obtain ⟨_, _, _, hE₀, -⟩ := extOne_reducedCharge_representations (κ := κ) (r := 0) hL₁ hL₂
  rw [hE₀, kcGenEnergy₀_def, kcGenCoeffOne_zero, Nat.cast_one]
  ring

/-- Section 4.1 bridge for the `m = 1` first-excited-state energy `E₁`:
`kcGenEnergy₁` at `m = 1` matches `extOneEnergy₁`. -/
theorem kcGenEnergy₁_one_eq_extOne {κ L Q : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    kcGenEnergy₁ κ L (kcReducedCharge L Q) 1 (kcGenCoeffOne 0) = extOneEnergy₁ κ L Q := by
  obtain ⟨_, _, _, _, hE₁⟩ := extOne_reducedCharge_representations (κ := κ) (r := 0) hL₁ hL₂
  rw [hE₁, kcGenEnergy₁_def, kcGenCoeffOne_zero, Nat.cast_one]
  ring

/-! ### 2. General-`m` Riccati Potential Decomposition and Line 949 Erratum -/

/-- Closed-form potential expansion coefficients `B₁, …, B₂ₘ` of `extendedKCPotential`
reconstructed from the Riccati partner potential `W² - f W' + E₀` for the `m`-member
generating-function ansatz `(4.29)`. -/
noncomputable def kcGenPotentialCoeff (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  let c₀ : ℝ := (1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 + 1)
  let p : ℕ → ℝ := fun k ↦
    if k = 0 then (1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))
    else (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k + 1)
  let q : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k)
  if j = 0 then 0
  else if j % 2 = 1 then
    let s : ℕ := (j + 1) / 2
    (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), if s ≤ k then q k else 0) +
      (∑ k ∈ Finset.Icc 1 (m / 2), if k + 1 = s then -2 * (k : ℝ) * q k else 0) +
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), if k + 1 = s then 2 * c₀ * p k else 0) +
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
        if k + l + 1 = s then 2 * p k * q l else 0
  else
    let s : ℕ := j / 2
    (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then -2 * (L + 1) * p k else 0) +
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        if k + 1 = s then -(2 * (k : ℝ) + 1) * p k else 0) +
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then 2 * (k : ℝ) * p k else 0) +
      ((∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) +
        ∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
          if k + l = s then q k * q l else 0) / κ +
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k + l + 1 = s then p k * p l else 0) -
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k + l = s then p k * p l else 0

/-- Definitional unfolding of `kcGenPotentialCoeff`. -/
theorem kcGenPotentialCoeff_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    kcGenPotentialCoeff κ L 𝒬 m a j =
      let c₀ : ℝ := (1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 + 1)
      let p : ℕ → ℝ := fun k ↦
        if k = 0 then (1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))
        else (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k + 1)
      let q : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k)
      if j = 0 then 0
      else if j % 2 = 1 then
        let s : ℕ := (j + 1) / 2
        (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), if s ≤ k then q k else 0) +
          (∑ k ∈ Finset.Icc 1 (m / 2), if k + 1 = s then -2 * (k : ℝ) * q k else 0) +
          (∑ k ∈ Finset.range ((m - 1) / 2 + 1), if k + 1 = s then 2 * c₀ * p k else 0) +
          ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
            if k + l + 1 = s then 2 * p k * q l else 0
      else
        let s : ℕ := j / 2
        (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then -2 * (L + 1) * p k else 0) +
          (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
            if k + 1 = s then -(2 * (k : ℝ) + 1) * p k else 0) +
          (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then 2 * (k : ℝ) * p k else 0) +
          ((∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) +
            ∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
              if k + l = s then q k * q l else 0) / κ +
          (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
            if k + l + 1 = s then p k * p l else 0) -
          ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
            if k + l = s then p k * p l else 0 := by
  rfl

/-- Exact algebraic derivation of `E₀` from the constant term `(4.32)` of `W² - f W'` under
`((m : ℝ) + 1) * a 0 - a 1 = 1` (Eq. `(4.33)`). -/
theorem kcGenEnergy₀_eq_constantTerm {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hc1 : ((m : ℝ) + 1) * a 0 - a 1 = 1) :
    -(1 / 4 : ℝ) * (-(2 * L + 2) ^ 2 * κ + 𝒬 ^ 2 * ((2 * L + 3) * a 0 + 1) ^ 2 -
        ((2 * L + 3) * a 1 - (m : ℝ)) ^ 2 * κ -
        2 * (2 * L + 2) * ((2 * L + 3) * a 1 - (m : ℝ)) * κ) =
      kcGenEnergy₀ κ L 𝒬 m (a 0) := by
  rw [kcGenEnergy₀_def]
  have ha1 : a 1 = ((m : ℝ) + 1) * a 0 - 1 := by linarith
  rw [ha1]
  ring

/-- Counterexample refuting the literal constant-term expression printed at line 949 of
`QES-KC-3.tex` (`- [(2L+3)a_1 - m^2] κ` instead of `- [(2L+3)a_1 - m]^2 κ`) at `m = 2`, `κ = 1`,
`L = 1`, `𝒬 = 1`, `a = kcGenCoeffTwo 1 1` (which satisfies `IsKCGeneratingCoeffSystem`). -/
theorem kcGenEnergy₀_line949_literal_ne :
    IsKCGeneratingCoeffSystem 1 1 2 (kcGenCoeffTwo 1 1) ∧
      -(1 / 4 : ℝ) * (-(2 * (1 : ℝ) + 2) ^ 2 * 1 +
          (1 : ℝ) ^ 2 * ((2 * 1 + 3) * kcGenCoeffTwo 1 1 0 + 1) ^ 2 -
          ((2 * 1 + 3) * kcGenCoeffTwo 1 1 1 - ((2 : ℕ) : ℝ) ^ 2) * 1 -
          2 * (2 * 1 + 2) * ((2 * 1 + 3) * kcGenCoeffTwo 1 1 1 - (2 : ℕ)) * 1) ≠
        kcGenEnergy₀ 1 1 1 2 (kcGenCoeffTwo 1 1 0) := by
  refine ⟨isKCGeneratingCoeffSystem_two (by norm_num), ?_⟩
  rw [kcGenEnergy₀_def, kcGenCoeffTwo_zero, kcGenCoeffTwo_one]
  norm_num

private noncomputable def kcGenSupConst (L 𝒬 : ℝ) (a : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 + 1)

private noncomputable def kcGenSupOddCoeff (L : ℝ) (m : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))
  else (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k + 1)

private noncomputable def kcGenSupEvenCoeff (L : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k)

private lemma kcGenSuperpotential₁_eq_decomposed (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenSuperpotential₁ κ L 𝒬 m a r =
      -(L + 1) * (sphereFactor κ r / r) + kcGenSupConst L 𝒬 a +
        κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          kcGenSupOddCoeff L m a k * (r / sphereFactor κ r ^ (2 * k + 1)) +
        ∑ k ∈ Finset.Icc 1 (m / 2), kcGenSupEvenCoeff L a k / sphereFactor κ r ^ (2 * k) := by
  rw [kcGenSuperpotential₁_def, range_succ_eq_insert_Icc', Finset.sum_insert (by simp)]
  simp only [kcGenSupConst, kcGenSupOddCoeff, kcGenSupEvenCoeff, ↓reduceIte, mul_zero, zero_add,
    pow_one]
  have hsum : (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      (if k = 0 then (1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))
        else (1 / 2 : ℝ) * (2 * L + 3) * a (2 * k + 1)) *
        (r / sphereFactor κ r ^ (2 * k + 1))) =
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    simp only [hk0, ↓reduceIte]; ring
  have hsum2 : (∑ k ∈ Finset.Icc 1 (m / 2),
      ((1 / 2 : ℝ) * (2 * L + 3) * a (2 * k)) / sphereFactor κ r ^ (2 * k)) =
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        a (2 * k) / sphereFactor κ r ^ (2 * k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hsum2]; ring

private lemma hasDerivAt_kcGenSuperpotential₁ {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (kcGenSuperpotential₁ κ L 𝒬 m a)
      ((L + 1) / (r ^ 2 * sphereFactor κ r) +
        κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          kcGenSupOddCoeff L m a k *
            ((1 + 2 * (k : ℝ) * κ * r ^ 2) / sphereFactor κ r ^ (2 * k + 3)) +
        ∑ k ∈ Finset.Icc 1 (m / 2),
          kcGenSupEvenCoeff L a k *
            (2 * (k : ℝ) * κ * r / sphereFactor κ r ^ (2 * k + 2))) r := by
  have heq : kcGenSuperpotential₁ κ L 𝒬 m a = fun s ↦
      -(L + 1) * (sphereFactor κ s / s) + kcGenSupConst L 𝒬 a +
        κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          kcGenSupOddCoeff L m a k * (s / sphereFactor κ s ^ (2 * k + 1)) +
        ∑ k ∈ Finset.Icc 1 (m / 2), kcGenSupEvenCoeff L a k / sphereFactor κ s ^ (2 * k) :=
    funext (kcGenSuperpotential₁_eq_decomposed κ L 𝒬 m a)
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ -(L + 1) * (sphereFactor κ s / s) + kcGenSupConst L 𝒬 a)
      ((L + 1) / (r ^ 2 * sphereFactor κ r)) r :=
    (((hasDerivAt_sphereFactor_div hκ hr).const_mul (-(L + 1))).add_const _).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        kcGenSupOddCoeff L m a k * (s / sphereFactor κ s ^ (2 * k + 1)))
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        kcGenSupOddCoeff L m a k *
          ((1 + 2 * (k : ℝ) * κ * r ^ 2) / sphereFactor κ r ^ (2 * k + 3))) r :=
    HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_div_pow_sphereFactor hκ hr (2 * k + 1)).const_mul _).congr_deriv
        (by push_cast; ring)
  have h3 : HasDerivAt (fun s ↦ ∑ k ∈ Finset.Icc 1 (m / 2),
        kcGenSupEvenCoeff L a k / sphereFactor κ s ^ (2 * k))
      (∑ k ∈ Finset.Icc 1 (m / 2),
        kcGenSupEvenCoeff L a k *
          (2 * (k : ℝ) * κ * r / sphereFactor κ r ^ (2 * k + 2))) r :=
    HasDerivAt.fun_sum fun k _ ↦ by
      rw [show (fun s ↦ kcGenSupEvenCoeff L a k / sphereFactor κ s ^ (2 * k)) =
        fun s ↦ kcGenSupEvenCoeff L a k * (1 / sphereFactor κ s ^ (2 * k)) from
        funext fun _ ↦ div_eq_mul_one_div _ _]
      exact ((hasDerivAt_inv_pow_sphereFactor hκ hr (2 * k)).const_mul _).congr_deriv
        (by push_cast; ring)
  exact (h1.fun_add (h2.const_mul κ)).fun_add h3

private lemma sum_Icc_expand_odd_even_pot {κ L 𝒬 : ℝ} {m : ℕ} (hm : 1 ≤ m) (hκ : 0 < κ)
    (a : ℕ → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    let f := sphereFactor κ r
    let c₀ := kcGenSupConst L 𝒬 a
    let p := kcGenSupOddCoeff L m a
    let q := kcGenSupEvenCoeff L a
    κ * ∑ s ∈ Finset.Icc 1 m,
      (kcGenPotentialCoeff κ L 𝒬 m a (2 * s - 1) * r / f ^ (2 * s - 1) +
        kcGenPotentialCoeff κ L 𝒬 m a (2 * s) / f ^ (2 * s)) =
      (-2 * (L + 1) * κ * ∑ k ∈ Finset.Icc 1 (m / 2),
        q k * ∑ j ∈ Finset.range k, r / f ^ (2 * j + 1)) +
      (κ * ∑ k ∈ Finset.Icc 1 (m / 2), -2 * (k : ℝ) * q k * (r / f ^ (2 * k + 1))) +
      (2 * c₀ * κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), p k * (r / f ^ (2 * k + 1))) +
      (2 * κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
        p k * q l * (r / f ^ (2 * (k + l) + 1))) +
      (κ * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), -2 * (L + 1) * p k / f ^ (2 * k)) +
      (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), -(2 * (k : ℝ) + 1) * p k / f ^ (2 * k + 2)) +
      (κ * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), 2 * (k : ℝ) * p k / f ^ (2 * k)) +
      (2 * c₀ * ∑ k ∈ Finset.Icc 1 (m / 2), q k / f ^ (2 * k)) +
      (∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2), q k * q l / f ^ (2 * (k + l))) +
      (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        p k * p l / f ^ (2 * (k + l + 1))) -
      (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k = 0 ∧ l = 0 then 0 else p k * p l / f ^ (2 * (k + l))) := by
  intro f c₀ p q
  have hf_ne : f ≠ 0 := sphereFactor_ne_zero hκ hr
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hodd_eval : ∀ s ∈ Finset.Icc 1 m, kcGenPotentialCoeff κ L 𝒬 m a (2 * s - 1) =
      (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), if s ≤ k then q k else 0) +
      (∑ k ∈ Finset.Icc 1 (m / 2), if k + 1 = s then -2 * (k : ℝ) * q k else 0) +
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), if k + 1 = s then 2 * c₀ * p k else 0) +
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
        if k + l + 1 = s then 2 * p k * q l else 0 := fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [kcGenPotentialCoeff_def]
    simp only [show 2 * s - 1 ≠ 0 by omega, ↓reduceIte, show (2 * s - 1) % 2 = 1 by omega,
      show (2 * s - 1 + 1) / 2 = s by omega]
    rfl
  have heven_eval : ∀ s ∈ Finset.Icc 1 m, kcGenPotentialCoeff κ L 𝒬 m a (2 * s) =
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then -2 * (L + 1) * p k else 0) +
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), if k + 1 = s then -(2 * (k : ℝ) + 1) * p k else 0) +
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then 2 * (k : ℝ) * p k else 0) +
      ((∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) +
        ∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
          if k + l = s then q k * q l else 0) / κ +
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k + l + 1 = s then p k * p l else 0) -
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k + l = s then p k * p l else 0 := fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [kcGenPotentialCoeff_def]
    simp only [show 2 * s ≠ 0 by omega, ↓reduceIte, show (2 * s) % 2 = 0 by omega,
      Nat.zero_ne_one, show (2 * s) / 2 = s by omega]
    rfl
  have h1 : (∑ s ∈ Finset.Icc 1 m,
      (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), if s ≤ k then q k else 0) *
        (r / f ^ (2 * s - 1))) =
      -2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2),
        q k * ∑ j ∈ Finset.range k, r / f ^ (2 * j + 1) := by
    simp_rw [mul_assoc (-2 * (L + 1))]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := by simp only [Finset.mem_Icc] at hk; omega
    have hswap : (∑ s ∈ Finset.Icc 1 m, if s ≤ k then q k * (r / f ^ (2 * s - 1)) else 0) =
        q k * ∑ s ∈ Finset.Icc 1 k, r / f ^ (2 * s - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hswap]
    congr 1
    symm
    refine Finset.sum_nbij (· + 1)
      (fun j hj ↦ by
        simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ _ j₂ _ heq ↦ by dsimp only at heq; omega)
      (fun s hs ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
      fun j _ ↦ by rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have h2 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.Icc 1 (m / 2), if k + 1 = s then -2 * (k : ℝ) * q k else 0) *
        (r / f ^ (2 * s - 1))) =
      ∑ k ∈ Finset.Icc 1 (m / 2), -2 * (k : ℝ) * q k * (r / f ^ (2 * k + 1)) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k + 1 ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have h3 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), if k + 1 = s then 2 * c₀ * p k else 0) *
        (r / f ^ (2 * s - 1))) =
      2 * c₀ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), p k * (r / f ^ (2 * k + 1)) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k + 1 ∈ Finset.Icc 1 m := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  have h4 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
        if k + l + 1 = s then 2 * p k * q l else 0) * (r / f ^ (2 * s - 1))) =
      2 * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
        p k * q l * (r / f ^ (2 * (k + l) + 1)) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hmem : k + l + 1 ∈ Finset.Icc 1 m := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hl ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
    rw [show 2 * (k + l + 1) - 1 = 2 * (k + l) + 1 by omega]; ring
  have h5 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then -2 * (L + 1) * p k else 0) /
        f ^ (2 * s)) =
      ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), -2 * (L + 1) * p k / f ^ (2 * k) := by
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
  have h6 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        if k + 1 = s then -(2 * (k : ℝ) + 1) * p k else 0) / f ^ (2 * s)) =
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), -(2 * (k : ℝ) + 1) * p k / f ^ (2 * k + 2) := by
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k + 1 ∈ Finset.Icc 1 m := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  have h7 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then 2 * (k : ℝ) * p k else 0) / f ^ (2 * s)) =
      ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), 2 * (k : ℝ) * p k / f ^ (2 * k) := by
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
  have h8 : κ * (∑ s ∈ Finset.Icc 1 m,
      ((∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) / κ) / f ^ (2 * s)) =
      2 * c₀ * ∑ k ∈ Finset.Icc 1 (m / 2), q k / f ^ (2 * k) := by
    rw [Finset.mul_sum]
    have hκ_div : (∑ s ∈ Finset.Icc 1 m,
        κ * (((∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) / κ) / f ^ (2 * s))) =
        ∑ s ∈ Finset.Icc 1 m,
          (∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) / f ^ (2 * s) :=
      Finset.sum_congr rfl fun _ _ ↦ by field_simp [hκ_ne, hf_ne]
    rw [hκ_div]
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]; ring
  have h9 : κ * (∑ s ∈ Finset.Icc 1 m,
      ((∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
        if k + l = s then q k * q l else 0) / κ) / f ^ (2 * s)) =
      ∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2), q k * q l / f ^ (2 * (k + l)) := by
    rw [Finset.mul_sum]
    have hκ_div : (∑ s ∈ Finset.Icc 1 m,
        κ * (((∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
          if k + l = s then q k * q l else 0) / κ) / f ^ (2 * s))) =
        ∑ s ∈ Finset.Icc 1 m,
          (∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
            if k + l = s then q k * q l else 0) / f ^ (2 * s) :=
      Finset.sum_congr rfl fun _ _ ↦ by field_simp [hκ_ne, hf_ne]
    rw [hκ_div]
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hmem : k + l ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hk hl ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
  have h10 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k + l + 1 = s then p k * p l else 0) / f ^ (2 * s)) =
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        p k * p l / f ^ (2 * (k + l + 1)) := by
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hmem : k + l + 1 ∈ Finset.Icc 1 m := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hl ⊢; omega
    rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
  have h11 : (∑ s ∈ Finset.Icc 1 m,
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k + l = s then p k * p l else 0) / f ^ (2 * s)) =
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
        if k = 0 ∧ l = 0 then 0 else p k * p l / f ^ (2 * (k + l)) := by
    simp_rw [Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.sum_ite_eq]
    by_cases h0 : k = 0 ∧ l = 0
    · simp [h0]
    · have hmem : k + l ∈ Finset.Icc 1 m := by
        simp only [Finset.mem_range, Finset.mem_Icc] at hk hl ⊢; omega
      simp [h0, hmem]
  have hsplit : (∑ s ∈ Finset.Icc 1 m,
      (kcGenPotentialCoeff κ L 𝒬 m a (2 * s - 1) * r / f ^ (2 * s - 1) +
        kcGenPotentialCoeff κ L 𝒬 m a (2 * s) / f ^ (2 * s))) =
      (∑ s ∈ Finset.Icc 1 m,
        (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), if s ≤ k then q k else 0) *
          (r / f ^ (2 * s - 1))) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.Icc 1 (m / 2), if k + 1 = s then -2 * (k : ℝ) * q k else 0) *
          (r / f ^ (2 * s - 1))) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.range ((m - 1) / 2 + 1), if k + 1 = s then 2 * c₀ * p k else 0) *
          (r / f ^ (2 * s - 1))) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
          if k + l + 1 = s then 2 * p k * q l else 0) * (r / f ^ (2 * s - 1))) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then -2 * (L + 1) * p k else 0) /
          f ^ (2 * s)) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          if k + 1 = s then -(2 * (k : ℝ) + 1) * p k else 0) / f ^ (2 * s)) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), if k = s then 2 * (k : ℝ) * p k else 0) /
          f ^ (2 * s)) +
      (∑ s ∈ Finset.Icc 1 m,
        ((∑ k ∈ Finset.Icc 1 (m / 2), if k = s then 2 * c₀ * q k else 0) / κ) / f ^ (2 * s)) +
      (∑ s ∈ Finset.Icc 1 m,
        ((∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2),
          if k + l = s then q k * q l else 0) / κ) / f ^ (2 * s)) +
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
          if k + l + 1 = s then p k * p l else 0) / f ^ (2 * s)) -
      (∑ s ∈ Finset.Icc 1 m,
        (∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
          if k + l = s then p k * p l else 0) / f ^ (2 * s)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hodd_eval s hs, heven_eval s hs]
    ring
  rw [hsplit]
  simp only [mul_add κ, mul_sub κ]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

/-- **General-`m` Riccati potential verification** (Eqs. `(4.30)`–`(4.34)`): when `1 ≤ m`, `0 < κ`,
and `a` solves the generating-function linear system `IsKCGeneratingCoeffSystem κ 𝒬 m a`, the
first DSUSY partner potential of `kcGenSuperpotential₁ κ L 𝒬 m a` shifted by `kcGenEnergy₀`
reproduces the `m`-term `extendedKCPotential` with Coulomb charge `2 (L + 1) (L + 2) 𝒬` and
coefficients `kcGenPotentialCoeff κ L 𝒬 m a` on `(0, 1 / √κ)`. -/
theorem dsusyPartnerPot₁_kcGenSuperpotential₁_eq {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hsys : IsKCGeneratingCoeffSystem κ 𝒬 m a) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ) (kcGenSuperpotential₁ κ L 𝒬 m a) r +
        kcGenEnergy₀ κ L 𝒬 m (a 0) =
      extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) m
        (kcGenPotentialCoeff κ L 𝒬 m a) r := by
  intro r hr
  have hc6 := kcGeneratingCoeff_cond_six hsys
  have hc1 := (isKCGeneratingCoeffSystem_iff κ 𝒬 m a).mp hsys |>.1
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hf_ne : sphereFactor κ r ≠ 0 := sphereFactor_ne_zero hκ hr
  have hf2 : sphereFactor κ r ^ 2 = 1 - κ * r ^ 2 := sq_sphereFactor_of_mem_Ioo hκ hr
  have hκr2 : κ * r ^ 2 = 1 - sphereFactor κ r ^ 2 := mul_sq_eq_one_sub_sq_sphereFactor hκ hr
  rw [dsusyPartnerPot₁_def, (hasDerivAt_kcGenSuperpotential₁ hκ hr).deriv,
    kcGenSuperpotential₁_eq_decomposed, extendedKCPotential_def,
    sum_Icc_expand_odd_even_pot hm hκ a hr]
  set f := sphereFactor κ r
  set c₀ := kcGenSupConst L 𝒬 a
  set p := kcGenSupOddCoeff L m a
  set q := kcGenSupEvenCoeff L a
  set S_odd : ℝ := ∑ k ∈ Finset.range ((m - 1) / 2 + 1), p k * (r / f ^ (2 * k + 1))
  set S_even : ℝ := ∑ k ∈ Finset.Icc 1 (m / 2), q k / f ^ (2 * k)
  have hhead : (-(L + 1) * (f / r)) ^ 2 - f * ((L + 1) / (r ^ 2 * f)) =
      L * (L + 1) / r ^ 2 - (L + 1) ^ 2 * κ := by
    field_simp [hr_ne, hf_ne]
    rw [hf2]
    ring
  have hfr_cross_odd : -2 * (L + 1) * (f / r) * (κ * S_odd) =
      -2 * (L + 1) * κ * p 0 +
        κ * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), -2 * (L + 1) * p k / f ^ (2 * k) := by
    dsimp only [S_odd]
    rw [range_succ_eq_insert_Icc', Finset.sum_insert (by simp)]
    simp only [mul_zero, zero_add, pow_one]
    have hsplit_m : -2 * (L + 1) * (f / r) *
        (κ * (p 0 * (r / f) + ∑ x ∈ Finset.Icc 1 ((m - 1) / 2), p x * (r / f ^ (2 * x + 1)))) =
        -2 * (L + 1) * (f / r) * (κ * (p 0 * (r / f))) +
          κ * ∑ x ∈ Finset.Icc 1 ((m - 1) / 2),
            -2 * (L + 1) * (f / r) * (p x * (r / f ^ (2 * x + 1))) := by
      rw [← Finset.mul_sum, Finset.mul_sum]
      rw [show -2 * (L + 1) * (f / r) * (κ * (p 0 * (r / f) +
          ∑ x ∈ Finset.Icc 1 ((m - 1) / 2), p x * (r / f ^ (2 * x + 1)))) =
        -2 * (L + 1) * (f / r) * (κ * (p 0 * (r / f))) +
          κ * (-2 * (L + 1) * (f / r) *
            ∑ x ∈ Finset.Icc 1 ((m - 1) / 2), p x * (r / f ^ (2 * x + 1))) by ring,
        Finset.mul_sum]
    rw [hsplit_m]
    congr 1
    · field_simp [hr_ne, hf_ne]
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [pow_succ]
      field_simp [hr_ne, hf_ne]
  have hfr_cross_even : -2 * (L + 1) * (f / r) * S_even =
      (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), q k) * (f / r) +
        (-2 * (L + 1) * κ * ∑ k ∈ Finset.Icc 1 (m / 2),
          q k * ∑ j ∈ Finset.range k, r / f ^ (2 * j + 1)) := by
    dsimp only [S_even]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hodd := one_div_mul_pow_odd_sphereFactor hκ hr (k - 1)
    rw [show k - 1 + 1 = k by omega, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hodd
    have hpow : f ^ (2 * k) = f ^ (2 * k - 1) * f := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    have h1 : -2 * (L + 1) * (f / r) * (q k / f ^ (2 * k)) =
        -2 * (L + 1) * q k * (1 / (r * f ^ (2 * k - 1))) := by rw [hpow]; field_simp [hr_ne, hf_ne]
    rw [h1, hodd]; ring
  have hd_odd : -f * (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        p k * ((1 + 2 * (k : ℝ) * κ * r ^ 2) / f ^ (2 * k + 3))) =
      (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), -(2 * (k : ℝ) + 1) * p k / f ^ (2 * k + 2)) +
        (κ * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), 2 * (k : ℝ) * p k / f ^ (2 * k)) := by
    have hsplit_zero : (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), 2 * (k : ℝ) * p k / f ^ (2 * k)) =
        ∑ k ∈ Finset.range ((m - 1) / 2 + 1), 2 * (k : ℝ) * p k / f ^ (2 * k) := by
      rw [range_succ_eq_insert_Icc', Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
    rw [hsplit_zero, ← mul_add κ, ← Finset.sum_add_distrib, ← mul_assoc (-f) κ,
      mul_comm (-f) κ, mul_assoc κ (-f)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnum : 1 + 2 * (k : ℝ) * κ * r ^ 2 = (2 * (k : ℝ) + 1) - 2 * (k : ℝ) * f ^ 2 := by
      linear_combination 2 * (k : ℝ) * hκr2
    rw [hnum, show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]
    field_simp [hf_ne]; ring
  have hd_even : -f * (∑ k ∈ Finset.Icc 1 (m / 2),
        q k * (2 * (k : ℝ) * κ * r / f ^ (2 * k + 2))) =
      κ * ∑ k ∈ Finset.Icc 1 (m / 2), -2 * (k : ℝ) * q k * (r / f ^ (2 * k + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    field_simp [hf_ne]
  have hS_odd_sq : (κ * S_odd) ^ 2 =
      -κ * p 0 ^ 2 +
        (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
          p k * p l / f ^ (2 * (k + l + 1))) -
        (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
          if k = 0 ∧ l = 0 then 0 else p k * p l / f ^ (2 * (k + l))) := by
    dsimp only [S_odd]
    let A : ℝ := ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
      if k = 0 ∧ l = 0 then p k * p l / f ^ (2 * (k + l)) else 0
    let B : ℝ := ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
      if k = 0 ∧ l = 0 then 0 else p k * p l / f ^ (2 * (k + l))
    let C : ℝ := ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
      p k * p l / f ^ (2 * (k + l))
    let D : ℝ := ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
      p k * p l / f ^ (2 * (k + l + 1))
    have hzero : κ * p 0 ^ 2 = κ * A := by
      dsimp only [A]
      rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hk0])
        (by simp), Finset.sum_eq_single 0 (fun l _ hl0 ↦ by simp [hl0]) (by simp)]
      simp [sq]
    have hcomb : A + B = C := by
      dsimp only [A, B, C]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
    have hrhs : -κ * p 0 ^ 2 + κ * D - κ * B =
        κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.range ((m - 1) / 2 + 1),
          (p k * p l / f ^ (2 * (k + l + 1)) - p k * p l / f ^ (2 * (k + l))) := by
      rw [show -κ * p 0 ^ 2 = -(κ * p 0 ^ 2) by ring, hzero,
        show -(κ * A) + κ * D - κ * B = κ * (D - (A + B)) by ring, hcomb]
      dsimp only [D, C]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
    change (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), p k * (r / f ^ (2 * k + 1))) ^ 2 =
      -κ * p 0 ^ 2 + κ * D - κ * B
    rw [hrhs, sq, mul_mul_mul_comm, ← sq,
      show ∀ X : ℝ, κ ^ 2 * X = κ * (κ * X) from fun _ ↦ by ring]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbase : κ * (p k * (r / f ^ (2 * k + 1)) * (p l * (r / f ^ (2 * l + 1)))) =
        p k * p l * (1 - f ^ 2) / (f ^ (2 * k + 1) * f ^ (2 * l + 1)) := by
      rw [← hκr2]; ring
    have hf_prod : f ^ (2 * k + 1) * f ^ (2 * l + 1) = f ^ (2 * (k + l + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hf_sum : f ^ (2 * (k + l + 1)) = f ^ (2 * (k + l)) * f ^ 2 := by
      rw [← pow_add]; congr 1
    rw [hbase, hf_prod, hf_sum]
    field_simp [hf_ne]
  have hS_even_sq : S_even ^ 2 =
      ∑ k ∈ Finset.Icc 1 (m / 2), ∑ l ∈ Finset.Icc 1 (m / 2), q k * q l / f ^ (2 * (k + l)) := by
    dsimp only [S_even]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show 2 * (k + l) = 2 * k + 2 * l by omega, pow_add]; ring
  have hS_odd_even : 2 * (κ * S_odd) * S_even =
      2 * κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ∑ l ∈ Finset.Icc 1 (m / 2),
        p k * q l * (r / f ^ (2 * (k + l) + 1)) := by
    dsimp only [S_odd, S_even]
    rw [← mul_assoc 2 κ, mul_assoc (2 * κ), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show 2 * (k + l) + 1 = (2 * k + 1) + 2 * l by omega, pow_add]; ring
  have hcoulomb : -(L + 1) * (f / r) * (2 * c₀) +
      (-2 * (L + 1) * ∑ k ∈ Finset.Icc 1 (m / 2), q k) * (f / r) =
      -(2 * (L + 1) * (L + 2) * 𝒬) / r * f := by
    have hsum_q : ∑ k ∈ Finset.Icc 1 (m / 2), q k =
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) := by
      dsimp only [q, kcGenSupEvenCoeff]; rw [← Finset.mul_sum]
    have hsum_a : ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) = 𝒬 - 𝒬 * a 0 := by linarith
    dsimp only [c₀, kcGenSupConst]
    rw [hsum_q, hsum_a]; ring
  have hconst : -(L + 1) ^ 2 * κ - 2 * (L + 1) * κ * p 0 + c₀ ^ 2 - κ * p 0 ^ 2 +
      kcGenEnergy₀ κ L 𝒬 m (a 0) = 0 := by
    dsimp only [c₀, p, kcGenSupConst, kcGenSupOddCoeff]
    simp only [↓reduceIte]
    have hE := kcGenEnergy₀_eq_constantTerm (κ := κ) (L := L) (𝒬 := 𝒬) hc1
    linarith
  have hexpand : (-(L + 1) * (f / r) + c₀ + κ * S_odd + S_even) ^ 2 =
      (-(L + 1) * (f / r)) ^ 2 + -(L + 1) * (f / r) * (2 * c₀) +
        -2 * (L + 1) * (f / r) * (κ * S_odd) + -2 * (L + 1) * (f / r) * S_even +
        c₀ ^ 2 + 2 * c₀ * (κ * S_odd) + 2 * c₀ * S_even +
        2 * (κ * S_odd) * S_even + (κ * S_odd) ^ 2 + S_even ^ 2 := by ring
  have hd_split : f * ((L + 1) / (r ^ 2 * f) +
        κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          p k * ((1 + 2 * (k : ℝ) * κ * r ^ 2) / f ^ (2 * k + 3)) +
        ∑ k ∈ Finset.Icc 1 (m / 2), q k * (2 * (k : ℝ) * κ * r / f ^ (2 * k + 2))) =
      f * ((L + 1) / (r ^ 2 * f)) +
        -(-f * (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          p k * ((1 + 2 * (k : ℝ) * κ * r ^ 2) / f ^ (2 * k + 3)))) +
        -(-f * (∑ k ∈ Finset.Icc 1 (m / 2),
          q k * (2 * (k : ℝ) * κ * r / f ^ (2 * k + 2)))) := by ring
  rw [hexpand, hd_split, sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_neg_eq_add, sub_neg_eq_add,
    hfr_cross_odd, hfr_cross_even, hd_odd, hd_even, hS_odd_sq, hS_even_sq, hS_odd_even]
  dsimp only [S_odd, S_even]
  linear_combination hhead + hcoulomb + hconst

end Papers.arxiv_2206_01033

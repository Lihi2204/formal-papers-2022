module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2206_00639.DiracSpinorFierz
public import Papers.arxiv_2206_00639.MinoginComparison

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Essential Fierz Identities, Boost Family, and Refutation of the Zero-Two-Form Claim

This module formalizes Section 4 ("Algebraic interpretation of the Fierz identities") of Dale–
Herrero–Morales-Lladosa (`arXiv:2206.00639v1`) under standard Lean axioms. It proves spinor
satisfaction of the Crawford, Pauli, relative 16-equation, and Minogin 21-equation systems;
defines the boost-parameterized current family `(J_ξ, K_ξ)` and chiral spinor family `Ψ_ξ` with
exact parity, time-reversal, and bilinear transformation laws; establishes the regular-case
equivalence theorems (Statement (a)); proves the singular-case collinear and null-zero limits and
singular spinor characterization (Statement (b)); and provides a formal Weyl-spinor refutation of
the source's false zero-spin-two-form claim (Statement (c) and Abstract).

## Main declarations

- `spinor_satisfiesCrawfordFierz`, `spinor_satisfiesPauliIdentities`,
  `spinor_satisfiesRelativeFierz16`, `spinor_satisfiesMinogin21`.
- `boostCurrentJ`, `boostCurrentK`, `boostCurrentJ_eq_cosh_sinh`, `boostCurrentK_eq_sinh_cosh`,
  `boostCurrent_pauli`, `boostCurrent_crawford`, `boostCurrentJ_swap_parity`,
  `boostCurrentK_swap_parity`, `boostCurrentJ_time_reversal`, `boostCurrentK_time_reversal`.
- `chiralBoostSpinor`, `scalarOmega1_chiralBoostSpinor`, `pseudoscalarOmega2_chiralBoostSpinor`,
  `spinTwoForm_chiralBoostSpinor`, `vectorCurrent_chiralBoostSpinor`,
  `axialCurrent_chiralBoostSpinor`.
- `regular_fierz_iff_boostFamily`, `regular_fierz_iff_unique_boostFamily_of_future`,
  `regular_fierz_iff_eigen_and_relative`.
- `singular_boost_limit_collinear`, `singular_boost_limit_null_zero`, `singular_spinor_fierz`.
- `weylBasisSpinor`, `exists_nonzero_spinor_spinTwoForm_eq_zero`,
  `not_timelike_vectorCurrent_when_spinTwoForm_eq_zero`,
  `not_noncollinear_spinor_currents_when_spinTwoForm_eq_zero`,
  `not_exists_null_pair_in_currentSpan_when_spinTwoForm_eq_zero`,
  `spinTwoForm_eq_zero_chiralBoostSpinor`.

## Source correspondence

- `main.tex` (`\label{sec:4}`, lines 413–574, Abstract line 57):
  - `\label{Craw1}`–`\label{Craw4}`, `\label{alfake}`–`\label{betakjhje}`, Statements (a), (b),
    (c), `\label{subsec:4c}`.

## Formalization Notes

- Statement (c) (`\label{subsec:4c}`, Abstract): a spinor with `S = 0` satisfies `Ω₁ = Ω₂ = 0`,
  `J² = K² = J · K = 0`, and `K = ±J` rather than having a timelike `J`, spacelike `K`, or two
  non-collinear currents spanning a `l · n = -1` null pair. Refuted by `weylBasisSpinor`.
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix
open LinearMap (BilinForm)
open exteriorPower

/-! ## Private Bilinear, Observer, and Algebraic Helpers -/

private lemma minkowskiBilin_add_left (x y z : MinkowskiVec) :
    minkowskiBilin (x + y) z = minkowskiBilin x z + minkowskiBilin y z :=
  by rw [map_add, LinearMap.add_apply]

private lemma minkowskiBilin_add_right (x y z : MinkowskiVec) :
    minkowskiBilin x (y + z) = minkowskiBilin x y + minkowskiBilin x z := by rw [map_add]

private lemma minkowskiBilin_sub_left (x y z : MinkowskiVec) :
    minkowskiBilin (x - y) z = minkowskiBilin x z - minkowskiBilin y z :=
  by rw [map_sub, LinearMap.sub_apply]

private lemma minkowskiBilin_sub_right (x y z : MinkowskiVec) :
    minkowskiBilin x (y - z) = minkowskiBilin x y - minkowskiBilin x z := by rw [map_sub]

private lemma minkowskiBilin_smul_left (a : ℝ) (x y : MinkowskiVec) :
    minkowskiBilin (a • x) y = a * minkowskiBilin x y :=
  by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma minkowskiBilin_smul_right (a : ℝ) (x y : MinkowskiVec) :
    minkowskiBilin x (a • y) = a * minkowskiBilin x y := by rw [map_smul, smul_eq_mul]

private lemma observerTime_add (u x y : MinkowskiVec) :
    observerTime u (x + y) = observerTime u x + observerTime u y :=
  by rw [observerTime_def, observerTime_def, observerTime_def, minkowskiBilin_add_left]; ring

private lemma observerTime_smul (u : MinkowskiVec) (a : ℝ) (x : MinkowskiVec) :
    observerTime u (a • x) = a * observerTime u x :=
  by rw [observerTime_def, observerTime_def, minkowskiBilin_smul_left]; ring

private lemma observerTime_neg (u x : MinkowskiVec) :
    observerTime u (-x) = -observerTime u x :=
  by rw [observerTime_def, observerTime_def, map_neg, LinearMap.neg_apply, neg_neg]

private lemma lorentzForm_eq_neg_minkowskiBilin (x y : MinkowskiVec) :
    LinearMap.BilinForm.lorentzForm ℝ 3 x y = -minkowskiBilin x y :=
  by rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg]

private lemma exists_smul_eq_of_minkowskiBilin_isotropic {u v : MinkowskiVec}
    (huu : minkowskiBilin u u = 0) (hvv : minkowskiBilin v v = 0)
    (huv : minkowskiBilin u v = 0) (hu : u ≠ 0) :
    ∃ c : ℝ, v = c • u :=
  (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).exists_smul_eq_of_isotropic
    (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3)
    (by rw [lorentzForm_eq_neg_minkowskiBilin, huu, neg_zero])
    (by rw [lorentzForm_eq_neg_minkowskiBilin, hvv, neg_zero])
    (by rw [lorentzForm_eq_neg_minkowskiBilin, huv, neg_zero]) hu

private lemma pauliIdentities_iff_null_pair (J K : MinkowskiVec) {α β : ℝ}
    (hab : α ^ 2 + β ^ 2 ≠ 0) :
    let c := 1 / √(2 * (α ^ 2 + β ^ 2))
    let l := c • (J + K)
    let n := c • (J - K)
    SatisfiesPauliIdentities J K α β ↔
      minkowskiBilin l l = 0 ∧ minkowskiBilin n n = 0 ∧ minkowskiBilin l n = -1 := by
  dsimp only
  set r : ℝ := α ^ 2 + β ^ 2
  have hr_pos : 0 < r := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
  have h2r_pos : 0 < 2 * r := by linarith
  set c : ℝ := 1 / √(2 * r)
  have hc_sq : c * c = (2 * r)⁻¹ := by
    dsimp only [c]; rw [one_div, ← mul_inv, Real.mul_self_sqrt h2r_pos.le]
  have hll_eq : minkowskiBilin (c • (J + K)) (c • (J + K)) =
      (c * c) * (minkowskiBilin J J + 2 * minkowskiBilin J K + minkowskiBilin K K) := by
    simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_add_left,
      minkowskiBilin_add_right, minkowskiBilin_comm K J]; ring
  have hnn_eq : minkowskiBilin (c • (J - K)) (c • (J - K)) =
      (c * c) * (minkowskiBilin J J - 2 * minkowskiBilin J K + minkowskiBilin K K) := by
    simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_sub_left,
      minkowskiBilin_sub_right, minkowskiBilin_comm K J]; ring
  have hln_eq : minkowskiBilin (c • (J + K)) (c • (J - K)) =
      (c * c) * (minkowskiBilin J J - minkowskiBilin K K) := by
    simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_add_left,
      minkowskiBilin_sub_right, minkowskiBilin_comm K J]; ring
  have hcc_ne : c * c ≠ 0 := by rw [hc_sq]; exact inv_ne_zero h2r_pos.ne'
  rw [satisfiesPauliIdentities_def, hll_eq, hnn_eq, hln_eq, hc_sq]
  constructor
  · rintro ⟨hJJ, hKK, hJK⟩
    have h1 : minkowskiBilin J J = -r := by linarith
    rw [h1, hKK, hJK]
    refine ⟨by ring, by ring, ?_⟩
    rw [show -r - r = -(2 * r) by ring, mul_neg, inv_mul_cancel₀ h2r_pos.ne']
  · rintro ⟨hll, hnn, hln⟩
    have h1 : minkowskiBilin J J + 2 * minkowskiBilin J K + minkowskiBilin K K = 0 :=
      (mul_eq_zero.mp (by rw [hc_sq]; exact hll)).resolve_left hcc_ne
    have h2 : minkowskiBilin J J - 2 * minkowskiBilin J K + minkowskiBilin K K = 0 :=
      (mul_eq_zero.mp (by rw [hc_sq]; exact hnn)).resolve_left hcc_ne
    have h3 : minkowskiBilin J J - minkowskiBilin K K = -(2 * r) := by
      have hln' : (2 * r)⁻¹ * (minkowskiBilin J J - minkowskiBilin K K) = -1 := hln
      calc minkowskiBilin J J - minkowskiBilin K K
          = (2 * r) * ((2 * r)⁻¹ * (minkowskiBilin J J - minkowskiBilin K K)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2r_pos.ne', one_mul]
        _ = -(2 * r) := by rw [hln']; ring
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma covariant_interiorProd_iff_null_eigen (S : ⋀[ℝ]^2 MinkowskiVec)
    (J K : MinkowskiVec) {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0) :
    let c := 1 / √(2 * (α ^ 2 + β ^ 2))
    let l := c • (J + K)
    let n := c • (J - K)
    (interiorProd J S = (-α) • K ∧ interiorProd K S = (-α) • J ∧
      interiorProd J (hodgeStarTwo S) = β • K ∧ interiorProd K (hodgeStarTwo S) = β • J) ↔
      (interiorProd l S = (-α) • l ∧ interiorProd n S = α • n ∧
        interiorProd l (hodgeStarTwo S) = β • l ∧
        interiorProd n (hodgeStarTwo S) = (-β) • n) := by
  dsimp only
  have h2r_pos : 0 < 2 * (α ^ 2 + β ^ 2) := by
    have hr := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm; linarith
  set c : ℝ := 1 / √(2 * (α ^ 2 + β ^ 2))
  have h2c_ne : 2 * c ≠ 0 := mul_ne_zero (by norm_num)
    (one_div_ne_zero (Real.sqrt_pos.mpr h2r_pos).ne')
  have hJ : J = (2 * c)⁻¹ • (c • (J + K) + c • (J - K)) := by
    rw [show c • (J + K) + c • (J - K) = (2 * c) • J by module, smul_smul,
      inv_mul_cancel₀ h2c_ne, one_smul]
  have hK : K = (2 * c)⁻¹ • (c • (J + K) - c • (J - K)) := by
    rw [show c • (J + K) - c • (J - K) = (2 * c) • K by module, smul_smul,
      inv_mul_cancel₀ h2c_ne, one_smul]
  constructor
  · rintro ⟨hJS, hKS, hJstar, hKstar⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hJS, hKS]; module
    · rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hJS, hKS]; module
    · rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hJstar, hKstar]; module
    · rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hJstar, hKstar]; module
  · rintro ⟨hlS, hnS, hlstar, hnstar⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [hJ]
      rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlS, hnS]
      conv_rhs => rw [hK]
      module
    · conv_lhs => rw [hK]
      rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hlS, hnS]
      conv_rhs => rw [hJ]
      module
    · conv_lhs => rw [hJ]
      rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlstar, hnstar]
      conv_rhs => rw [hK]
      module
    · conv_lhs => rw [hK]
      rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hlstar, hnstar]
      conv_rhs => rw [hJ]
      module

/-! ## 1. Spinor Satisfaction of the Fierz Systems -/

/-- The bilinear covariants `(S, J, K, Ω₂, Ω₁)` of any Dirac spinor satisfy Crawford's
overcomplete covariant Fierz system. -/
theorem spinor_satisfiesCrawfordFierz (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    SatisfiesCrawfordFierz (spinTwoForm rep Ψ) (vectorCurrent rep Ψ) (axialCurrent rep Ψ)
      (pseudoscalarOmega2 rep Ψ) (scalarOmega1 rep Ψ) := by
  rw [satisfiesCrawfordFierz_def]
  refine ⟨interiorProd_vectorCurrent_spinTwoForm rep Ψ,
    interiorProd_axialCurrent_spinTwoForm rep Ψ,
    interiorProd_vectorCurrent_hodgeStar_spinTwoForm rep Ψ,
    interiorProd_axialCurrent_hodgeStar_spinTwoForm rep Ψ,
    (wedgeOne_vectorCurrent_axialCurrent rep Ψ).symm,
    (hodgeStarTwo_wedgeOne_vectorCurrent_axialCurrent rep Ψ).symm,
    trSq_spinTwoForm rep Ψ, ?_⟩
  rw [trMulHodgeStar_spinTwoForm]; ring

/-- The vector and axial currents `(J, K)` of any Dirac spinor satisfy the quadratic Pauli
identities with parameters `(Ω₂, Ω₁)`. -/
theorem spinor_satisfiesPauliIdentities (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    SatisfiesPauliIdentities (vectorCurrent rep Ψ) (axialCurrent rep Ψ)
      (pseudoscalarOmega2 rep Ψ) (scalarOmega1 rep Ψ) := by
  rw [satisfiesPauliIdentities_def]
  refine ⟨?_, ?_, minkowskiBilin_vectorCurrent_axialCurrent rep Ψ⟩
  · rw [vectorCurrent_minkowskiBilin_self]; ring
  · rw [axialCurrent_minkowskiBilin_self]; ring

/-- The bilinear covariants of any Dirac spinor satisfy the 3+1 relative 16-equation Fierz system
with respect to every unit timelike observer `u`. -/
theorem spinor_satisfiesRelativeFierz16 (rep : DiracGammaRep) (Ψ : DiracSpinor)
    {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    SatisfiesRelativeFierz16 u (spinTwoForm rep Ψ) (vectorCurrent rep Ψ)
      (axialCurrent rep Ψ) (pseudoscalarOmega2 rep Ψ) (scalarOmega1 rep Ψ) := by
  have hCraw := spinor_satisfiesCrawfordFierz rep Ψ
  rw [satisfiesCrawfordFierz_def] at hCraw
  rcases hCraw with ⟨h1, h2, h3, h4, _⟩
  exact (satisfiesRelativeFierz16_iff_covariant hu _ _ _ _ _).mpr ⟨h1, h2, h3, h4⟩

/-- The bilinear covariants of any Dirac spinor satisfy Minogin's 21-equation system with respect
to every unit timelike observer `u`. -/
theorem spinor_satisfiesMinogin21 (rep : DiracGammaRep) (Ψ : DiracSpinor)
    {u : MinkowskiVec} (hu : IsTimelikeUnit u) :
    SatisfiesMinogin21 u (spinTwoForm rep Ψ) (vectorCurrent rep Ψ) (axialCurrent rep Ψ)
      (pseudoscalarOmega2 rep Ψ) (scalarOmega1 rep Ψ) :=
  satisfiesCrawfordFierz_implies_minogin21 hu (spinor_satisfiesCrawfordFierz rep Ψ)
    (spinor_satisfiesPauliIdentities rep Ψ)

/-! ## 2. Boost Current Family `(J_ξ, K_ξ)` and Chiral Spinor Family `Ψ_ξ` -/

/-- Boost-parameterized vector current `J_ξ = √((α² + β²) / 2) (e^ξ l + e^{-ξ} n)`. -/
noncomputable def boostCurrentJ (α β ξ : ℝ) (l n : MinkowskiVec) : MinkowskiVec :=
  √((α ^ 2 + β ^ 2) / 2) • (Real.exp ξ • l + Real.exp (-ξ) • n)

/-- Definitional unfolding of `boostCurrentJ`. -/
theorem boostCurrentJ_def (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentJ α β ξ l n =
      √((α ^ 2 + β ^ 2) / 2) • (Real.exp ξ • l + Real.exp (-ξ) • n) := by rfl

/-- Boost-parameterized axial current `K_ξ = √((α² + β²) / 2) (e^ξ l - e^{-ξ} n)`. -/
noncomputable def boostCurrentK (α β ξ : ℝ) (l n : MinkowskiVec) : MinkowskiVec :=
  √((α ^ 2 + β ^ 2) / 2) • (Real.exp ξ • l - Real.exp (-ξ) • n)

/-- Definitional unfolding of `boostCurrentK`. -/
theorem boostCurrentK_def (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentK α β ξ l n =
      √((α ^ 2 + β ^ 2) / 2) • (Real.exp ξ • l - Real.exp (-ξ) • n) := by rfl

/-- Boost transformation `J_ξ = cosh ξ • J_0 + sinh ξ • K_0` in the `{l, n}` plane. -/
theorem boostCurrentJ_eq_cosh_sinh (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentJ α β ξ l n =
      Real.cosh ξ • boostCurrentJ α β 0 l n + Real.sinh ξ • boostCurrentK α β 0 l n := by
  have h1 : Real.cosh ξ + Real.sinh ξ = Real.exp ξ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh ξ - Real.sinh ξ = Real.exp (-ξ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [boostCurrentJ_def, boostCurrentJ_def, boostCurrentK_def, ← h1, ← h2]
  simp only [neg_zero, Real.exp_zero, one_smul]; module

/-- Boost transformation `K_ξ = sinh ξ • J_0 + cosh ξ • K_0` in the `{l, n}` plane. -/
theorem boostCurrentK_eq_sinh_cosh (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentK α β ξ l n =
      Real.sinh ξ • boostCurrentJ α β 0 l n + Real.cosh ξ • boostCurrentK α β 0 l n := by
  have h1 : Real.sinh ξ + Real.cosh ξ = Real.exp ξ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh ξ - Real.sinh ξ = Real.exp (-ξ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [boostCurrentK_def, boostCurrentJ_def, boostCurrentK_def, ← h1, ← h2]
  simp only [neg_zero, Real.exp_zero, one_smul]; module

/-- For every normalized null pair `(l, n)` and every rapidity `ξ`, `(J_ξ, K_ξ)` satisfies the
Pauli identities with parameters `(α, β)`. -/
theorem boostCurrent_pauli (α β ξ : ℝ) {l n : MinkowskiVec} (hl : minkowskiBilin l l = 0)
    (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) :
    SatisfiesPauliIdentities (boostCurrentJ α β ξ l n) (boostCurrentK α β ξ l n) α β := by
  rw [satisfiesPauliIdentities_def, boostCurrentJ_def, boostCurrentK_def]
  have hsqrt : √((α ^ 2 + β ^ 2) / 2) * √((α ^ 2 + β ^ 2) / 2) = (α ^ 2 + β ^ 2) / 2 :=
    Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_add_left,
    minkowskiBilin_add_right, minkowskiBilin_sub_left, minkowskiBilin_sub_right, hl, hn,
    minkowskiBilin_comm n l, hln]
  refine ⟨?_, ?_, by ring⟩
  · calc -(√((α ^ 2 + β ^ 2) / 2) * _)
        = (√((α ^ 2 + β ^ 2) / 2) * √((α ^ 2 + β ^ 2) / 2)) *
            (2 * (Real.exp ξ * Real.exp (-ξ))) := by ring
      _ = α ^ 2 + β ^ 2 := by rw [hsqrt, hexp]; ring
  · calc √((α ^ 2 + β ^ 2) / 2) * _
        = (√((α ^ 2 + β ^ 2) / 2) * √((α ^ 2 + β ^ 2) / 2)) *
            (2 * (Real.exp ξ * Real.exp (-ξ))) := by ring
      _ = α ^ 2 + β ^ 2 := by rw [hsqrt, hexp]; ring

/-- For every normalized null pair `(l, n)` and every rapidity `ξ`, the canonical regular 2-form
`S = α (n ∧ l) + β *(n ∧ l)` and currents `(J_ξ, K_ξ)` satisfy Crawford's Fierz system. -/
theorem boostCurrent_crawford (α β ξ : ℝ) {l n : MinkowskiVec} (hl : minkowskiBilin l l = 0)
    (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) :
    SatisfiesCrawfordFierz (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l))
      (boostCurrentJ α β ξ l n) (boostCurrentK α β ξ l n) α β := by
  rw [satisfiesCrawfordFierz_def, boostCurrentJ_def, boostCurrentK_def]
  set S : ⋀[ℝ]^2 MinkowskiVec := α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)
  set c : ℝ := √((α ^ 2 + β ^ 2) / 2)
  have hcsq : c * c = (α ^ 2 + β ^ 2) / 2 := Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlS : interiorProd l S = (-α) • l := regular_form_interiorProd_left hl hln α β
  have hnS : interiorProd n S = α • n := regular_form_interiorProd_right hn hln α β
  have hlstar : interiorProd l (hodgeStarTwo S) = β • l :=
    regular_form_hodgeStar_interiorProd_left hl hln α β
  have hnstar : interiorProd n (hodgeStarTwo S) = (-β) • n :=
    regular_form_hodgeStar_interiorProd_right hn hln α β
  have hln_w : wedgeOne l n = -wedgeOne n l := wedgeOne_swap n l
  have hwedge : wedgeOne (c • (Real.exp ξ • l + Real.exp (-ξ) • n))
      (c • (Real.exp ξ • l - Real.exp (-ξ) • n)) = (α ^ 2 + β ^ 2) • wedgeOne n l := by
    simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_sub,
      wedgeOne_self, hln_w]
    calc _ = (2 * (c * c) * (Real.exp ξ * Real.exp (-ξ))) • wedgeOne n l := by module
      _ = (α ^ 2 + β ^ 2) • wedgeOne n l := by rw [hcsq, hexp]; congr 1; ring
  have hdual : hodgeStarTwo S =
      (-β) • wedgeOne n l + α • hodgeStarTwo (wedgeOne n l) := by
    rw [show hodgeStarTwo S = β • wedgeOne l n - α • hodgeStarTwo (wedgeOne l n) from
        hodgeStarTwo_regular_form α β l n, hln_w, map_neg]
    module
  have htr1 : trSq S = 2 * (α ^ 2 - β ^ 2) := by
    rw [show trSq S = 2 * invariantA S by rw [invariantA_def]; ring,
      regular_form_invariantA hl hn hln α β]
  have htr2 : trMulHodgeStar S = -4 * α * β := by
    rw [show trMulHodgeStar S = 2 * invariantB S by rw [invariantB_def]; ring,
      regular_form_invariantB hl hn hln α β]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, htr1, htr2⟩
  · simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlS, hnS]; module
  · simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hlS, hnS]; module
  · simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlstar, hnstar]
    module
  · simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hlstar, hnstar]
    module
  · rw [hwedge, hdual]; module
  · rw [hwedge, hdual, map_smul]; module

/-- Parity transformation `(α, l, n) ↦ (-α, n, l)` sends `J_ξ` to `J_{-ξ}`. -/
theorem boostCurrentJ_swap_parity (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentJ (-α) β ξ n l = boostCurrentJ α β (-ξ) l n := by
  rw [boostCurrentJ_def, boostCurrentJ_def, neg_sq, neg_neg, add_comm (Real.exp ξ • n)]

/-- Parity transformation `(α, l, n) ↦ (-α, n, l)` sends `K_ξ` to `-K_{-ξ}`. -/
theorem boostCurrentK_swap_parity (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentK (-α) β ξ n l = -boostCurrentK α β (-ξ) l n := by
  rw [boostCurrentK_def, boostCurrentK_def, neg_sq, neg_neg]; module

/-- Time reversal `(l, n) ↦ (-n, -l)` sends `J_ξ` to `-J_{-ξ}`. -/
theorem boostCurrentJ_time_reversal (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentJ α β ξ (-n) (-l) = -boostCurrentJ α β (-ξ) l n := by
  rw [boostCurrentJ_def, boostCurrentJ_def, neg_neg]; module

/-- Time reversal `(l, n) ↦ (-n, -l)` sends `K_ξ` to `K_{-ξ}`. -/
theorem boostCurrentK_time_reversal (α β ξ : ℝ) (l n : MinkowskiVec) :
    boostCurrentK α β ξ (-n) (-l) = boostCurrentK α β (-ξ) l n := by
  rw [boostCurrentK_def, boostCurrentK_def, neg_neg]; module

/-- Explicit chiral boost spinor family `Ψ_ξ = cosh(ξ / 2) Ψ + sinh(ξ / 2) γ⁵ Ψ`. -/
noncomputable def chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    DiracSpinor :=
  (Real.cosh (ξ / 2) : ℂ) • Ψ + (Real.sinh (ξ / 2) : ℂ) • (gamma5 rep *ᵥ Ψ)

/-- Definitional unfolding of `chiralBoostSpinor`. -/
theorem chiralBoostSpinor_def (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    chiralBoostSpinor rep ξ Ψ =
      (Real.cosh (ξ / 2) : ℂ) • Ψ + (Real.sinh (ξ / 2) : ℂ) • (gamma5 rep *ᵥ Ψ) := by rfl

/-- At `ξ = 0`, `chiralBoostSpinor rep 0 Ψ = Ψ`. -/
@[simp]
theorem chiralBoostSpinor_zero (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    chiralBoostSpinor rep 0 Ψ = Ψ := by
  simp [chiralBoostSpinor_def]

private lemma star_mulVec_gamma5 (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    star (gamma5 rep *ᵥ Ψ) = star Ψ ᵥ* gamma5 rep := by
  ext i
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.conjTranspose_apply, gamma5_conjTranspose]

private lemma diracAdjoint_gamma5_mulVec (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    diracAdjoint rep (gamma5 rep *ᵥ Ψ) = -(diracAdjoint rep Ψ ᵥ* gamma5 rep) := by
  rw [diracAdjoint_def, star_mulVec_gamma5, Matrix.vecMul_vecMul, gamma5_mul_gamma,
    Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← diracAdjoint_def]

private lemma diracAdjoint_chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    diracAdjoint rep (chiralBoostSpinor rep ξ Ψ) =
      (Real.cosh (ξ / 2) : ℂ) • diracAdjoint rep Ψ -
        (Real.sinh (ξ / 2) : ℂ) • (diracAdjoint rep Ψ ᵥ* gamma5 rep) := by
  rw [chiralBoostSpinor_def, diracAdjoint_def, star_add, star_smul, star_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, ← diracAdjoint_def,
    ← diracAdjoint_def, diracAdjoint_gamma5_mulVec, smul_neg, ← sub_eq_add_neg]

private lemma diracAdjoint_chiralBoostSpinor_mulVec_of_comm (rep : DiracGammaRep) (ξ : ℝ)
    (Ψ : DiracSpinor) {M : DiracMatrix} (hM : gamma5 rep * M = M * gamma5 rep) :
    diracAdjoint rep (chiralBoostSpinor rep ξ Ψ) ⬝ᵥ (M *ᵥ chiralBoostSpinor rep ξ Ψ) =
      diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ) := by
  have hcs : (Real.cosh (ξ / 2) : ℂ) ^ 2 - (Real.sinh (ξ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (ξ / 2)
  rw [diracAdjoint_chiralBoostSpinor, chiralBoostSpinor_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, sub_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc (gamma5 rep) M, hM,
    Matrix.mul_assoc M (gamma5 rep), gamma5_mul_self, Matrix.mul_one]
  linear_combination (diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) * hcs

private lemma diracAdjoint_chiralBoostSpinor_mulVec_of_anticomm (rep : DiracGammaRep) (ξ : ℝ)
    (Ψ : DiracSpinor) {M : DiracMatrix} (hM : gamma5 rep * M = -(M * gamma5 rep)) :
    diracAdjoint rep (chiralBoostSpinor rep ξ Ψ) ⬝ᵥ (M *ᵥ chiralBoostSpinor rep ξ Ψ) =
      (Real.cosh ξ : ℂ) * (diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) +
        (Real.sinh ξ : ℂ) * (diracAdjoint rep Ψ ⬝ᵥ ((M * gamma5 rep) *ᵥ Ψ)) := by
  have hcosh : (Real.cosh ξ : ℂ) =
      (Real.cosh (ξ / 2) : ℂ) ^ 2 + (Real.sinh (ξ / 2) : ℂ) ^ 2 := by
    have h := Real.cosh_add (ξ / 2) (ξ / 2); rw [add_halves] at h
    exact_mod_cast (by linarith : Real.cosh ξ = Real.cosh (ξ / 2) ^ 2 + Real.sinh (ξ / 2) ^ 2)
  have hsinh : (Real.sinh ξ : ℂ) = 2 * (Real.cosh (ξ / 2) : ℂ) * (Real.sinh (ξ / 2) : ℂ) := by
    have h := Real.sinh_add (ξ / 2) (ξ / 2); rw [add_halves] at h
    exact_mod_cast (by linarith : Real.sinh ξ = 2 * Real.cosh (ξ / 2) * Real.sinh (ξ / 2))
  rw [diracAdjoint_chiralBoostSpinor, chiralBoostSpinor_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, sub_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc (gamma5 rep) M, hM, Matrix.neg_mul,
    Matrix.neg_mulVec, dotProduct_neg, Matrix.mul_assoc M (gamma5 rep), gamma5_mul_self,
    Matrix.mul_one]
  rw [hcosh, hsinh]; ring

private lemma gamma5_comm_gamma_mul_gamma (rep : DiracGammaRep) (μ ν : Fin 4) :
    gamma5 rep * (rep.gamma μ * rep.gamma ν) = (rep.gamma μ * rep.gamma ν) * gamma5 rep := by
  rw [← Matrix.mul_assoc, gamma5_mul_gamma, Matrix.neg_mul, Matrix.mul_assoc, gamma5_mul_gamma,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- The scalar invariant `Ω₁` is invariant under the chiral boost `Ψ ↦ Ψ_ξ`. -/
@[simp]
theorem scalarOmega1_chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    scalarOmega1 rep (chiralBoostSpinor rep ξ Ψ) = scalarOmega1 rep Ψ := by
  apply Complex.ofReal_injective
  rw [scalarOmega1_cast, scalarOmega1_cast]
  simpa [Matrix.one_mulVec] using
    diracAdjoint_chiralBoostSpinor_mulVec_of_comm rep ξ Ψ (M := 1)
      (by rw [Matrix.mul_one, Matrix.one_mul])

/-- The pseudoscalar invariant `Ω₂` is invariant under the chiral boost `Ψ ↦ Ψ_ξ`. -/
@[simp]
theorem pseudoscalarOmega2_chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    pseudoscalarOmega2 rep (chiralBoostSpinor rep ξ Ψ) = pseudoscalarOmega2 rep Ψ := by
  apply Complex.ofReal_injective
  rw [pseudoscalarOmega2_cast, pseudoscalarOmega2_cast]
  congr 1
  exact diracAdjoint_chiralBoostSpinor_mulVec_of_comm rep ξ Ψ (M := gamma5 rep) rfl

/-- The spin 2-form `S` is invariant under the chiral boost `Ψ ↦ Ψ_ξ`. -/
@[simp]
theorem spinTwoForm_chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    spinTwoForm rep (chiralBoostSpinor rep ξ Ψ) = spinTwoForm rep Ψ := by
  have hcomp : ∀ μ ν : Fin 4,
      spinTwoFormComp rep (chiralBoostSpinor rep ξ Ψ) μ ν = spinTwoFormComp rep Ψ μ ν := by
    intro μ ν
    apply Complex.ofReal_injective
    rw [spinTwoFormComp_cast, spinTwoFormComp_cast]
    congr 1
    refine diracAdjoint_chiralBoostSpinor_mulVec_of_comm rep ξ Ψ ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, gamma5_comm_gamma_mul_gamma]
  simp only [spinTwoForm_def, hcomp]

/-- The vector current transforms as `J(Ψ_ξ) = cosh ξ • J(Ψ) + sinh ξ • K(Ψ)`. -/
theorem vectorCurrent_chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    vectorCurrent rep (chiralBoostSpinor rep ξ Ψ) =
      Real.cosh ξ • vectorCurrent rep Ψ + Real.sinh ξ • axialCurrent rep Ψ := by
  have hcomp : ∀ μ : Fin 4, vectorCurrentComp rep (chiralBoostSpinor rep ξ Ψ) μ =
      Real.cosh ξ * vectorCurrentComp rep Ψ μ + Real.sinh ξ * axialCurrentComp rep Ψ μ := by
    intro μ
    apply Complex.ofReal_injective
    rw [vectorCurrentComp_cast, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      vectorCurrentComp_cast, axialCurrentComp_cast]
    exact diracAdjoint_chiralBoostSpinor_mulVec_of_anticomm rep ξ Ψ (gamma5_mul_gamma rep μ)
  rw [vectorCurrent_def, vectorCurrent_def, axialCurrent_def]
  simp_rw [hcomp, add_smul, mul_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

/-- The axial current transforms as `K(Ψ_ξ) = sinh ξ • J(Ψ) + cosh ξ • K(Ψ)`. -/
theorem axialCurrent_chiralBoostSpinor (rep : DiracGammaRep) (ξ : ℝ) (Ψ : DiracSpinor) :
    axialCurrent rep (chiralBoostSpinor rep ξ Ψ) =
      Real.sinh ξ • vectorCurrent rep Ψ + Real.cosh ξ • axialCurrent rep Ψ := by
  have hcomp : ∀ μ : Fin 4, axialCurrentComp rep (chiralBoostSpinor rep ξ Ψ) μ =
      Real.sinh ξ * vectorCurrentComp rep Ψ μ + Real.cosh ξ * axialCurrentComp rep Ψ μ := by
    intro μ
    apply Complex.ofReal_injective
    rw [axialCurrentComp_cast, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      vectorCurrentComp_cast, axialCurrentComp_cast]
    have hanti : gamma5 rep * (rep.gamma μ * gamma5 rep) =
        -((rep.gamma μ * gamma5 rep) * gamma5 rep) := by
      rw [← Matrix.mul_assoc, gamma5_mul_gamma, Matrix.neg_mul, Matrix.mul_assoc, gamma5_mul_self,
        Matrix.mul_one]
    have h := diracAdjoint_chiralBoostSpinor_mulVec_of_anticomm rep ξ Ψ hanti
    rw [Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one] at h
    rw [h, add_comm]
  rw [axialCurrent_def, vectorCurrent_def, axialCurrent_def]
  simp_rw [hcomp, add_smul, mul_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

/-! ## 3. Statement (a): Regular Spin 2-Form Essential Equivalence -/

private lemma satisfiable_neg_crawford {S : ⋀[ℝ]^2 MinkowskiVec} {J K : MinkowskiVec} {α β : ℝ}
    (h : SatisfiesCrawfordFierz S J K α β) : SatisfiesCrawfordFierz S (-J) (-K) α β := by
  rw [satisfiesCrawfordFierz_def] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7, h8⟩
  · rw [map_neg, LinearMap.neg_apply, h1]; module
  · rw [map_neg, LinearMap.neg_apply, h2]; module
  · rw [map_neg, LinearMap.neg_apply, h3]; module
  · rw [map_neg, LinearMap.neg_apply, h4]; module
  · simp only [map_neg, LinearMap.neg_apply, neg_neg, h5]
  · simp only [map_neg, LinearMap.neg_apply, neg_neg, h6]

private lemma satisfiable_neg_pauli {J K : MinkowskiVec} {α β : ℝ}
    (h : SatisfiesPauliIdentities J K α β) : SatisfiesPauliIdentities (-J) (-K) α β := by
  rw [satisfiesPauliIdentities_def] at h ⊢
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact h

/-- Injectivity of the rapidity parameter `ξ ↦ boostCurrentJ α β ξ l n` whenever
`minkowskiBilin n n = 0`, `minkowskiBilin l n = -1`, and `α² + β² ≠ 0`. -/
theorem boostCurrentJ_injOn_rapidity {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0)
    {l n : MinkowskiVec} (hn : minkowskiBilin n n = 0)
    (hln : minkowskiBilin l n = -1) {ξ₁ ξ₂ : ℝ}
    (h : boostCurrentJ α β ξ₁ l n = boostCurrentJ α β ξ₂ l n) : ξ₁ = ξ₂ := by
  have hr_pos : 0 < (α ^ 2 + β ^ 2) / 2 := by
    have h0 := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm; linarith
  have hc_pos : 0 < √((α ^ 2 + β ^ 2) / 2) := Real.sqrt_pos.mpr hr_pos
  have hpair := congrArg (fun x ↦ minkowskiBilin x n) h
  simp only [boostCurrentJ_def, minkowskiBilin_smul_left, minkowskiBilin_add_left, hln, hn,
    mul_neg, mul_one, mul_zero, add_zero] at hpair
  exact Real.exp_injective (mul_left_cancel₀ hc_pos.ne' (neg_inj.mp hpair))

private lemma null_pair_scale_of_wedge_eq {S : ⋀[ℝ]^2 MinkowskiVec} {l n l' n' : MinkowskiVec}
    {α β : ℝ} (hS : S = α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l))
    (hl : minkowskiBilin l l = 0) (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1)
    (hab : α ^ 2 + β ^ 2 ≠ 0) (hl'l' : minkowskiBilin l' l' = 0)
    (hn'n' : minkowskiBilin n' n' = 0) (hl'n' : minkowskiBilin l' n' = -1)
    (hl'S : interiorProd l' S = (-α) • l') (hl'star : interiorProd l' (hodgeStarTwo S) = β • l')
    (hw_eq : wedgeOne n' l' = wedgeOne n l) :
    ∃ a : ℝ, a ≠ 0 ∧ l' = a • l ∧ n' = a⁻¹ • n := by
  have hw_eq' : wedgeOne l' n' = wedgeOne l n := by
    rw [wedgeOne_swap n' l', hw_eq, wedgeOne_swap l n, neg_neg]
  have hl'_span : l' = minkowskiBilin l' l • n - minkowskiBilin l' n • l := by
    have hi := congrArg (interiorProd l') hw_eq'
    rwa [interiorProd_wedgeOne, interiorProd_wedgeOne, hl'l', zero_smul, zero_sub, hl'n',
      neg_one_smul, neg_neg] at hi
  set a : ℝ := -minkowskiBilin l' n
  set b : ℝ := minkowskiBilin l' l
  have hln_ne : n ≠ 0 := by intro hn0; rw [hn0, map_zero] at hln; norm_num at hln
  have hl'_ab : l' = a • l + b • n := by rw [hl'_span]; dsimp only [a, b]; module
  have h2ab : -2 * (a * b) = 0 := by
    have h0 := hl'l'
    simp only [hl'_ab, minkowskiBilin_add_left, minkowskiBilin_add_right,
      minkowskiBilin_smul_left, minkowskiBilin_smul_right, hl, hn, minkowskiBilin_comm n l,
      hln] at h0
    linarith
  have hb0 : b = 0 := by
    by_contra hb_ne
    have ha0 : a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h2ab).resolve_left (by norm_num))).resolve_right hb_ne
    have hl'_bn : l' = b • n := by rw [hl'_ab, ha0, zero_smul, zero_add]
    have hS1 : (2 * α * b) • n = 0 := by
      have hs := hl'S
      rw [hl'_bn, map_smul, LinearMap.smul_apply, hS,
        regular_form_interiorProd_right hn hln α β, smul_smul, smul_smul] at hs
      calc (2 * α * b) • n = (b * α) • n - ((-α) * b) • n := by module
        _ = 0 := by rw [hs, sub_self]
    have hS2 : (2 * β * b) • n = 0 := by
      have hs := hl'star
      rw [hl'_bn, map_smul, LinearMap.smul_apply, hS,
        regular_form_hodgeStar_interiorProd_right hn hln α β, smul_smul, smul_smul] at hs
      calc (2 * β * b) • n = (β * b) • n - (b * (-β)) • n := by module
        _ = 0 := by rw [← hs, sub_self]
    have hα0 : α = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hS1).resolve_right
        hln_ne)).resolve_right hb_ne)).resolve_left (by norm_num)
    have hβ0 : β = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hS2).resolve_right
        hln_ne)).resolve_right hb_ne)).resolve_left (by norm_num)
    exact hab (by rw [hα0, hβ0]; norm_num)
  have hl'_eq : l' = a • l := by rw [hl'_ab, hb0, zero_smul, add_zero]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hl'0 : l' = 0 := by rw [hl'_eq, ha0, zero_smul]
    rw [hl'0, map_zero, LinearMap.zero_apply] at hl'n'; norm_num at hl'n'
  have hn'_span : n' = minkowskiBilin n' n • l - minkowskiBilin n' l • n := by
    have hi := congrArg (interiorProd n') hw_eq'
    rw [interiorProd_wedgeOne, interiorProd_wedgeOne, hn'n', zero_smul, sub_zero,
      minkowskiBilin_comm n' l', hl'n', neg_one_smul] at hi
    have hi' := congrArg Neg.neg hi
    rw [neg_neg, neg_sub] at hi'
    exact hi'
  set a' : ℝ := minkowskiBilin n' n
  set b' : ℝ := -minkowskiBilin n' l
  have hn'_eq' : n' = a' • l + b' • n := by rw [hn'_span]; dsimp only [a', b']; module
  have hb'_eq : b' = a⁻¹ := by
    have h1 : -1 = -(a * b') := by
      calc -1 = minkowskiBilin l' n' := hl'n'.symm
        _ = minkowskiBilin (a • l) (a' • l + b' • n) := by rw [hl'_eq, hn'_eq']
        _ = -(a * b') := by
            simp only [minkowskiBilin_smul_left, minkowskiBilin_add_right,
              minkowskiBilin_smul_right, hl, hln]; ring
    calc b' = a⁻¹ * (a * b') := by rw [← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
      _ = a⁻¹ := by rw [show a * b' = 1 by linarith, mul_one]
  have ha'_eq : a' = 0 := by
    have h0 : a' = -a' := by
      calc a' = minkowskiBilin n' n := rfl
        _ = minkowskiBilin (a' • l + b' • n) n := by rw [hn'_eq']
        _ = -a' := by
            simp only [minkowskiBilin_add_left, minkowskiBilin_smul_left, hln, hn]; ring
    linarith
  exact ⟨a, ha_ne, hl'_eq, by rw [hn'_eq', ha'_eq, zero_smul, zero_add, hb'_eq]⟩

/-- **Statement (a), boost-family characterization**: for a regular 2-form in canonical form
`S = α (n ∧ l) + β *(n ∧ l)` (`α² + β² ≠ 0`), `(J, K)` solves the Crawford and Pauli Fierz
systems if and only if `(J, K) = ±(J_ξ, K_ξ)` for some rapidity `ξ : ℝ`. -/
theorem regular_fierz_iff_boostFamily {S : ⋀[ℝ]^2 MinkowskiVec} {l n : MinkowskiVec}
    {α β : ℝ} (hS : S = α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l))
    (hl : minkowskiBilin l l = 0) (hn : minkowskiBilin n n = 0)
    (hln : minkowskiBilin l n = -1) (hab : α ^ 2 + β ^ 2 ≠ 0) (J K : MinkowskiVec) :
    SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β ↔
      ∃ ξ : ℝ,
        (J = boostCurrentJ α β ξ l n ∧ K = boostCurrentK α β ξ l n) ∨
          (J = -boostCurrentJ α β ξ l n ∧ K = -boostCurrentK α β ξ l n) := by
  constructor
  · rintro ⟨hCraw, hPauli⟩
    set r : ℝ := α ^ 2 + β ^ 2
    have hr_pos : 0 < r := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
    have h2r_pos : 0 < 2 * r := by linarith
    set c : ℝ := 1 / √(2 * r)
    set l' : MinkowskiVec := c • (J + K)
    set n' : MinkowskiVec := c • (J - K)
    have hnull' := (pauliIdentities_iff_null_pair J K hab).mp hPauli
    change minkowskiBilin l' l' = 0 ∧ minkowskiBilin n' n' = 0 ∧
      minkowskiBilin l' n' = -1 at hnull'
    rcases hnull' with ⟨hl'l', hn'n', hl'n'⟩
    have hcraw' := hCraw
    rw [satisfiesCrawfordFierz_def] at hcraw'
    rcases hcraw' with ⟨hJS, hKS, hJstar, hKstar, hJKw, _, _, _⟩
    have heig' := (covariant_interiorProd_iff_null_eigen S J K hab).mp ⟨hJS, hKS, hJstar, hKstar⟩
    change interiorProd l' S = (-α) • l' ∧ interiorProd n' S = α • n' ∧
      interiorProd l' (hodgeStarTwo S) = β • l' ∧
      interiorProd n' (hodgeStarTwo S) = (-β) • n' at heig'
    have hcsq : c * c = (2 * r)⁻¹ := by
      dsimp only [c]; rw [one_div, ← mul_inv, Real.mul_self_sqrt h2r_pos.le]
    have hw_l'n' : wedgeOne n' l' = r⁻¹ • wedgeOne J K := by
      dsimp only [n', l']
      simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_add,
        wedgeOne_self, wedgeOne_swap J K]
      rw [show c • (c • (0 - -wedgeOne J K) + c • (wedgeOne J K - 0)) =
          (2 * (c * c)) • wedgeOne J K by module, hcsq]
      congr 1; rw [mul_inv_rev]; ring
    have hdual : hodgeStarTwo S =
        (-β) • wedgeOne n l + α • hodgeStarTwo (wedgeOne n l) := by
      rw [hS, hodgeStarTwo_regular_form, wedgeOne_swap l n, map_neg]; module
    have hw_eq : wedgeOne n' l' = wedgeOne n l := by
      have hαS_sub : α • S - β • hodgeStarTwo S = r • wedgeOne n l := by
        nth_rw 1 [hS]; rw [hdual]; dsimp only [r]; module
      rw [hw_l'n', ← hJKw, hαS_sub, smul_smul, inv_mul_cancel₀ hab, one_smul]
    obtain ⟨a, ha_ne, hl'_eq, hn'_eq⟩ := null_pair_scale_of_wedge_eq hS hl hn hln hab hl'l' hn'n'
      hl'n' heig'.1 heig'.2.2.1 hw_eq
    have hc_pos : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr h2r_pos)
    have hsqrt_eq : √((α ^ 2 + β ^ 2) / 2) = (2 * c)⁻¹ := by
      have h1 : √((α ^ 2 + β ^ 2) / 2) * (2 * c) = 1 := by
        have hsq : (√((α ^ 2 + β ^ 2) / 2) * (2 * c)) ^ 2 = 1 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), show (2 * c) ^ 2 = 4 * (c * c) by ring, hcsq]
          dsimp only [r]
          have hab' : α ^ 2 + β ^ 2 ≠ 0 := hab
          field_simp [hab']; ring
        have hpos : 0 < √((α ^ 2 + β ^ 2) / 2) * (2 * c) := by positivity
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
      calc √((α ^ 2 + β ^ 2) / 2)
          = √((α ^ 2 + β ^ 2) / 2) * (2 * c) * (2 * c)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hc_pos.ne'), mul_one]
        _ = (2 * c)⁻¹ := by rw [h1, one_mul]
    have hJ_l'n' : J = √((α ^ 2 + β ^ 2) / 2) • (l' + n') := by
      rw [hsqrt_eq]; dsimp only [l', n']
      rw [show c • (J + K) + c • (J - K) = (2 * c) • J by module, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc_pos.ne'), one_smul]
    have hK_l'n' : K = √((α ^ 2 + β ^ 2) / 2) • (l' - n') := by
      rw [hsqrt_eq]; dsimp only [l', n']
      rw [show c • (J + K) - c • (J - K) = (2 * c) • K by module, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc_pos.ne'), one_smul]
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · refine ⟨Real.log (-a), Or.inr ⟨?_, ?_⟩⟩
      · rw [boostCurrentJ_def, Real.exp_neg, Real.exp_log (neg_pos.mpr ha_neg), inv_neg,
          hJ_l'n', hl'_eq, hn'_eq]; module
      · rw [boostCurrentK_def, Real.exp_neg, Real.exp_log (neg_pos.mpr ha_neg), inv_neg,
          hK_l'n', hl'_eq, hn'_eq]; module
    · refine ⟨Real.log a, Or.inl ⟨?_, ?_⟩⟩
      · rw [boostCurrentJ_def, Real.exp_neg, Real.exp_log ha_pos, hJ_l'n', hl'_eq, hn'_eq]
      · rw [boostCurrentK_def, Real.exp_neg, Real.exp_log ha_pos, hK_l'n', hl'_eq, hn'_eq]
  · rintro ⟨ξ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [hS]; exact ⟨boostCurrent_crawford α β ξ hl hn hln, boostCurrent_pauli α β ξ hl hn hln⟩
    · rw [hS]; exact ⟨satisfiable_neg_crawford (boostCurrent_crawford α β ξ hl hn hln),
        satisfiable_neg_pauli (boostCurrent_pauli α β ξ hl hn hln)⟩

/-- When `l, n` and `J` are future-directed with respect to `u`, only the positive branch of the
boost family occurs and the rapidity `ξ` is unique. -/
theorem regular_fierz_iff_unique_boostFamily_of_future (u : MinkowskiVec)
    {S : ⋀[ℝ]^2 MinkowskiVec} {l n : MinkowskiVec} {α β : ℝ}
    (hS : S = α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l))
    (hl : minkowskiBilin l l = 0) (hn : minkowskiBilin n n = 0)
    (hln : minkowskiBilin l n = -1) (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hlpos : 0 < observerTime u l) (hnpos : 0 < observerTime u n)
    {J K : MinkowskiVec} (hJpos : 0 < observerTime u J) :
    SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β ↔
      ∃! ξ : ℝ, J = boostCurrentJ α β ξ l n ∧ K = boostCurrentK α β ξ l n := by
  have hJ_pos_boost : ∀ ξ : ℝ, 0 < observerTime u (boostCurrentJ α β ξ l n) := fun ξ ↦ by
    have hr_pos : 0 < (α ^ 2 + β ^ 2) / 2 := by
      have h0 := lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm; linarith
    rw [boostCurrentJ_def, observerTime_smul, observerTime_add, observerTime_smul,
      observerTime_smul]
    exact mul_pos (Real.sqrt_pos.mpr hr_pos)
      (add_pos (mul_pos (Real.exp_pos ξ) hlpos) (mul_pos (Real.exp_pos (-ξ)) hnpos))
  constructor
  · intro h
    obtain ⟨ξ, ⟨rfl, rfl⟩ | ⟨hJeq, _⟩⟩ :=
      (regular_fierz_iff_boostFamily hS hl hn hln hab J K).mp h
    · exact ⟨ξ, ⟨rfl, rfl⟩, fun ξ' ⟨hJ', _⟩ ↦
        (boostCurrentJ_injOn_rapidity hab hn hln hJ').symm⟩
    · exfalso
      have hneg : observerTime u J < 0 := by
        rw [hJeq, observerTime_neg]; linarith [hJ_pos_boost ξ]
      linarith
  · rintro ⟨ξ, hξ, _⟩
    exact (regular_fierz_iff_boostFamily hS hl hn hln hab J K).mpr ⟨ξ, Or.inl hξ⟩

/-- **Statement (a), equivalence of Fierz formulations in the regular case (`α² + β² ≠ 0`)**:
the covariant Crawford+Pauli system, the relative 16-equation+Pauli system, and the four
eigenvector equations for `l = (J + K)/√(2(α² + β²))` and `n = (J - K)/√(2(α² + β²))` are
pairwise equivalent. -/
theorem regular_fierz_iff_eigen_and_relative {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (J K : MinkowskiVec) {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0) :
    let c := 1 / √(2 * (α ^ 2 + β ^ 2))
    let l := c • (J + K)
    let n := c • (J - K)
    (SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β ↔
      SatisfiesRelativeFierz16 u S J K α β ∧ SatisfiesPauliIdentities J K α β) ∧
    (SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β ↔
      minkowskiBilin l l = 0 ∧ minkowskiBilin n n = 0 ∧ minkowskiBilin l n = -1 ∧
        interiorProd l S = (-α) • l ∧ interiorProd n S = α • n ∧
        interiorProd l (hodgeStarTwo S) = β • l ∧
        interiorProd n (hodgeStarTwo S) = (-β) • n) := by
  dsimp only
  have h1 : SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β ↔
      SatisfiesRelativeFierz16 u S J K α β ∧ SatisfiesPauliIdentities J K α β := by
    constructor
    · rintro ⟨hCraw, hPauli⟩
      have hM := satisfiesCrawfordFierz_implies_minogin21 hu hCraw hPauli
      exact ⟨((satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mp hM).2.2, hPauli⟩
    · rintro ⟨hRel, hPauli⟩
      obtain ⟨hll, hnn, hln⟩ := (pauliIdentities_iff_null_pair J K hab).mp hPauli
      have hCov := (satisfiesRelativeFierz16_iff_covariant hu S J K α β).mp hRel
      obtain ⟨hlS, hnS, hlstar, hnstar⟩ :=
        (covariant_interiorProd_iff_null_eigen S J K hab).mp hCov
      exact (satisfiesMinogin21_iff_covariant_of_regular hu S J K hab).mp
        ((satisfiesMinogin21_iff_regular_eigen_of_regular hu S J K hab).mpr
          ⟨hll, hnn, hln, hlS, hnS, hlstar, hnstar⟩)
  have h2 := (satisfiesMinogin21_iff_covariant_of_regular hu S J K hab).symm.trans
    (satisfiesMinogin21_iff_regular_eigen_of_regular hu S J K hab)
  exact ⟨h1, h2⟩

/-- Any regular solution `(S, J, K, α, β)` of the relative 16-equation and Pauli systems makes
`S` a regular 2-form in canonical principal-null form `S = α (n ∧ l) + β *(n ∧ l)`. -/
theorem canonical_form_and_regular_of_relative_fierz {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    {S : ⋀[ℝ]^2 MinkowskiVec} {J K : MinkowskiVec} {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hRel : SatisfiesRelativeFierz16 u S J K α β) (hPauli : SatisfiesPauliIdentities J K α β) :
    IsRegularTwoForm S ∧
      let c := 1 / √(2 * (α ^ 2 + β ^ 2))
      let l := c • (J + K)
      let n := c • (J - K)
      S = α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l) := by
  have heq := regular_fierz_iff_eigen_and_relative hu S J K hab
  have hCraw : SatisfiesCrawfordFierz S J K α β := (heq.1.mpr ⟨hRel, hPauli⟩).1
  obtain ⟨hll, hnn, hln, hlS, hnS, hlstar, hnstar⟩ := heq.2.mp ⟨hCraw, hPauli⟩
  have hCanon := canonical_form_of_eigen_rels hll hnn hln hlS hnS hlstar hnstar
  have hReg : IsRegularTwoForm S := by
    rw [isRegularTwoForm_def, hCanon, regular_form_invariantA hll hnn hln α β,
      regular_form_invariantB hll hnn hln α β,
      show (α ^ 2 - β ^ 2) ^ 2 + (-2 * α * β) ^ 2 = (α ^ 2 + β ^ 2) ^ 2 by ring]
    exact sq_pos_of_ne_zero hab
  exact ⟨hReg, hCanon⟩

/-- Every regular 2-form `S` admits currents `(J, K)` and parameters `(α, β)` with `α² + β² ≠ 0`
satisfying all four equivalent regular Fierz formulations simultaneously. -/
theorem exists_regular_fierz_of_isRegularTwoForm {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    {S : ⋀[ℝ]^2 MinkowskiVec} (hS : IsRegularTwoForm S) :
    ∃ (J K : MinkowskiVec) (α β : ℝ), α ^ 2 + β ^ 2 ≠ 0 ∧
      SatisfiesCrawfordFierz S J K α β ∧ SatisfiesPauliIdentities J K α β ∧
      SatisfiesRelativeFierz16 u S J K α β ∧ SatisfiesMinogin21 u S J K α β := by
  obtain ⟨l, n, _, _, hll, hnn, hln, hCanon, _⟩ := exists_eigen_of_isRegularTwoForm hS
  set α : ℝ := eigenAlpha S
  set β : ℝ := eigenBeta S
  have hab : α ^ 2 + β ^ 2 ≠ 0 := by
    change eigenAlpha S ^ 2 + eigenBeta S ^ 2 ≠ 0
    rw [eigenAlpha_sq_add_eigenBeta_sq]
    rw [isRegularTwoForm_def] at hS
    exact (Real.sqrt_pos.mpr hS).ne'
  set J : MinkowskiVec := boostCurrentJ α β 0 l n
  set K : MinkowskiVec := boostCurrentK α β 0 l n
  have hCraw : SatisfiesCrawfordFierz S J K α β := by
    rw [hCanon]; exact boostCurrent_crawford α β 0 hll hnn hln
  have hPauli : SatisfiesPauliIdentities J K α β := boostCurrent_pauli α β 0 hll hnn hln
  have hM : SatisfiesMinogin21 u S J K α β :=
    satisfiesCrawfordFierz_implies_minogin21 hu hCraw hPauli
  exact ⟨J, K, α, β, hab, hCraw, hPauli,
    ((satisfiesMinogin21_iff_relative_and_invariants hu S J K α β).mp hM).2.2, hM⟩

/-! ## 4. Statement (b): Singular Spin 2-Form and Limits (b1)–(b2) -/

private lemma boostCurrent_log_coeffs {t : ℝ} (ht : 0 < t) :
    (t / √2) * (√2 / t) = 1 ∧ (t / √2) * (t / √2) = t ^ 2 / 2 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨by field_simp [ht.ne', h2], ?_⟩
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; ring

/-- Exact value of `boostCurrentJ` along `ξ(t) = log(√2 / t)` (`t > 0`). -/
theorem boostCurrentJ_log_eq (l n : MinkowskiVec) {t : ℝ} (ht : 0 < t) :
    boostCurrentJ t 0 (Real.log (√2 / t)) l n = l + (t ^ 2 / 2) • n := by
  obtain ⟨h1, h2⟩ := boostCurrent_log_coeffs ht
  rw [boostCurrentJ_def, show (t ^ 2 + 0 ^ 2) / 2 = t ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, Real.exp_neg,
    Real.exp_log (div_pos (by positivity) ht), inv_div, smul_add, smul_smul, smul_smul, h1, h2,
    one_smul]

/-- Exact value of `boostCurrentK` along `ξ(t) = log(√2 / t)` (`t > 0`). -/
theorem boostCurrentK_log_eq (l n : MinkowskiVec) {t : ℝ} (ht : 0 < t) :
    boostCurrentK t 0 (Real.log (√2 / t)) l n = l - (t ^ 2 / 2) • n := by
  obtain ⟨h1, h2⟩ := boostCurrent_log_coeffs ht
  rw [boostCurrentK_def, show (t ^ 2 + 0 ^ 2) / 2 = t ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, Real.exp_neg,
    Real.exp_log (div_pos (by positivity) ht), inv_div, smul_sub, smul_smul, smul_smul, h1, h2,
    one_smul]

/-- Exact value of `boostCurrentJ` along `ξ(t) = -log(√2 / t)` (`t > 0`). -/
theorem boostCurrentJ_neg_log_eq (l n : MinkowskiVec) {t : ℝ} (ht : 0 < t) :
    boostCurrentJ t 0 (-Real.log (√2 / t)) l n = (t ^ 2 / 2) • l + n := by
  obtain ⟨h1, h2⟩ := boostCurrent_log_coeffs ht
  rw [boostCurrentJ_def, show (t ^ 2 + 0 ^ 2) / 2 = t ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, neg_neg, Real.exp_neg,
    Real.exp_log (div_pos (by positivity) ht), inv_div, smul_add, smul_smul, smul_smul, h2, h1,
    one_smul]

/-- Exact value of `boostCurrentK` along `ξ(t) = -log(√2 / t)` (`t > 0`). -/
theorem boostCurrentK_neg_log_eq (l n : MinkowskiVec) {t : ℝ} (ht : 0 < t) :
    boostCurrentK t 0 (-Real.log (√2 / t)) l n = (t ^ 2 / 2) • l - n := by
  obtain ⟨h1, h2⟩ := boostCurrent_log_coeffs ht
  rw [boostCurrentK_def, show (t ^ 2 + 0 ^ 2) / 2 = t ^ 2 / 2 by ring,
    Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, neg_neg, Real.exp_neg,
    Real.exp_log (div_pos (by positivity) ht), inv_div, smul_sub, smul_smul, smul_smul, h2, h1,
    one_smul]

/-- **Singular limit `(b1)`**: as `t → 0+` along `α(t)² + β(t)² = t²`, the boosted currents
with `ξ(t) = ±log(√2 / t)` converge to the collinear null pairs `(l, l)` and `(n, -n)`. -/
theorem singular_boost_limit_collinear (l n : MinkowskiVec) :
    Filter.Tendsto (fun t : ℝ ↦ boostCurrentJ t 0 (Real.log (√2 / t)) l n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds l) ∧
      Filter.Tendsto (fun t : ℝ ↦ boostCurrentK t 0 (Real.log (√2 / t)) l n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds l) ∧
      Filter.Tendsto (fun t : ℝ ↦ boostCurrentJ t 0 (-Real.log (√2 / t)) l n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds n) ∧
      Filter.Tendsto (fun t : ℝ ↦ boostCurrentK t 0 (-Real.log (√2 / t)) l n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-n)) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ 2 / 2) 0 :=
    ((continuous_pow 2).div_const 2).continuousAt
  have hsq : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hl0 : Filter.Tendsto (fun t : ℝ ↦ l + (t ^ 2 / 2) • n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds l) := by
    simpa using (tendsto_const_nhds (x := l)).add (hsq.smul (tendsto_const_nhds (x := n)))
  have hk0 : Filter.Tendsto (fun t : ℝ ↦ l - (t ^ 2 / 2) • n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds l) := by
    simpa using (tendsto_const_nhds (x := l)).sub (hsq.smul (tendsto_const_nhds (x := n)))
  have hn0 : Filter.Tendsto (fun t : ℝ ↦ (t ^ 2 / 2) • l + n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds n) := by
    simpa using (hsq.smul (tendsto_const_nhds (x := l))).add (tendsto_const_nhds (x := n))
  have hkn0 : Filter.Tendsto (fun t : ℝ ↦ (t ^ 2 / 2) • l - n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-n)) := by
    simpa using (hsq.smul (tendsto_const_nhds (x := l))).sub (tendsto_const_nhds (x := n))
  exact ⟨hl0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (boostCurrentJ_log_eq l n ht).symm),
    hk0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (boostCurrentK_log_eq l n ht).symm),
    hn0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (boostCurrentJ_neg_log_eq l n ht).symm),
    hkn0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (boostCurrentK_neg_log_eq l n ht).symm)⟩

/-- For collinear currents `(J, K) = (l, c • l)` with `α = β = 0`, the relative 16-equation
system is equivalent to the singular kernel equations `i(l) S = 0` and `i(l) (*S) = 0`. -/
theorem singular_relativeFierz16_iff_kernel {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (l : MinkowskiVec) (c : ℝ) :
    SatisfiesRelativeFierz16 u S l (c • l) 0 0 ↔
      interiorProd l S = 0 ∧ interiorProd l (hodgeStarTwo S) = 0 := by
  rw [satisfiesRelativeFierz16_iff_covariant hu]
  simp only [neg_zero, zero_smul, map_smul, LinearMap.smul_apply]
  constructor
  · rintro ⟨h1, _, h3, _⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h1, smul_zero], h3, by rw [h3, smul_zero]⟩

/-- For a nonzero null vector `l` and collinear currents `(J, K) = (l, c • l)` with `α = β = 0`,
the Crawford and Pauli systems are equivalent to `i(l) S = 0` and `i(l) (*S) = 0`. -/
theorem singular_crawford_pauli_iff_kernel {S : ⋀[ℝ]^2 MinkowskiVec} {l : MinkowskiVec}
    (hl : l ≠ 0) (hll : minkowskiBilin l l = 0) (c : ℝ) :
    SatisfiesCrawfordFierz S l (c • l) 0 0 ∧ SatisfiesPauliIdentities l (c • l) 0 0 ↔
      interiorProd l S = 0 ∧ interiorProd l (hodgeStarTwo S) = 0 := by
  rw [satisfiesCrawfordFierz_def, satisfiesPauliIdentities_def]
  simp only [neg_zero, zero_smul, map_smul, LinearMap.smul_apply, sub_self, add_zero,
    wedgeOne_self, smul_zero, map_zero, mul_zero, sq, hll]
  constructor
  · rintro ⟨⟨h1, _, h3, _⟩, _⟩; exact ⟨h1, h3⟩
  · rintro ⟨hlS, hlstar⟩
    have hSing : IsSingularTwoForm S :=
      (isSingularTwoForm_iff_kernel S).mpr ⟨l, hl, hll, hlS, hlstar⟩
    rw [isSingularTwoForm_def, invariantA_def, invariantB_def] at hSing
    refine ⟨⟨hlS, by rw [hlS, smul_zero], hlstar, by rw [hlstar, smul_zero], trivial, trivial,
      by linarith [hSing.1], by linarith [hSing.2]⟩, trivial, trivial, trivial⟩

/-- **Singular limit `(b2)`**: at `J = l`, `K = 0`, `α = β = 0` on a nonzero null direction `l`,
both the relative 16-equation system and the Crawford+Pauli system reduce exactly to the 8 kernel
equations `i(l) S = 0` and `i(l) (*S) = 0`. -/
theorem singular_boost_limit_null_zero {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    {S : ⋀[ℝ]^2 MinkowskiVec} {l : MinkowskiVec} (hl : l ≠ 0) (hll : minkowskiBilin l l = 0) :
    (SatisfiesRelativeFierz16 u S l 0 0 0 ↔
        interiorProd l S = 0 ∧ interiorProd l (hodgeStarTwo S) = 0) ∧
      (SatisfiesCrawfordFierz S l 0 0 0 ∧ SatisfiesPauliIdentities l 0 0 0 ↔
        interiorProd l S = 0 ∧ interiorProd l (hodgeStarTwo S) = 0) := by
  have h1 := singular_relativeFierz16_iff_kernel hu S l 0
  have h2 := singular_crawford_pauli_iff_kernel (S := S) hl hll 0
  rw [zero_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- If `S` is singular and satisfies Crawford's Fierz system with parameters `(α, β)`, then
`α = 0` and `β = 0`. -/
theorem singular_fierz_params_eq_zero {S : ⋀[ℝ]^2 MinkowskiVec} (hS : IsSingularTwoForm S)
    {J K : MinkowskiVec} {α β : ℝ} (hCraw : SatisfiesCrawfordFierz S J K α β) :
    α = 0 ∧ β = 0 := by
  rw [isSingularTwoForm_def, invariantA_def, invariantB_def] at hS
  rw [satisfiesCrawfordFierz_def] at hCraw
  rcases hCraw with ⟨_, _, _, _, _, _, htr1, htr2⟩
  have hsum : (α ^ 2 + β ^ 2) ^ 2 = 0 := by
    calc (α ^ 2 + β ^ 2) ^ 2 = (α ^ 2 - β ^ 2) ^ 2 + (-2 * α * β) ^ 2 := by ring
      _ = 0 := by rw [show α ^ 2 - β ^ 2 = 0 by linarith [hS.1],
        show -2 * α * β = 0 by linarith [hS.2]]; ring
  have hsq : α ^ 2 + β ^ 2 = 0 := sq_eq_zero_iff.mp hsum
  exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg α, sq_nonneg β]),
    sq_eq_zero_iff.mp (by linarith [sq_nonneg α, sq_nonneg β])⟩

private lemma vectorCurrent_time_add_smul_axialCurrent_time (rep : DiracGammaRep)
    (Ψ : DiracSpinor) {s : ℝ} (hs : s ^ 2 = 1) :
    2 * ((vectorCurrent rep Ψ).1 + s * (axialCurrent rep Ψ).1) =
      ∑ a : Fin 2 ⊕ Fin 2,
        (((Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a).re ^ 2 +
          ((Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a).im ^ 2) := by
  let Φ : DiracSpinor := Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)
  have hJ0 : ((vectorCurrent rep Ψ).1 : ℂ) = star Ψ ⬝ᵥ Ψ := by
    rw [← minkowskiBasis_repr_zero, vectorCurrent_repr, vectorCurrentComp_cast,
      diracAdjoint_def, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gamma_sq_zero,
      Matrix.one_mulVec]
  have hK0 : ((axialCurrent rep Ψ).1 : ℂ) = star Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ) := by
    rw [← minkowskiBasis_repr_zero, axialCurrent_repr, axialCurrentComp_cast,
      diracAdjoint_def, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      gamma_sq_zero, Matrix.one_mul]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hdot : star Φ ⬝ᵥ Φ = 2 * (star Ψ ⬝ᵥ Ψ + (s : ℂ) * (star Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ))) := by
    have hstarΦ : star Φ = star Ψ + (s : ℂ) • (star Ψ ᵥ* gamma5 rep) := by
      simp only [Φ, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
        star_mulVec_gamma5]
    dsimp only [Φ]
    rw [hstarΦ]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gamma5_mul_self, Matrix.one_mulVec]
    linear_combination (star Ψ ⬝ᵥ Ψ) * hsC
  have hre : (star Φ ⬝ᵥ Φ).re = ∑ a : Fin 2 ⊕ Fin 2, ((Φ a).re ^ 2 + (Φ a).im ^ 2) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hc := congrArg Complex.re hdot
  rw [hre, ← hJ0, ← hK0] at hc
  dsimp only [Φ] at hc
  simpa using hc.symm

/-- For every Dirac representation and spinor, `|K⁰| ≤ J⁰`. -/
theorem abs_axialCurrent_time_le_vectorCurrent_time (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    |(axialCurrent rep Ψ).1| ≤ (vectorCurrent rep Ψ).1 := by
  have hadd : 0 ≤ (vectorCurrent rep Ψ).1 + (axialCurrent rep Ψ).1 := by
    have h := vectorCurrent_time_add_smul_axialCurrent_time rep Ψ (s := 1) (by ring)
    have hnn : 0 ≤ 2 * ((vectorCurrent rep Ψ).1 + 1 * (axialCurrent rep Ψ).1) := by
      rw [h]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hsub : 0 ≤ (vectorCurrent rep Ψ).1 - (axialCurrent rep Ψ).1 := by
    have h := vectorCurrent_time_add_smul_axialCurrent_time rep Ψ (s := -1) (by ring)
    have hnn : 0 ≤ 2 * ((vectorCurrent rep Ψ).1 + (-1) * (axialCurrent rep Ψ).1) := by
      rw [h]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma spinTwoForm_eq_zero_of_gamma5_eq_smul (rep : DiracGammaRep) {Ψ : DiracSpinor}
    {s : ℂ} (hs : s ^ 2 = 1) (h : gamma5 rep *ᵥ Ψ = s • Ψ) :
    spinTwoForm rep Ψ = 0 := by
  have hΨ : Ψ = s • (gamma5 rep *ᵥ Ψ) := by
    rw [h, smul_smul, show s * s = s ^ 2 by ring, hs, one_smul]
  have hadj : diracAdjoint rep (gamma5 rep *ᵥ Ψ) = -(diracAdjoint rep Ψ ᵥ* gamma5 rep) :=
    diracAdjoint_gamma5_mulVec rep Ψ
  have hcomp : ∀ μ ν : Fin 4, spinTwoFormComp rep Ψ μ ν = 0 := by
    intro μ ν
    let M : DiracMatrix := rep.gamma μ * rep.gamma ν - rep.gamma ν * rep.gamma μ
    have hcomm : gamma5 rep * M * gamma5 rep = M := by
      dsimp only [M]
      simp only [Matrix.mul_sub, Matrix.sub_mul, gamma5_comm_gamma_mul_gamma, Matrix.mul_assoc,
        gamma5_mul_self, Matrix.mul_one]
    have hneg : diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ) = -(diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) := by
      calc diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)
          = diracAdjoint rep (s • (gamma5 rep *ᵥ Ψ)) ⬝ᵥ (M *ᵥ (s • (gamma5 rep *ᵥ Ψ))) := by
            conv_lhs => rw [hΨ]
        _ = (star s * s) * (diracAdjoint rep (gamma5 rep *ᵥ Ψ) ⬝ᵥ
              (M *ᵥ (gamma5 rep *ᵥ Ψ))) := by
            rw [diracAdjoint_def, star_smul, Matrix.smul_vecMul, Matrix.mulVec_smul,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← diracAdjoint_def]
            ring
        _ = (star s * s) * (-(diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ))) := by
            rw [hadj, neg_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, hcomm]
        _ = -(diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) := by
            have hss : star s * s = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
            rw [hss, one_mul]
    have hzero : diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ) = 0 :=
      (mul_eq_zero.mp (by linear_combination hneg :
        2 * (diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) = 0)).resolve_left (by norm_num)
    apply Complex.ofReal_injective
    rw [spinTwoFormComp_cast]
    change (Complex.I / 2) * (diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) = (0 : ℝ)
    rw [hzero, mul_zero, Complex.ofReal_zero]
  simp [spinTwoForm_def, hcomp]

/-- Any right-handed chiral spinor (`γ⁵ Ψ = Ψ`) has vanishing spin 2-form `S = 0`. -/
theorem spinTwoForm_eq_zero_of_gamma5_mulVec_eq (rep : DiracGammaRep) {Ψ : DiracSpinor}
    (h : gamma5 rep *ᵥ Ψ = Ψ) : spinTwoForm rep Ψ = 0 :=
  spinTwoForm_eq_zero_of_gamma5_eq_smul rep (s := 1) (by ring) (by simpa using h)

/-- Any left-handed chiral spinor (`γ⁵ Ψ = -Ψ`) has vanishing spin 2-form `S = 0`. -/
theorem spinTwoForm_eq_zero_of_gamma5_mulVec_eq_neg (rep : DiracGammaRep) {Ψ : DiracSpinor}
    (h : gamma5 rep *ᵥ Ψ = -Ψ) : spinTwoForm rep Ψ = 0 :=
  spinTwoForm_eq_zero_of_gamma5_eq_smul rep (s := -1) (by ring) (by simpa using h)

private lemma vectorCurrent_time_pos_of_null_ne {rep : DiracGammaRep} {Ψ : DiracSpinor}
    (hΨ : Ψ ≠ 0) (hJJ : minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0) :
    0 < (vectorCurrent rep Ψ).1 := by
  have hJne : vectorCurrent rep Ψ ≠ 0 := fun h ↦ hΨ ((vectorCurrent_eq_zero_iff rep Ψ).mp h)
  refine lt_of_le_of_ne (vectorCurrent_time_nonneg rep Ψ) fun ht ↦ hJne ?_
  have hss : ∑ i : Fin 3, (vectorCurrent rep Ψ).2 i ^ 2 = 0 := by
    have ha := hJJ
    rw [minkowskiBilin_apply, ← ht] at ha
    have hsq' : ∑ i : Fin 3, (vectorCurrent rep Ψ).2 i * (vectorCurrent rep Ψ).2 i =
        ∑ i : Fin 3, (vectorCurrent rep Ψ).2 i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    linarith
  ext i
  · exact ht.symm
  · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      sq_nonneg _)).mp hss i (Finset.mem_univ i))

/-- General singular spinor consequence (including `S = 0`): if `IsSingularTwoForm S`, then
`Ω₁ = Ω₂ = 0`, `J` and `K` are mutually orthogonal null vectors, `i(J) S = i(J) (*S) = 0`, and
`K = c • J` with `|c| ≤ 1`. -/
theorem isSingularTwoForm_spinTwoForm_imp (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (hS : IsSingularTwoForm (spinTwoForm rep Ψ)) :
    scalarOmega1 rep Ψ = 0 ∧ pseudoscalarOmega2 rep Ψ = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 ∧
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      interiorProd (vectorCurrent rep Ψ) (spinTwoForm rep Ψ) = 0 ∧
      interiorProd (vectorCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) = 0 ∧
      (∃ c : ℝ, axialCurrent rep Ψ = c • vectorCurrent rep Ψ ∧ |c| ≤ 1) := by
  rw [isSingularTwoForm_def, invariantA_spinTwoForm, invariantB_spinTwoForm] at hS
  have hsum : (scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2) ^ 2 = 0 := by
    calc (scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2) ^ 2
        = (pseudoscalarOmega2 rep Ψ ^ 2 - scalarOmega1 rep Ψ ^ 2) ^ 2 +
            (-2 * scalarOmega1 rep Ψ * pseudoscalarOmega2 rep Ψ) ^ 2 := by ring
      _ = 0 := by rw [hS.1, hS.2]; ring
  have hsq : scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2 = 0 :=
    sq_eq_zero_iff.mp hsum
  have hΩ1 : scalarOmega1 rep Ψ = 0 := sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (scalarOmega1 rep Ψ), sq_nonneg (pseudoscalarOmega2 rep Ψ)])
  have hΩ2 : pseudoscalarOmega2 rep Ψ = 0 := sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (scalarOmega1 rep Ψ), sq_nonneg (pseudoscalarOmega2 rep Ψ)])
  have hJJ : minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 := by
    linarith [vectorCurrent_minkowskiBilin_self rep Ψ, hΩ1, hΩ2]
  have hKK : minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 := by
    rw [axialCurrent_minkowskiBilin_self, hΩ1, hΩ2]; norm_num
  have hJK := minkowskiBilin_vectorCurrent_axialCurrent rep Ψ
  have hiS : interiorProd (vectorCurrent rep Ψ) (spinTwoForm rep Ψ) = 0 := by
    rw [interiorProd_vectorCurrent_spinTwoForm, hΩ2, neg_zero, zero_smul]
  have histar : interiorProd (vectorCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) = 0 := by
    rw [interiorProd_vectorCurrent_hodgeStar_spinTwoForm, hΩ1, zero_smul]
  refine ⟨hΩ1, hΩ2, hJJ, hKK, hJK, hiS, histar, ?_⟩
  by_cases hΨ : Ψ = 0
  · subst hΨ; exact ⟨0, by rw [axialCurrent_zero, zero_smul], by norm_num⟩
  · have hJne : vectorCurrent rep Ψ ≠ 0 := fun h ↦ hΨ ((vectorCurrent_eq_zero_iff rep Ψ).mp h)
    obtain ⟨c, hc⟩ := exists_smul_eq_of_minkowskiBilin_isotropic hJJ hKK hJK hJne
    have hJ0_pos : 0 < (vectorCurrent rep Ψ).1 := vectorCurrent_time_pos_of_null_ne hΨ hJJ
    have hK0 : (axialCurrent rep Ψ).1 = c * (vectorCurrent rep Ψ).1 := by rw [hc]; rfl
    have habs : |c| * (vectorCurrent rep Ψ).1 ≤ (vectorCurrent rep Ψ).1 := by
      calc |c| * (vectorCurrent rep Ψ).1
          = |c| * |(vectorCurrent rep Ψ).1| := by rw [abs_of_pos hJ0_pos]
        _ = |(axialCurrent rep Ψ).1| := by rw [← abs_mul, hK0]
        _ ≤ (vectorCurrent rep Ψ).1 := abs_axialCurrent_time_le_vectorCurrent_time rep Ψ
    exact ⟨c, hc, by nlinarith⟩

/-- **Statement (b), singular spinor Fierz identities**: for any Dirac spinor with a nonzero
singular spin 2-form `S`, `Ω₁ = Ω₂ = 0`, `J` and `K` are collinear null vectors (`K = c • J`)
with `|c| < 1` (covering both flag-dipole `0 < |c| < 1` and Majorana `c = 0` spinors). -/
theorem singular_spinor_fierz (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (hS : IsSingularTwoForm (spinTwoForm rep Ψ)) (hSne : spinTwoForm rep Ψ ≠ 0) :
    scalarOmega1 rep Ψ = 0 ∧ pseudoscalarOmega2 rep Ψ = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 ∧
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      (∃ c : ℝ, axialCurrent rep Ψ = c • vectorCurrent rep Ψ ∧ |c| < 1) := by
  obtain ⟨hΩ1, hΩ2, hJJ, hKK, hJK, _, _, c, hc, hle⟩ :=
    isSingularTwoForm_spinTwoForm_imp rep Ψ hS
  refine ⟨hΩ1, hΩ2, hJJ, hKK, hJK, c, hc, lt_of_le_of_ne hle fun habs ↦ ?_⟩
  have hΨ : Ψ ≠ 0 := by
    rintro rfl
    exact hSne (by simp [spinTwoForm_def, spinTwoFormComp_def, diracAdjoint_def])
  have hJ0_pos : 0 < (vectorCurrent rep Ψ).1 := vectorCurrent_time_pos_of_null_ne hΨ hJJ
  have hK0 : (axialCurrent rep Ψ).1 = c * (vectorCurrent rep Ψ).1 := by rw [hc]; rfl
  have hzero_comb : ∀ {s : ℝ} (hs : s ^ 2 = 1),
      (vectorCurrent rep Ψ).1 + s * (axialCurrent rep Ψ).1 = 0 →
      gamma5 rep *ᵥ Ψ = (-s : ℂ) • Ψ := by
    intro s hs hcomb
    have hsum := vectorCurrent_time_add_smul_axialCurrent_time rep Ψ hs
    rw [hcomb, mul_zero] at hsum
    have hΦ0 : ∀ a : Fin 2 ⊕ Fin 2, (Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a = 0 := fun a ↦ by
      have ha : ((Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a).re ^ 2 +
          ((Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a).im ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum.symm a
          (Finset.mem_univ a)
      exact Complex.ext
        (sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg ((Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a).im]))
        (sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg ((Ψ + (s : ℂ) • (gamma5 rep *ᵥ Ψ)) a).re]))
    have hlin : (s : ℂ) • (gamma5 rep *ᵥ Ψ) = -Ψ := eq_neg_of_add_eq_zero_right (funext hΦ0)
    have hmul := congrArg ((s : ℂ) • ·) hlin
    have hsC : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hs : s * s = 1)
    rw [smul_smul, hsC, one_smul, smul_neg, ← neg_smul] at hmul
    exact hmul
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
  · have h5 := hzero_comb (s := -1) (by ring) (by linarith)
    exact hSne (spinTwoForm_eq_zero_of_gamma5_mulVec_eq rep (by simpa using h5))
  · have h5 := hzero_comb (s := 1) (by ring) (by linarith)
    exact hSne (spinTwoForm_eq_zero_of_gamma5_mulVec_eq_neg rep (by simpa using h5))

/-! ## 5. Case 2 Refutation of Statement (c) (`S = 0`) and Non-Vacuity -/

/-- Explicit nonzero left-handed Weyl spinor witness `Sum.elim ![1, 0] ![0, 0]`. -/
noncomputable def weylBasisSpinor : DiracSpinor :=
  Sum.elim ![1, 0] ![0, 0]

/-- Definitional unfolding of `weylBasisSpinor`. -/
theorem weylBasisSpinor_def : weylBasisSpinor = Sum.elim ![1, 0] ![0, 0] := by rfl

/-- The witness `weylBasisSpinor` is nonzero. -/
theorem weylBasisSpinor_ne_zero : weylBasisSpinor ≠ 0 := by
  intro h; have h0 := congrFun h (Sum.inl 0); simp [weylBasisSpinor_def] at h0

/-- In `weylGammaRep`, `weylBasisSpinor` is a left-handed chirality eigenstate `γ⁵ Ψ = -Ψ`. -/
theorem gamma5_mulVec_weylBasisSpinor :
    gamma5 weylGammaRep *ᵥ weylBasisSpinor = -weylBasisSpinor := by
  rw [gamma5_weylGammaRep, TauCeti.diracChirality_eq, weylBasisSpinor_def]
  ext (i | i) <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]

/-- The spin 2-form of `weylBasisSpinor` vanishes identically (`S = 0`). -/
theorem spinTwoForm_weylBasisSpinor :
    spinTwoForm weylGammaRep weylBasisSpinor = 0 :=
  spinTwoForm_eq_zero_of_gamma5_mulVec_eq_neg weylGammaRep gamma5_mulVec_weylBasisSpinor

/-- The scalar invariant `Ω₁` of `weylBasisSpinor` vanishes (`Ω₁ = 0`). -/
theorem scalarOmega1_weylBasisSpinor :
    scalarOmega1 weylGammaRep weylBasisSpinor = 0 :=
  (spinTwoForm_eq_zero_imp weylGammaRep weylBasisSpinor spinTwoForm_weylBasisSpinor).1

/-- The pseudoscalar invariant `Ω₂` of `weylBasisSpinor` vanishes (`Ω₂ = 0`). -/
theorem pseudoscalarOmega2_weylBasisSpinor :
    pseudoscalarOmega2 weylGammaRep weylBasisSpinor = 0 :=
  (spinTwoForm_eq_zero_imp weylGammaRep weylBasisSpinor spinTwoForm_weylBasisSpinor).2.1

/-- The vector current of `weylBasisSpinor` is the null vector `e₀ + e₁`. -/
theorem vectorCurrent_weylBasisSpinor :
    vectorCurrent weylGammaRep weylBasisSpinor = minkowskiBasis 0 + minkowskiBasis 1 := by
  have hadj : diracAdjoint weylGammaRep weylBasisSpinor = Sum.elim ![0, 0] ![1, 0] := by
    rw [diracAdjoint_def, weylGammaRep_gamma, TauCeti.diracGamma_zero, weylBasisSpinor_def]
    ext (i | i) <;> fin_cases i <;>
      simp [Matrix.vecMul, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]
  have hcomp : ∀ μ : Fin 4, vectorCurrentComp weylGammaRep weylBasisSpinor μ =
      if μ = 0 then 1 else if μ = 1 then 1 else 0 := by
    intro μ
    apply Complex.ofReal_injective
    rw [vectorCurrentComp_cast, hadj, weylGammaRep_gamma, weylBasisSpinor_def]
    fin_cases μ <;> dsimp
    · rw [TauCeti.diracGamma_zero]; simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    · rw [TauCeti.diracGamma_one]; simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    · rw [TauCeti.diracGamma_two]; simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    · rw [TauCeti.diracGamma_three]; simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [vectorCurrent_def, Fin.sum_univ_four]
  simp only [hcomp, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_smul, zero_smul, add_zero]

/-- The axial current of `weylBasisSpinor` satisfies `K = -J`. -/
theorem axialCurrent_weylBasisSpinor :
    axialCurrent weylGammaRep weylBasisSpinor =
      -(vectorCurrent weylGammaRep weylBasisSpinor) := by
  have hcomp : ∀ μ : Fin 4, axialCurrentComp weylGammaRep weylBasisSpinor μ =
      -vectorCurrentComp weylGammaRep weylBasisSpinor μ := by
    intro μ
    apply Complex.ofReal_injective
    rw [axialCurrentComp_cast, Complex.ofReal_neg, vectorCurrentComp_cast,
      ← Matrix.mulVec_mulVec, gamma5_mulVec_weylBasisSpinor, Matrix.mulVec_neg, dotProduct_neg]
  rw [axialCurrent_def, vectorCurrent_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hcomp, neg_smul]

/-- Non-vacuity witness: there exists a nonzero Dirac spinor with vanishing spin 2-form `S = 0`.
-/
theorem exists_nonzero_spinor_spinTwoForm_eq_zero :
    ∃ (rep : DiracGammaRep) (Ψ : DiracSpinor), Ψ ≠ 0 ∧ spinTwoForm rep Ψ = 0 :=
  ⟨weylGammaRep, weylBasisSpinor, weylBasisSpinor_ne_zero, spinTwoForm_weylBasisSpinor⟩

/-- **Case 2 refutation (Abstract & Section 4.3)**: it is false that every nonzero Dirac spinor
with `S = 0` has timelike vector current and spacelike axial current (`J² < 0 < K²`). -/
theorem not_timelike_vectorCurrent_when_spinTwoForm_eq_zero :
    ¬ ∀ (rep : DiracGammaRep) (Ψ : DiracSpinor), Ψ ≠ 0 → spinTwoForm rep Ψ = 0 →
      minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) < 0 ∧
        0 < minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) := by
  intro h
  have h0 := h weylGammaRep weylBasisSpinor weylBasisSpinor_ne_zero spinTwoForm_weylBasisSpinor
  have hJJ :=
    (spinTwoForm_eq_zero_imp weylGammaRep weylBasisSpinor spinTwoForm_weylBasisSpinor).2.2.1
  linarith [h0.1]

/-- **Case 2 refutation (Statement (c))**: it is false that every nonzero Dirac spinor with
`S = 0` has two linearly independent (non-collinear) spinor currents `J` and `K`. -/
theorem not_noncollinear_spinor_currents_when_spinTwoForm_eq_zero :
    ¬ ∀ (rep : DiracGammaRep) (Ψ : DiracSpinor), Ψ ≠ 0 → spinTwoForm rep Ψ = 0 →
      LinearIndependent ℝ ![vectorCurrent rep Ψ, axialCurrent rep Ψ] := by
  intro h
  have hli := h weylGammaRep weylBasisSpinor weylBasisSpinor_ne_zero spinTwoForm_weylBasisSpinor
  have hsum : ∑ i : Fin 2, (![(1 : ℝ), 1] i) •
      ![vectorCurrent weylGammaRep weylBasisSpinor,
        axialCurrent weylGammaRep weylBasisSpinor] i = 0 := by
    rw [Fin.sum_univ_two]; simp [axialCurrent_weylBasisSpinor]
  have hc0 := Fintype.linearIndependent_iff.mp hli ![1, 1] hsum 0
  simp at hc0

/-- **Case 2 refutation (Statement (c), null-pair parametrization)**: it is false that every
nonzero spinor with `S = 0` admits a null pair `(l, n)` in `span{J, K}` with `l · n = -1`. -/
theorem not_exists_null_pair_in_currentSpan_when_spinTwoForm_eq_zero :
    ¬ ∀ (rep : DiracGammaRep) (Ψ : DiracSpinor), Ψ ≠ 0 → spinTwoForm rep Ψ = 0 →
      ∃ a₁ b₁ a₂ b₂ : ℝ,
        let l := a₁ • vectorCurrent rep Ψ + b₁ • axialCurrent rep Ψ
        let n := a₂ • vectorCurrent rep Ψ + b₂ • axialCurrent rep Ψ
        minkowskiBilin l l = 0 ∧ minkowskiBilin n n = 0 ∧ minkowskiBilin l n = -1 := by
  intro h
  obtain ⟨a₁, b₁, a₂, b₂, _, _, hln⟩ :=
    h weylGammaRep weylBasisSpinor weylBasisSpinor_ne_zero spinTwoForm_weylBasisSpinor
  have hJJ :=
    (spinTwoForm_eq_zero_imp weylGammaRep weylBasisSpinor spinTwoForm_weylBasisSpinor).2.2.1
  rw [axialCurrent_weylBasisSpinor] at hln
  simp only [minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
    minkowskiBilin_smul_right, map_neg, LinearMap.neg_apply, hJJ] at hln
  linarith

/-- **Repaired `S = 0` chiral boost behavior**: when `spinTwoForm rep Ψ = 0`, the chiral boost
family `Ψ_ξ` preserves `S = 0` while merely rescaling the collinear null currents `(J, K)` by
`e^{±ξ}` (so it spans a single null ray rather than a timelike 2-plane). -/
theorem spinTwoForm_eq_zero_chiralBoostSpinor (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (hS : spinTwoForm rep Ψ = 0) (ξ : ℝ) :
    spinTwoForm rep (chiralBoostSpinor rep ξ Ψ) = 0 ∧
      (axialCurrent rep Ψ = vectorCurrent rep Ψ →
        vectorCurrent rep (chiralBoostSpinor rep ξ Ψ) = Real.exp ξ • vectorCurrent rep Ψ ∧
          axialCurrent rep (chiralBoostSpinor rep ξ Ψ) = Real.exp ξ • vectorCurrent rep Ψ) ∧
      (axialCurrent rep Ψ = -vectorCurrent rep Ψ →
        vectorCurrent rep (chiralBoostSpinor rep ξ Ψ) = Real.exp (-ξ) • vectorCurrent rep Ψ ∧
          axialCurrent rep (chiralBoostSpinor rep ξ Ψ) =
            -(Real.exp (-ξ) • vectorCurrent rep Ψ)) := by
  refine ⟨by rw [spinTwoForm_chiralBoostSpinor, hS], ?_, ?_⟩
  · intro hKJ
    have hexp : Real.cosh ξ + Real.sinh ξ = Real.exp ξ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [vectorCurrent_chiralBoostSpinor, axialCurrent_chiralBoostSpinor, hKJ, ← add_smul,
      ← add_smul, add_comm (Real.sinh ξ), hexp]
    exact ⟨rfl, rfl⟩
  · intro hKJ
    have hexp : Real.cosh ξ - Real.sinh ξ = Real.exp (-ξ) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [vectorCurrent_chiralBoostSpinor, axialCurrent_chiralBoostSpinor, hKJ, smul_neg,
      ← sub_eq_add_neg, ← sub_smul, hexp]
    refine ⟨rfl, ?_⟩
    rw [show Real.sinh ξ • vectorCurrent rep Ψ + Real.cosh ξ • -vectorCurrent rep Ψ =
      -(Real.cosh ξ - Real.sinh ξ) • vectorCurrent rep Ψ by module, hexp, neg_smul]

end Papers.arxiv_2206_00639

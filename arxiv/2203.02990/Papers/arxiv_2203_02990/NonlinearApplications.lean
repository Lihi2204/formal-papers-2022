module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v1,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02990.ConditionalEquivalence
public import Papers.arxiv_2203_02990.PolynomialRecasting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear Applications: Duffing Oscillator and Rayleigh--Plesset System (`arxiv-2203.02990`)

Formalizes the Section 3.1--3.2 nonlinear benchmark applications of Reconstruction Harmonic Balance
(RHB) from `ReconstructionHarmoicBalance.tex` (`arXiv:2203.02990`),
connecting the polynomial recasting of `PolynomialRecasting.lean` to the conditional identity and
RHB--HB equivalence theory of `ConditionalEquivalence.lean`:

1. **Duffing oscillator RHB--HB equivalence (Section 3.1)**: when `1 ≤ φ` and `1 ≤ N`, the
   evaluated Duffing vector field `t ↦ duffingVectorField c k α F ω φ t` along
   `fourierSeriesEval ω xHat t` has coordinatewise real trigonometric degree at most `φ * N`
   (`HarmonicBalance.duffing_isRealTrigPolyDegLE`), yielding the conditional identity
   `HarmonicBalance.duffing_conditional_identity` and full RHB--HB algebraic equivalence
   `HarmonicBalance.duffing_rhb_iff_hb` whenever `ω ≠ 0` and `(φ + 1) * N < M`.
2. **Concrete non-degenerate cubic Duffing witness (`φ = 3, N = 1`)**: for `c = 1`, `k = -2`,
   `α = 1`, `F = -2`, `ω = 1`, `φ = 3`, the first-harmonic state `x(t) = 2 cos t`,
   `y(t) = -2 sin t` (`HarmonicBalance.cubicDuffingWitnessVec`) solves the `N = 1` HB system
   (`HarmonicBalance.cubicDuffing_hb_sol`) and every RHB system at or above the dealiasing threshold
   `rhbCollocCount 3 1 = 5 ≤ M` (`HarmonicBalance.cubicDuffing_rhb_sol`), whereas at the HDHB
   sample count `hdhbCollocCount 1 = 3` aliasing shifts the `0`-th mode of component `1` from `0`
   to `-2` (`HarmonicBalance.cubicDuffing_hdhb_aliased_mode_zero`,
   `HarmonicBalance.cubicDuffing_hdhb_aliasing_failure`).
3. **Rayleigh--Plesset recast degree-4 RHB--HB equivalence and witnesses (Section 3.2)**: when
   `1 ≤ N`, the recast Rayleigh--Plesset vector field evaluated on `fourierSeriesEval ω xHat` has
   coordinatewise trigonometric degree at most `4 * N`
   (`HarmonicBalance.recastRayleighPlesset_isRealTrigPolyDegLE`), yielding
   `HarmonicBalance.recastRayleighPlesset_conditional_identity` and
   `HarmonicBalance.recastRayleighPlesset_rhb_iff_hb` for `ω ≠ 0` and `5 * N < M`. We establish
   joint non-vacuity via the positive equilibrium `R(t) = 2`
   (`HarmonicBalance.rayleighPlesset_equilibrium_witness`) solving `IsRayleighPlessetPeriodicSol`,
   `IsNonautPeriodicODESol`, `IsHBAlgebraicSol`, and `IsRHBAlgebraicSol`, and separate RHB
   (`M = 6`) from HDHB (`M = 3`) on the non-constant quartic trial `u(t) = (2, 0, 1 + cos t)`
   (`HarmonicBalance.rayleighPlesset_quartic_aliasing_separation`).

## Main declarations

* `HarmonicBalance.duffing_isRealTrigPolyDegLE`,
  `HarmonicBalance.duffing_conditional_identity`, `HarmonicBalance.duffing_rhb_iff_hb`.
* `HarmonicBalance.cubicDuffingWitnessVec`, `HarmonicBalance.cubicDuffingWitnessVec_def`,
  `HarmonicBalance.cubicDuffingWitnessVec_apply`, `HarmonicBalance.cubicDuffing_hb_sol`,
  `HarmonicBalance.cubicDuffing_rhb_sol`, `HarmonicBalance.cubicDuffing_hdhb_aliased_mode_zero`,
  `HarmonicBalance.cubicDuffing_hdhb_aliasing_failure`.
* `HarmonicBalance.recastRayleighPlesset_isRealTrigPolyDegLE`,
  `HarmonicBalance.recastRayleighPlesset_conditional_identity`,
  `HarmonicBalance.recastRayleighPlesset_rhb_iff_hb`.
* `HarmonicBalance.rayleighPlessetEquilibriumVec`,
  `HarmonicBalance.rayleighPlessetEquilibriumVec_def`,
  `HarmonicBalance.rayleighPlessetEquilibriumVec_apply`,
  `HarmonicBalance.rayleighPlesset_equilibrium_witness`.
* `HarmonicBalance.rayleighPlessetQuarticVec`,
  `HarmonicBalance.rayleighPlessetQuarticVec_def`,
  `HarmonicBalance.rayleighPlessetQuarticVec_apply`,
  `HarmonicBalance.rayleighPlesset_quartic_aliasing_separation`.

## Source correspondence

In `arXiv:2203.02990v1`:
* Section 3.1 (Nonlinear Duffing equation, Fig. 2): `duffing_isRealTrigPolyDegLE`,
  `duffing_conditional_identity`, `duffing_rhb_iff_hb`, `cubicDuffing_hb_sol`,
  `cubicDuffing_rhb_sol`, `cubicDuffing_hdhb_aliasing_failure`.
* Section 3.2 (Cavitation bubble dynamics, Fig. 4): `recastRayleighPlesset_isRealTrigPolyDegLE`,
  `recastRayleighPlesset_conditional_identity`, `recastRayleighPlesset_rhb_iff_hb`,
  `rayleighPlesset_equilibrium_witness`, `rayleighPlesset_quartic_aliasing_separation`.
-/

@[expose] public section

namespace Papers.arxiv_2203_02990.HarmonicBalance

/-! ### Private Helpers -/

private lemma fourierSeriesEval_coord (ω : ℝ) {N d : ℕ}
    (xHat : Fin (2 * N + 1) → Fin d → ℝ) (t : ℝ) (i : Fin d) :
    fourierSeriesEval ω xHat t i = fourierSeriesEval ω (fun j ↦ xHat j i) t := by
  simp only [fourierSeriesEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma real_cos_three_mul (t : ℝ) :
    Real.cos (3 * t) = 4 * (Real.cos t) ^ 3 - 3 * Real.cos t := by
  have h1 : 3 * t = 2 * t + t := by ring
  rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul,
    show 2 * Real.sin t * Real.cos t * Real.sin t = 2 * Real.cos t * (Real.sin t) ^ 2 by ring,
    Real.sin_sq]
  ring

private lemma one_add_cos_pow_four (t : ℝ) :
    (1 + Real.cos t) ^ 4 =
      35 / 8 + 7 * Real.cos t + (7 / 2) * Real.cos (2 * t) +
        Real.cos (3 * t) + (1 / 8) * Real.cos (4 * t) := by
  have h2 : Real.cos (2 * t) = 2 * (Real.cos t) ^ 2 - 1 := Real.cos_two_mul t
  have h3 : Real.cos (3 * t) = 4 * (Real.cos t) ^ 3 - 3 * Real.cos t := real_cos_three_mul t
  have h4 : Real.cos (4 * t) = 2 * (Real.cos (2 * t)) ^ 2 - 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
  rw [h4, h3, h2]
  ring

private lemma cos_collocationAngle_two_mul_one_zero :
    Real.cos (collocationAngle (2 * 1 + 1) 0) = 1 := by
  rw [collocationAngle_zero, Real.cos_zero]

private lemma cos_collocationAngle_two_mul_one_one :
    Real.cos (collocationAngle (2 * 1 + 1) 1) = -(1 / 2) := by
  rw [collocationAngle_apply]
  have harg : 2 * Real.pi * ((1 : Fin (2 * 1 + 1)) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) =
      Real.pi - Real.pi / 3 := by
    rw [show ((1 : Fin (2 * 1 + 1)) : ℝ) = 1 by norm_num,
      show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num]
    ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_collocationAngle_two_mul_one_two :
    Real.cos (collocationAngle (2 * 1 + 1) 2) = -(1 / 2) := by
  rw [collocationAngle_apply]
  have harg : 2 * Real.pi * ((2 : Fin (2 * 1 + 1)) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) =
      Real.pi / 3 + Real.pi := by
    rw [show ((2 : Fin (2 * 1 + 1)) : ℝ) = 2 by norm_num,
      show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num]
    ring
  rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]

/-! ### 1. Duffing Oscillator RHB--HB Equivalence (Section 3.1) -/

section DuffingEquivalence

/-- When `1 ≤ φ` and `1 ≤ N`, evaluating the Duffing vector field along any truncated Fourier
state `fourierSeriesEval ω xHat` yields a real trigonometric polynomial of harmonic degree at most
`φ * N` in each coordinate `i : Fin 2`. -/
theorem duffing_isRealTrigPolyDegLE (c k α F ω : ℝ) {φ N : ℕ} (hφ : 1 ≤ φ) (hN : 1 ≤ N)
    (xHat : Fin (2 * N + 1) → (Fin 2 → ℝ)) (i : Fin 2) :
    IsRealTrigPolyDegLE ω (φ * N)
      (fun t ↦ duffingVectorField c k α F ω φ t (fourierSeriesEval ω xHat t) i) := by
  have hx : ∀ s ∈ (duffingPolyField c k α φ i).vars,
      IsRealTrigPolyDegLE ω N (fun t ↦ fourierSeriesEval ω xHat t s) := fun s _ ↦
    (isRealTrigPolyDegLE_iff ω N _).mpr
      ⟨fun j ↦ xHat j s, fun t ↦ fourierSeriesEval_coord ω xHat t s⟩
  have hpoly : IsRealTrigPolyDegLE ω (φ * N)
      (fun t ↦ MvPolynomial.eval (fourierSeriesEval ω xHat t) (duffingPolyField c k α φ i)) :=
    (IsRealTrigPolyDegLE.mvPolynomial_eval (duffingPolyField c k α φ i)
      (fun s t ↦ fourierSeriesEval ω xHat t s) hx).mono
      (Nat.mul_le_mul_right N (totalDegree_duffingPolyField_le_of_one_le c k α hφ i))
  have hforc : IsRealTrigPolyDegLE ω (φ * N)
      (fun t ↦ if i = 1 then F * Real.sin (ω * t) else 0) := by
    fin_cases i
    · exact (isRealTrigPolyDegLE_const ω (φ * N) 0).congr fun _ ↦ rfl
    · have h1 : 1 ≤ φ * N := Nat.mul_pos hφ hN
      refine ((isRealTrigPolyDegLE_sin ω h1).smul F).congr fun t ↦ ?_
      change F * Real.sin ((1 : ℕ) * ω * t) =
        if (1 : Fin 2) = 1 then F * Real.sin (ω * t) else 0
      simp only [Nat.cast_one, one_mul, ↓reduceIte]
  exact (hpoly.add hforc).congr fun t ↦
    (duffingVectorField_apply c k α F ω φ t (fourierSeriesEval ω xHat t) i).symm

/-- **Duffing conditional identity**: when `ω ≠ 0`, `1 ≤ φ`, `1 ≤ N`, and `(φ + 1) * N < M`,
applying the collocation pseudoinverse to the Duffing collocation operator recovers the exact
classical HB vector-field operator. -/
theorem duffing_conditional_identity (c k α F : ℝ) {ω : ℝ} (hω : ω ≠ 0) {M N φ : ℕ}
    (hφ : 1 ≤ φ) (hN : 1 ≤ N) (hM : (φ + 1) * N < M)
    (xHat : Fin (2 * N + 1) → (Fin 2 → ℝ)) :
    matrixVecAct (collocationPinv M N)
        (rhbCollocationOperator ω M 2 (duffingVectorField c k α F ω φ)
          (matrixVecAct (collocationMatrix M N) xHat)) =
      hbVectorFieldOperator ω N 2 (duffingVectorField c k α F ω φ) xHat :=
  conditional_identity_operator hω hφ hM (duffingVectorField c k α F ω φ) xHat
    (duffing_isRealTrigPolyDegLE c k α F ω hφ hN xHat)

/-- **Duffing RHB--HB equivalence**: when `ω ≠ 0`, `1 ≤ φ`, `1 ≤ N`, and `(φ + 1) * N < M`, the
RHB algebraic system on `matrixVecAct (collocationMatrix M N) xHat` is equivalent to the classical
HB algebraic system on `xHat`. -/
theorem duffing_rhb_iff_hb (c k α F : ℝ) {ω : ℝ} (hω : ω ≠ 0) {M N φ : ℕ}
    (hφ : 1 ≤ φ) (hN : 1 ≤ N) (hM : (φ + 1) * N < M)
    (xHat : Fin (2 * N + 1) → (Fin 2 → ℝ)) :
    IsRHBAlgebraicSol ω M N
        (rhbCollocationOperator ω M 2 (duffingVectorField c k α F ω φ))
        (matrixVecAct (collocationMatrix M N) xHat) ↔
      IsHBAlgebraicSol ω (hbVectorFieldOperator ω N 2 (duffingVectorField c k α F ω φ)) xHat :=
  conditional_equivalence_rhb_hb hω hφ hM (duffingVectorField c k α F ω φ) xHat
    (duffing_isRealTrigPolyDegLE c k α F ω hφ hN xHat)

end DuffingEquivalence

/-! ### 2. Concrete Non-Degenerate Cubic Duffing Witness (`φ = 3, N = 1`) -/

section CubicDuffingWitness

/-- First-harmonic witness coefficient vector in `Fin 3 → Fin 2 → ℝ` representing
`x(t) = 2 * cos t`, `y(t) = -2 * sin t` (`j = 0 ↦ (0, 0)`, `j = 1 ↦ (2, 0)`,
`j = 2 ↦ (0, -2)`). -/
def cubicDuffingWitnessVec : Fin 3 → Fin 2 → ℝ := fun j i ↦
  if j.val = 1 ∧ i.val = 0 then 2
  else if j.val = 2 ∧ i.val = 1 then -2
  else 0

/-- Defining formula for `HarmonicBalance.cubicDuffingWitnessVec`. -/
theorem cubicDuffingWitnessVec_def :
    cubicDuffingWitnessVec = fun j i : _ ↦
      if j.val = 1 ∧ i.val = 0 then (2 : ℝ)
      else if j.val = 2 ∧ i.val = 1 then -2
      else 0 := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.cubicDuffingWitnessVec`. -/
@[simp, grind =]
theorem cubicDuffingWitnessVec_apply (j : Fin 3) (i : Fin 2) :
    cubicDuffingWitnessVec j i =
      if j.val = 1 ∧ i.val = 0 then 2
      else if j.val = 2 ∧ i.val = 1 then -2
      else 0 := rfl

private lemma fourierSeriesEval_cubicDuffingWitnessVec_zero (t : ℝ) :
    fourierSeriesEval 1 (N := 1) cubicDuffingWitnessVec t 0 = 2 * Real.cos t := by
  rw [fourierSeriesEval_coord, fourierSeriesEval_eq_sum_Icc, Finset.Icc_self,
    Finset.sum_singleton]
  simp only [cubicDuffingWitnessVec_apply, Fin.val_zero, Fin.val_ofNat, Nat.cast_one, one_mul,
    smul_eq_mul]
  norm_num
  ring

private lemma fourierSeriesEval_cubicDuffingWitnessVec_one (t : ℝ) :
    fourierSeriesEval 1 (N := 1) cubicDuffingWitnessVec t 1 = -2 * Real.sin t := by
  rw [fourierSeriesEval_coord, fourierSeriesEval_eq_sum_Icc, Finset.Icc_self,
    Finset.sum_singleton]
  simp only [cubicDuffingWitnessVec_apply, Fin.val_zero, Fin.val_ofNat, Nat.cast_one, one_mul,
    smul_eq_mul]
  norm_num
  ring

private lemma duffingVectorField_cubicDuffingWitness_zero (t : ℝ) :
    duffingVectorField 1 (-2) 1 (-2) 1 3 t
        (fourierSeriesEval 1 (N := 1) cubicDuffingWitnessVec t) 0 =
      -2 * Real.sin t := by
  rw [duffingVectorField_zero, fourierSeriesEval_cubicDuffingWitnessVec_one]

private lemma duffingVectorField_cubicDuffingWitness_one (t : ℝ) :
    duffingVectorField 1 (-2) 1 (-2) 1 3 t
        (fourierSeriesEval 1 (N := 1) cubicDuffingWitnessVec t) 1 =
      -2 * Real.cos t - 2 * Real.cos (3 * t) := by
  rw [duffingVectorField_one, fourierSeriesEval_cubicDuffingWitnessVec_zero,
    fourierSeriesEval_cubicDuffingWitnessVec_one]
  simp only [one_mul]
  have h3 := real_cos_three_mul t
  linarith [show (2 * Real.cos t) ^ 3 = 8 * (Real.cos t) ^ 3 by ring]

/-- **Cubic Duffing HB non-vacuity witness**: for `c = 1, k = -2, α = 1, F = -2, ω = 1, φ = 3`,
`HarmonicBalance.cubicDuffingWitnessVec` solves the `N = 1` classical HB algebraic system. -/
theorem cubicDuffing_hb_sol :
    IsHBAlgebraicSol 1 (hbVectorFieldOperator 1 1 2 (duffingVectorField 1 (-2) 1 (-2) 1 3))
      cubicDuffingWitnessVec := by
  rw [isHBAlgebraicSol_iff]
  let h0 : Fin 3 → ℝ := fun j ↦ if j.val = 2 then -2 else 0
  let h1 : Fin 7 → ℝ := fun j ↦ if j.val = 1 ∨ j.val = 5 then -2 else 0
  have hev0 :
      (fun t ↦
        duffingVectorField 1 (-2) 1 (-2) 1 3 t
          (fourierSeriesEval 1 (N := 1) cubicDuffingWitnessVec t) 0) =
        fourierSeriesEval 1 (N := 1) h0 := funext fun t ↦ by
    rw [duffingVectorField_cubicDuffingWitness_zero, fourierSeriesEval_eq_sum_Icc, Finset.Icc_self,
      Finset.sum_singleton]
    simp only [h0, Fin.val_zero, Fin.val_ofNat, Nat.cast_one, one_mul, smul_eq_mul]
    norm_num
    ring
  have hev1 :
      (fun t ↦
        duffingVectorField 1 (-2) 1 (-2) 1 3 t
          (fourierSeriesEval 1 (N := 1) cubicDuffingWitnessVec t) 1) =
        fourierSeriesEval 1 (N := 3) h1 := funext fun t ↦ by
    rw [duffingVectorField_cubicDuffingWitness_one, fourierSeriesEval_eq_sum_Icc,
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, smul_eq_mul]
    simp only [h1, Fin.val_zero, Fin.val_ofNat, Nat.cast_one, Nat.cast_ofNat, one_mul]
    norm_num
    ring
  ext j i
  rw [Pi.smul_apply, one_smul, hbVectorFieldOperator_apply]
  fin_cases i <;> dsimp only
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, hev0,
      realFourierCoeffVec_fourierSeriesEval_of_le one_ne_zero (le_rfl : 1 ≤ 1) h0 j]
    fin_cases j <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, matrixVecAct_harmonicDerivMatrix_zero]
      simp [h0]
    · rw [matrixVecAct_harmonicDerivMatrix_two_mul_sub_one (n := 1) (N := 1) le_rfl le_rfl]
      simp [h0]
    · rw [matrixVecAct_harmonicDerivMatrix_two_mul (n := 1) (N := 1) le_rfl le_rfl]
      simp [h0]
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, hev1,
      realFourierCoeffVec_fourierSeriesEval_of_le one_ne_zero (by decide : 1 ≤ 3) h1 j]
    fin_cases j <;> dsimp only
    · rw [show matrixVecAct (harmonicDerivMatrix 1) cubicDuffingWitnessVec ⟨0, by decide⟩ = 0 from
        matrixVecAct_harmonicDerivMatrix_zero 1 _]
      simp [h1]
    · rw [matrixVecAct_harmonicDerivMatrix_two_mul_sub_one (n := 1) (N := 1) le_rfl le_rfl]
      simp [h1]
    · rw [matrixVecAct_harmonicDerivMatrix_two_mul (n := 1) (N := 1) le_rfl le_rfl]
      simp [h1]

/-- **Cubic Duffing RHB solution**: for every collocation count `M` satisfying the RHB
dealiasing threshold `rhbCollocCount 3 1 ≤ M` (`5 ≤ M`), the collocated witness
`matrixVecAct (collocationMatrix M 1) cubicDuffingWitnessVec` solves the RHB algebraic
system. -/
theorem cubicDuffing_rhb_sol {M : ℕ} (hM : rhbCollocCount 3 1 ≤ M) :
    IsRHBAlgebraicSol 1 M 1
      (rhbCollocationOperator 1 M 2 (duffingVectorField 1 (-2) 1 (-2) 1 3))
      (matrixVecAct (collocationMatrix M 1) cubicDuffingWitnessVec) := by
  rw [rhbCollocCount_apply] at hM
  exact (duffing_rhb_iff_hb 1 (-2) 1 (-2) one_ne_zero (by decide : 1 ≤ 3)
    (by decide : 1 ≤ 1) (by omega) cubicDuffingWitnessVec).mpr cubicDuffing_hb_sol

/-- At the HDHB collocation count `M = hdhbCollocCount 1 = 3`, aliasing shifts the `0`-th mode of
the projected Duffing operator at component `1` from its exact HB value `0` to `-2`. -/
theorem cubicDuffing_hdhb_aliased_mode_zero :
    matrixVecAct (collocationPinv (hdhbCollocCount 1) 1)
        (rhbCollocationOperator 1 (hdhbCollocCount 1) 2 (duffingVectorField 1 (-2) 1 (-2) 1 3)
          (matrixVecAct (collocationMatrix (hdhbCollocCount 1) 1) cubicDuffingWitnessVec)) 0 1 =
      -2 := by
  rw [hdhbCollocCount_apply,
    ← collocationEval_eq_matrixVecAct one_ne_zero (2 * 1 + 1) (N := 1) cubicDuffingWitnessVec,
    matrixVecAct_apply, Finset.sum_apply, Fin.sum_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, collocationPinv_zero, rhbCollocationOperator_apply,
    collocationNode_apply, div_one]
  rw [duffingVectorField_cubicDuffingWitness_one,
    duffingVectorField_cubicDuffingWitness_one,
    duffingVectorField_cubicDuffingWitness_one,
    cos_collocationAngle_two_mul_one_zero, cos_collocationAngle_two_mul_one_one,
    cos_collocationAngle_two_mul_one_two]
  have ha0 : 3 * collocationAngle (2 * 1 + 1) 0 = 0 := by rw [collocationAngle_zero]; ring
  have ha1 : 3 * collocationAngle (2 * 1 + 1) 1 = 2 * Real.pi := by
    rw [collocationAngle_apply, show ((1 : Fin (2 * 1 + 1)) : ℝ) = 1 by norm_num,
      show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num]
    ring
  have ha2 : 3 * collocationAngle (2 * 1 + 1) 2 = 4 * Real.pi := by
    rw [collocationAngle_apply, show ((2 : Fin (2 * 1 + 1)) : ℝ) = 2 by norm_num,
      show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num]
    ring
  rw [ha0, ha1, ha2, Real.cos_zero, Real.cos_two_pi,
    show (4 * Real.pi : ℝ) = ((2 : ℕ) : ℝ) * (2 * Real.pi) by simp only [Nat.cast_ofNat]; ring,
    Real.cos_nat_mul_two_pi]
  norm_num

/-- **Cubic Duffing HDHB aliasing failure**: at `M = hdhbCollocCount 1 = 3`, the collocated
witness fails to solve the RHB algebraic system because the aliased `0`-th mode at component `1`
is `-2 ≠ 0`. -/
theorem cubicDuffing_hdhb_aliasing_failure :
    ¬ IsRHBAlgebraicSol 1 (hdhbCollocCount 1) 1
        (rhbCollocationOperator 1 (hdhbCollocCount 1) 2 (duffingVectorField 1 (-2) 1 (-2) 1 3))
        (matrixVecAct (collocationMatrix (hdhbCollocCount 1) 1) cubicDuffingWitnessVec) := by
  have hMN : 2 * 1 + 1 ≤ hdhbCollocCount 1 := by rw [hdhbCollocCount_apply]
  rw [isRHBAlgebraicSol_collocationMatrix_iff 1 hMN]
  intro hsol
  have h01 := congrFun (congrFun hsol 0) 1
  rw [Pi.smul_apply, matrixVecAct_harmonicDerivMatrix_zero, smul_zero, Pi.zero_apply,
    cubicDuffing_hdhb_aliased_mode_zero] at h01
  norm_num at h01

end CubicDuffingWitness

/-! ### 3. Rayleigh--Plesset Recast RHB--HB Equivalence and Witnesses (Section 3.2) -/

section RayleighPlessetApplications

/-- When `1 ≤ N`, evaluating the recast degree-4 Rayleigh--Plesset vector field along any
truncated Fourier state `fourierSeriesEval ω xHat` yields a real trigonometric polynomial of
harmonic degree at most `4 * N` in each coordinate `i : Fin 3`. -/
theorem recastRayleighPlesset_isRealTrigPolyDegLE (A B C D E ω : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (xHat : Fin (2 * N + 1) → (Fin 3 → ℝ)) (i : Fin 3) :
    IsRealTrigPolyDegLE ω (4 * N)
      (fun t ↦
        recastRayleighPlessetVectorField A B C D E ω t (fourierSeriesEval ω xHat t) i) := by
  have hx : ∀ s ∈ (recastRayleighPlessetPolyField A B C D i).vars,
      IsRealTrigPolyDegLE ω N (fun t ↦ fourierSeriesEval ω xHat t s) := fun s _ ↦
    (isRealTrigPolyDegLE_iff ω N _).mpr
      ⟨fun j ↦ xHat j s, fun t ↦ fourierSeriesEval_coord ω xHat t s⟩
  have hpoly : IsRealTrigPolyDegLE ω (4 * N)
      (fun t ↦
        MvPolynomial.eval (fourierSeriesEval ω xHat t)
          (recastRayleighPlessetPolyField A B C D i)) :=
    (IsRealTrigPolyDegLE.mvPolynomial_eval (recastRayleighPlessetPolyField A B C D i)
      (fun s t ↦ fourierSeriesEval ω xHat t s) hx).mono
      (Nat.mul_le_mul_right N (totalDegree_recastRayleighPlessetPolyField_le A B C D i))
  have hforc : IsRealTrigPolyDegLE ω (4 * N)
      (fun t ↦ if i = 1 then -E * Real.cos (ω * t) * fourierSeriesEval ω xHat t 2 else 0) := by
    fin_cases i
    · exact (isRealTrigPolyDegLE_const ω (4 * N) 0).congr fun _ ↦ rfl
    · have hcos : IsRealTrigPolyDegLE ω 1 (fun t ↦ Real.cos ((1 : ℕ) * ω * t)) :=
        isRealTrigPolyDegLE_cos ω le_rfl
      have hu2 : IsRealTrigPolyDegLE ω N (fun t ↦ fourierSeriesEval ω xHat t 2) :=
        (isRealTrigPolyDegLE_iff ω N _).mpr
          ⟨fun j ↦ xHat j 2, fun t ↦ fourierSeriesEval_coord ω xHat t 2⟩
      have hmul : IsRealTrigPolyDegLE ω (4 * N)
          (fun t ↦ -E * (Real.cos ((1 : ℕ) * ω * t) * fourierSeriesEval ω xHat t 2)) :=
        ((hcos.mul hu2).mono (by omega : 1 + N ≤ 4 * N)).smul (-E)
      refine hmul.congr fun t ↦ ?_
      change -E * (Real.cos ((1 : ℕ) * ω * t) * fourierSeriesEval ω xHat t 2) =
        if (1 : Fin 3) = 1 then -E * Real.cos (ω * t) * fourierSeriesEval ω xHat t 2 else 0
      simp only [Nat.cast_one, one_mul, ↓reduceIte]
      ring
    · exact (isRealTrigPolyDegLE_const ω (4 * N) 0).congr fun _ ↦ rfl
  exact (hpoly.add hforc).congr fun t ↦
    (recastRayleighPlessetVectorField_apply A B C D E ω t (fourierSeriesEval ω xHat t) i).symm

/-- **Rayleigh--Plesset conditional identity**: when `ω ≠ 0`, `1 ≤ N`, and `5 * N < M`, applying
the collocation pseudoinverse to the recast Rayleigh--Plesset collocation operator recovers the
exact classical HB vector-field operator. -/
theorem recastRayleighPlesset_conditional_identity (A B C D E : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    {M N : ℕ} (hN : 1 ≤ N) (hM : 5 * N < M) (xHat : Fin (2 * N + 1) → (Fin 3 → ℝ)) :
    matrixVecAct (collocationPinv M N)
        (rhbCollocationOperator ω M 3 (recastRayleighPlessetVectorField A B C D E ω)
          (matrixVecAct (collocationMatrix M N) xHat)) =
      hbVectorFieldOperator ω N 3 (recastRayleighPlessetVectorField A B C D E ω) xHat :=
  conditional_identity_operator hω (φ := 4) (by decide) (by omega)
    (recastRayleighPlessetVectorField A B C D E ω) xHat
    (recastRayleighPlesset_isRealTrigPolyDegLE A B C D E ω hN xHat)

/-- **Rayleigh--Plesset RHB--HB equivalence**: when `ω ≠ 0`, `1 ≤ N`, and `5 * N < M`, the RHB
algebraic system on `matrixVecAct (collocationMatrix M N) xHat` for the recast Rayleigh--Plesset
vector field is equivalent to the classical HB algebraic system on `xHat`. -/
theorem recastRayleighPlesset_rhb_iff_hb (A B C D E : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    {M N : ℕ} (hN : 1 ≤ N) (hM : 5 * N < M) (xHat : Fin (2 * N + 1) → (Fin 3 → ℝ)) :
    IsRHBAlgebraicSol ω M N
        (rhbCollocationOperator ω M 3 (recastRayleighPlessetVectorField A B C D E ω))
        (matrixVecAct (collocationMatrix M N) xHat) ↔
      IsHBAlgebraicSol ω
        (hbVectorFieldOperator ω N 3 (recastRayleighPlessetVectorField A B C D E ω)) xHat :=
  conditional_equivalence_rhb_hb hω (φ := 4) (by decide) (by omega)
    (recastRayleighPlessetVectorField A B C D E ω) xHat
    (recastRayleighPlesset_isRealTrigPolyDegLE A B C D E ω hN xHat)

/-- Coefficient vector in `Fin 3 → Fin 3 → ℝ` representing the equilibrium state
`u(t) = (2, 0, 1/2)` (`j = 0 ↦ (2, 0, 1/2)`, `j = 1, 2 ↦ (0, 0, 0)`). -/
noncomputable def rayleighPlessetEquilibriumVec : Fin 3 → Fin 3 → ℝ := fun j i ↦
  if j.val = 0 then
    if i.val = 0 then 2 else if i.val = 2 then 1 / 2 else 0
  else 0

/-- Defining formula for `HarmonicBalance.rayleighPlessetEquilibriumVec`. -/
theorem rayleighPlessetEquilibriumVec_def :
    rayleighPlessetEquilibriumVec = fun j i : _ ↦
      if j.val = 0 then
        if i.val = 0 then (2 : ℝ) else if i.val = 2 then 1 / 2 else 0
      else 0 := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.rayleighPlessetEquilibriumVec`. -/
@[simp, grind =]
theorem rayleighPlessetEquilibriumVec_apply (j : Fin 3) (i : Fin 3) :
    rayleighPlessetEquilibriumVec j i =
      if j.val = 0 then
        if i.val = 0 then 2 else if i.val = 2 then 1 / 2 else 0
      else 0 := rfl

private lemma fourierSeriesEval_rayleighPlessetEquilibriumVec (t : ℝ) :
    fourierSeriesEval 1 (N := 1) rayleighPlessetEquilibriumVec t =
      rayleighPlessetEquilibriumVec 0 := by
  ext i
  rw [fourierSeriesEval_coord, fourierSeriesEval_apply, Fin.sum_univ_three, trigMode_zero,
    one_smul]
  simp only [rayleighPlessetEquilibriumVec_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
    smul_eq_mul]
  norm_num

/-- **Rayleigh--Plesset non-vacuity equilibrium witness**: for `A = 1, B = 2, C = 8, D = 0,
E = 0, ω = 1`, the positive equilibrium `R(t) = 2` satisfies `IsRayleighPlessetPeriodicSol`, and
its lifted `Fin 3` Fourier state `u(t) = (2, 0, 1/2)` simultaneously satisfies
`IsNonautPeriodicODESol`, `IsHBAlgebraicSol`, and `IsRHBAlgebraicSol` at `N = 1` and
`M = rhbCollocCount 4 1 = 6`. -/
theorem rayleighPlesset_equilibrium_witness :
    IsRayleighPlessetPeriodicSol 1 2 8 0 0 1 (fun _ ↦ 2) ∧
      IsNonautPeriodicODESol (2 * Real.pi)
        (recastRayleighPlessetVectorField 1 2 8 0 0 1)
        (fourierSeriesEval 1 (N := 1) rayleighPlessetEquilibriumVec) ∧
      IsHBAlgebraicSol 1
        (hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 1 2 8 0 0 1))
        rayleighPlessetEquilibriumVec ∧
      IsRHBAlgebraicSol 1 (rhbCollocCount 4 1) 1
        (rhbCollocationOperator 1 (rhbCollocCount 4 1) 3
          (recastRayleighPlessetVectorField 1 2 8 0 0 1))
        (matrixVecAct (collocationMatrix (rhbCollocCount 4 1) 1)
          rayleighPlessetEquilibriumVec) := by
  have hRP : IsRayleighPlessetPeriodicSol 1 2 8 0 0 1 (fun _ ↦ 2) := by
    rw [isRayleighPlessetPeriodicSol_iff]
    refine ⟨fun _ ↦ rfl, fun _ ↦ by norm_num, fun _ ↦ 0,
      fun t ↦ hasDerivAt_const t 2, fun t ↦ ?_⟩
    have hval :
        (-3 / 2 * (0 : ℝ) ^ 2 - 1 * 0 / 2 - 2 / 2 + 8 / 2 ^ 3 + 0 - 0 * Real.cos (1 * t)) / 2 =
          0 := by norm_num
    rw [hval]
    exact hasDerivAt_const t 0
  have hvf : ∀ t : ℝ,
      recastRayleighPlessetVectorField 1 2 8 0 0 1 t
        (fourierSeriesEval 1 (N := 1) rayleighPlessetEquilibriumVec t) = 0 := fun t ↦ by
    rw [fourierSeriesEval_rayleighPlessetEquilibriumVec]
    ext i
    fin_cases i <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, recastRayleighPlessetVectorField_zero]
      simp [rayleighPlessetEquilibriumVec_apply]
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, recastRayleighPlessetVectorField_one]
      simp only [rayleighPlessetEquilibriumVec_apply, Fin.val_zero, ↓reduceIte,
        Fin.val_one, Nat.one_ne_zero]
      norm_num
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, recastRayleighPlessetVectorField_two]
      simp [rayleighPlessetEquilibriumVec_apply]
  have hHB : IsHBAlgebraicSol 1
      (hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 1 2 8 0 0 1))
      rayleighPlessetEquilibriumVec := by
    rw [isHBAlgebraicSol_iff]
    ext j i
    rw [Pi.smul_apply, one_smul, hbVectorFieldOperator_apply]
    have hfun :
        (fun t ↦ recastRayleighPlessetVectorField 1 2 8 0 0 1 t
          (fourierSeriesEval 1 (N := 1) rayleighPlessetEquilibriumVec t) i) =
          fourierSeriesEval 1 (N := 1) (0 : Fin 3 → ℝ) := funext fun t ↦ by
      rw [hvf t, Pi.zero_apply, fourierSeriesEval_apply]
      simp
    rw [hfun, realFourierCoeffVec_fourierSeriesEval_of_le one_ne_zero (le_rfl : 1 ≤ 1) 0 j,
      Pi.zero_apply]
    fin_cases j <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, matrixVecAct_harmonicDerivMatrix_zero,
        Pi.zero_apply]
    · rw [matrixVecAct_harmonicDerivMatrix_two_mul_sub_one (n := 1) (N := 1) le_rfl le_rfl]
      simp [rayleighPlessetEquilibriumVec_apply]
    · rw [matrixVecAct_harmonicDerivMatrix_two_mul (n := 1) (N := 1) le_rfl le_rfl]
      simp [rayleighPlessetEquilibriumVec_apply]
  have hclosed : ∀ t : ℝ,
      recastRayleighPlessetVectorField 1 2 8 0 0 1 t
          (fourierSeriesEval 1 (N := 1) rayleighPlessetEquilibriumVec t) =
        fourierSeriesEval 1 (N := 1)
          (hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 1 2 8 0 0 1)
            rayleighPlessetEquilibriumVec) t := fun t ↦ by
    rw [hvf t, ← (isHBAlgebraicSol_iff _ _ _).mp hHB]
    have hzero :
        (1 : ℝ) • matrixVecAct (harmonicDerivMatrix 1) rayleighPlessetEquilibriumVec = 0 := by
      ext j i
      fin_cases j <;> dsimp only
      · rw [Pi.smul_apply, one_smul, show matrixVecAct (harmonicDerivMatrix 1)
            rayleighPlessetEquilibriumVec ⟨0, by decide⟩ = 0 from
          matrixVecAct_harmonicDerivMatrix_zero 1 _]
        rfl
      · rw [Pi.smul_apply, one_smul,
          matrixVecAct_harmonicDerivMatrix_two_mul_sub_one (n := 1) (N := 1) le_rfl le_rfl]
        simp [rayleighPlessetEquilibriumVec_apply]
      · rw [Pi.smul_apply, one_smul,
          matrixVecAct_harmonicDerivMatrix_two_mul (n := 1) (N := 1) le_rfl le_rfl]
        simp [rayleighPlessetEquilibriumVec_apply]
    rw [hzero, fourierSeriesEval_apply]
    simp
  have hODE : IsNonautPeriodicODESol (2 * Real.pi)
      (recastRayleighPlessetVectorField 1 2 8 0 0 1)
      (fourierSeriesEval 1 (N := 1) rayleighPlessetEquilibriumVec) := by
    simpa only [div_one] using
      (isHBAlgebraicSol_iff_isNonautPeriodicODESol_of_closed one_ne_zero
        (recastRayleighPlessetVectorField 1 2 8 0 0 1)
        (hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 1 2 8 0 0 1))
        rayleighPlessetEquilibriumVec hclosed).mp hHB
  have hRHB : IsRHBAlgebraicSol 1 (rhbCollocCount 4 1) 1
      (rhbCollocationOperator 1 (rhbCollocCount 4 1) 3
        (recastRayleighPlessetVectorField 1 2 8 0 0 1))
      (matrixVecAct (collocationMatrix (rhbCollocCount 4 1) 1) rayleighPlessetEquilibriumVec) :=
    (recastRayleighPlesset_rhb_iff_hb 1 2 8 0 0 one_ne_zero le_rfl
      (by rw [rhbCollocCount_apply]; decide) rayleighPlessetEquilibriumVec).mpr hHB
  exact ⟨hRP, hODE, hHB, hRHB⟩

/-- Non-constant first-harmonic witness vector in `Fin 3 → Fin 3 → ℝ` representing
`u(t) = (2, 0, 1 + cos t)` (`j = 0 ↦ (2, 0, 1)`, `j = 1 ↦ (0, 0, 1)`, `j = 2 ↦ (0, 0, 0)`). -/
def rayleighPlessetQuarticVec : Fin 3 → Fin 3 → ℝ := fun j i ↦
  if j.val = 0 then (if i.val = 0 then 2 else if i.val = 2 then 1 else 0)
  else if j.val = 1 then (if i.val = 2 then 1 else 0)
  else 0

/-- Defining formula for `HarmonicBalance.rayleighPlessetQuarticVec`. -/
theorem rayleighPlessetQuarticVec_def :
    rayleighPlessetQuarticVec = fun j i : _ ↦
      if j.val = 0 then (if i.val = 0 then (2 : ℝ) else if i.val = 2 then 1 else 0)
      else if j.val = 1 then (if i.val = 2 then 1 else 0)
      else 0 := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.rayleighPlessetQuarticVec`. -/
@[simp, grind =]
theorem rayleighPlessetQuarticVec_apply (j : Fin 3) (i : Fin 3) :
    rayleighPlessetQuarticVec j i =
      if j.val = 0 then (if i.val = 0 then 2 else if i.val = 2 then 1 else 0)
      else if j.val = 1 then (if i.val = 2 then 1 else 0)
      else 0 := rfl

private lemma recastRayleighPlessetVectorField_quartic_one (t : ℝ) :
    recastRayleighPlessetVectorField 0 0 1 0 0 1 t
        (fourierSeriesEval 1 (N := 1) rayleighPlessetQuarticVec t) 1 =
      (1 + Real.cos t) ^ 4 := by
  have hu1 : fourierSeriesEval 1 (N := 1) rayleighPlessetQuarticVec t 1 = 0 := by
    rw [fourierSeriesEval_coord, fourierSeriesEval_apply, Fin.sum_univ_three]
    simp [rayleighPlessetQuarticVec_apply]
  have hu2 : fourierSeriesEval 1 (N := 1) rayleighPlessetQuarticVec t 2 = 1 + Real.cos t := by
    rw [fourierSeriesEval_coord, fourierSeriesEval_eq_sum_Icc, Finset.Icc_self,
      Finset.sum_singleton]
    simp only [rayleighPlessetQuarticVec_apply, Fin.val_zero, Fin.val_ofNat, Nat.cast_one,
      one_mul, smul_eq_mul]
    norm_num
  rw [recastRayleighPlessetVectorField_one, hu1, hu2]
  ring

/-- **Rayleigh--Plesset quartic aliasing separation**: at `N = 1`, `A = B = D = E = 0`, `C = 1`,
`ω = 1`, and the non-constant trial `u(t) = (2, 0, 1 + cos t)`:
1. At the RHB dealiasing threshold `M = rhbCollocCount 4 1 = 6`, `E⁺ f̃(E x̂)` equals `f̂(x̂)`
   identically.
2. The exact `0`-th harmonic mode of `f̂(x̂)` at component `1` is `35 / 8`.
3. At the HDHB count `M = hdhbCollocCount 1 = 3`, aliasing shifts the `0`-th mode of `E⁺ f̃(E x̂)`
   at component `1` to `43 / 8`.
4. Hence `E⁺ f̃(E x̂) ≠ f̂(x̂)` at `M = hdhbCollocCount 1`. -/
theorem rayleighPlesset_quartic_aliasing_separation :
    matrixVecAct (collocationPinv (rhbCollocCount 4 1) 1)
        (rhbCollocationOperator 1 (rhbCollocCount 4 1) 3
          (recastRayleighPlessetVectorField 0 0 1 0 0 1)
          (matrixVecAct (collocationMatrix (rhbCollocCount 4 1) 1) rayleighPlessetQuarticVec)) =
      hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 0 0 1 0 0 1)
        rayleighPlessetQuarticVec ∧
    hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 0 0 1 0 0 1)
      rayleighPlessetQuarticVec 0 1 = 35 / 8 ∧
    matrixVecAct (collocationPinv (hdhbCollocCount 1) 1)
        (rhbCollocationOperator 1 (hdhbCollocCount 1) 3
          (recastRayleighPlessetVectorField 0 0 1 0 0 1)
          (matrixVecAct (collocationMatrix (hdhbCollocCount 1) 1) rayleighPlessetQuarticVec))
        0 1 = 43 / 8 ∧
    matrixVecAct (collocationPinv (hdhbCollocCount 1) 1)
        (rhbCollocationOperator 1 (hdhbCollocCount 1) 3
          (recastRayleighPlessetVectorField 0 0 1 0 0 1)
          (matrixVecAct (collocationMatrix (hdhbCollocCount 1) 1) rayleighPlessetQuarticVec)) ≠
      hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 0 0 1 0 0 1)
        rayleighPlessetQuarticVec := by
  have hid :
      matrixVecAct (collocationPinv (rhbCollocCount 4 1) 1)
          (rhbCollocationOperator 1 (rhbCollocCount 4 1) 3
            (recastRayleighPlessetVectorField 0 0 1 0 0 1)
            (matrixVecAct (collocationMatrix (rhbCollocCount 4 1) 1) rayleighPlessetQuarticVec)) =
        hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 0 0 1 0 0 1)
          rayleighPlessetQuarticVec :=
    recastRayleighPlesset_conditional_identity 0 0 1 0 0 one_ne_zero le_rfl
      (by rw [rhbCollocCount_apply]; decide) rayleighPlessetQuarticVec
  let hQuartic : Fin 9 → ℝ := fun j ↦
    if j.val = 0 then 35 / 8
    else if j.val = 1 then 7
    else if j.val = 3 then 7 / 2
    else if j.val = 5 then 1
    else if j.val = 7 then 1 / 8
    else 0
  have hev :
      (fun t ↦ recastRayleighPlessetVectorField 0 0 1 0 0 1 t
        (fourierSeriesEval 1 (N := 1) rayleighPlessetQuarticVec t) 1) =
        fourierSeriesEval 1 (N := 4) hQuartic := funext fun t ↦ by
    rw [recastRayleighPlessetVectorField_quartic_one, one_add_cos_pow_four,
      fourierSeriesEval_eq_sum_Icc, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, smul_eq_mul]
    simp only [hQuartic, Fin.val_zero, Fin.val_ofNat, Nat.cast_one, Nat.cast_ofNat, one_mul]
    norm_num
    ring
  have hhb :
      hbVectorFieldOperator 1 1 3 (recastRayleighPlessetVectorField 0 0 1 0 0 1)
        rayleighPlessetQuarticVec 0 1 = 35 / 8 := by
    rw [hbVectorFieldOperator_apply, hev,
      realFourierCoeffVec_fourierSeriesEval_of_le one_ne_zero (by decide : 1 ≤ 4) hQuartic 0]
    simp [hQuartic]
  have hhdhb :
      matrixVecAct (collocationPinv (hdhbCollocCount 1) 1)
          (rhbCollocationOperator 1 (hdhbCollocCount 1) 3
            (recastRayleighPlessetVectorField 0 0 1 0 0 1)
            (matrixVecAct (collocationMatrix (hdhbCollocCount 1) 1) rayleighPlessetQuarticVec))
          0 1 = 43 / 8 := by
    rw [hdhbCollocCount_apply,
      ← collocationEval_eq_matrixVecAct one_ne_zero (2 * 1 + 1) (N := 1) rayleighPlessetQuarticVec,
      matrixVecAct_apply, Finset.sum_apply, Fin.sum_univ_three]
    simp only [Pi.smul_apply, smul_eq_mul, collocationPinv_zero, rhbCollocationOperator_apply,
      collocationNode_apply, div_one]
    rw [recastRayleighPlessetVectorField_quartic_one,
      recastRayleighPlessetVectorField_quartic_one,
      recastRayleighPlessetVectorField_quartic_one,
      cos_collocationAngle_two_mul_one_zero, cos_collocationAngle_two_mul_one_one,
      cos_collocationAngle_two_mul_one_two]
    norm_num
  refine ⟨hid, hhb, hhdhb, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  rw [hhdhb, hhb] at h01
  norm_num at h01

end RayleighPlessetApplications

end Papers.arxiv_2203_02990.HarmonicBalance

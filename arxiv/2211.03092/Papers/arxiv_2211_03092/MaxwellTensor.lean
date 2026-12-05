module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.VariationIdentity

/-!
# Generalized Maxwell-Type Lagrangians and Hilbert's Energy-Momentum Current

This module formalizes Section 3 ("Variation of a Maxwell-type Lagrangian", `main.tex` lines
378–660) of Yakov Itin, *Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`):

1. **Generalized Maxwell-type Lagrangian, variational Euler–Lagrange equations, and Hilbert's
   energy-momentum current (Section 3.1, `\label{3.1--2}`–`\label{sum-energy}`)**:
   - Maxwell Lagrangian `n`-form `maxwellLagrangianForm` (`-(1 / 2) F ∧ H`), global action
     `maxwellAction`, and local action difference `maxwellActionDiff`.
   - Hilbert's energy-momentum current `(n - 1)`-form `hilbertCurrent`, its equivalent
     interior-product representations, and its top-degree (`p = n`) and scalar (`p = 0`)
     specializations.
   - Full Lagrangian variation formula (`\label{3.1--3}`–`\label{3.1--5}`) under joint field and
     coframe deformations, plus the variational Euler–Lagrange equivalences `d(⋄F) = 0` and `dH
     = J` on boundaryless Hausdorff `σ`-compact
     manifolds.
2. **Mixed energy-momentum tensor `Θ_α^β` and comparison with Hilbert's metric energy-momentum
   tensor `T^{ij}` (Section 3.2, `\label{3.2--1}`–`\label{3.2-7}`)**:
   - Volume-prescribed mixed tensor `energyMomentumMixedTensor` satisfying `ϑ^β ∧ Σ_α = Θ_α^β
     vol` and `Σ_α = ∑_β Θ_α^β (e_β ⌋ vol)`.
   - Orthonormal coframe metric relation and `T^{αβ} vol = (1 / 2) ∑_γ Σ_γ ∧
     (η^{αγ} ϑ^β + η^{βγ} ϑ^α)`.
3. **Trace of Hilbert's energy-momentum current (Section 3.3)**:
   - Trace top-form `∑_α ϑ^α ∧ Σ_α = (∑_α Θ_α^α) vol`, exact Maxwell trace
     identity `∑_α ϑ^α ∧ Σ_α = (2p - n) L`, and tracelessness equivalence
     `Even n ∧ p = n / 2`.
4. **Symmetry of Hilbert's energy-momentum current (Section 3.4)**:
   - Skew-symmetry `(n - 2)`-form `skewCurrentForm` (`W = ∑_{α,β} η^{αβ} (e_α ⌋ Σ_β)`), symmetry
     criterion `W = 0 ↔ ∀ α β, Θ^{αβ} = Θ^{βα}`, and explicit Maxwell formula
     `W = (-1)^p ∑_{α,β} η^{αβ} (e_α ⌋ F) ∧ (e_β ⌋ H)`.

## Main declarations

- `Papers.arxiv_2211_03092.maxwellLagrangianForm`,
  `Papers.arxiv_2211_03092.maxwellAction`,
  `Papers.arxiv_2211_03092.hilbertCurrent`
- `Papers.arxiv_2211_03092.maxwellLagrangian_variation`,
  `Papers.arxiv_2211_03092.euler_lagrange_vacuum_iff`,
  `Papers.arxiv_2211_03092.euler_lagrange_sourced_iff`
- `Papers.arxiv_2211_03092.energyMomentumMixedTensor`,
  `Papers.arxiv_2211_03092.hilbert_tensor_eq_current_symmetrization`
- `Papers.arxiv_2211_03092.sum_coframe_wedge_hilbertCurrent`,
  `Papers.arxiv_2211_03092.hilbertCurrent_traceless_iff`
- `Papers.arxiv_2211_03092.skewCurrentForm`,
  `Papers.arxiv_2211_03092.skewCurrentForm_eq_zero_iff_raisedTensor_symm`,
  `Papers.arxiv_2211_03092.skewCurrentForm_hilbertCurrent`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - `\label{3.1--2}`–`\label{3.1--5}`, `\label{sum-act}` (lines 384–407, 465):
    `maxwellLagrangianForm`, `maxwellAction`, `maxwellLagrangian_variation`.
  - `\label{3.1--8}`, `\label{sum-eqs}` (lines 429–431, 473–475):
    `euler_lagrange_vacuum_iff`, `euler_lagrange_sourced_iff`.
  - `\label{3.1--9}`, `\label{sum-energy}` (lines 439–460,
    477–479): `hilbertCurrent`, `hilbertCurrent_eq_interior_lagrangian_add`,
    `hilbertCurrent_eq_neg_interior_lagrangian_sub`, `hilbertCurrent_top_source`,
    `hilbertCurrent_zero_source`.
  - `\label{3.2--1}`–`\label{3.2-7}` (lines 487–582): `energyMomentumMixedTensor`,
    `coframe_wedge_current_eq_mixedTensor`, `current_eq_sum_mixedTensor_interior_vol`,
    `hilbert_tensor_eq_current_symmetrization`.
  - `\label{3.3--1}`, `\label{3.3--2}` (lines 587–620): `sum_coframe_wedge_current_eq_trace`,
    `sum_coframe_wedge_hilbertCurrent`, `hilbertCurrent_traceless_iff`.
  - Section 3.4, `\label{W}` (lines 625–659): `skewCurrentForm`, `energyMomentumRaisedTensor`,
    `skewCurrentForm_eq_zero_iff_raisedTensor_symm`, `skewCurrentForm_hilbertCurrent`.

## Formalization Notes

1. Comparing `\label{3.1--5}` (`δL|_{\mathrm{coframe}} = - ∑_α δϑ^α ∧ Σ_α`) with `\label{3.2--1}`
   (`δL = ∑_α Σ_α ∧ δϑ^α`), commuting `δϑ^α` (`deg 1`) past `Σ_α` (`deg n - 1`) introduces
   `(-1)^{n - 1}`, so `- ∑_α δϑ^α ∧ Σ_α = (-1)^n ∑_α Σ_α ∧ δϑ^α`
   (`coframe_variation_wedgeRight_hilbertCurrent`), agreeing with `+ ∑_α Σ_α ∧ δϑ^α` in even
   spacetime dimension `n` (such as `n = 4`). By contrast, `\label{3.2--6}` holds in every
   dimension `n` because commuting twice cancels `((-1)^{n - 1})^2 = 1`.
2. In the proof of `\label{3.3--2}`, `\label{3.3--5}` (`main.tex` line 614) prints `(n - p) F` on
   the right-hand side instead of `(n - p) ⋄F`; substituting `(n - p) ⋄F` into `\label{3.3--3}`
   immediately gives `\label{3.3--6}` and `\label{3.3--2}`.
3. In the prose of `\label{W}` (`main.tex` line 641), `L = -(1 / 2) F ∧ ⋄F` is written without the
   minus sign and `W` is referred to as a `2`-form (the `n = 4` case of `(n - 2)`-form).
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

section MixedContractionHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem hasCompactSupport_cast {k k' : ℕ} (hk : k = k') {η : TwistedForm I M ℝ k}
    (hη : η.HasCompactSupport) : (TwistedForm.cast hk η).HasCompactSupport := by
  cases hk
  rwa [TwistedForm.cast_rfl]

/-- All-degree operation `F ∧ (X ⌋ H)` for `F : Ω^p(M)` and `H : Ω^q_tw(M)` with `p + q = m + 1`
(vanishing when `q = 0`). -/
def wedgeInteriorRight :
    ∀ {p q m : ℕ}, p + q = m + 1 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →
      SmoothForm I M ℝ p → TwistedForm I M ℝ q → TwistedForm I M ℝ m
  | _, 0, _, _, _, _, _ => 0
  | p, q' + 1, m, hpq, X, F, H =>
    TwistedForm.cast (show p + q' = m by omega) (TwistedForm.wedgeLeft F (H.interior X))

/-- All-degree operation `(X ⌋ F) ∧ H` for `F : Ω^p(M)` and `H : Ω^q_tw(M)` with `p + q = m + 1`
(vanishing when `p = 0`). -/
def interiorWedgeLeft :
    ∀ {p q m : ℕ}, p + q = m + 1 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →
      SmoothForm I M ℝ p → TwistedForm I M ℝ q → TwistedForm I M ℝ m
  | 0, _, _, _, _, _, _ => 0
  | p' + 1, q, m, hpq, X, F, H =>
    TwistedForm.cast (show p' + q = m by omega) (TwistedForm.wedgeLeft (F.interior X) H)

@[simp]
theorem wedgeInteriorRight_zero {p m : ℕ} (hpq : p + 0 = m + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ p)
    (H : TwistedForm I M ℝ 0) :
    wedgeInteriorRight hpq X F H = 0 := by
  rfl

@[simp]
theorem wedgeInteriorRight_succ {p q' m : ℕ} (hpq : p + (q' + 1) = m + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ p)
    (H : TwistedForm I M ℝ (q' + 1)) :
    wedgeInteriorRight hpq X F H =
      TwistedForm.cast (show p + q' = m by omega) (TwistedForm.wedgeLeft F (H.interior X)) := by
  rfl

@[simp]
theorem interiorWedgeLeft_zero {q m : ℕ} (hpq : 0 + q = m + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ 0)
    (H : TwistedForm I M ℝ q) :
    interiorWedgeLeft hpq X F H = 0 := by
  rfl

@[simp]
theorem interiorWedgeLeft_succ {p' q m : ℕ} (hpq : (p' + 1) + q = m + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ (p' + 1))
    (H : TwistedForm I M ℝ q) :
    interiorWedgeLeft hpq X F H =
      TwistedForm.cast (show p' + q = m by omega) (TwistedForm.wedgeLeft (F.interior X) H) := by
  rfl

/-- All-degree antiderivation rule (`main.tex` line 447):
`X ⌋ (F ∧ H) = (X ⌋ F) ∧ H + (-1)^p F ∧ (X ⌋ H)` for `p + q = m + 1`. -/
theorem interior_wedgeLeft_all {p q m : ℕ} (hpq : p + q = m + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ p)
    (H : TwistedForm I M ℝ q) :
    (TwistedForm.cast hpq (TwistedForm.wedgeLeft F H)).interior X =
      interiorWedgeLeft hpq X F H + (-1 : ℝ) ^ p • wedgeInteriorRight hpq X F H := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      have hqm : q' = m := by omega
      subst hqm
      simp only [interiorWedgeLeft_zero, zero_add, pow_zero, one_smul, wedgeInteriorRight_succ]
      exact TwistedForm.interior_wedgeLeft_zero_left X F H
  | succ p' =>
    cases q with
    | zero =>
      have hpm : p' = m := by omega
      subst hpm
      simp only [wedgeInteriorRight_zero, smul_zero, add_zero, interiorWedgeLeft_succ,
        TwistedForm.cast_rfl]
      exact TwistedForm.interior_wedgeLeft_zero_right X F H
    | succ q' =>
      simp only [interiorWedgeLeft_succ, wedgeInteriorRight_succ]
      rw [TwistedForm.interior_cast hpq, TwistedForm.interior_wedgeLeft_apply, map_add,
        TwistedForm.cast_cast, map_smul]

theorem oneForm_wedge_wedgeInteriorRight {p q m : ℕ} (hpq : p + q = m + 1)
    (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q) :
    TwistedForm.cast (Nat.add_comm 1 m) (TwistedForm.wedgeLeft θ (wedgeInteriorRight hpq X F H)) =
      (-1 : ℝ) ^ p •
        TwistedForm.cast hpq (TwistedForm.wedgeLeft F (wedgeInteriorTwisted θ X H)) := by
  cases q with
  | zero => simp
  | succ q' =>
    rw [wedgeInteriorRight_succ, wedgeInteriorTwisted_succ, wedgeLeft_cast_right,
      wedgeLeft_cast_right, TwistedForm.cast_cast]
    have hw1 := congrArg (TwistedForm.cast (show (1 + p) + q' = m + 1 by omega))
      (TwistedForm.wedgeLeft_wedge θ F (H.interior X))
    rw [TwistedForm.cast_cast] at hw1
    rw [← hw1, wedge_comm_castUntwisted θ F, LinearMap.map_smul, LinearMap.smul_apply,
      LinearEquiv.map_smul, wedgeLeft_cast_left, TwistedForm.wedgeLeft_wedge,
      TwistedForm.cast_cast, TwistedForm.cast_cast, TwistedForm.cast_cast, mul_comm 1 p, mul_one]

theorem oneForm_wedge_interiorWedgeLeft {p q m : ℕ} (hpq : p + q = m + 1)
    (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q) :
    TwistedForm.cast (Nat.add_comm 1 m) (TwistedForm.wedgeLeft θ (interiorWedgeLeft hpq X F H)) =
      TwistedForm.cast hpq (TwistedForm.wedgeLeft (wedgeInteriorUntwisted θ X F) H) := by
  cases p with
  | zero => simp
  | succ p' =>
    rw [interiorWedgeLeft_succ, wedgeInteriorUntwisted_succ, wedgeLeft_cast_right,
      wedgeLeft_cast_left, TwistedForm.wedgeLeft_wedge, TwistedForm.cast_cast,
      TwistedForm.cast_cast, TwistedForm.cast_cast]

/-- All-degree double-contraction product `(X ⌋ F) ∧ (Y ⌋ H)` for `p + q = k + 2` (vanishing when
`p = 0` or `q = 0`). -/
def interiorWedgeInterior :
    ∀ {p q k : ℕ}, p + q = k + 2 →
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →
      SmoothForm I M ℝ p → TwistedForm I M ℝ q → TwistedForm I M ℝ k
  | 0, _, _, _, _, _, _, _ => 0
  | _ + 1, 0, _, _, _, _, _, _ => 0
  | p' + 1, q' + 1, k, hpq, X, Y, F, H =>
    TwistedForm.cast (show p' + q' = k by omega)
      (TwistedForm.wedgeLeft (F.interior X) (H.interior Y))

@[simp]
theorem interiorWedgeInterior_zero_left {q k : ℕ} (hpq : 0 + q = k + 2)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ 0)
    (H : TwistedForm I M ℝ q) :
    interiorWedgeInterior hpq X Y F H = 0 := by
  rfl

@[simp]
theorem interiorWedgeInterior_zero_right {p' k : ℕ} (hpq : (p' + 1) + 0 = k + 2)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ (p' + 1))
    (H : TwistedForm I M ℝ 0) :
    interiorWedgeInterior hpq X Y F H = 0 := by
  rfl

@[simp]
theorem interiorWedgeInterior_succ {p' q' k : ℕ} (hpq : (p' + 1) + (q' + 1) = k + 2)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (F : SmoothForm I M ℝ (p' + 1))
    (H : TwistedForm I M ℝ (q' + 1)) :
    interiorWedgeInterior hpq X Y F H =
      TwistedForm.cast (show p' + q' = k by omega)
        (TwistedForm.wedgeLeft (F.interior X) (H.interior Y)) := by
  rfl

end MixedContractionHelpers

/-! ### Section 3.1: Generalized Maxwell-Type Lagrangian, Field Equations, and Hilbert Current -/

section MaxwellLagrangian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Maxwell-type Lagrangian `n`-form (`main.tex` `\label{3.1--2}`).**
`L = -(1 / 2) F ∧ H` for an untwisted `p`-form `F` and twisted `q`-form `H` (`p + q = n`). -/
def maxwellLagrangianForm {p q n : ℕ} (hpq : p + q = n) (F : SmoothForm I M ℝ p)
    (H : TwistedForm I M ℝ q) : TwistedForm I M ℝ n :=
  -(2⁻¹ : ℝ) • TwistedForm.cast hpq (TwistedForm.wedgeLeft F H)

theorem maxwellLagrangianForm_def {p q n : ℕ} (hpq : p + q = n) (F : SmoothForm I M ℝ p)
    (H : TwistedForm I M ℝ q) :
    maxwellLagrangianForm hpq F H =
      -(2⁻¹ : ℝ) • TwistedForm.cast hpq (TwistedForm.wedgeLeft F H) := by
  rfl

/-- **Maxwell-type action functional (`main.tex` `\label{3.1--2}`).**
`S = ∫_M L = -(1 / 2) ∫_M F ∧ ⋄F`. -/
def maxwellAction {n p q : ℕ} (D : HodgeTypeMap I M n p q) (F : SmoothForm I M ℝ p) : ℝ :=
  TwistedForm.integral D.dim_eq (maxwellLagrangianForm D.deg_sum F (D F))

/-- Local Maxwell action variation `∫_M (L(d(A₀ + s • δA)) - L(dA₀))`, well-defined for compactly
supported perturbations `δA` even when the background potential `A₀` has non-compact support. -/
def maxwellActionDiff {n p' q : ℕ} (D : HodgeTypeMap I M n (p' + 1) q)
    (A₀ δA : SmoothForm I M ℝ p') (s : ℝ) : ℝ :=
  TwistedForm.integral D.dim_eq
    (maxwellLagrangianForm D.deg_sum (mextDerivₗ I p' (A₀ + s • δA))
        (D (mextDerivₗ I p' (A₀ + s • δA))) -
      maxwellLagrangianForm D.deg_sum (mextDerivₗ I p' A₀) (D (mextDerivₗ I p' A₀)))

/-- Source-coupled local Maxwell action difference for potential perturbations `A₀ + s • δA` against
a non-dynamical source `(q + 1)`-form `J` (`main.tex` `\label{sum-eqs}`). -/
def sourcedMaxwellActionDiff {n p' q : ℕ} (D : HodgeTypeMap I M n (p' + 1) q)
    (hpq' : p' + (q + 1) = n) (J : TwistedForm I M ℝ (q + 1))
    (A₀ δA : SmoothForm I M ℝ p') (s : ℝ) : ℝ :=
  TwistedForm.integral D.dim_eq
    ((maxwellLagrangianForm D.deg_sum (mextDerivₗ I p' (A₀ + s • δA))
          (D (mextDerivₗ I p' (A₀ + s • δA))) -
        (-1 : ℝ) ^ p' • TwistedForm.cast hpq' (TwistedForm.wedgeLeft (A₀ + s • δA) J)) -
      (maxwellLagrangianForm D.deg_sum (mextDerivₗ I p' A₀) (D (mextDerivₗ I p' A₀)) -
        (-1 : ℝ) ^ p' • TwistedForm.cast hpq' (TwistedForm.wedgeLeft A₀ J)))

/-- **Hilbert's energy-momentum current (`main.tex` `\label{3.1--9}`).**
For an untwisted `p`-form `F` and twisted `q`-form `H` with `p + q = m + 1` (`n = m + 1`),
`Σ_α = (1 / 2) ((-1)^p F ∧ (e_α ⌋ H) - (e_α ⌋ F) ∧ H)`. -/
def hilbertCurrent {n : ℕ} (C : SmoothCoframe I M n) {p q m : ℕ} (hpq : p + q = m + 1)
    (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q) (α : Fin n) : TwistedForm I M ℝ m :=
  (2⁻¹ : ℝ) •
    ((-1 : ℝ) ^ p • wedgeInteriorRight hpq (C.frame α) F H -
      interiorWedgeLeft hpq (C.frame α) F H)

theorem hilbertCurrent_def {n : ℕ} (C : SmoothCoframe I M n) {p q m : ℕ} (hpq : p + q = m + 1)
    (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q) (α : Fin n) :
    hilbertCurrent C hpq F H α =
      (2⁻¹ : ℝ) •
        ((-1 : ℝ) ^ p • wedgeInteriorRight hpq (C.frame α) F H -
          interiorWedgeLeft hpq (C.frame α) F H) := by
  rfl

/-- **First interior-product representation of Hilbert's current (`main.tex` `\label{3.1--10}`).**
`Σ_α = e_α ⌋ L + (-1)^p F ∧ (e_α ⌋ H)`. -/
theorem hilbertCurrent_eq_interior_lagrangian_add {n : ℕ} (C : SmoothCoframe I M n)
    {p q m : ℕ} (hpq : p + q = m + 1) (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q)
    (α : Fin n) :
    hilbertCurrent C hpq F H α =
      (maxwellLagrangianForm hpq F H).interior (C.frame α) +
        (-1 : ℝ) ^ p • wedgeInteriorRight hpq (C.frame α) F H := by
  unfold hilbertCurrent maxwellLagrangianForm
  rw [neg_smul, TwistedForm.interior_neg, TwistedForm.interior_smul,
    interior_wedgeLeft_all hpq (C.frame α) F H]
  module

/-- **Second interior-product representation of Hilbert's current (`main.tex` `\label{3.1--10x}`).**
`Σ_α = - e_α ⌋ L - (e_α ⌋ F) ∧ H`. -/
theorem hilbertCurrent_eq_neg_interior_lagrangian_sub {n : ℕ} (C : SmoothCoframe I M n)
    {p q m : ℕ} (hpq : p + q = m + 1) (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q)
    (α : Fin n) :
    hilbertCurrent C hpq F H α =
      -(maxwellLagrangianForm hpq F H).interior (C.frame α) -
        interiorWedgeLeft hpq (C.frame α) F H := by
  unfold hilbertCurrent maxwellLagrangianForm
  rw [neg_smul, TwistedForm.interior_neg, neg_neg, TwistedForm.interior_smul,
    interior_wedgeLeft_all hpq (C.frame α) F H]
  module

/-- **Top-form specialization (`main.tex` line 460): `Σ_α = e_α ⌋ L` when `p = n` (`q = 0`).** -/
theorem hilbertCurrent_top_source {n m : ℕ} (C : SmoothCoframe I M n)
    (hpq : (m + 1) + 0 = m + 1) (F : SmoothForm I M ℝ (m + 1)) (H : TwistedForm I M ℝ 0)
    (α : Fin n) :
    hilbertCurrent C hpq F H α = (maxwellLagrangianForm hpq F H).interior (C.frame α) := by
  rw [hilbertCurrent_eq_interior_lagrangian_add, wedgeInteriorRight_zero, smul_zero, add_zero]

/-- **Scalar specialization (`main.tex` line 460): `Σ_α = - e_α ⌋ L` when `p = 0` (`q = n`).** -/
theorem hilbertCurrent_zero_source {n m : ℕ} (C : SmoothCoframe I M n)
    (hpq : 0 + (m + 1) = m + 1) (F : SmoothForm I M ℝ 0) (H : TwistedForm I M ℝ (m + 1))
    (α : Fin n) :
    hilbertCurrent C hpq F H α = -(maxwellLagrangianForm hpq F H).interior (C.frame α) := by
  rw [hilbertCurrent_eq_neg_interior_lagrangian_sub, interiorWedgeLeft_zero, sub_zero]

/-- **Variation of the Maxwell-type Lagrangian `n`-form
(`main.tex` `\label{3.1--3}`–`\label{3.1--5}`).**
Under joint variations of the `p`-form field `F` and smooth coframe `C` on a Hausdorff manifold
`M` (`n = m + 1`),
`δL = - (δF ∧ ⋄F₀) - ∑_α δϑ^α ∧ Σ_α`. -/
theorem maxwellLagrangian_variation [T2Space M] {m p q : ℕ} (hpq : p + q = m + 1)
    {C : ℝ → SmoothCoframe I M (m + 1)} {δϑ : Fin (m + 1) → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (D : ℝ → HodgeTypeMap I M (m + 1) p q)
    (hD : IsNonDynamicalTwistedMap C δϑ (fun s ↦ (D s).toLinearMap))
    {F : ℝ → SmoothForm I M ℝ p} {δF : SmoothForm I M ℝ p} (hF : HasUntwistedVariation F δF) :
    HasTwistedVariation (fun s ↦ maxwellLagrangianForm hpq (F s) (D s (F s)))
      (-TwistedForm.cast hpq (TwistedForm.wedgeLeft δF (D 0 (F 0))) -
        ∑ α : Fin (m + 1),
          TwistedForm.cast (Nat.add_comm 1 m)
            (TwistedForm.wedgeLeft (δϑ α)
              (hilbertCurrent (C 0) hpq (F 0) (D 0 (F 0)) α))) := by
  have hDF := hasTwistedVariation_mapped hϑ hD hF
  have hw := (HasTwistedVariation.wedgeLeft hF hDF).cast hpq |>.smul_real (-(2⁻¹ : ℝ))
  refine Eq.subst (motive := HasTwistedVariation
    (fun s ↦ maxwellLagrangianForm hpq (F s) (D s (F s)))) ?_ hw
  have hself1 :
      TwistedForm.wedgeLeft (F 0) (D 0 δF) = TwistedForm.wedgeLeft δF (D 0 (F 0)) :=
    (D 0).wedge_selfAdjoint (F 0) δF
  have hself2 :
      TwistedForm.wedgeLeft (F 0)
          ((D 0).toLinearMap (∑ α : Fin (m + 1),
            wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (F 0))) =
        ∑ α : Fin (m + 1),
          TwistedForm.wedgeLeft
            (wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (F 0)) (D 0 (F 0)) := by
    rw [(D 0).coe_toLinearMap, (D 0).wedge_selfAdjoint, map_sum, LinearMap.sum_apply]
  have hterm3 :
      TwistedForm.cast hpq
          (TwistedForm.wedgeLeft (F 0)
            (∑ α : Fin (m + 1),
              wedgeInteriorTwisted (δϑ α) ((C 0).frame α) ((D 0).toLinearMap (F 0)))) =
        ∑ α : Fin (m + 1),
          (-1 : ℝ) ^ p •
            TwistedForm.cast (Nat.add_comm 1 m)
              (TwistedForm.wedgeLeft (δϑ α)
                (wedgeInteriorRight hpq ((C 0).frame α) (F 0) (D 0 (F 0)))) := by
    rw [(D 0).coe_toLinearMap, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [oneForm_wedge_wedgeInteriorRight hpq, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_smul]
  have hterm2 :
      TwistedForm.cast hpq
          (∑ α : Fin (m + 1),
            TwistedForm.wedgeLeft
              (wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (F 0)) (D 0 (F 0))) =
        ∑ α : Fin (m + 1),
          TwistedForm.cast (Nat.add_comm 1 m)
            (TwistedForm.wedgeLeft (δϑ α)
              (interiorWedgeLeft hpq ((C 0).frame α) (F 0) (D 0 (F 0)))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact (oneForm_wedge_interiorWedgeLeft hpq (δϑ α) ((C 0).frame α) (F 0) (D 0 (F 0))).symm
  simp only [(D 0).coe_toLinearMap] at hself2 ⊢
  rw [map_add, map_add, map_sub, hself1, hself2]
  rw [map_add, map_sub, hterm2, hterm3]
  have hcur_sum :
      (∑ α : Fin (m + 1),
          TwistedForm.cast (Nat.add_comm 1 m)
            (TwistedForm.wedgeLeft (δϑ α)
              (hilbertCurrent (C 0) hpq (F 0) (D 0 (F 0)) α))) =
        (2⁻¹ : ℝ) •
          ((∑ α : Fin (m + 1),
              (-1 : ℝ) ^ p •
                TwistedForm.cast (Nat.add_comm 1 m)
                  (TwistedForm.wedgeLeft (δϑ α)
                    (wedgeInteriorRight hpq ((C 0).frame α) (F 0) (D 0 (F 0))))) -
            ∑ α : Fin (m + 1),
              TwistedForm.cast (Nat.add_comm 1 m)
                (TwistedForm.wedgeLeft (δϑ α)
                  (interiorWedgeLeft hpq ((C 0).frame α) (F 0) (D 0 (F 0))))) := by
    unfold hilbertCurrent
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [LinearMap.map_smul, LinearEquiv.map_smul, map_sub]
  rw [hcur_sum]
  module

/-- Parity relation `- ∑_α δϑ^α ∧ Σ_α = (-1)^(m + 1) • ∑_α Σ_α ∧ δϑ^α` connecting `\label{3.1--5}`
and `\label{3.2--1}` (`(-1)^n = +1` when `n = m + 1` is even). -/
theorem coframe_variation_wedgeRight_hilbertCurrent {n m : ℕ}
    (δϑ : Fin n → SmoothForm I M ℝ 1) (cur : Fin n → TwistedForm I M ℝ m) :
    -(∑ α : Fin n, TwistedForm.cast (Nat.add_comm 1 m) (TwistedForm.wedgeLeft (δϑ α) (cur α))) =
      (-1 : ℝ) ^ (m + 1) • ∑ α : Fin n, TwistedForm.wedgeRight (cur α) (δϑ α) := by
  rw [← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [TwistedForm.wedgeLeft_comm (δϑ α) (cur α), LinearEquiv.map_smul, TwistedForm.cast_cast,
    TwistedForm.cast_rfl, one_mul, pow_succ, mul_neg, mul_one, neg_smul]

/-- Exact total-derivative decomposition (`main.tex` line 424):
`d(δA) ∧ H = d(δA ∧ H) - (-1)^(p - 1) δA ∧ dH`. -/
theorem maxwell_potential_leibniz {p' q m : ℕ} (hpq : (p' + 1) + q = m + 1)
    (δA : SmoothForm I M ℝ p') (H : TwistedForm I M ℝ q) :
    TwistedForm.cast hpq (TwistedForm.wedgeLeft (mextDerivₗ I p' δA) H) =
      TwistedForm.extDeriv m
          (TwistedForm.cast (show p' + q = m by omega) (TwistedForm.wedgeLeft δA H)) -
        (-1 : ℝ) ^ p' •
          TwistedForm.cast (show p' + (q + 1) = m + 1 by omega)
            (TwistedForm.wedgeLeft δA (TwistedForm.extDeriv q H)) := by
  have hd := congrArg (TwistedForm.cast (show p' + q + 1 = m + 1 by omega))
    (TwistedForm.extDeriv_wedgeLeft δA H)
  rw [← TwistedForm.extDeriv_cast (show p' + q = m by omega) (TwistedForm.wedgeLeft δA H),
    map_add, TwistedForm.cast_cast, map_smul] at hd
  rw [hd]
  abel

omit [FiniteDimensional ℝ E] in
private theorem isCompact_tsupport_smul_smoothForm {k : ℕ} {f : C^∞⟮I, M; ℝ⟯}
    (hf : _root_.HasCompactSupport f) (φ : SmoothForm I M ℝ k) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (f • φ).1) := by
  refine hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
  intro x hx
  by_contra hnx
  apply hx
  have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hnx
  change ((f • φ).1 x : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) = 0
  ext v
  simp [hf0]

private theorem hasDerivAt_maxwellActionDiff [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {m p' q : ℕ} (D₀ : HodgeTypeMap I M (m + 1) (p' + 1) q)
    (A₀ δA : SmoothForm I M ℝ p')
    (hδA : IsCompact (_root_.tsupport (α := E [⋀^Fin p']→L[ℝ] ℝ) δA.1)) :
    HasDerivAt (maxwellActionDiff D₀ A₀ δA)
      ((-1 : ℝ) ^ p' *
        TwistedForm.integral D₀.dim_eq
          (TwistedForm.cast (show p' + (q + 1) = m + 1 by have := D₀.deg_sum; omega)
            (TwistedForm.wedgeLeft δA (TwistedForm.extDeriv q (D₀ (mextDerivₗ I p' A₀)))))) 0 := by
  let F₀ := mextDerivₗ I p' A₀
  let H₀ := D₀ F₀
  let dδA := mextDerivₗ I p' δA
  have hdδA_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin (p' + 1)]→L[ℝ] ℝ) dδA.1) := by
    dsimp only [dδA]
    rw [mextDerivₗ_apply]
    exact hδA.of_isClosed_subset (isClosed_tsupport _) (RoughForm.tsupport_mextDeriv_subset δA.1)
  have hdiff_eq (s : ℝ) :
      maxwellActionDiff D₀ A₀ δA s =
        -s * TwistedForm.integral D₀.dim_eq
            (TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft dδA H₀)) -
          (2⁻¹ * s ^ 2) * TwistedForm.integral D₀.dim_eq
            (TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft dδA (D₀ dδA))) := by
    unfold maxwellActionDiff maxwellLagrangianForm
    have hlin : mextDerivₗ I p' (A₀ + s • δA) = F₀ + s • dδA := by
      rw [map_add, map_smul]
    rw [hlin, D₀.map_add, D₀.map_smul_real]
    have hexp :
        -(2⁻¹ : ℝ) • TwistedForm.cast D₀.deg_sum
            (TwistedForm.wedgeLeft (F₀ + s • dδA) (H₀ + s • D₀ dδA)) -
          -(2⁻¹ : ℝ) • TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft F₀ H₀) =
          (-s) • TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft dδA H₀) -
            (2⁻¹ * s ^ 2) •
              TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft dδA (D₀ dδA)) := by
      simp only [H₀, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        D₀.wedge_selfAdjoint F₀ dδA]
      module
    rw [hexp]
    have hc1 := (hasCompactSupport_cast D₀.deg_sum
      (TwistedForm.hasCompactSupport_wedgeLeft_of_left hdδA_comp H₀)).smul_real (-s)
    have hc2 := (hasCompactSupport_cast D₀.deg_sum
      (TwistedForm.hasCompactSupport_wedgeLeft_of_left hdδA_comp (D₀ dδA))).smul_real
      (2⁻¹ * s ^ 2)
    rw [TwistedForm.integral_sub D₀.dim_eq hc1 hc2, TwistedForm.integral_smul,
      TwistedForm.integral_smul, neg_mul]
  have hstokes :
      TwistedForm.integral D₀.dim_eq
          (TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft dδA H₀)) =
        -((-1 : ℝ) ^ p' *
          TwistedForm.integral D₀.dim_eq
            (TwistedForm.cast (show p' + (q + 1) = m + 1 by have := D₀.deg_sum; omega)
              (TwistedForm.wedgeLeft δA (TwistedForm.extDeriv q H₀)))) := by
    rw [maxwell_potential_leibniz D₀.deg_sum δA H₀]
    have hc_bd := hasCompactSupport_cast (show p' + q = m by have := D₀.deg_sum; omega)
      (TwistedForm.hasCompactSupport_wedgeLeft_of_left hδA H₀)
    have hc_ext : (TwistedForm.extDeriv m
        (TwistedForm.cast (show p' + q = m by have := D₀.deg_sum; omega)
          (TwistedForm.wedgeLeft δA H₀))).HasCompactSupport := by
      have hc_bd' := hc_bd
      rw [TwistedForm.hasCompactSupport_iff] at hc_bd'
      rw [TwistedForm.hasCompactSupport_iff, TwistedForm.toCoverForm_extDeriv, mextDerivₗ_apply]
      exact hc_bd'.of_isClosed_subset (isClosed_tsupport _)
        (RoughForm.tsupport_mextDeriv_subset _)
    have hc_el := (hasCompactSupport_cast
      (show p' + (q + 1) = m + 1 by have := D₀.deg_sum; omega)
      (TwistedForm.hasCompactSupport_wedgeLeft_of_left hδA
        (TwistedForm.extDeriv q H₀))).smul_real ((-1 : ℝ) ^ p')
    rw [TwistedForm.integral_sub D₀.dim_eq hc_ext hc_el,
      TwistedForm.integral_extDeriv_eq_zero D₀.dim_eq hc_bd, zero_sub,
      TwistedForm.integral_smul]
  let c₁ := (-1 : ℝ) ^ p' *
    TwistedForm.integral D₀.dim_eq
      (TwistedForm.cast (show p' + (q + 1) = m + 1 by have := D₀.deg_sum; omega)
        (TwistedForm.wedgeLeft δA (TwistedForm.extDeriv q H₀)))
  let c₂ := TwistedForm.integral D₀.dim_eq
    (TwistedForm.cast D₀.deg_sum (TwistedForm.wedgeLeft dδA (D₀ dδA)))
  have hfun_eq :
      maxwellActionDiff D₀ A₀ δA = fun s : ℝ ↦ -s * (-c₁) - (2⁻¹ * s ^ 2) * c₂ := by
    funext s
    rw [hdiff_eq s, hstokes]
  rw [hfun_eq]
  have hp1 : HasDerivAt (fun s : ℝ ↦ -s * (-c₁)) c₁ 0 := by
    have heq : (fun s : ℝ ↦ -s * (-c₁)) = fun s : ℝ ↦ s * c₁ := by funext s; ring
    rw [heq]
    exact ((hasDerivAt_id (0 : ℝ)).mul_const c₁).congr_deriv (one_mul c₁)
  have hp2 : HasDerivAt (fun s : ℝ ↦ (2⁻¹ * s ^ 2) * c₂) 0 0 := by
    have heq_sq : (fun s : ℝ ↦ (2⁻¹ * s ^ 2) * c₂) = fun s : ℝ ↦ (2⁻¹ * c₂) * (s * s) := by
      funext s; ring
    rw [heq_sq]
    exact (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul
      (2⁻¹ * c₂)).congr_deriv (by simp only [id_eq]; ring)
  exact (hp1.sub hp2).congr_deriv (sub_zero c₁)

private theorem eq_zero_of_forall_integral_wedgeLeft_compact [T2Space M] {m p' r : ℕ}
    (C₀ : SmoothCoframe I M (m + 1)) (hp'r : p' + r = m + 1) (ξ : TwistedForm I M ℝ r)
    (h : ∀ δA : SmoothForm I M ℝ p',
      IsCompact (_root_.tsupport (α := E [⋀^Fin p']→L[ℝ] ℝ) δA.1) →
      TwistedForm.integral C₀.dim_eq (TwistedForm.cast hp'r (TwistedForm.wedgeLeft δA ξ)) = 0) :
    ξ = 0 := by
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  refine C₀.eq_zero_of_forall_wedgeLeft_revBasisForm (show r + p' = m + 1 by omega) ξ fun μ ↦ ?_
  apply (TwistedForm.cast (I := I) (M := M) (F := ℝ) hp'r).injective
  rw [map_zero]
  refine TwistedForm.eq_zero_of_forall_integral_smul_eq_zero C₀.dim_eq _ fun f hf ↦ ?_
  have hsmul :
      f • TwistedForm.cast hp'r (TwistedForm.wedgeLeft (C₀.revBasisForm μ) ξ) =
        TwistedForm.cast hp'r (TwistedForm.wedgeLeft (f • C₀.revBasisForm μ) ξ) := by
    rw [TwistedForm.wedgeLeft_smul_contMDiffMap_left, TwistedForm.cast_smul_contMDiffMap]
  rw [hsmul]
  exact h (f • C₀.revBasisForm μ) (isCompact_tsupport_smul_smoothForm hf _)

/-- **Variational Euler–Lagrange Equivalence for Vacuum Maxwell Models
(`main.tex` `\label{3.1--8}`).**
On a boundaryless Hausdorff `σ`-compact manifold `M` of dimension `m + 1` equipped with a smooth
coframe `C₀` and Hodge-type map `D₀`, a potential `p'`-form `A₀` (`F₀ = dA₀`) satisfies
`d(⋄F₀) = 0` **if and only if** the local Maxwell action `maxwellActionDiff D₀ A₀ δA` is stationary
at `s = 0` for every compactly supported smooth `p'`-form perturbation `δA`. -/
theorem euler_lagrange_vacuum_iff [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {m p' q : ℕ} (C₀ : SmoothCoframe I M (m + 1)) (D₀ : HodgeTypeMap I M (m + 1) (p' + 1) q)
    (A₀ : SmoothForm I M ℝ p') :
    TwistedForm.extDeriv q (D₀ (mextDerivₗ I p' A₀)) = 0 ↔
      ∀ δA : SmoothForm I M ℝ p',
        IsCompact (_root_.tsupport (α := E [⋀^Fin p']→L[ℝ] ℝ) δA.1) →
        HasDerivAt (maxwellActionDiff D₀ A₀ δA) 0 0 := by
  constructor
  · intro hclosed δA hδA
    have hd := hasDerivAt_maxwellActionDiff D₀ A₀ δA hδA
    rwa [hclosed, LinearMap.map_zero, map_zero, TwistedForm.integral_zero, mul_zero] at hd
  · intro hstat
    refine eq_zero_of_forall_integral_wedgeLeft_compact C₀
      (show p' + (q + 1) = m + 1 by have := D₀.deg_sum; omega) _ fun δA hδA ↦ ?_
    have h0 := (hasDerivAt_maxwellActionDiff D₀ A₀ δA hδA).unique (hstat δA hδA)
    have hpow : (-1 : ℝ) ^ p' ≠ 0 := pow_ne_zero p' (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hpow

/-- **Variational Euler–Lagrange Equivalence for Source-Coupled Maxwell Models
(`main.tex` `\label{sum-eqs}`).**
A potential `p'`-form `A₀` (`F₀ = dA₀`, `H₀ = ⋄F₀`) satisfies `dH₀ = J` **if and only if**
`sourcedMaxwellActionDiff D₀ hpq' J A₀ δA` is stationary at `s = 0` for every compactly supported
smooth `p'`-form perturbation `δA`. -/
theorem euler_lagrange_sourced_iff [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {m p' q : ℕ} (C₀ : SmoothCoframe I M (m + 1)) (D₀ : HodgeTypeMap I M (m + 1) (p' + 1) q)
    (hpq' : p' + (q + 1) = m + 1) (J : TwistedForm I M ℝ (q + 1)) (A₀ : SmoothForm I M ℝ p') :
    TwistedForm.extDeriv q (D₀ (mextDerivₗ I p' A₀)) = J ↔
      ∀ δA : SmoothForm I M ℝ p',
        IsCompact (_root_.tsupport (α := E [⋀^Fin p']→L[ℝ] ℝ) δA.1) →
        HasDerivAt (sourcedMaxwellActionDiff D₀ hpq' J A₀ δA) 0 0 := by
  have hderiv :
      ∀ δA : SmoothForm I M ℝ p',
        IsCompact (_root_.tsupport (α := E [⋀^Fin p']→L[ℝ] ℝ) δA.1) →
        HasDerivAt (sourcedMaxwellActionDiff D₀ hpq' J A₀ δA)
          ((-1 : ℝ) ^ p' *
            TwistedForm.integral D₀.dim_eq
              (TwistedForm.cast hpq'
                (TwistedForm.wedgeLeft δA
                  (TwistedForm.extDeriv q (D₀ (mextDerivₗ I p' A₀)) - J)))) 0 := by
    intro δA hδA
    have hsplit (s : ℝ) :
        sourcedMaxwellActionDiff D₀ hpq' J A₀ δA s =
          maxwellActionDiff D₀ A₀ δA s -
            s * ((-1 : ℝ) ^ p' *
              TwistedForm.integral D₀.dim_eq
                (TwistedForm.cast hpq' (TwistedForm.wedgeLeft δA J))) := by
      unfold sourcedMaxwellActionDiff maxwellActionDiff
      set ΔL := maxwellLagrangianForm D₀.deg_sum (mextDerivₗ I p' (A₀ + s • δA))
          (D₀ (mextDerivₗ I p' (A₀ + s • δA))) -
        maxwellLagrangianForm D₀.deg_sum (mextDerivₗ I p' A₀) (D₀ (mextDerivₗ I p' A₀))
      have hdδA_comp :
          IsCompact (_root_.tsupport (α := E [⋀^Fin (p' + 1)]→L[ℝ] ℝ)
            (mextDerivₗ I p' δA).1) := by
        rw [mextDerivₗ_apply]
        exact hδA.of_isClosed_subset (isClosed_tsupport _)
          (RoughForm.tsupport_mextDeriv_subset δA.1)
      have hΔL_eq :
          ΔL =
            (-s) • TwistedForm.cast D₀.deg_sum
                (TwistedForm.wedgeLeft (mextDerivₗ I p' δA) (D₀ (mextDerivₗ I p' A₀))) -
              (2⁻¹ * s ^ 2) • TwistedForm.cast D₀.deg_sum
                (TwistedForm.wedgeLeft (mextDerivₗ I p' δA) (D₀ (mextDerivₗ I p' δA))) := by
        simp only [ΔL, maxwellLagrangianForm]
        have hlin : mextDerivₗ I p' (A₀ + s • δA) =
            mextDerivₗ I p' A₀ + s • mextDerivₗ I p' δA := by
          rw [map_add, map_smul]
        rw [hlin, D₀.map_add, D₀.map_smul_real]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          D₀.wedge_selfAdjoint (mextDerivₗ I p' A₀) (mextDerivₗ I p' δA)]
        module
      have hc_ΔL : ΔL.HasCompactSupport := by
        rw [hΔL_eq]
        exact ((hasCompactSupport_cast D₀.deg_sum
          (TwistedForm.hasCompactSupport_wedgeLeft_of_left hdδA_comp _)).smul_real (-s)).sub
          ((hasCompactSupport_cast D₀.deg_sum
            (TwistedForm.hasCompactSupport_wedgeLeft_of_left hdδA_comp _)).smul_real
            (2⁻¹ * s ^ 2))
      have hsrc :
          ((maxwellLagrangianForm D₀.deg_sum (mextDerivₗ I p' (A₀ + s • δA))
                (D₀ (mextDerivₗ I p' (A₀ + s • δA))) -
              (-1 : ℝ) ^ p' • TwistedForm.cast hpq' (TwistedForm.wedgeLeft (A₀ + s • δA) J)) -
            (maxwellLagrangianForm D₀.deg_sum (mextDerivₗ I p' A₀) (D₀ (mextDerivₗ I p' A₀)) -
              (-1 : ℝ) ^ p' • TwistedForm.cast hpq' (TwistedForm.wedgeLeft A₀ J))) =
            ΔL - (s * (-1 : ℝ) ^ p') • TwistedForm.cast hpq' (TwistedForm.wedgeLeft δA J) := by
        simp only [ΔL, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
          smul_smul]
        module
      have hc_J := (hasCompactSupport_cast hpq'
        (TwistedForm.hasCompactSupport_wedgeLeft_of_left hδA J)).smul_real (s * (-1 : ℝ) ^ p')
      rw [hsrc, TwistedForm.integral_sub D₀.dim_eq hc_ΔL hc_J, TwistedForm.integral_smul]
      ring
    rw [funext hsplit]
    have hd1 := hasDerivAt_maxwellActionDiff D₀ A₀ δA hδA
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ s * ((-1 : ℝ) ^ p' *
          TwistedForm.integral D₀.dim_eq (TwistedForm.cast hpq' (TwistedForm.wedgeLeft δA J))))
        ((-1 : ℝ) ^ p' *
          TwistedForm.integral D₀.dim_eq (TwistedForm.cast hpq' (TwistedForm.wedgeLeft δA J)))
        0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
    refine (hd1.sub hd2).congr_deriv ?_
    have hc1 := hasCompactSupport_cast hpq'
      (TwistedForm.hasCompactSupport_wedgeLeft_of_left hδA
        (TwistedForm.extDeriv q (D₀ (mextDerivₗ I p' A₀))))
    have hc2 := hasCompactSupport_cast hpq'
      (TwistedForm.hasCompactSupport_wedgeLeft_of_left hδA J)
    rw [map_sub, _root_.map_sub, TwistedForm.integral_sub D₀.dim_eq hc1 hc2, mul_sub]
  constructor
  · intro heq δA hδA
    have hd := hderiv δA hδA
    rwa [heq, sub_self, LinearMap.map_zero, map_zero, TwistedForm.integral_zero, mul_zero] at hd
  · intro hstat
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_integral_wedgeLeft_compact C₀ hpq' _ fun δA hδA ↦ ?_
    have h0 := (hderiv δA hδA).unique (hstat δA hδA)
    have hpow : (-1 : ℝ) ^ p' ≠ 0 := pow_ne_zero p' (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hpow

end MaxwellLagrangian

/-! ### Section 3.2: Mixed Energy-Momentum Tensor and Hilbert Tensor Comparison -/

section EnergyMomentumTensor

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Mixed energy-momentum tensor `Θ_α^β` (`main.tex` `\label{3.2--3}`).**
Extracted from a twisted `(n - 1)`-form current `Σ_α` (`1 + m = n`) and volume element `vol` via
`ϑ^β ∧ Σ_α = Θ_α^β vol`. -/
def energyMomentumMixedTensor (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) {m : ℕ} (h1m : 1 + m = n) (cur : Fin n → TwistedForm I M ℝ m)
    (α β : Fin n) : C^∞⟮I, M; ℝ⟯ :=
  C.topFormRatio vol hvol (TwistedForm.cast h1m (TwistedForm.wedgeLeft (C.coframe β) (cur α)))

/-- **`ϑ^β ∧ Σ_α = Θ_α^β • vol` (`main.tex` `\label{3.2--3x}`).** -/
theorem coframe_wedge_current_eq_mixedTensor (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) {m : ℕ} (h1m : 1 + m = n) (cur : Fin n → TwistedForm I M ℝ m)
    (α β : Fin n) :
    TwistedForm.cast h1m (TwistedForm.wedgeLeft (C.coframe β) (cur α)) =
      energyMomentumMixedTensor C vol hvol h1m cur α β • vol := by
  exact (C.topFormRatio_smul_vol vol hvol _).symm

/-- **`Σ_α = ∑_β Θ_α^β • (e_β ⌋ vol)` (`main.tex` `\label{3.2--3}`).** -/
theorem current_eq_sum_mixedTensor_interior_vol (C : SmoothCoframe I M n)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) {m : ℕ} (h1m : 1 + m = n)
    (cur : Fin n → TwistedForm I M ℝ m) (α : Fin n) :
    cur α =
      ∑ β : Fin n,
        energyMomentumMixedTensor C vol hvol h1m cur α β •
          (TwistedForm.cast (show n = m + 1 by omega) vol).interior (C.frame β) := by
  have hm1 : m + 1 = n := by omega
  conv_lhs => rw [C.volumeContractionExpansion hm1 vol hvol (cur α)]
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun idx ↦ ?_
  have hrev : C.revBasisForm idx = C.coframe (idx 0) := by
    rw [SmoothCoframe.revBasisForm_succ, SmoothCoframe.revBasisForm_zero]
    have hw := wedge_ofFunction_left (I := I) (M := M) (1 : C^∞⟮I, M; ℝ⟯) (C.coframe (idx 0))
    rwa [one_smul, castUntwisted_rfl] at hw
  have hdual : C.volumeDualComponent hm1 vol hvol (cur α) idx =
      energyMomentumMixedTensor C vol hvol h1m cur α (Equiv.funUnique (Fin 1) (Fin n) idx) := by
    unfold energyMomentumMixedTensor
    rw [← C.eq_topFormRatio_iff vol hvol, C.volumeDualComponent_smul_vol, hrev]
    rfl
  rw [hdual]
  congr 1
  rw [SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
    TwistedForm.cast_cast]
  rfl

/-- **Comparison between Hilbert's metric energy-momentum tensor `T^{ij}` and the coframe
energy-momentum current `Σ_α` (`main.tex` `\label{3.2-5}`).**
Suppose `T^{ij}` is symmetric (`T i j = T j i`), `η` and `ηInv` are mutually inverse symmetric
matrices (`g_{ij} = η_{αβ} ϑ^α_i ϑ^β_j`), `T^{αβ} = ∑_{i, j} T^{ij} ϑ^α_i ϑ^β_j`,
and the metric variation `\label{3.2-4}` agrees with the coframe variation `\label{3.2--1}` along
all `η`-symmetric coframe variations `ε^a_ρ = ∑_σ η^{aσ} s_{σρ}` (`s_{σρ} = s_{ρσ}`). Then
`T^{αβ} • vol = (1 / 2) ∑_γ Σ_γ ∧ (η^{αγ} ϑ^β + η^{βγ} ϑ^α)`. -/
theorem hilbert_tensor_eq_current_symmetrization (C : SmoothCoframe I M n)
    (vol : TwistedForm I M ℝ n) {m : ℕ} (hm1 : m + 1 = n)
    (η ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : η.IsSymm) (hηInv : ηInv.IsSymm)
    (hinv : η * ηInv = 1)
    (ϑComp : Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (T : Fin n → Fin n → C^∞⟮I, M; ℝ⟯) (hTsym : ∀ i j : Fin n, T i j = T j i)
    (cur : Fin n → TwistedForm I M ℝ m)
    (hvar_eq : ∀ s : Fin n → Fin n → C^∞⟮I, M; ℝ⟯,
      (∀ σ ρ : Fin n, s σ ρ = s ρ σ) →
      (2⁻¹ : ℝ) •
          (∑ i : Fin n, ∑ j : Fin n,
            T i j *
              ∑ a : Fin n, ∑ b : Fin n,
                η a b •
                  ((∑ ρ : Fin n, (∑ σ : Fin n, ηInv a σ • s σ ρ) * ϑComp ρ i) * ϑComp b j +
                    ϑComp a i * (∑ ρ : Fin n, (∑ σ : Fin n, ηInv b σ • s σ ρ) * ϑComp ρ j))) •
          vol =
        ∑ γ : Fin n,
          TwistedForm.cast hm1
            (TwistedForm.wedgeRight (cur γ)
              (∑ ρ : Fin n, (∑ σ : Fin n, ηInv γ σ • s σ ρ) • C.coframe ρ)))
    (α β : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, T i j * ϑComp α i * ϑComp β j) • vol =
      (2⁻¹ : ℝ) •
        ∑ γ : Fin n,
          TwistedForm.cast hm1
            (TwistedForm.wedgeRight (cur γ)
              (ηInv α γ • C.coframe β + ηInv β γ • C.coframe α)) := by
  let s : Fin n → Fin n → C^∞⟮I, M; ℝ⟯ := fun σ ρ ↦
    kroneckerFun σ α * kroneckerFun ρ β + kroneckerFun σ β * kroneckerFun ρ α
  have hs_sym (σ ρ : Fin n) : s σ ρ = s ρ σ := by
    simp only [s, mul_comm (kroneckerFun σ α), mul_comm (kroneckerFun σ β), add_comm]
  have heval := hvar_eq s hs_sym
  have hsum_η (b σ : Fin n) : (∑ a : Fin n, η a b * ηInv a σ) = if b = σ then 1 else 0 := by
    have hm := congrArg (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P b σ) hinv
    simp only [Matrix.mul_apply, Matrix.one_apply] at hm
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hm
    rw [hη.apply a b]
  have hlhs :
      (2⁻¹ : ℝ) •
          (∑ i : Fin n, ∑ j : Fin n,
            T i j *
              ∑ a : Fin n, ∑ b : Fin n,
                η a b •
                  ((∑ ρ : Fin n, (∑ σ : Fin n, ηInv a σ • s σ ρ) * ϑComp ρ i) * ϑComp b j +
                    ϑComp a i * (∑ ρ : Fin n, (∑ σ : Fin n, ηInv b σ • s σ ρ) * ϑComp ρ j))) =
        (2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, T i j * ϑComp α i * ϑComp β j := by
    ext x
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_sum, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_add, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.add_apply,
      smul_eq_mul, s, kroneckerFun_apply]
    have hinner_s (a ρ : Fin n) :
        (∑ σ : Fin n,
          ηInv a σ *
            ((if σ = α then (1 : ℝ) else 0) * (if ρ = β then 1 else 0) +
              (if σ = β then 1 else 0) * (if ρ = α then 1 else 0))) =
          ηInv a α * (if ρ = β then 1 else 0) + ηInv a β * (if ρ = α then 1 else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single α]
        · simp
        · intro σ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single β]
        · simp
        · intro σ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner_s]
    have hinner_ρ (a i : Fin n) :
        (∑ ρ : Fin n,
          (ηInv a α * (if ρ = β then (1 : ℝ) else 0) +
              ηInv a β * (if ρ = α then 1 else 0)) *
            ϑComp ρ i x) =
          ηInv a α * ϑComp β i x + ηInv a β * ϑComp α i x := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single β]
        · simp
        · intro ρ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single α]
        · simp
        · intro ρ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner_ρ]
    have hab (i j : Fin n) :
        (∑ a : Fin n, ∑ b : Fin n,
          η a b *
            ((ηInv a α * ϑComp β i x + ηInv a β * ϑComp α i x) * ϑComp b j x +
              ϑComp a i x * (ηInv b α * ϑComp β j x + ηInv b β * ϑComp α j x))) =
          2 * (ϑComp β i x * ϑComp α j x + ϑComp α i x * ϑComp β j x) := by
      have hpart1 :
          (∑ a : Fin n, ∑ b : Fin n,
              η a b * ((ηInv a α * ϑComp β i x + ηInv a β * ϑComp α i x) * ϑComp b j x)) =
            ϑComp β i x * ϑComp α j x + ϑComp α i x * ϑComp β j x := by
        rw [Finset.sum_comm]
        have hb (b : Fin n) :
            (∑ a : Fin n,
                η a b * ((ηInv a α * ϑComp β i x + ηInv a β * ϑComp α i x) * ϑComp b j x)) =
              ((if b = α then (1 : ℝ) else 0) * ϑComp β i x +
                  (if b = β then 1 else 0) * ϑComp α i x) * ϑComp b j x := by
          rw [← hsum_η b α, ← hsum_η b β, add_mul, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        simp_rw [hb, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single α]
          · simp
          · intro b _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single β]
          · simp
          · intro b _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hpart2 :
          (∑ a : Fin n, ∑ b : Fin n,
              η a b * (ϑComp a i x * (ηInv b α * ϑComp β j x + ηInv b β * ϑComp α j x))) =
            ϑComp α i x * ϑComp β j x + ϑComp β i x * ϑComp α j x := by
        have ha (a : Fin n) :
            (∑ b : Fin n,
                η a b * (ϑComp a i x * (ηInv b α * ϑComp β j x + ηInv b β * ϑComp α j x))) =
              ϑComp a i x *
                ((if a = α then (1 : ℝ) else 0) * ϑComp β j x +
                  (if a = β then 1 else 0) * ϑComp α j x) := by
          have hs_a (σ : Fin n) : (∑ b : Fin n, η a b * ηInv b σ) = if a = σ then 1 else 0 := by
            rw [← hsum_η a σ]
            refine Finset.sum_congr rfl fun b _ ↦ by rw [hη.apply a b]
          rw [← hs_a α, ← hs_a β, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [ha, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single α]
          · simp
          · intro a _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single β]
          · simp
          · intro a _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsplit_ab :
          (∑ a : Fin n, ∑ b : Fin n,
              η a b *
                ((ηInv a α * ϑComp β i x + ηInv a β * ϑComp α i x) * ϑComp b j x +
                  ϑComp a i x * (ηInv b α * ϑComp β j x + ηInv b β * ϑComp α j x))) =
            (∑ a : Fin n, ∑ b : Fin n,
                η a b * ((ηInv a α * ϑComp β i x + ηInv a β * ϑComp α i x) * ϑComp b j x)) +
              ∑ a : Fin n, ∑ b : Fin n,
                η a b * (ϑComp a i x * (ηInv b α * ϑComp β j x + ηInv b β * ϑComp α j x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ mul_add _ _ _
      rw [hsplit_ab, hpart1, hpart2]
      ring
    simp_rw [hab]
    have hsym_sum :
        (∑ i : Fin n, ∑ j : Fin n, T i j x * (ϑComp β i x * ϑComp α j x)) =
          ∑ i : Fin n, ∑ j : Fin n, T i j x * (ϑComp α i x * ϑComp β j x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) (hTsym j i)
      rw [hij]
      ring
    have hpull2 :
        (∑ i : Fin n, ∑ j : Fin n,
            T i j x * (2 * (ϑComp β i x * ϑComp α j x + ϑComp α i x * ϑComp β j x))) =
          2 * ((∑ i : Fin n, ∑ j : Fin n, T i j x * (ϑComp β i x * ϑComp α j x)) +
            ∑ i : Fin n, ∑ j : Fin n, T i j x * (ϑComp α i x * ϑComp β j x)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull2, hsym_sum]
    simp_rw [← mul_assoc]
    ring
  have hrhs :
      (∑ γ : Fin n,
          TwistedForm.cast hm1
            (TwistedForm.wedgeRight (cur γ)
              (∑ ρ : Fin n, (∑ σ : Fin n, ηInv γ σ • s σ ρ) • C.coframe ρ))) =
        ∑ γ : Fin n,
          TwistedForm.cast hm1
            (TwistedForm.wedgeRight (cur γ)
              (ηInv α γ • C.coframe β + ηInv β γ • C.coframe α)) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    congr 2
    have hform_eq :
        (∑ ρ : Fin n, (∑ σ : Fin n, ηInv γ σ • s σ ρ) • C.coframe ρ) =
          ηInv α γ • C.coframe β + ηInv β γ • C.coframe α := by
      simp only [s, smul_add, Finset.sum_add_distrib, add_smul]
      congr 1
      · rw [Finset.sum_eq_single β]
        · simp only [kroneckerFun_self, mul_one]
          rw [Finset.sum_eq_single α]
          · simp only [kroneckerFun_self, smul_assoc, one_smul, hηInv.apply γ α]
          · intro σ _ hne; simp [kroneckerFun_of_ne hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ρ _ hne; simp [kroneckerFun_of_ne hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single α]
        · simp only [kroneckerFun_self, mul_one]
          rw [Finset.sum_eq_single β]
          · simp only [kroneckerFun_self, smul_assoc, one_smul, hηInv.apply γ β]
          · intro σ _ hne; simp [kroneckerFun_of_ne hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ρ _ hne; simp [kroneckerFun_of_ne hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hform_eq]
  rw [← smul_assoc, hlhs, smul_assoc, hrhs] at heval
  have hdiv := congrArg ((2⁻¹ : ℝ) • ·) heval
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hdiv

end EnergyMomentumTensor

/-! ### Section 3.3: Trace of Hilbert's Energy-Momentum Current -/

section TraceCurrent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Trace top-form identity (`main.tex` `\label{3.3--1}`).**
`∑_α ϑ^α ∧ Σ_α = (∑_α Θ_α^α) • vol`. -/
theorem sum_coframe_wedge_current_eq_trace {n m : ℕ} (C : SmoothCoframe I M n)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) (h1m : 1 + m = n)
    (cur : Fin n → TwistedForm I M ℝ m) :
    (∑ α : Fin n, TwistedForm.cast h1m (TwistedForm.wedgeLeft (C.coframe α) (cur α))) =
      (∑ α : Fin n, energyMomentumMixedTensor C vol hvol h1m cur α α) • vol := by
  simp_rw [coframe_wedge_current_eq_mixedTensor C vol hvol h1m cur, Finset.sum_smul]

/-- **Trace identity for Maxwell-type Lagrangians (`main.tex` `\label{3.3--2}`).**
For any `p`-form field strength `F` and dual `q`-form `H` (`p + q = m + 1`, `n = m + 1`),
`∑_α ϑ^α ∧ Σ_α = (2p - n) • L`. -/
theorem sum_coframe_wedge_hilbertCurrent {m p q : ℕ} (C : SmoothCoframe I M (m + 1))
    (hpq : p + q = m + 1) (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q) :
    (∑ α : Fin (m + 1),
        TwistedForm.cast (Nat.add_comm 1 m)
          (TwistedForm.wedgeLeft (C.coframe α) (hilbertCurrent C hpq F H α))) =
      (2 * (p : ℝ) - ((m + 1 : ℕ) : ℝ)) • maxwellLagrangianForm hpq F H := by
  have hterm (α : Fin (m + 1)) :
      TwistedForm.cast (Nat.add_comm 1 m)
          (TwistedForm.wedgeLeft (C.coframe α) (hilbertCurrent C hpq F H α)) =
        (2⁻¹ : ℝ) •
          (TwistedForm.cast hpq
              (TwistedForm.wedgeLeft F (wedgeInteriorTwisted (C.coframe α) (C.frame α) H)) -
            TwistedForm.cast hpq
              (TwistedForm.wedgeLeft
                (wedgeInteriorUntwisted (C.coframe α) (C.frame α) F) H)) := by
    unfold hilbertCurrent
    rw [LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.map_sub, map_sub,
      LinearMap.map_smul, LinearEquiv.map_smul, oneForm_wedge_wedgeInteriorRight hpq,
      oneForm_wedge_interiorWedgeLeft hpq, smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul]
  have hsum_left :
      (∑ α : Fin (m + 1),
          TwistedForm.wedgeLeft (wedgeInteriorUntwisted (C.coframe α) (C.frame α) F) H) =
        TwistedForm.wedgeLeft
          (∑ α : Fin (m + 1), wedgeInteriorUntwisted (C.coframe α) (C.frame α) F) H := by
    rw [map_sum, LinearMap.sum_apply]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, ← map_sum, hsum_left,
    C.sum_coframe_wedge_interior_twisted H, C.sum_coframe_wedge_interior_untwisted F,
    LinearMap.map_smul, LinearMap.smul_apply, LinearEquiv.map_smul, ← sub_smul]
  unfold maxwellLagrangianForm
  rw [smul_smul, smul_smul]
  congr 1
  have hqp : (q : ℝ) = ((m + 1 : ℕ) : ℝ) - (p : ℝ) := by
    have hcast : (p : ℝ) + (q : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hpq
    linarith
  rw [hqp]
  ring

/-- **Tracelessness equivalence (`main.tex` lines 596–597).**
Whenever the Maxwell Lagrangian `maxwellLagrangianForm hpq F H` is non-zero (`p + q = m + 1`),
Hilbert's energy-momentum current is traceless (`∑_α ϑ^α ∧ Σ_α = 0`) **if and only if** the
manifold is even-dimensional and `F` is a middle-degree form (`Even (m + 1) ∧ p = (m + 1) / 2`). -/
theorem hilbertCurrent_traceless_iff {m p q : ℕ} (C : SmoothCoframe I M (m + 1))
    (hpq : p + q = m + 1) {F : SmoothForm I M ℝ p} {H : TwistedForm I M ℝ q}
    (hL : maxwellLagrangianForm hpq F H ≠ 0) :
    (∑ α : Fin (m + 1),
        TwistedForm.cast (Nat.add_comm 1 m)
          (TwistedForm.wedgeLeft (C.coframe α) (hilbertCurrent C hpq F H α))) = 0 ↔
      Even (m + 1) ∧ p = (m + 1) / 2 := by
  rw [sum_coframe_wedge_hilbertCurrent C hpq F H, smul_eq_zero, or_iff_left hL]
  constructor
  · intro h0
    have h2p : 2 * (p : ℝ) = ((m + 1 : ℕ) : ℝ) := by linarith
    have hnat : 2 * p = m + 1 := by exact_mod_cast h2p
    exact ⟨⟨p, by omega⟩, by omega⟩
  · rintro ⟨⟨r, hr⟩, hp⟩
    have h2p : 2 * p = m + 1 := by omega
    have hreal : (2 : ℝ) * (p : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2p
    linarith

end TraceCurrent

/-! ### Section 3.4: Skew-Symmetric `(n - 2)`-Form `W` and Current Symmetry -/

section CurrentSymmetry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Skew-symmetry `(n - 2)`-form `W = ∑_{α,β} η^{αβ} (e_α ⌋ Σ_β)` (`main.tex` line 626).** -/
def skewCurrentForm (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (cur : Fin n → TwistedForm I M ℝ (k + 1)) : TwistedForm I M ℝ k :=
  ∑ α : Fin n, ∑ β : Fin n, ηInv α β • (cur β).interior (C.frame α)

/-- Contravariant (index-raised) energy-momentum tensor `Θ^{αν} = ∑_β η^{αβ} Θ_β^ν`
(`main.tex` lines 623, 635). -/
def energyMomentumRaisedTensor (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) {m : ℕ} (h1m : 1 + m = n)
    (cur : Fin n → TwistedForm I M ℝ m) (α ν : Fin n) : C^∞⟮I, M; ℝ⟯ :=
  ∑ β : Fin n, ηInv α β • energyMomentumMixedTensor C vol hvol h1m cur β ν

theorem energyMomentumRaisedTensor_def (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) {m : ℕ} (h1m : 1 + m = n)
    (cur : Fin n → TwistedForm I M ℝ m) (α ν : Fin n) :
    energyMomentumRaisedTensor C ηInv vol hvol h1m cur α ν =
      ∑ β : Fin n, ηInv α β • energyMomentumMixedTensor C vol hvol h1m cur β ν := by
  rfl

/-- Expansion `W = ∑_{α,ν} Θ^{αν} • (e_α ⌋ (e_ν ⌋ vol))` (`main.tex` line 635). -/
theorem skewCurrentForm_eq_sum_raisedTensor (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol)
    {k : ℕ} (hk : 1 + (k + 1) = n) (cur : Fin n → TwistedForm I M ℝ (k + 1)) :
    skewCurrentForm C ηInv cur =
      ∑ α : Fin n, ∑ ν : Fin n,
        energyMomentumRaisedTensor C ηInv vol hvol hk cur α ν •
          (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
            (C.frame ν)).interior (C.frame α)) := by
  unfold skewCurrentForm energyMomentumRaisedTensor
  have hterm (α β : Fin n) :
      ηInv α β • (cur β).interior (C.frame α) =
        ∑ ν : Fin n,
          (ηInv α β • energyMomentumMixedTensor C vol hvol hk cur β ν) •
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame ν)).interior (C.frame α)) := by
    conv_lhs => rw [current_eq_sum_mixedTensor_interior_vol C vol hvol hk cur β]
    let intA : TwistedForm I M ℝ (k + 1) →ₗ[ℝ] TwistedForm I M ℝ k :=
      { toFun := fun ξ ↦ ξ.interior (C.frame α)
        map_add' := fun a b ↦ TwistedForm.interior_add a b _
        map_smul' := fun c a ↦ TwistedForm.interior_smul c a _ }
    change ηInv α β • intA _ = _
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp [intA, TwistedForm.interior_smul_contMDiffMap, smul_assoc]
  simp_rw [hterm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]

/-- **Symmetry criterion for Hilbert's energy-momentum current (`main.tex` lines 628–638).**
The `(n - 2)`-form `W` vanishes **if and only if** the contravariant energy-momentum tensor
`Θ^{αν}` is symmetric (`∀ α ν, Θ^{αν} = Θ^{να}`). -/
theorem skewCurrentForm_eq_zero_iff_raisedTensor_symm (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol)
    {k : ℕ} (hk : 1 + (k + 1) = n) (cur : Fin n → TwistedForm I M ℝ (k + 1)) :
    skewCurrentForm C ηInv cur = 0 ↔
      ∀ α ν : Fin n,
        energyMomentumRaisedTensor C ηInv vol hvol hk cur α ν =
          energyMomentumRaisedTensor C ηInv vol hvol hk cur ν α := by
  let Θ := energyMomentumRaisedTensor C ηInv vol hvol hk cur
  let B (α ν : Fin n) : TwistedForm I M ℝ k :=
    ((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior (C.frame ν)).interior
      (C.frame α)
  have hB_skew (α ν : Fin n) : B ν α = -B α ν :=
    TwistedForm.interior_swap _ (C.frame ν) (C.frame α)
  have hW_skew :
      skewCurrentForm C ηInv cur =
        (2⁻¹ : ℝ) • ∑ α : Fin n, ∑ ν : Fin n, (Θ α ν - Θ ν α) • B α ν := by
    rw [skewCurrentForm_eq_sum_raisedTensor C ηInv vol hvol hk cur]
    change (∑ α : Fin n, ∑ ν : Fin n, Θ α ν • B α ν) = _
    have hswap :
        (∑ α : Fin n, ∑ ν : Fin n, Θ ν α • B α ν) =
          -(∑ α : Fin n, ∑ ν : Fin n, Θ α ν • B α ν) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hB_skew ν α, smul_neg]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hswap, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  constructor
  · intro hW0 μ ρ
    rw [hW_skew] at hW0
    have hsum0 : (∑ α : Fin n, ∑ ν : Fin n, (Θ α ν - Θ ν α) • B α ν) = 0 :=
      (smul_eq_zero.mp hW0).resolve_left (by norm_num)
    have hw0 := congrArg
      (fun ξ : TwistedForm I M ℝ k ↦
        TwistedForm.cast (show 2 + k = n by omega)
          (TwistedForm.wedgeLeft (C.revBasisForm ![μ, ρ]) ξ)) hsum0
    simp only [map_zero, map_sum, TwistedForm.wedgeLeft_smul_contMDiffMap_right,
      TwistedForm.cast_smul_contMDiffMap] at hw0
    have hB_iter (α ν : Fin n) :
        B α ν = C.iteratedInterior (TwistedForm.cast (show n = k + 2 by omega) vol) ![α, ν] := by
      simp only [B, SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
        TwistedForm.cast_cast, Matrix.cons_val_zero]
      have h1 : (![α, ν] ∘ Fin.succ) 0 = ν := rfl
      rw [h1]
    have hdet2 (α ν : Fin n) :
        TwistedForm.cast (show 2 + k = n by omega)
            (TwistedForm.wedgeLeft (C.revBasisForm ![μ, ρ]) (B α ν)) =
          ((kroneckerFun μ α * kroneckerFun ρ ν -
              kroneckerFun μ ν * kroneckerFun ρ α : C^∞⟮I, M; ℝ⟯)) • vol := by
      rw [hB_iter, C.wedge_revBasisForm_iteratedInterior (show k + 2 = n by omega) vol ![μ, ρ]
        ![α, ν]]
      have hcf :
          (kroneckerFun μ α * kroneckerFun ρ ν -
              kroneckerFun μ ν * kroneckerFun ρ α : C^∞⟮I, M; ℝ⟯) =
            Matrix.det (Matrix.of fun r s : Fin 2 ↦
              if ![μ, ρ] r = ![α, ν] s then (1 : ℝ) else 0) • (1 : C^∞⟮I, M; ℝ⟯) := by
        ext x
        simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
          ContMDiffMap.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply,
          Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          kroneckerFun_apply, smul_eq_mul, mul_one]
        by_cases h1 : μ = α <;> by_cases h2 : ρ = ν <;>
          by_cases h3 : μ = ν <;> by_cases h4 : ρ = α <;>
          simp [h1, h2, h3, h4]
      rw [hcf, smul_assoc, one_smul]
    simp_rw [hdet2, smul_smul, ← Finset.sum_smul] at hw0
    have hcoef0 :
        (∑ α : Fin n, ∑ ν : Fin n,
          (Θ α ν - Θ ν α) *
            (kroneckerFun μ α * kroneckerFun ρ ν - kroneckerFun μ ν * kroneckerFun ρ α)) = 0 := by
      have htop := (C.eq_topFormRatio_iff vol hvol _ 0).mp hw0
      have h0r : C.topFormRatio vol hvol 0 = 0 := by
        symm
        rw [← C.eq_topFormRatio_iff vol hvol, zero_smul]
      rwa [h0r] at htop
    have heval_sum :
        (∑ α : Fin n, ∑ ν : Fin n,
          (Θ α ν - Θ ν α) *
            (kroneckerFun μ α * kroneckerFun ρ ν - kroneckerFun μ ν * kroneckerFun ρ α)) =
          (2 : ℝ) • (Θ μ ρ - Θ ρ μ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hp1 :
          (∑ α : Fin n, ∑ ν : Fin n,
              (Θ α ν - Θ ν α) * (kroneckerFun μ α * kroneckerFun ρ ν)) =
            Θ μ ρ - Θ ρ μ := by
        rw [Finset.sum_eq_single μ]
        · rw [Finset.sum_eq_single ρ]
          · simp
          · intro ν _ hne; rw [kroneckerFun_of_ne (Ne.symm hne), mul_zero, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro α _ hne
          refine Finset.sum_eq_zero fun ν _ ↦ ?_
          rw [kroneckerFun_of_ne (Ne.symm hne), zero_mul, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hp2 :
          (∑ α : Fin n, ∑ ν : Fin n,
              (Θ α ν - Θ ν α) * (kroneckerFun μ ν * kroneckerFun ρ α)) =
            Θ ρ μ - Θ μ ρ := by
        rw [Finset.sum_eq_single ρ]
        · rw [Finset.sum_eq_single μ]
          · simp
          · intro ν _ hne; rw [kroneckerFun_of_ne (Ne.symm hne), zero_mul, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro α _ hne
          refine Finset.sum_eq_zero fun ν _ ↦ ?_
          rw [kroneckerFun_of_ne (Ne.symm hne), mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hp1, hp2]
      ext x
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [heval_sum] at hcoef0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hcoef0).resolve_left two_ne_zero)
  · intro hsym
    rw [hW_skew]
    have h0 (α ν : Fin n) : Θ α ν - Θ ν α = 0 := sub_eq_zero.mpr (hsym α ν)
    simp_rw [h0, zero_smul, Finset.sum_const_zero, smul_zero]

end CurrentSymmetry

private theorem sum_symm_skew_aux {n : ℕ} {M₀ : Type*} [AddCommGroup M₀] [Module ℝ M₀]
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (f : Fin n → Fin n → M₀)
    (hskew : ∀ α β : Fin n, f β α = -f α β) :
    (∑ α : Fin n, ∑ β : Fin n, ηInv α β • f α β) = 0 := by
  have hneg :
      (∑ α : Fin n, ∑ β : Fin n, ηInv α β • f α β) =
        -(∑ α : Fin n, ∑ β : Fin n, ηInv α β • f α β) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hη.apply β α, hskew α β, smul_neg]
  have h2 : (2 : ℝ) • (∑ α : Fin n, ∑ β : Fin n, ηInv α β • f α β) = 0 := by
    rw [two_smul]
    nth_rw 1 [hneg]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

section CurrentSymmetryMaxwell

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Explicit Maxwell-type formula for `W` (`main.tex` `\label{W}`).**
For any symmetric inverse metric `ηInv`, `p + q = k + 2`, `F : Ω^p(M)`, and `H : Ω^q_tw(M)`,
`W = (-1)^p ∑_{α,β} η^{αβ} • ((e_α ⌋ F) ∧ (e_β ⌋ H))`. -/
theorem skewCurrentForm_hilbertCurrent (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) {p q k : ℕ} (hpq : p + q = k + 2)
    (F : SmoothForm I M ℝ p) (H : TwistedForm I M ℝ q) :
    skewCurrentForm C ηInv (hilbertCurrent C (show p + q = (k + 1) + 1 by omega) F H) =
      (-1 : ℝ) ^ p •
        ∑ α : Fin n, ∑ β : Fin n,
          ηInv α β • interiorWedgeInterior hpq (C.frame α) (C.frame β) F H := by
  unfold skewCurrentForm hilbertCurrent
  simp only [TwistedForm.interior_smul, TwistedForm.interior_sub, smul_comm _ (2⁻¹ : ℝ),
    ← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub]
  cases p with
  | zero =>
    simp only [interiorWedgeInterior_zero_left, smul_zero, Finset.sum_const_zero, pow_zero,
      one_smul, interiorWedgeLeft_zero, TwistedForm.interior_zero, sub_zero]
    cases q with
    | zero => omega
    | succ q' =>
      cases q' with
      | zero => omega
      | succ r =>
        have hrk : r = k := by omega
        subst hrk
        have hint (α β : Fin n) :
            (wedgeInteriorRight (show 0 + (r + 2) = (r + 1) + 1 by omega)
                (C.frame β) F H).interior (C.frame α) =
              TwistedForm.cast (Nat.zero_add r)
                (TwistedForm.wedgeLeft F ((H.interior (C.frame β)).interior (C.frame α))) := by
          rw [wedgeInteriorRight_succ]
          exact TwistedForm.interior_wedgeLeft_zero_left (C.frame α) F (H.interior (C.frame β))
        simp_rw [hint]
        rw [sum_symm_skew_aux ηInv hη _ fun α β ↦ by
          rw [TwistedForm.interior_swap H (C.frame β) (C.frame α), LinearMap.map_neg, map_neg]]
        simp
  | succ p' =>
    cases q with
    | zero =>
      simp only [interiorWedgeInterior_zero_right, smul_zero, Finset.sum_const_zero,
        wedgeInteriorRight_zero, TwistedForm.interior_zero, zero_sub]
      cases p' with
      | zero => omega
      | succ r =>
        have hrk : r = k := by omega
        subst hrk
        have hint (α β : Fin n) :
            (interiorWedgeLeft (show (r + 2) + 0 = (r + 1) + 1 by omega)
                (C.frame β) F H).interior (C.frame α) =
              TwistedForm.wedgeLeft ((F.interior (C.frame β)).interior (C.frame α)) H := by
          rw [interiorWedgeLeft_succ, TwistedForm.cast_rfl,
            TwistedForm.interior_wedgeLeft_zero_right]
        simp_rw [hint]
        rw [sum_symm_skew_aux ηInv hη _ fun α β ↦ by
          rw [SmoothForm.interior_swap F (C.frame β) (C.frame α), LinearMap.map_neg,
            LinearMap.neg_apply]]
        simp
    | succ q' =>
      -- Both `p = p' + 1 ≥ 1` and `q = q' + 1 ≥ 1`:
      have hterm1 :
          (∑ α : Fin n, ∑ β : Fin n,
              ηInv α β •
                ((-1 : ℝ) ^ (p' + 1) •
                  (wedgeInteriorRight (show (p' + 1) + (q' + 1) = (k + 1) + 1 by omega)
                    (C.frame β) F H).interior (C.frame α))) =
            (-1 : ℝ) ^ (p' + 1) •
              ∑ α : Fin n, ∑ β : Fin n,
                ηInv α β •
                  interiorWedgeInterior hpq (C.frame α) (C.frame β) F H := by
        cases q' with
        | zero =>
          have hpk : p' = k := by omega
          subst hpk
          simp_rw [wedgeInteriorRight_succ, TwistedForm.cast_rfl,
            TwistedForm.interior_wedgeLeft_zero_right, interiorWedgeInterior_succ,
            TwistedForm.cast_rfl, smul_comm (ηInv _ _), ← Finset.smul_sum]
        | succ r =>
          have hint1 (α β : Fin n) :
              (wedgeInteriorRight (show (p' + 1) + (r + 2) = (k + 1) + 1 by omega)
                  (C.frame β) F H).interior (C.frame α) =
                interiorWedgeInterior hpq (C.frame α) (C.frame β) F H +
                  (-1 : ℝ) ^ (p' + 1) •
                    TwistedForm.cast (show (p' + 1) + r = k by omega)
                      (TwistedForm.wedgeLeft F
                        ((H.interior (C.frame β)).interior (C.frame α))) := by
            rw [wedgeInteriorRight_succ, TwistedForm.interior_cast _,
              TwistedForm.interior_wedgeLeft_apply, map_add, TwistedForm.cast_cast,
              map_smul, interiorWedgeInterior_succ]
          simp_rw [hint1, smul_add, Finset.sum_add_distrib]
          have hvan :
              (∑ α : Fin n, ∑ β : Fin n,
                  ηInv α β •
                    ((-1 : ℝ) ^ (p' + 1) •
                      ((-1 : ℝ) ^ (p' + 1) •
                        TwistedForm.cast (show (p' + 1) + r = k by omega)
                          (TwistedForm.wedgeLeft F
                            ((H.interior (C.frame β)).interior (C.frame α)))))) = 0 :=
            sum_symm_skew_aux ηInv hη _ fun α β ↦ by
              rw [TwistedForm.interior_swap H (C.frame β) (C.frame α), LinearMap.map_neg, map_neg,
                smul_neg, smul_neg]
          rw [hvan, add_zero]
          simp_rw [smul_comm (ηInv _ _), ← Finset.smul_sum]
      have hterm2 :
          (∑ α : Fin n, ∑ β : Fin n,
              ηInv α β •
                (interiorWedgeLeft (show (p' + 1) + (q' + 1) = (k + 1) + 1 by omega)
                  (C.frame β) F H).interior (C.frame α)) =
            -((-1 : ℝ) ^ (p' + 1) •
              ∑ α : Fin n, ∑ β : Fin n,
                ηInv α β •
                  interiorWedgeInterior hpq (C.frame α) (C.frame β) F H) := by
        have hswap_sum :
            (∑ α : Fin n, ∑ β : Fin n,
                ηInv α β • interiorWedgeInterior hpq (C.frame β) (C.frame α) F H) =
              ∑ α : Fin n, ∑ β : Fin n,
                ηInv α β • interiorWedgeInterior hpq (C.frame α) (C.frame β) F H := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hη.apply α β]
        cases p' with
        | zero =>
          have hqk : q' = k := by omega
          subst hqk
          have hint2 (α β : Fin n) :
              (interiorWedgeLeft (show 1 + (q' + 1) = (q' + 1) + 1 by omega)
                  (C.frame β) F H).interior (C.frame α) =
                interiorWedgeInterior hpq (C.frame β) (C.frame α) F H := by
            rw [interiorWedgeLeft_succ, interiorWedgeInterior_succ]
            exact TwistedForm.interior_wedgeLeft_zero_left (C.frame α) (F.interior (C.frame β)) H
          simp_rw [hint2]
          rw [hswap_sum, pow_one, neg_one_smul, neg_neg]
        | succ r =>
          have hint2 (α β : Fin n) :
              (interiorWedgeLeft (show (r + 2) + (q' + 1) = (k + 1) + 1 by omega)
                  (C.frame β) F H).interior (C.frame α) =
                TwistedForm.cast (show r + (q' + 1) = k by omega)
                    (TwistedForm.wedgeLeft
                      ((F.interior (C.frame β)).interior (C.frame α)) H) +
                  (-1 : ℝ) ^ (r + 1) •
                    interiorWedgeInterior hpq (C.frame β) (C.frame α) F H := by
            rw [interiorWedgeLeft_succ, TwistedForm.interior_cast _,
              TwistedForm.interior_wedgeLeft_apply, map_add, TwistedForm.cast_cast,
              map_smul, interiorWedgeInterior_succ]
          simp_rw [hint2, smul_add, Finset.sum_add_distrib]
          have hvan :
              (∑ α : Fin n, ∑ β : Fin n,
                  ηInv α β •
                    TwistedForm.cast (show r + (q' + 1) = k by omega)
                      (TwistedForm.wedgeLeft
                        ((F.interior (C.frame β)).interior (C.frame α)) H)) = 0 :=
            sum_symm_skew_aux ηInv hη _ fun α β ↦ by
              rw [SmoothForm.interior_swap F (C.frame β) (C.frame α), LinearMap.map_neg,
                LinearMap.neg_apply, map_neg]
          rw [hvan, zero_add]
          simp_rw [smul_comm (ηInv _ _), ← Finset.smul_sum]
          rw [hswap_sum, pow_succ ((-1 : ℝ)) (r + 1), mul_neg, mul_one, neg_smul, neg_neg]
      rw [hterm1, hterm2, smul_neg, sub_neg_eq_add, ← add_smul]
      norm_num

end CurrentSymmetryMaxwell

end Papers.arxiv_2211_03092

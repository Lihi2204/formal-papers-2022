module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, "Analysis of an SIR--model
   with global and local infections", arXiv:2202.00322 (v1), https://arxiv.org/abs/2202.00322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2202_00322.ModelAndJacobian
public import Papers.arxiv_2202_00322.MixedEquilibria
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Next-Generation Matrix and Basic Reproduction Number $\mathcal{R}_{0,p}$

This module formalizes the next-generation matrix analysis of the pair-approximation SIR model
with global transmission probability $p \in [0, 1]$ and local transmission probability
$q = 1 - p$:

- The decomposition $\xi' = \mathcal{F}_p(\xi, \eta) - \mathcal{V}_p(\xi, \eta)$ of the infected
  compartments $\xi = (I, Y)$ and non-infected compartments $\eta = (S, X)$.
- The Jacobian matrices $F_p = \frac{\partial}{\partial \xi}\mathcal{F}_p(0, \eta^0)$ and
  $V_p = \frac{\partial}{\partial \xi}\mathcal{V}_p(0, \eta^0)$ at the disease-free state
  $(\xi^0, \eta^0) = ((0, 0), (1, 2))$, the explicit inverse $V_p^{-1}$, and the next-generation
  matrix $M_p = F_p V_p^{-1}$.
- The basic reproduction number $\mathcal{R}_{0,p}$ and its exact characterization as the
  spectral radius $\rho(M_p)$ in $\mathbb{C}$.
- The limiting global ($p = 1$) and purely local ($p = 0$) formulas, the inequality
  $\mathcal{R}_{0,0} < \mathcal{R}_{0,1}$, the factored representation of $\mathcal{R}_{0,p}$,
  and the exact threshold equivalences $\mathcal{R}_{0,p} \gtreqless 1 \iff \beta \gtreqless
  \tilde{\beta}_p$ matching the endemic bifurcation threshold $\tilde{\beta}_p$.

## Main declarations

- `Papers.arxiv_2202_00322.newInfectionsF`, `Papers.arxiv_2202_00322.transitionsV`,
  `Papers.arxiv_2202_00322.newInfectionsF_sub_transitionsV_eq`: next-generation splitting of the
  infected subsystem.
- `Papers.arxiv_2202_00322.ngmF`, `Papers.arxiv_2202_00322.ngmV`,
  `Papers.arxiv_2202_00322.hasFDerivAt_newInfectionsF`,
  `Papers.arxiv_2202_00322.hasFDerivAt_transitionsV`: linearization at the disease-free
  equilibrium.
- `Papers.arxiv_2202_00322.ngmVInv`, `Papers.arxiv_2202_00322.nextGenMatrix`,
  `Papers.arxiv_2202_00322.nextGenMatrix_eq`: explicit inverse $V_p^{-1}$ and next-generation
  matrix $M_p = F_p V_p^{-1}$.
- `Papers.arxiv_2202_00322.basicReprodNum`,
  `Papers.arxiv_2202_00322.basicReprodNum_isSpectralRadius`: formula for $\mathcal{R}_{0,p}$
  and proof that $\mathcal{R}_{0,p} = \rho(M_p)$.
- `Papers.arxiv_2202_00322.basicReprodNum_one`, `Papers.arxiv_2202_00322.basicReprodNum_zero`,
  `Papers.arxiv_2202_00322.basicReprodNum_zero_lt_one`,
  `Papers.arxiv_2202_00322.basicReprodNum_eq_factored`,
  `Papers.arxiv_2202_00322.basicReprodNum_zero_eq_one_iff`,
  `Papers.arxiv_2202_00322.basicReprodNum_gt_one_iff`,
  `Papers.arxiv_2202_00322.basicReprodNum_eq_one_iff`,
  `Papers.arxiv_2202_00322.basicReprodNum_lt_one_iff`,
  `Papers.arxiv_2202_00322.basicReprodNum_gt_one_iff_gt_mixedThreshold`,
  `Papers.arxiv_2202_00322.basicReprodNum_eq_one_iff_eq_mixedThreshold`,
  `Papers.arxiv_2202_00322.basicReprodNum_lt_one_iff_lt_mixedThreshold`: extremal cases,
  factored form, and epidemic threshold equivalences.

## Source correspondence

- `goetz_sir_globallocal.tex` (`arXiv:2202.00322v1`), Section 4
  (lines 331–395) and Subsection 3.3 (threshold `\tilde{\beta}_p`, lines 289–306).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00322

/-! ### Next-generation decomposition of the infected subsystem -/

/-- Rate vector `F_p(ξ, η)` of new infections entering the infected compartments `ξ = (I, Y)`
from non-infected compartments `η = (S, X)`. -/
noncomputable def newInfectionsF (β p : ℝ) (ξ η : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p * β * ξ 0 * η 0 + (1 - p) * β * ξ 1 / 4,
    2 * p * β * ξ 0 * η 1 + 3 / 8 * (1 - p) * β * ξ 1 * η 1 / η 0]

/-- Unfolding lemma for `newInfectionsF`. -/
theorem newInfectionsF_def (β p : ℝ) (ξ η : Fin 2 → ℝ) :
    newInfectionsF β p ξ η =
      ![p * β * ξ 0 * η 0 + (1 - p) * β * ξ 1 / 4,
        2 * p * β * ξ 0 * η 1 + 3 / 8 * (1 - p) * β * ξ 1 * η 1 / η 0] := by
  unfold newInfectionsF
  rfl

@[simp]
theorem newInfectionsF_zero (β p : ℝ) (ξ η : Fin 2 → ℝ) :
    newInfectionsF β p ξ η 0 = p * β * ξ 0 * η 0 + (1 - p) * β * ξ 1 / 4 := by
  unfold newInfectionsF
  rfl

@[simp]
theorem newInfectionsF_one (β p : ℝ) (ξ η : Fin 2 → ℝ) :
    newInfectionsF β p ξ η 1 =
      2 * p * β * ξ 0 * η 1 + 3 / 8 * (1 - p) * β * ξ 1 * η 1 / η 0 := by
  unfold newInfectionsF
  rfl

/-- Rate vector `V_p(ξ, η)` of non-infection transitions in the infected compartments
`ξ = (I, Y)`. -/
noncomputable def transitionsV (β γ μ p : ℝ) (ξ η : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(γ + μ) * ξ 0,
    p * β * ξ 0 * ξ 1 + (1 - p) * β / 4 * ξ 1 * (3 * ξ 1 / (4 * η 0) + 1) +
      (γ + μ) * ξ 1 - μ * (4 * ξ 0 - ξ 1)]

/-- Unfolding lemma for `transitionsV`. -/
theorem transitionsV_def (β γ μ p : ℝ) (ξ η : Fin 2 → ℝ) :
    transitionsV β γ μ p ξ η =
      ![(γ + μ) * ξ 0,
        p * β * ξ 0 * ξ 1 + (1 - p) * β / 4 * ξ 1 * (3 * ξ 1 / (4 * η 0) + 1) +
          (γ + μ) * ξ 1 - μ * (4 * ξ 0 - ξ 1)] := by
  unfold transitionsV
  rfl

@[simp]
theorem transitionsV_zero (β γ μ p : ℝ) (ξ η : Fin 2 → ℝ) :
    transitionsV β γ μ p ξ η 0 = (γ + μ) * ξ 0 := by
  unfold transitionsV
  rfl

@[simp]
theorem transitionsV_one (β γ μ p : ℝ) (ξ η : Fin 2 → ℝ) :
    transitionsV β γ μ p ξ η 1 =
      p * β * ξ 0 * ξ 1 + (1 - p) * β / 4 * ξ 1 * (3 * ξ 1 / (4 * η 0) + 1) +
        (γ + μ) * ξ 1 - μ * (4 * ξ 0 - ξ 1) := by
  unfold transitionsV
  rfl

private lemma vec2_eq_iff (u v : Fin 2 → ℝ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma vec2_apply_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
private lemma vec2_apply_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

/-- The difference `F_p(ξ, η) - V_p(ξ, η)` with `ξ = (I, Y)` and `η = (S, X)` equals the
infected components `(I', Y')` of `pairModelRHS`. -/
theorem newInfectionsF_sub_transitionsV_eq (β γ μ p : ℝ) (x : Fin 4 → ℝ) :
    newInfectionsF β p ![x 1, x 3] ![x 0, x 2] -
      transitionsV β γ μ p ![x 1, x 3] ![x 0, x 2] =
      ![pairModelRHS β γ μ p x 1, pairModelRHS β γ μ p x 3] := by
  rw [vec2_eq_iff]
  simp only [Pi.sub_apply, newInfectionsF_zero, newInfectionsF_one, transitionsV_zero,
    transitionsV_one, pairModelRHS_one, pairModelRHS_three, vec2_apply_zero, vec2_apply_one]
  exact ⟨by ring, by ring⟩

/-! ### Next-generation matrices `F_p`, `V_p`, `V_p⁻¹`, and `M_p = F_p V_p⁻¹` -/

/-- New-infection Jacobian `F_p = ∂_ξ F_p(0, η⁰)` at the disease-free state `η⁰ = (1, 2)`. -/
noncomputable def ngmF (β p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p * β, (1 - p) * β / 4; 4 * p * β, 3 * (1 - p) * β / 4]

/-- Unfolding lemma for `ngmF`. -/
theorem ngmF_def (β p : ℝ) :
    ngmF β p = !![p * β, (1 - p) * β / 4; 4 * p * β, 3 * (1 - p) * β / 4] := by
  unfold ngmF
  rfl

@[simp]
theorem ngmF_0_0 (β p : ℝ) : ngmF β p 0 0 = p * β := by
  unfold ngmF; rfl

@[simp]
theorem ngmF_0_1 (β p : ℝ) : ngmF β p 0 1 = (1 - p) * β / 4 := by
  unfold ngmF; rfl

@[simp]
theorem ngmF_1_0 (β p : ℝ) : ngmF β p 1 0 = 4 * p * β := by
  unfold ngmF; rfl

@[simp]
theorem ngmF_1_1 (β p : ℝ) : ngmF β p 1 1 = 3 * (1 - p) * β / 4 := by
  unfold ngmF; rfl

/-- Transition Jacobian `V_p = ∂_ξ V_p(0, η⁰)` at the disease-free state `η⁰ = (1, 2)`. -/
noncomputable def ngmV (β γ μ p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ + μ, 0; -4 * μ, (1 - p) * β / 4 + γ + 2 * μ]

/-- Unfolding lemma for `ngmV`. -/
theorem ngmV_def (β γ μ p : ℝ) :
    ngmV β γ μ p = !![γ + μ, 0; -4 * μ, (1 - p) * β / 4 + γ + 2 * μ] := by
  unfold ngmV
  rfl

@[simp]
theorem ngmV_0_0 (β γ μ p : ℝ) : ngmV β γ μ p 0 0 = γ + μ := by
  unfold ngmV; rfl

@[simp]
theorem ngmV_0_1 (β γ μ p : ℝ) : ngmV β γ μ p 0 1 = 0 := by
  unfold ngmV; rfl

@[simp]
theorem ngmV_1_0 (β γ μ p : ℝ) : ngmV β γ μ p 1 0 = -4 * μ := by
  unfold ngmV; rfl

@[simp]
theorem ngmV_1_1 (β γ μ p : ℝ) : ngmV β γ μ p 1 1 = (1 - p) * β / 4 + γ + 2 * μ := by
  unfold ngmV; rfl

private lemma hasFDerivAt_coord2 (i : Fin 2) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ i) (ContinuousLinearMap.proj (R := ℝ) i) ξ :=
  hasFDerivAt_apply i ξ

/-- `ngmF β p` is the exact Fréchet derivative of `ξ ↦ newInfectionsF β p ξ ![1, 2]`
at `ξ⁰ = ![0, 0]`. -/
theorem hasFDerivAt_newInfectionsF (β p : ℝ) :
    HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ newInfectionsF β p ξ ![1, 2])
      (Matrix.toLin' (ngmF β p)).toContinuousLinearMap ![0, 0] := by
  have h0 := hasFDerivAt_coord2 0 (![0, 0] : Fin 2 → ℝ)
  have h1 := hasFDerivAt_coord2 1 (![0, 0] : Fin 2 → ℝ)
  have hc0 : HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ newInfectionsF β p ξ ![1, 2] 0) _ ![0, 0] :=
    ((h0.const_mul (p * β)).add (h1.const_mul ((1 - p) * β / 4))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [newInfectionsF_zero, vec2_apply_zero, Pi.add_apply]
        ring)
  have hc1 : HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ newInfectionsF β p ξ ![1, 2] 1) _ ![0, 0] :=
    ((h0.const_mul (4 * p * β)).add (h1.const_mul (3 * (1 - p) * β / 4))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [newInfectionsF_one, vec2_apply_zero, vec2_apply_one, Pi.add_apply]
        ring)
  have hpi : HasFDerivAt (fun ξ i ↦ newInfectionsF β p ξ ![1, 2] i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => _
        | 1 => _) ![0, 0] :=
    hasFDerivAt_pi.mpr fun i : Fin 2 ↦
      match i with
      | 0 => hc0
      | 1 => hc1
  convert hpi using 1
  ext v i
  fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, ngmF_0_0, ngmF_0_1, ngmF_1_0, ngmF_1_1]

/-- `ngmV β γ μ p` is the exact Fréchet derivative of `ξ ↦ transitionsV β γ μ p ξ ![1, 2]`
at `ξ⁰ = ![0, 0]`. -/
theorem hasFDerivAt_transitionsV (β γ μ p : ℝ) :
    HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ transitionsV β γ μ p ξ ![1, 2])
      (Matrix.toLin' (ngmV β γ μ p)).toContinuousLinearMap ![0, 0] := by
  have h0 := hasFDerivAt_coord2 0 (![0, 0] : Fin 2 → ℝ)
  have h1 := hasFDerivAt_coord2 1 (![0, 0] : Fin 2 → ℝ)
  have h01 := h0.mul h1
  have h11 := h1.mul h1
  have hc0 : HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ transitionsV β γ μ p ξ ![1, 2] 0) _ ![0, 0] :=
    (h0.const_mul (γ + μ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [transitionsV_zero])
  have hc1 : HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ transitionsV β γ μ p ξ ![1, 2] 1) _ ![0, 0] :=
    ((((h0.const_mul (-4 * μ)).add
      (h1.const_mul ((1 - p) * β / 4 + γ + 2 * μ))).add
      (h01.const_mul (p * β))).add
      (h11.const_mul (3 * (1 - p) * β / 16))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [transitionsV_one, vec2_apply_zero, Pi.add_apply, Pi.mul_apply]
        ring)
  have hpi : HasFDerivAt (fun ξ i ↦ transitionsV β γ μ p ξ ![1, 2] i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => _
        | 1 => _) ![0, 0] :=
    hasFDerivAt_pi.mpr fun i : Fin 2 ↦
      match i with
      | 0 => hc0
      | 1 => hc1
  convert hpi using 1
  ext v i
  fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, ngmV_0_0, ngmV_0_1, ngmV_1_0, ngmV_1_1]

/-- Auxiliary ratio `k₁ = β / (γ + μ)` appearing in the next-generation matrix. -/
noncomputable def ngmK1 (β γ μ : ℝ) : ℝ :=
  β / (γ + μ)

/-- Unfolding lemma for `ngmK1`. -/
theorem ngmK1_def (β γ μ : ℝ) : ngmK1 β γ μ = β / (γ + μ) := by
  unfold ngmK1
  rfl

/-- Auxiliary quantity `k₂ = γ + 2 * μ + (1 - p) * β / 4` appearing in `V_p⁻¹` and `M_p`. -/
noncomputable def ngmK2 (β γ μ p : ℝ) : ℝ :=
  γ + 2 * μ + (1 - p) * β / 4

/-- Unfolding lemma for `ngmK2`. -/
theorem ngmK2_def (β γ μ p : ℝ) : ngmK2 β γ μ p = γ + 2 * μ + (1 - p) * β / 4 := by
  unfold ngmK2
  rfl

/-- Explicit inverse `V_p⁻¹` of the transition Jacobian `ngmV β γ μ p`. -/
noncomputable def ngmVInv (β γ μ p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (γ + μ), 0; 4 * μ / ((γ + μ) * ngmK2 β γ μ p), 1 / ngmK2 β γ μ p]

/-- Unfolding lemma for `ngmVInv`. -/
theorem ngmVInv_def (β γ μ p : ℝ) :
    ngmVInv β γ μ p =
      !![1 / (γ + μ), 0; 4 * μ / ((γ + μ) * ngmK2 β γ μ p), 1 / ngmK2 β γ μ p] := by
  unfold ngmVInv
  rfl

@[simp]
theorem ngmVInv_0_0 (β γ μ p : ℝ) : ngmVInv β γ μ p 0 0 = 1 / (γ + μ) := by
  unfold ngmVInv; rfl

@[simp]
theorem ngmVInv_0_1 (β γ μ p : ℝ) : ngmVInv β γ μ p 0 1 = 0 := by
  unfold ngmVInv; rfl

@[simp]
theorem ngmVInv_1_0 (β γ μ p : ℝ) :
    ngmVInv β γ μ p 1 0 = 4 * μ / ((γ + μ) * ngmK2 β γ μ p) := by
  unfold ngmVInv; rfl

@[simp]
theorem ngmVInv_1_1 (β γ μ p : ℝ) : ngmVInv β γ μ p 1 1 = 1 / ngmK2 β γ μ p := by
  unfold ngmVInv; rfl

private lemma mat2_eq_iff (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> assumption

/-- Right inverse identity `V_p * V_p⁻¹ = 1` when `γ + μ ≠ 0` and `k₂ ≠ 0`. -/
theorem ngmV_mul_ngmVInv {β γ μ p : ℝ} (hγμ : γ + μ ≠ 0) (hk2 : ngmK2 β γ μ p ≠ 0) :
    ngmV β γ μ p * ngmVInv β γ μ p = 1 := by
  rw [mat2_eq_iff]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, Fin.one_eq_zero_iff,
    ngmV_0_0, ngmV_0_1, ngmV_1_0, ngmV_1_1, ngmVInv_0_0, ngmVInv_0_1, ngmVInv_1_0, ngmVInv_1_1]
  have hk2' : (1 - p) * β / 4 + γ + 2 * μ = ngmK2 β γ μ p := by
    simp only [ngmK2_def]; ring
  rw [hk2']
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hγμ]
    ring
  · ring
  · field_simp [hγμ, hk2]
    ring
  · field_simp [hk2]
    ring

/-- Left inverse identity `V_p⁻¹ * V_p = 1` when `γ + μ ≠ 0` and `k₂ ≠ 0`. -/
theorem ngmVInv_mul_ngmV {β γ μ p : ℝ} (hγμ : γ + μ ≠ 0) (hk2 : ngmK2 β γ μ p ≠ 0) :
    ngmVInv β γ μ p * ngmV β γ μ p = 1 := by
  rw [mat2_eq_iff]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, Fin.one_eq_zero_iff,
    ngmV_0_0, ngmV_0_1, ngmV_1_0, ngmV_1_1, ngmVInv_0_0, ngmVInv_0_1, ngmVInv_1_0, ngmVInv_1_1]
  have hk2' : (1 - p) * β / 4 + γ + 2 * μ = ngmK2 β γ μ p := by
    simp only [ngmK2_def]; ring
  rw [hk2']
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hγμ]
    ring
  · ring
  · field_simp [hγμ, hk2]
    ring
  · field_simp [hk2]
    ring

/-- Next-generation matrix `M_p = F_p V_p⁻¹`. -/
noncomputable def nextGenMatrix (β γ μ p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ngmF β p * ngmVInv β γ μ p

/-- Unfolding lemma for `nextGenMatrix`. -/
theorem nextGenMatrix_def (β γ μ p : ℝ) :
    nextGenMatrix β γ μ p = ngmF β p * ngmVInv β γ μ p := by
  unfold nextGenMatrix
  rfl

/-- Explicit entry formula for `M_p = F_p V_p⁻¹` in terms of `k₁` and `k₂`. -/
theorem nextGenMatrix_eq (β γ μ p : ℝ) :
    nextGenMatrix β γ μ p =
      !![p * ngmK1 β γ μ + (1 - p) * μ * ngmK1 β γ μ / ngmK2 β γ μ p,
          (1 - p) * β / (4 * ngmK2 β γ μ p);
        4 * p * ngmK1 β γ μ + 3 * (1 - p) * μ * ngmK1 β γ μ / ngmK2 β γ μ p,
          3 * (1 - p) * β / (4 * ngmK2 β γ μ p)] := by
  rw [mat2_eq_iff]
  simp only [nextGenMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, ngmF_0_0, ngmF_0_1,
    ngmF_1_0, ngmF_1_1, ngmVInv_0_0, ngmVInv_0_1, ngmVInv_1_0, ngmVInv_1_1, ngmK1_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    div_eq_mul_inv, mul_inv]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-! ### Basic reproduction number `R_{0,p}`, spectral radius, and threshold equivalences -/

/-- Basic reproduction number `R_{0,p}` of the pair-approximation SIR model with global
transmission probability `p` and local transmission probability `q = 1 - p`. -/
noncomputable def basicReprodNum (β γ μ p : ℝ) : ℝ :=
  let k₁ := ngmK1 β γ μ
  let k₂ := ngmK2 β γ μ p
  let q := 1 - p
  1 / (8 * k₂) * (4 * p * k₁ * k₂ + q * (3 * β + 4 * μ * k₁) +
    Real.sqrt ((4 * p * k₁ * k₂ + q * (3 * β + 4 * μ * k₁)) ^ 2 +
      16 * p * q * β * k₁ * k₂))

/-- Unfolding lemma for `basicReprodNum`. -/
theorem basicReprodNum_def (β γ μ p : ℝ) :
    basicReprodNum β γ μ p =
      let k₁ := ngmK1 β γ μ
      let k₂ := ngmK2 β γ μ p
      let q := 1 - p
      1 / (8 * k₂) * (4 * p * k₁ * k₂ + q * (3 * β + 4 * μ * k₁) +
        Real.sqrt ((4 * p * k₁ * k₂ + q * (3 * β + 4 * μ * k₁)) ^ 2 +
          16 * p * q * β * k₁ * k₂)) := by
  unfold basicReprodNum
  rfl

private lemma ngmK1_pos {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    0 < ngmK1 β γ μ := by
  rw [ngmK1_def]
  positivity

private lemma ngmK2_pos {β γ μ p : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp1 : p ≤ 1) :
    0 < ngmK2 β γ μ p := by
  rw [ngmK2_def]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma ngmB_pos {β γ μ p : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < 4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
      (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ) := by
  have hk1 : 0 < ngmK1 β γ μ := ngmK1_pos hβ hγ hμ
  have hk2 : 0 < ngmK2 β γ μ p := ngmK2_pos hβ hγ hμ hp1
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have : 0 < (1 - 0) * (3 * β + 4 * μ * ngmK1 β γ μ) := by positivity
    have : 0 ≤ 4 * (0 : ℝ) * ngmK1 β γ μ * ngmK2 β γ μ 0 := by norm_num
    linarith
  · have : 0 < 4 * p * ngmK1 β γ μ * ngmK2 β γ μ p := by positivity
    have : 0 ≤ (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ) := by positivity
    linarith

private lemma ngmΔ_nonneg {β γ μ p : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
      (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)) ^ 2 +
      16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p := by
  have hk1 : 0 < ngmK1 β γ μ := ngmK1_pos hβ hγ hμ
  have hk2 : 0 < ngmK2 β γ μ p := ngmK2_pos hβ hγ hμ hp1
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma ngmB_sq_le_Δ {β γ μ p : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
      (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)) ^ 2 ≤
      (4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
        (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)) ^ 2 +
        16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p := by
  have hk1 : 0 < ngmK1 β γ μ := ngmK1_pos hβ hγ hμ
  have hk2 : 0 < ngmK2 β γ μ p := ngmK2_pos hβ hγ hμ hp1
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have : 0 ≤ 16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p := by positivity
  linarith

private lemma nextGenMatrix_trace_det {β γ μ p : ℝ} (hk2 : ngmK2 β γ μ p ≠ 0) :
    let M := nextGenMatrix β γ μ p
    let B := 4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
      (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)
    M 0 0 + M 1 1 = B / (4 * ngmK2 β γ μ p) ∧
      M 0 0 * M 1 1 - M 0 1 * M 1 0 =
        -(p * (1 - p) * β * ngmK1 β γ μ) / (4 * ngmK2 β γ μ p) := by
  dsimp only
  rw [nextGenMatrix_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨?_, ?_⟩ <;> { field_simp [hk2]; ring }

private lemma mem_spectrum_nextGenMatrix_iff {β γ μ p : ℝ} (hk2 : ngmK2 β γ μ p ≠ 0)
    (hΔ : 0 ≤ (4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
      (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)) ^ 2 +
      16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p) (w : ℂ) :
    w ∈ spectrum ℂ ((nextGenMatrix β γ μ p).map Complex.ofReal) ↔
      let r₁ := basicReprodNum β γ μ p
      let B := 4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
        (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)
      let Δ := B ^ 2 + 16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p
      let r₂ := 1 / (8 * ngmK2 β γ μ p) * (B - Real.sqrt Δ)
      w = (r₁ : ℂ) ∨ w = (r₂ : ℂ) := by
  dsimp only
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
    Matrix.map_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ↓reduceIte, zero_sub, neg_mul_neg, Fin.zero_eq_one_iff, Nat.succ_ne_self,
    Fin.one_eq_zero_iff]
  have ⟨htr, hdet⟩ := nextGenMatrix_trace_det (β := β) (γ := γ) (μ := μ) (p := p) hk2
  set M := nextGenMatrix β γ μ p
  set B := 4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
    (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)
  set Δ := B ^ 2 + 16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p
  set r₁ := basicReprodNum β γ μ p
  set r₂ := 1 / (8 * ngmK2 β γ μ p) * (B - Real.sqrt Δ)
  have hsum : r₁ + r₂ = M 0 0 + M 1 1 := by
    rw [htr]
    simp only [r₁, r₂, basicReprodNum_def, B, Δ]
    field_simp [hk2]
    ring
  have hprod : r₁ * r₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [hdet]
    simp only [r₁, r₂, basicReprodNum_def, B, Δ]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
    have hlin : (B + Real.sqrt Δ) * (B - Real.sqrt Δ) =
        -16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p := by
      dsimp only [Δ] at hsq ⊢
      linear_combination -hsq
    calc
      1 / (8 * ngmK2 β γ μ p) * (B + Real.sqrt Δ) *
          (1 / (8 * ngmK2 β γ μ p) * (B - Real.sqrt Δ))
        = (B + Real.sqrt Δ) * (B - Real.sqrt Δ) / (64 * ngmK2 β γ μ p ^ 2) := by ring
      _ = (-16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p) /
            (64 * ngmK2 β γ μ p ^ 2) := by rw [hlin]
      _ = -(p * (1 - p) * β * ngmK1 β γ μ) / (4 * ngmK2 β γ μ p) := by
            field_simp [hk2]
            ring
  have hsumC : (r₁ : ℂ) + (r₂ : ℂ) = (M 0 0 : ℂ) + (M 1 1 : ℂ) := by exact_mod_cast hsum
  have hprodC : (r₁ : ℂ) * (r₂ : ℂ) =
      (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) := by
    exact_mod_cast hprod
  have hpoly : (w - (M 0 0 : ℂ)) * (w - (M 1 1 : ℂ)) - (M 0 1 : ℂ) * (M 1 0 : ℂ) =
      (w - (r₁ : ℂ)) * (w - (r₂ : ℂ)) := by
    calc
      (w - (M 0 0 : ℂ)) * (w - (M 1 1 : ℂ)) - (M 0 1 : ℂ) * (M 1 0 : ℂ)
        = w ^ 2 - ((M 0 0 : ℂ) + (M 1 1 : ℂ)) * w +
            ((M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ)) := by ring
      _ = w ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * w + (r₁ : ℂ) * (r₂ : ℂ) := by
            rw [← hsumC, ← hprodC]
      _ = (w - (r₁ : ℂ)) * (w - (r₂ : ℂ)) := by ring
  rw [hpoly, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `basicReprodNum β γ μ p` is the spectral radius of the complexified next-generation matrix
`M_p = F_p V_p⁻¹` for `β, γ, μ > 0` and `p ∈ [0, 1]`. -/
theorem basicReprodNum_isSpectralRadius {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((basicReprodNum β γ μ p : ℂ)) ∈
        spectrum ℂ ((nextGenMatrix β γ μ p).map Complex.ofReal) ∧
      ∀ w ∈ spectrum ℂ ((nextGenMatrix β γ μ p).map Complex.ofReal),
        ‖w‖ ≤ basicReprodNum β γ μ p := by
  have hk2 : 0 < ngmK2 β γ μ p := ngmK2_pos hβ hγ hμ hp1
  have hB := ngmB_pos hβ hγ hμ hp0 hp1
  have hΔ := ngmΔ_nonneg hβ hγ hμ hp0 hp1
  refine ⟨?_, ?_⟩
  · rw [mem_spectrum_nextGenMatrix_iff (ne_of_gt hk2) hΔ]
    exact Or.inl rfl
  · intro w hw
    rw [mem_spectrum_nextGenMatrix_iff (ne_of_gt hk2) hΔ] at hw
    dsimp only at hw
    set B := 4 * p * ngmK1 β γ μ * ngmK2 β γ μ p +
      (1 - p) * (3 * β + 4 * μ * ngmK1 β γ μ)
    set Δ := B ^ 2 + 16 * p * (1 - p) * β * ngmK1 β γ μ * ngmK2 β γ μ p
    have hsqrt_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
    have h8k2 : 0 < 8 * ngmK2 β γ μ p := by positivity
    have hr1_nonneg : 0 ≤ basicReprodNum β γ μ p := by
      rw [basicReprodNum_def]
      dsimp only
      positivity
    rcases hw with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr1_nonneg]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      rw [basicReprodNum_def]
      dsimp only
      refine ⟨?_, ?_⟩
      · have hle : -(B + Real.sqrt Δ) ≤ B - Real.sqrt Δ := by linarith
        calc
          -(1 / (8 * ngmK2 β γ μ p) * (B + Real.sqrt Δ))
            = -(B + Real.sqrt Δ) / (8 * ngmK2 β γ μ p) := by ring
          _ ≤ (B - Real.sqrt Δ) / (8 * ngmK2 β γ μ p) :=
                div_le_div_of_nonneg_right hle (le_of_lt h8k2)
          _ = 1 / (8 * ngmK2 β γ μ p) * (B - Real.sqrt Δ) := by ring
      · have hle : B - Real.sqrt Δ ≤ B + Real.sqrt Δ := by linarith
        exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- In the purely global limit `p = 1`, `R_{0,1} = β / (γ + μ)` recovers the classical SIR
reproduction number. -/
theorem basicReprodNum_one {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    basicReprodNum β γ μ 1 = β / (γ + μ) := by
  have hγμ : γ + μ ≠ 0 := by linarith
  have hk2 : γ + 2 * μ ≠ 0 := by linarith
  rw [basicReprodNum_def, ngmK1_def, ngmK2_def]
  simp only [sub_self, zero_mul, zero_div, add_zero, mul_one, mul_zero]
  have hsq : Real.sqrt ((4 * (β / (γ + μ)) * (γ + 2 * μ)) ^ 2) =
      4 * (β / (γ + μ)) * (γ + 2 * μ) :=
    Real.sqrt_sq (by positivity)
  rw [hsq]
  field_simp [hγμ, hk2]
  ring

/-- In the purely local limit `p = 0`, `R_{0,0} = R_{0,1} * (3γ + 7μ) / (4γ + 8μ + β)`. -/
theorem basicReprodNum_zero {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    basicReprodNum β γ μ 0 =
      basicReprodNum β γ μ 1 * ((3 * γ + 7 * μ) / (4 * γ + 8 * μ + β)) := by
  have hγμ : γ + μ ≠ 0 := by linarith
  have hk2 : γ + 2 * μ + 1 * β / 4 ≠ 0 := by linarith
  have hden : 4 * γ + 8 * μ + β ≠ 0 := by linarith
  rw [basicReprodNum_one hβ hγ hμ, basicReprodNum_def, ngmK1_def, ngmK2_def]
  simp only [sub_zero, mul_zero, zero_mul, zero_add, add_zero, one_mul]
  have hsq : Real.sqrt ((3 * β + 4 * μ * (β / (γ + μ))) ^ 2) =
      3 * β + 4 * μ * (β / (γ + μ)) :=
    Real.sqrt_sq (by positivity)
  rw [hsq]
  field_simp [hγμ, hk2, hden]
  ring

/-- Local transmission via pair interactions yields a strictly smaller reproduction number than
global transmission: `R_{0,0} < R_{0,1}` for `β, γ, μ > 0`. -/
theorem basicReprodNum_zero_lt_one {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    basicReprodNum β γ μ 0 < basicReprodNum β γ μ 1 := by
  rw [basicReprodNum_zero hβ hγ hμ, basicReprodNum_one hβ hγ hμ]
  have hr1 : 0 < β / (γ + μ) := by positivity
  have hfrac : (3 * γ + 7 * μ) / (4 * γ + 8 * μ + β) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact mul_lt_of_lt_one_right hr1 hfrac

/-- Factored representation of `R_{0,p}` relative to `R_{0,1}` for `p ∈ [0, 1]`. -/
theorem basicReprodNum_eq_factored {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    basicReprodNum β γ μ p =
      basicReprodNum β γ μ 1 *
        (1 / 2 * p + (1 - p) * (3 * γ + 7 * μ) / (8 * γ + 16 * μ + 2 * (1 - p) * β) +
          Real.sqrt
            ((1 / 2 * p + (1 - p) * (3 * γ + 7 * μ) /
                (8 * γ + 16 * μ + 2 * (1 - p) * β)) ^ 2 +
              p * (1 - p) * (γ + μ) / (4 * γ + 8 * μ + (1 - p) * β))) := by
  rw [basicReprodNum_one hβ hγ hμ, basicReprodNum_def, ngmK1_def, ngmK2_def]
  dsimp only
  have hγμ : γ + μ ≠ 0 := by linarith
  have hk1 : 0 < β / (γ + μ) := by positivity
  have hk2 : 0 < γ + 2 * μ + (1 - p) * β / 4 := ngmK2_pos hβ hγ hμ hp1
  have hk2_ne : γ + 2 * μ + (1 - p) * β / 4 ≠ 0 := ne_of_gt hk2
  have hden8 : 8 * γ + 16 * μ + 2 * (1 - p) * β ≠ 0 := by linarith
  have hden4 : 4 * γ + 8 * μ + (1 - p) * β ≠ 0 := by linarith
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  set k₁ := β / (γ + μ)
  set k₂ := γ + 2 * μ + (1 - p) * β / 4
  set B := 4 * p * k₁ * k₂ + (1 - p) * (3 * β + 4 * μ * k₁)
  set Δ := B ^ 2 + 16 * p * (1 - p) * β * k₁ * k₂
  set C := 1 / 2 * p + (1 - p) * (3 * γ + 7 * μ) / (8 * γ + 16 * μ + 2 * (1 - p) * β)
  set D := p * (1 - p) * (γ + μ) / (4 * γ + 8 * μ + (1 - p) * β)
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have h8k2_nonneg : 0 ≤ 8 * k₂ := by positivity
  have hlin : k₁ * C = 1 / (8 * k₂) * B := by
    dsimp only [k₁, k₂, B, C]
    field_simp [hγμ, hk2_ne, hden8]
    ring
  have hrad : k₁ ^ 2 * (C ^ 2 + D) = Δ / (8 * k₂) ^ 2 := by
    dsimp only [k₁, k₂, B, Δ, C, D]
    field_simp [hγμ, hk2_ne, hden8, hden4]
    ring
  have hsqrt : k₁ * Real.sqrt (C ^ 2 + D) = 1 / (8 * k₂) * Real.sqrt Δ := by
    rw [← Real.sqrt_sq (le_of_lt hk1), ← Real.sqrt_mul (sq_nonneg k₁), hrad,
      Real.sqrt_div hΔ_nonneg, Real.sqrt_sq h8k2_nonneg]
    ring
  calc
    1 / (8 * k₂) * (B + Real.sqrt Δ)
      = 1 / (8 * k₂) * B + 1 / (8 * k₂) * Real.sqrt Δ := by ring
    _ = k₁ * C + k₁ * Real.sqrt (C ^ 2 + D) := by rw [← hlin, ← hsqrt]
    _ = k₁ * (C + Real.sqrt (C ^ 2 + D)) := by ring

/-- Threshold equivalence in the purely local case `p = 0`: `R_{0,0} = 1` if and only if
`β = 2(γ + 2μ)(γ + μ) / (γ + 3μ)`. -/
theorem basicReprodNum_zero_eq_one_iff {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    basicReprodNum β γ μ 0 = 1 ↔ β = 2 * (γ + 2 * μ) * (γ + μ) / (γ + 3 * μ) := by
  rw [basicReprodNum_zero hβ hγ hμ, basicReprodNum_one hβ hγ hμ]
  have hγμ : γ + μ ≠ 0 := by linarith
  have hden : 4 * γ + 8 * μ + β ≠ 0 := by linarith
  have hγ3μ : γ + 3 * μ ≠ 0 := by linarith
  constructor
  · intro h
    field_simp [hγμ, hden] at h
    field_simp [hγ3μ]
    linarith
  · intro h
    field_simp [hγ3μ] at h
    field_simp [hγμ, hden]
    linarith

private lemma basicReprodNum_discriminant_diff_eq {β γ μ p : ℝ} (hγμ : γ + μ ≠ 0) :
    let k₁ := ngmK1 β γ μ
    let k₂ := ngmK2 β γ μ p
    let B := 4 * p * k₁ * k₂ + (1 - p) * (3 * β + 4 * μ * k₁)
    let Δ := B ^ 2 + 16 * p * (1 - p) * β * k₁ * k₂
    (Δ - (8 * k₂ - B) ^ 2) * (γ + μ) =
      32 * k₂ *
        (β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
          2 * (2 * μ + γ) * (γ + μ)) := by
  dsimp only
  rw [ngmK1_def, ngmK2_def]
  field_simp [hγμ]
  ring

/-- Supercritical epidemic threshold equivalence for `p ∈ [0, 1]`: `R_{0,p} > 1` if and only if
`β²(p - p²) + β((3 + p)μ + (1 + p)γ) - 2(2μ + γ)(γ + μ) > 0`. -/
theorem basicReprodNum_gt_one_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    basicReprodNum β γ μ p > 1 ↔
      β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
        2 * (2 * μ + γ) * (γ + μ) > 0 := by
  have hγμ : 0 < γ + μ := by linarith
  have hB := ngmB_pos hβ hγ hμ hp0 hp1
  have hB_le_Δ := ngmB_sq_le_Δ hβ hγ hμ hp0 hp1
  have hk2_pos : 0 < ngmK2 β γ μ p := ngmK2_pos hβ hγ hμ hp1
  have h8k2 : 0 < 8 * ngmK2 β γ μ p := by positivity
  set k₁ := ngmK1 β γ μ
  set k₂ := ngmK2 β γ μ p
  set B := 4 * p * k₁ * k₂ + (1 - p) * (3 * β + 4 * μ * k₁)
  set Δ := B ^ 2 + 16 * p * (1 - p) * β * k₁ * k₂
  set T := β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
    2 * (2 * μ + γ) * (γ + μ)
  have hdiff : (Δ - (8 * k₂ - B) ^ 2) * (γ + μ) = 32 * k₂ * T :=
    basicReprodNum_discriminant_diff_eq (ne_of_gt hγμ)
  have hdiff_iff : 0 < Δ - (8 * k₂ - B) ^ 2 ↔ 0 < T := by
    constructor
    · intro h
      have hpos : 0 < 32 * k₂ * T := by rw [← hdiff]; exact mul_pos h hγμ
      nlinarith
    · intro h
      have hpos : 0 < (Δ - (8 * k₂ - B) ^ 2) * (γ + μ) := by
        rw [hdiff]; exact mul_pos (mul_pos (by norm_num) hk2_pos) h
      nlinarith
  rw [gt_iff_lt, gt_iff_lt, basicReprodNum_def]
  dsimp only
  have h1 : 1 < 1 / (8 * k₂) * (B + Real.sqrt Δ) ↔ 8 * k₂ - B < Real.sqrt Δ := by
    rw [one_div_mul_eq_div, one_lt_div h8k2]
    constructor <;> intro h <;> linarith
  rw [h1, ← hdiff_iff]
  by_cases hsign : 8 * k₂ - B ≤ 0
  · have hsqrt_pos : 0 < Real.sqrt Δ := by
      have : 0 < Δ := lt_of_lt_of_le (sq_pos_of_pos hB) hB_le_Δ
      exact Real.sqrt_pos.mpr this
    have hsq_lt : (8 * k₂ - B) ^ 2 < Δ := by
      have hsq1 : (8 * k₂ - B) ^ 2 < B ^ 2 := by nlinarith
      exact lt_of_lt_of_le hsq1 hB_le_Δ
    exact ⟨fun _ ↦ sub_pos.mpr hsq_lt, fun _ ↦ lt_of_le_of_lt hsign hsqrt_pos⟩
  · push Not at hsign
    rw [Real.lt_sqrt (le_of_lt hsign), sub_pos]

/-- Critical epidemic threshold equivalence for `p ∈ [0, 1]`: `R_{0,p} = 1` if and only if
`β²(p - p²) + β((3 + p)μ + (1 + p)γ) - 2(2μ + γ)(γ + μ) = 0`. -/
theorem basicReprodNum_eq_one_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    basicReprodNum β γ μ p = 1 ↔
      β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
        2 * (2 * μ + γ) * (γ + μ) = 0 := by
  have hgt := basicReprodNum_gt_one_iff hβ hγ hμ hp0 hp1
  have hγμ : 0 < γ + μ := by linarith
  have hB := ngmB_pos hβ hγ hμ hp0 hp1
  have hΔ_nonneg := ngmΔ_nonneg hβ hγ hμ hp0 hp1
  have hB_le_Δ := ngmB_sq_le_Δ hβ hγ hμ hp0 hp1
  have h8k2 : 0 < 8 * ngmK2 β γ μ p := by
    have := ngmK2_pos hβ hγ hμ hp1; positivity
  set k₁ := ngmK1 β γ μ
  set k₂ := ngmK2 β γ μ p
  set B := 4 * p * k₁ * k₂ + (1 - p) * (3 * β + 4 * μ * k₁)
  set Δ := B ^ 2 + 16 * p * (1 - p) * β * k₁ * k₂
  set T := β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
    2 * (2 * μ + γ) * (γ + μ)
  have hdiff : (Δ - (8 * k₂ - B) ^ 2) * (γ + μ) = 32 * k₂ * T :=
    basicReprodNum_discriminant_diff_eq (ne_of_gt hγμ)
  constructor
  · intro heq
    have hnotgt : ¬ basicReprodNum β γ μ p > 1 := by linarith
    have hT_le : T ≤ 0 := by
      by_contra hT_gt
      push Not at hT_gt
      exact hnotgt (hgt.mpr hT_gt)
    rw [basicReprodNum_def] at heq
    dsimp only at heq
    have hsqrt_eq : Real.sqrt Δ = 8 * k₂ - B := by
      rw [one_div_mul_eq_div, div_eq_one_iff_eq (ne_of_gt h8k2)] at heq
      linarith
    have hsq_eq : Δ = (8 * k₂ - B) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt hΔ_nonneg]
    have hzero : 32 * k₂ * T = 0 := by
      rw [← hdiff, hsq_eq]
      ring
    nlinarith
  · intro hT_eq
    have hsq_eq : Δ = (8 * k₂ - B) ^ 2 := by
      have hzero : (Δ - (8 * k₂ - B) ^ 2) * (γ + μ) = 0 := by
        rw [hdiff, hT_eq]
        ring
      have : Δ - (8 * k₂ - B) ^ 2 = 0 := by nlinarith
      linarith
    have hnonneg : 0 ≤ 8 * k₂ - B := by
      by_contra hneg
      push Not at hneg
      have hsq1 : (8 * k₂ - B) ^ 2 < B ^ 2 := by nlinarith
      linarith
    have hsqrt_eq : Real.sqrt Δ = 8 * k₂ - B := by
      rw [hsq_eq, Real.sqrt_sq hnonneg]
    rw [basicReprodNum_def]
    dsimp only
    rw [hsqrt_eq, one_div_mul_eq_div, div_eq_one_iff_eq (ne_of_gt h8k2)]
    ring

/-- Subcritical epidemic threshold equivalence for `p ∈ [0, 1]`: `R_{0,p} < 1` if and only if
`β²(p - p²) + β((3 + p)μ + (1 + p)γ) - 2(2μ + γ)(γ + μ) < 0`. -/
theorem basicReprodNum_lt_one_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    basicReprodNum β γ μ p < 1 ↔
      β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
        2 * (2 * μ + γ) * (γ + μ) < 0 := by
  have hgt := basicReprodNum_gt_one_iff hβ hγ hμ hp0 hp1
  have heq := basicReprodNum_eq_one_iff hβ hγ hμ hp0 hp1
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heqT | hgtT
    · have := heq.mpr heqT.symm
      linarith
    · have := hgt.mpr hgtT
      linarith
  · intro hltT
    by_contra hgeR
    push Not at hgeR
    rcases eq_or_lt_of_le hgeR with heqR | hgtR
    · have := heq.mp heqR.symm
      linarith
    · have := hgt.mp hgtR
      linarith

/-- Direct supercritical threshold equivalence for `0 < p < 1`:
`\mathcal{R}_{0,p} > 1` if and only if `β > \tilde{\beta}_p`. -/
theorem basicReprodNum_gt_one_iff_gt_mixedThreshold {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    basicReprodNum β γ μ p > 1 ↔ mixedThreshold γ μ p < β := by
  rw [basicReprodNum_gt_one_iff hβ hγ hμ hp0.le hp1.le, gt_iff_lt]
  have hid : β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
      2 * (2 * μ + γ) * (γ + μ) =
      (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
        2 * (2 * μ + γ) * (γ + μ) := by ring
  rw [hid]
  exact mixedQuad_pos_iff hβ hγ hμ hp0 hp1

/-- Direct critical threshold equivalence for `0 < p < 1`:
`\mathcal{R}_{0,p} = 1` if and only if `β = \tilde{\beta}_p`. -/
theorem basicReprodNum_eq_one_iff_eq_mixedThreshold {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    basicReprodNum β γ μ p = 1 ↔ β = mixedThreshold γ μ p := by
  rw [basicReprodNum_eq_one_iff hβ hγ hμ hp0.le hp1.le]
  have hid : β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
      2 * (2 * μ + γ) * (γ + μ) =
      (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
        2 * (2 * μ + γ) * (γ + μ) := by ring
  rw [hid]
  exact mixedQuad_eq_zero_iff hβ hγ hμ hp0 hp1

/-- Direct subcritical threshold equivalence for `0 < p < 1`:
`\mathcal{R}_{0,p} < 1` if and only if `β < \tilde{\beta}_p`. -/
theorem basicReprodNum_lt_one_iff_lt_mixedThreshold {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    basicReprodNum β γ μ p < 1 ↔ β < mixedThreshold γ μ p := by
  rw [basicReprodNum_lt_one_iff hβ hγ hμ hp0.le hp1.le]
  have hid : β ^ 2 * (p - p ^ 2) + β * ((3 + p) * μ + (1 + p) * γ) -
      2 * (2 * μ + γ) * (γ + μ) =
      (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
        2 * (2 * μ + γ) * (γ + μ) := by ring
  rw [hid]
  exact mixedQuad_neg_iff hβ hγ hμ hp0 hp1

end Papers.arxiv_2202_00322

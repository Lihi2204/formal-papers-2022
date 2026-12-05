module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.DiscreteEulerTop
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Identities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Elliptic Function Solutions of the Discrete Time Euler Top

This module formalizes the Jacobi elliptic parametrization of the base curve `C_1 ∩ C_2 ∩ C_3` in
Cases (a) and (b), its cylinder membership, surjectivity, periodicity, uniform sampling
periodicity, the elliptic time step `ν`, the half-step identities, the explicit solutions of the
Hirota–Kimura discrete time Euler top, and the reversed-orientation symmetry between the two real
components of the intersection curve.

All results are proved under standard Lean axioms.

## Main declarations

* **Parametrization constants**:
  `ampA1`, `ampA2`, `ampA3`, `modA`, `ampB1`, `ampB2`, `ampB3`, `modB`, `IsParamASq`, `IsParamBSq`.
* **Real curve parametrizations**:
  `paramA`, `paramB`, `paramA_periodic`, `paramB_periodic`, `paramA_eq_iff`, `paramB_eq_iff`,
  `paramA_true_ne_false`, `paramB_true_ne_false`, `paramA_injOn_Ico`, `paramB_injOn_Ico`,
  cylinder membership, surjectivity (`exists_mem_Ico_paramA_eq`, `exists_mem_Ico_paramB_eq`,
  `exists_mem_Icc_paramA_true_eq`, `exists_mem_Icc_paramB_true_eq`), and sampling periodicity
  (`paramA_sampling_periodic_iff`, `paramB_sampling_periodic_iff`).
* **Elliptic time step and discrete flow**:
  `ellipticStepA`, `ellipticStepB`, `ellipticStepA_spec`, `ellipticStepB_spec`,
  `existsUnique_ellipticStepA`, `existsUnique_ellipticStepB`, `halfStep_identities_a`,
  `halfStep_identities_b`, `discreteEulerTop_paramA`, `discreteEulerTop_paramB`,
  `discreteEulerTop_iterate_paramA`, `discreteEulerTop_iterate_paramB`, and
  reversed-orientation symmetries (`paramA_neg_not_and_discreteEulerTop`,
  `paramB_neg_not_and_discreteEulerTop`).

## Source correspondence

Formalizes Section 2.1 (`\ref{Sec:case_a}`) of `Masterarbeit.tex` (arXiv:2206.12003v1):
- Parametrization amplitudes and moduli (`\ref{case_a_A_k}`, `\ref{case_b_B_k}`).
- Full parametrizations `v^a_±`, `v^b_±` (`\ref{case_a_v}`, `\ref{case_b_v}`), periodicity, and
  surjectivity onto `C_1 ∩ C_2 ∩ C_3`.
- Half-step identities, Proposition `\ref{Prop:nu}` (`\ref{case_a_nu}`, `\ref{case_b_nu}`), and
  orientation reversal across components.

## Formalization Notes

- Section 2.1 (line 328 of `Masterarbeit.tex`, `arXiv:2206.12003v1`): the stated periodicity
  condition `N ν = 4 K_σ - u_0` for some `N ∈ ℤ` is neither necessary nor sufficient for uniform
  sampling `n ↦ v^σ_±(u_0 + n ν)` to be periodic; the exact condition is `N ν = 4 m K_σ` for some
  `m ∈ ℤ`, independent of `u_0` (`printed_sampling_periodic_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix Real TauCeti.Real JacobiElliptic

/-! ### Case (a) and Case (b) parametrization constants -/

/-- Positive first amplitude `A_1 = √((1 - F_3) / (δ_2 δ_3))` in Case (a). -/
def ampA1 (δ : Fin 3 → ℝ) (F3 : ℝ) : ℝ := √((1 - F3) / (δ 1 * δ 2))
theorem ampA1_def : ampA1 = fun δ F3 ↦ √((1 - F3) / (δ 1 * δ 2)) := by rfl
@[simp] theorem ampA1_apply (δ : Fin 3 → ℝ) (F3 : ℝ) :
    ampA1 δ F3 = √((1 - F3) / (δ 1 * δ 2)) := by rfl

/-- Positive second amplitude `A_2 = √((1 - F_3⁻¹) / (δ_3 δ_1))` in Case (a). -/
def ampA2 (δ : Fin 3 → ℝ) (F3 : ℝ) : ℝ := √((1 - F3⁻¹) / (δ 2 * δ 0))
theorem ampA2_def : ampA2 = fun δ F3 ↦ √((1 - F3⁻¹) / (δ 2 * δ 0)) := by rfl
@[simp] theorem ampA2_apply (δ : Fin 3 → ℝ) (F3 : ℝ) :
    ampA2 δ F3 = √((1 - F3⁻¹) / (δ 2 * δ 0)) := by rfl

/-- Positive third amplitude `A_3 = √((1 - F_1⁻¹) / (δ_1 δ_2))` in Case (a). -/
def ampA3 (δ : Fin 3 → ℝ) (F1 : ℝ) : ℝ := √((1 - F1⁻¹) / (δ 0 * δ 1))
theorem ampA3_def : ampA3 = fun δ F1 ↦ √((1 - F1⁻¹) / (δ 0 * δ 1)) := by rfl
@[simp] theorem ampA3_apply (δ : Fin 3 → ℝ) (F1 : ℝ) :
    ampA3 δ F1 = √((1 - F1⁻¹) / (δ 0 * δ 1)) := by rfl

/-- Elliptic modulus `k_a = √((1 - F_3⁻¹) / (1 - F_1))` in Case (a). -/
def modA (F1 F3 : ℝ) : ℝ := √((1 - F3⁻¹) / (1 - F1))
theorem modA_def : modA = fun F1 F3 ↦ √((1 - F3⁻¹) / (1 - F1)) := by rfl
@[simp] theorem modA_apply (F1 F3 : ℝ) : modA F1 F3 = √((1 - F3⁻¹) / (1 - F1)) := by rfl

/-- Positive first amplitude `B_1 = √((1 - F_3) / (δ_2 δ_3))` in Case (b). -/
def ampB1 (δ : Fin 3 → ℝ) (F3 : ℝ) : ℝ := √((1 - F3) / (δ 1 * δ 2))
theorem ampB1_def : ampB1 = fun δ F3 ↦ √((1 - F3) / (δ 1 * δ 2)) := by rfl
@[simp] theorem ampB1_apply (δ : Fin 3 → ℝ) (F3 : ℝ) :
    ampB1 δ F3 = √((1 - F3) / (δ 1 * δ 2)) := by rfl

/-- Positive second amplitude `B_2 = √((1 - F_1) / (δ_1 δ_3))` in Case (b). -/
def ampB2 (δ : Fin 3 → ℝ) (F1 : ℝ) : ℝ := √((1 - F1) / (δ 0 * δ 2))
theorem ampB2_def : ampB2 = fun δ F1 ↦ √((1 - F1) / (δ 0 * δ 2)) := by rfl
@[simp] theorem ampB2_apply (δ : Fin 3 → ℝ) (F1 : ℝ) :
    ampB2 δ F1 = √((1 - F1) / (δ 0 * δ 2)) := by rfl

/-- Positive third amplitude `B_3 = √((1 - F_1⁻¹) / (δ_1 δ_2))` in Case (b). -/
def ampB3 (δ : Fin 3 → ℝ) (F1 : ℝ) : ℝ := √((1 - F1⁻¹) / (δ 0 * δ 1))
theorem ampB3_def : ampB3 = fun δ F1 ↦ √((1 - F1⁻¹) / (δ 0 * δ 1)) := by rfl
@[simp] theorem ampB3_apply (δ : Fin 3 → ℝ) (F1 : ℝ) :
    ampB3 δ F1 = √((1 - F1⁻¹) / (δ 0 * δ 1)) := by rfl

/-- Elliptic modulus `k_b = √((1 - F_1) / (1 - F_3⁻¹))` in Case (b). -/
def modB (F1 F3 : ℝ) : ℝ := √((1 - F1) / (1 - F3⁻¹))
theorem modB_def : modB = fun F1 F3 ↦ √((1 - F1) / (1 - F3⁻¹)) := by rfl
@[simp] theorem modB_apply (F1 F3 : ℝ) : modB F1 F3 = √((1 - F1) / (1 - F3⁻¹)) := by rfl

private theorem ampA1_rad_pos {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    0 < (1 - F3) / (δ 1 * δ 2) := by
  obtain ⟨_, hδ1, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hδ1 hδ2)

private theorem ampA2_rad_pos {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    0 < (1 - F3⁻¹) / (δ 2 * δ 0) := by
  obtain ⟨hδ0, _, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  exact div_pos (by linarith [inv_lt_one_of_one_lt₀ hF3]) (mul_pos_of_neg_of_neg hδ2 hδ0)

private theorem ampA3_rad_pos {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ)
    (hF10 : 0 < F1) (hF11 : F1 < 1) : 0 < (1 - F1⁻¹) / (δ 0 * δ 1) := by
  obtain ⟨hδ0, hδ1, _⟩ := (hasStandardSigns_iff δ).1 hδ
  exact div_pos_of_neg_of_neg (by linarith [(one_lt_inv₀ hF10).2 hF11])
    (mul_neg_of_neg_of_pos hδ0 hδ1)

private theorem ampB2_rad_pos {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ) (hF11 : F1 < 1) :
    0 < (1 - F1) / (δ 0 * δ 2) := by
  obtain ⟨hδ0, _, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  exact div_pos (by linarith) (mul_pos_of_neg_of_neg hδ0 hδ2)

/-- Positivity of `ampA1` in Case (a). -/
theorem ampA1_pos {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    0 < ampA1 δ F3 := Real.sqrt_pos.2 (ampA1_rad_pos hδ hF3)

/-- Square of `ampA1` in Case (a). -/
theorem ampA1_sq {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    ampA1 δ F3 ^ 2 = (1 - F3) / (δ 1 * δ 2) := Real.sq_sqrt (ampA1_rad_pos hδ hF3).le

/-- Positivity of `ampA2` in Case (a). -/
theorem ampA2_pos {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    0 < ampA2 δ F3 := Real.sqrt_pos.2 (ampA2_rad_pos hδ hF3)

/-- Square of `ampA2` in Case (a). -/
theorem ampA2_sq {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    ampA2 δ F3 ^ 2 = (1 - F3⁻¹) / (δ 2 * δ 0) := Real.sq_sqrt (ampA2_rad_pos hδ hF3).le

/-- Positivity of `ampA3` in Case (a). -/
theorem ampA3_pos {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ)
    (hF10 : 0 < F1) (hF11 : F1 < 1) : 0 < ampA3 δ F1 :=
  Real.sqrt_pos.2 (ampA3_rad_pos hδ hF10 hF11)

/-- Square of `ampA3` in Case (a). -/
theorem ampA3_sq {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ)
    (hF10 : 0 < F1) (hF11 : F1 < 1) : ampA3 δ F1 ^ 2 = (1 - F1⁻¹) / (δ 0 * δ 1) :=
  Real.sq_sqrt (ampA3_rad_pos hδ hF10 hF11).le

/-- Positivity of the Case (a) elliptic modulus `modA`. -/
theorem modA_pos {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) : 0 < modA F1 F3 :=
  Real.sqrt_pos.2 (div_pos (by linarith [inv_lt_one_of_one_lt₀ hF3]) (by linarith))

/-- Square of the Case (a) elliptic modulus `modA`. -/
theorem modA_sq {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) :
    modA F1 F3 ^ 2 = (1 - F3⁻¹) / (1 - F1) :=
  Real.sq_sqrt (div_pos (by linarith [inv_lt_one_of_one_lt₀ hF3]) (by linarith)).le

/-- Positivity of `modA^2`. -/
theorem modA_sq_pos {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) : 0 < modA F1 F3 ^ 2 :=
  sq_pos_of_pos (modA_pos hF11 hF3)

/-- Strict upper bound `modA^2 < 1` in Case (a) (`F_1 < F_3⁻¹`). -/
theorem modA_sq_lt_one {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F1 < F3⁻¹) :
    modA F1 F3 ^ 2 < 1 := by rw [modA_sq hF11 hF3, div_lt_one (by linarith)]; linarith

/-- Positivity of `ampB1` in Case (b). -/
theorem ampB1_pos {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    0 < ampB1 δ F3 := Real.sqrt_pos.2 (ampA1_rad_pos hδ hF3)

/-- Square of `ampB1` in Case (b). -/
theorem ampB1_sq {δ : Fin 3 → ℝ} {F3 : ℝ} (hδ : HasStandardSigns δ) (hF3 : 1 < F3) :
    ampB1 δ F3 ^ 2 = (1 - F3) / (δ 1 * δ 2) := Real.sq_sqrt (ampA1_rad_pos hδ hF3).le

/-- Positivity of `ampB2` in Case (b). -/
theorem ampB2_pos {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ) (hF11 : F1 < 1) :
    0 < ampB2 δ F1 := Real.sqrt_pos.2 (ampB2_rad_pos hδ hF11)

/-- Square of `ampB2` in Case (b). -/
theorem ampB2_sq {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ) (hF11 : F1 < 1) :
    ampB2 δ F1 ^ 2 = (1 - F1) / (δ 0 * δ 2) := Real.sq_sqrt (ampB2_rad_pos hδ hF11).le

/-- Positivity of `ampB3` in Case (b). -/
theorem ampB3_pos {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ)
    (hF10 : 0 < F1) (hF11 : F1 < 1) : 0 < ampB3 δ F1 :=
  Real.sqrt_pos.2 (ampA3_rad_pos hδ hF10 hF11)

/-- Square of `ampB3` in Case (b). -/
theorem ampB3_sq {δ : Fin 3 → ℝ} {F1 : ℝ} (hδ : HasStandardSigns δ)
    (hF10 : 0 < F1) (hF11 : F1 < 1) : ampB3 δ F1 ^ 2 = (1 - F1⁻¹) / (δ 0 * δ 1) :=
  Real.sq_sqrt (ampA3_rad_pos hδ hF10 hF11).le

/-- Positivity of the Case (b) elliptic modulus `modB`. -/
theorem modB_pos {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) : 0 < modB F1 F3 :=
  Real.sqrt_pos.2 (div_pos (by linarith) (by linarith [inv_lt_one_of_one_lt₀ hF3]))

/-- Square of the Case (b) elliptic modulus `modB`. -/
theorem modB_sq {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) :
    modB F1 F3 ^ 2 = (1 - F1) / (1 - F3⁻¹) :=
  Real.sq_sqrt (div_pos (by linarith) (by linarith [inv_lt_one_of_one_lt₀ hF3])).le

/-- Positivity of `modB^2`. -/
theorem modB_sq_pos {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) : 0 < modB F1 F3 ^ 2 :=
  sq_pos_of_pos (modB_pos hF11 hF3)

/-- Strict upper bound `modB^2 < 1` in Case (b) (`F_3⁻¹ < F_1`). -/
theorem modB_sq_lt_one {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1) :
    modB F1 F3 ^ 2 < 1 := by
  rw [modB_sq hF11 hF3, div_lt_one (by linarith [inv_lt_one_of_one_lt₀ hF3])]; linarith

/-! ### Real curve parametrizations `v^a_±` and `v^b_±` -/

/-- Case (a) parametrization `v^a_±(u)` of the two real components of the intersection curve. -/
def paramA (A1 A2 A3 k : ℝ) (comp : Bool) (u : ℝ) : Fin 3 → ℝ :=
  if comp then ![A1 * jacobiCn k u, A2 * jacobiSn k u, A3 * jacobiDn k u]
  else ![A1 * jacobiCn k u, -A2 * jacobiSn k u, -A3 * jacobiDn k u]

theorem paramA_def : paramA = fun A1 A2 A3 k comp u ↦
    if comp then ![A1 * jacobiCn k u, A2 * jacobiSn k u, A3 * jacobiDn k u]
    else ![A1 * jacobiCn k u, -A2 * jacobiSn k u, -A3 * jacobiDn k u] := by rfl

theorem paramA_apply (A1 A2 A3 k : ℝ) (comp : Bool) (u : ℝ) : paramA A1 A2 A3 k comp u =
    if comp then ![A1 * jacobiCn k u, A2 * jacobiSn k u, A3 * jacobiDn k u]
    else ![A1 * jacobiCn k u, -A2 * jacobiSn k u, -A3 * jacobiDn k u] := by rfl

/-- Positive component (`comp = true`) of `paramA`. -/
theorem paramA_true (A1 A2 A3 k u : ℝ) :
    paramA A1 A2 A3 k true u = ![A1 * jacobiCn k u, A2 * jacobiSn k u, A3 * jacobiDn k u] := by
  rfl

/-- Negative component (`comp = false`) of `paramA`. -/
theorem paramA_false (A1 A2 A3 k u : ℝ) : paramA A1 A2 A3 k false u =
    ![A1 * jacobiCn k u, -A2 * jacobiSn k u, -A3 * jacobiDn k u] := by rfl

@[simp] theorem paramA_zero (A1 A2 A3 k : ℝ) (comp : Bool) (u : ℝ) :
    paramA A1 A2 A3 k comp u 0 = A1 * jacobiCn k u := by cases comp <;> rfl

@[simp] theorem paramA_one (A1 A2 A3 k : ℝ) (comp : Bool) (u : ℝ) :
    paramA A1 A2 A3 k comp u 1 = if comp then A2 * jacobiSn k u else -A2 * jacobiSn k u := by
  cases comp <;> rfl

@[simp] theorem paramA_two (A1 A2 A3 k : ℝ) (comp : Bool) (u : ℝ) :
    paramA A1 A2 A3 k comp u 2 = if comp then A3 * jacobiDn k u else -A3 * jacobiDn k u := by
  cases comp <;> rfl

/-- Case (b) parametrization `v^b_±(u)` of the two real components of the intersection curve. -/
def paramB (B1 B2 B3 k : ℝ) (comp : Bool) (u : ℝ) : Fin 3 → ℝ :=
  if comp then ![B1 * jacobiDn k u, B2 * jacobiSn k u, B3 * jacobiCn k u]
  else ![-B1 * jacobiDn k u, -B2 * jacobiSn k u, B3 * jacobiCn k u]

theorem paramB_def : paramB = fun B1 B2 B3 k comp u ↦
    if comp then ![B1 * jacobiDn k u, B2 * jacobiSn k u, B3 * jacobiCn k u]
    else ![-B1 * jacobiDn k u, -B2 * jacobiSn k u, B3 * jacobiCn k u] := by rfl

theorem paramB_apply (B1 B2 B3 k : ℝ) (comp : Bool) (u : ℝ) : paramB B1 B2 B3 k comp u =
    if comp then ![B1 * jacobiDn k u, B2 * jacobiSn k u, B3 * jacobiCn k u]
    else ![-B1 * jacobiDn k u, -B2 * jacobiSn k u, B3 * jacobiCn k u] := by rfl

/-- Positive component (`comp = true`) of `paramB`. -/
theorem paramB_true (B1 B2 B3 k u : ℝ) :
    paramB B1 B2 B3 k true u = ![B1 * jacobiDn k u, B2 * jacobiSn k u, B3 * jacobiCn k u] := by
  rfl

/-- Negative component (`comp = false`) of `paramB`. -/
theorem paramB_false (B1 B2 B3 k u : ℝ) : paramB B1 B2 B3 k false u =
    ![-B1 * jacobiDn k u, -B2 * jacobiSn k u, B3 * jacobiCn k u] := by rfl

@[simp] theorem paramB_zero (B1 B2 B3 k : ℝ) (comp : Bool) (u : ℝ) :
    paramB B1 B2 B3 k comp u 0 = if comp then B1 * jacobiDn k u else -B1 * jacobiDn k u := by
  cases comp <;> rfl

@[simp] theorem paramB_one (B1 B2 B3 k : ℝ) (comp : Bool) (u : ℝ) :
    paramB B1 B2 B3 k comp u 1 = if comp then B2 * jacobiSn k u else -B2 * jacobiSn k u := by
  cases comp <;> rfl

@[simp] theorem paramB_two (B1 B2 B3 k : ℝ) (comp : Bool) (u : ℝ) :
    paramB B1 B2 B3 k comp u 2 = B3 * jacobiCn k u := by cases comp <;> rfl

private theorem jacobiDn_periodic_four {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiDn k) (4 * legendreK k) := fun u ↦ by
  rw [show u + 4 * legendreK k = (u + 2 * legendreK k) + 2 * legendreK k by ring,
    jacobiDn_periodic hk, jacobiDn_periodic hk]

/-- `paramA` is `4 K(k)`-periodic in `u`. -/
theorem paramA_periodic {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1) (comp : Bool) :
    Function.Periodic (paramA A1 A2 A3 k comp) (4 * legendreK k) := fun u ↦ by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, paramA_zero, paramA_one,
      paramA_two, jacobiCn_periodic hk u, jacobiSn_periodic hk u, jacobiDn_periodic_four hk u]

/-- `paramB` is `4 K(k)`-periodic in `u`. -/
theorem paramB_periodic {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1) (comp : Bool) :
    Function.Periodic (paramB B1 B2 B3 k comp) (4 * legendreK k) := fun u ↦ by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, paramB_zero, paramB_one,
      paramB_two, jacobiCn_periodic hk u, jacobiSn_periodic hk u, jacobiDn_periodic_four hk u]

/-- Period characterization for `paramA` on a single component. -/
theorem paramA_eq_iff {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1) (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0)
    (comp : Bool) {u v : ℝ} :
    paramA A1 A2 A3 k comp u = paramA A1 A2 A3 k comp v ↔
      ∃ n : ℤ, u = v + 4 * n * legendreK k := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have hcn : jacobiCn k u = jacobiCn k v := mul_left_cancel₀ hA1 (by simpa using congrFun h 0)
    have h1 := congrFun h 1
    have hsn : jacobiSn k u = jacobiSn k v := by
      cases comp
      · exact mul_left_cancel₀ (neg_ne_zero.2 hA2) (by simpa using h1)
      · exact mul_left_cancel₀ hA2 (by simpa using h1)
    exact (jacobiSn_cn_eq_iff hk).1 ⟨hsn, hcn⟩
  · rw [hn, show v + 4 * (n : ℝ) * legendreK k = v + n * (4 * legendreK k) by ring]
    exact (paramA_periodic hk comp).int_mul n v

/-- Period characterization for `paramB` on a single component. -/
theorem paramB_eq_iff {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0)
    (comp : Bool) {u v : ℝ} :
    paramB B1 B2 B3 k comp u = paramB B1 B2 B3 k comp v ↔
      ∃ n : ℤ, u = v + 4 * n * legendreK k := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have hcn : jacobiCn k u = jacobiCn k v := mul_left_cancel₀ hB3 (by simpa using congrFun h 2)
    have h1 := congrFun h 1
    have hsn : jacobiSn k u = jacobiSn k v := by
      cases comp
      · exact mul_left_cancel₀ (neg_ne_zero.2 hB2) (by simpa using h1)
      · exact mul_left_cancel₀ hB2 (by simpa using h1)
    exact (jacobiSn_cn_eq_iff hk).1 ⟨hsn, hcn⟩
  · rw [hn, show v + 4 * (n : ℝ) * legendreK k = v + n * (4 * legendreK k) by ring]
    exact (paramB_periodic hk comp).int_mul n v

/-- Disjointness of the two real components of `paramA`. -/
theorem paramA_true_ne_false {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1) (hA3 : A3 ≠ 0) (u v : ℝ) :
    paramA A1 A2 A3 k true u ≠ paramA A1 A2 A3 k false v := fun h ↦ by
  have h2 : A3 * jacobiDn k u = -A3 * jacobiDn k v := by simpa using congrFun h 2
  exact mul_ne_zero hA3 (add_pos (jacobiDn_pos hk u) (jacobiDn_pos hk v)).ne' (by linarith)

/-- Disjointness of the two real components of `paramB`. -/
theorem paramB_true_ne_false {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1) (hB1 : B1 ≠ 0) (u v : ℝ) :
    paramB B1 B2 B3 k true u ≠ paramB B1 B2 B3 k false v := fun h ↦ by
  have h0 : B1 * jacobiDn k u = -B1 * jacobiDn k v := by simpa using congrFun h 0
  exact mul_ne_zero hB1 (add_pos (jacobiDn_pos hk u) (jacobiDn_pos hk v)).ne' (by linarith)

private theorem eq_of_mem_Ico_eq_add_int_mul {K u v : ℝ} (hK : 0 < K)
    (hu : u ∈ Set.Ico 0 (4 * K)) (hv : v ∈ Set.Ico 0 (4 * K))
    (h : ∃ n : ℤ, u = v + 4 * n * K) : u = v := by
  rcases h with ⟨n, rfl⟩
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by nlinarith [hu.2, hv.1])
  have hn2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by nlinarith [hu.1, hv.2])
  have hn0 : n = 0 := by omega
  subst hn0; simp

/-- `paramA` is injective on `[0, 4 K(k))`. -/
theorem paramA_injOn_Ico {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1) (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0)
    (comp : Bool) : Set.InjOn (paramA A1 A2 A3 k comp) (Set.Ico 0 (4 * legendreK k)) :=
  fun _ hu _ hv heq ↦ eq_of_mem_Ico_eq_add_int_mul (legendreK_pos hk) hu hv
    ((paramA_eq_iff hk hA1 hA2 comp).1 heq)

/-- `paramB` is injective on `[0, 4 K(k))`. -/
theorem paramB_injOn_Ico {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0)
    (comp : Bool) : Set.InjOn (paramB B1 B2 B3 k comp) (Set.Ico 0 (4 * legendreK k)) :=
  fun _ hu _ hv heq ↦ eq_of_mem_Ico_eq_add_int_mul (legendreK_pos hk) hu hv
    ((paramB_eq_iff hk hB2 hB3 comp).1 heq)

/-! ### Cylinder membership, surjectivity, and sampling periodicity -/

/-- Squared-parameter relations for Case (a) amplitudes and modulus. -/
def IsParamASq (δ : Fin 3 → ℝ) (F1 F3 A1 A2 A3 k : ℝ) : Prop :=
  δ 1 * δ 2 * A1 ^ 2 = 1 - F3 ∧ δ 2 * δ 0 * A2 ^ 2 = 1 - F3⁻¹ ∧
  δ 0 * δ 1 * A3 ^ 2 = 1 - F1⁻¹ ∧ (1 - F1) * k ^ 2 = 1 - F3⁻¹

theorem isParamASq_def : IsParamASq = fun δ F1 F3 A1 A2 A3 k ↦
    δ 1 * δ 2 * A1 ^ 2 = 1 - F3 ∧ δ 2 * δ 0 * A2 ^ 2 = 1 - F3⁻¹ ∧
    δ 0 * δ 1 * A3 ^ 2 = 1 - F1⁻¹ ∧ (1 - F1) * k ^ 2 = 1 - F3⁻¹ := by rfl

@[simp] theorem isParamASq_iff (δ : Fin 3 → ℝ) (F1 F3 A1 A2 A3 k : ℝ) :
    IsParamASq δ F1 F3 A1 A2 A3 k ↔
      δ 1 * δ 2 * A1 ^ 2 = 1 - F3 ∧ δ 2 * δ 0 * A2 ^ 2 = 1 - F3⁻¹ ∧
      δ 0 * δ 1 * A3 ^ 2 = 1 - F1⁻¹ ∧ (1 - F1) * k ^ 2 = 1 - F3⁻¹ := Iff.rfl

/-- Squared-parameter relations for Case (b) amplitudes and modulus. -/
def IsParamBSq (δ : Fin 3 → ℝ) (F1 F3 B1 B2 B3 k : ℝ) : Prop :=
  δ 1 * δ 2 * B1 ^ 2 = 1 - F3 ∧ δ 0 * δ 2 * B2 ^ 2 = 1 - F1 ∧
  δ 0 * δ 1 * B3 ^ 2 = 1 - F1⁻¹ ∧ (1 - F3⁻¹) * k ^ 2 = 1 - F1

theorem isParamBSq_def : IsParamBSq = fun δ F1 F3 B1 B2 B3 k ↦
    δ 1 * δ 2 * B1 ^ 2 = 1 - F3 ∧ δ 0 * δ 2 * B2 ^ 2 = 1 - F1 ∧
    δ 0 * δ 1 * B3 ^ 2 = 1 - F1⁻¹ ∧ (1 - F3⁻¹) * k ^ 2 = 1 - F1 := by rfl

@[simp] theorem isParamBSq_iff (δ : Fin 3 → ℝ) (F1 F3 B1 B2 B3 k : ℝ) :
    IsParamBSq δ F1 F3 B1 B2 B3 k ↔
      δ 1 * δ 2 * B1 ^ 2 = 1 - F3 ∧ δ 0 * δ 2 * B2 ^ 2 = 1 - F1 ∧
      δ 0 * δ 1 * B3 ^ 2 = 1 - F1⁻¹ ∧ (1 - F3⁻¹) * k ^ 2 = 1 - F1 := Iff.rfl

/-- Signed amplitudes `s_i * ampA_i` and `modA` satisfy `IsParamASq`. -/
theorem isParamASq_of_signed_ampA {δ : Fin 3 → ℝ} {F1 F3 s1 s2 s3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1) :
    IsParamASq δ F1 F3 (s1 * ampA1 δ F3) (s2 * ampA2 δ F3) (s3 * ampA3 δ F1) (modA F1 F3) := by
  obtain ⟨hδ0, hδ1, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  exact ⟨by
      rw [mul_pow, hs1, one_mul, ampA1_sq hδ hF3, mul_div_cancel₀ _ (mul_ne_zero hδ1.ne' hδ2.ne)],
    by
      rw [mul_pow, hs2, one_mul, ampA2_sq hδ hF3, mul_div_cancel₀ _ (mul_ne_zero hδ2.ne hδ0.ne)],
    by
      rw [mul_pow, hs3, one_mul, ampA3_sq hδ hF10 hF11,
        mul_div_cancel₀ _ (mul_ne_zero hδ0.ne hδ1.ne')],
    by rw [modA_sq hF11 hF3, mul_div_cancel₀ _ (by linarith)]⟩

/-- Signed amplitudes `s_i * ampB_i` and `modB` satisfy `IsParamBSq`. -/
theorem isParamBSq_of_signed_ampB {δ : Fin 3 → ℝ} {F1 F3 s1 s2 s3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1) :
    IsParamBSq δ F1 F3 (s1 * ampB1 δ F3) (s2 * ampB2 δ F1) (s3 * ampB3 δ F1) (modB F1 F3) := by
  obtain ⟨hδ0, hδ1, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  exact ⟨by
      rw [mul_pow, hs1, one_mul, ampB1_sq hδ hF3, mul_div_cancel₀ _ (mul_ne_zero hδ1.ne' hδ2.ne)],
    by
      rw [mul_pow, hs2, one_mul, ampB2_sq hδ hF11, mul_div_cancel₀ _ (mul_ne_zero hδ0.ne hδ2.ne)],
    by
      rw [mul_pow, hs3, one_mul, ampB3_sq hδ hF10 hF11,
        mul_div_cancel₀ _ (mul_ne_zero hδ0.ne hδ1.ne')],
    by rw [modB_sq hF11 hF3, mul_div_cancel₀ _ (by linarith [inv_lt_one_of_one_lt₀ hF3])]⟩

/-- `paramA` lies in `cylinder1 δ F1`. -/
theorem paramA_mem_cylinder1 {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 k : ℝ}
    (hP : IsParamASq δ F1 F3 A1 A2 A3 k) (hk : k ^ 2 ≤ 1) (hF1 : F1 ≠ 0)
    (comp : Bool) (u : ℝ) : paramA A1 A2 A3 k comp u ∈ cylinder1 δ F1 := by
  rcases hP with ⟨_, hA2, hA3, hksq⟩; rw [mem_cylinder1_iff]
  have h1 : paramA A1 A2 A3 k comp u 1 ^ 2 = A2 ^ 2 * jacobiSn k u ^ 2 := by
    cases comp <;> simp <;> ring
  have h2 : paramA A1 A2 A3 k comp u 2 ^ 2 = A3 ^ 2 * jacobiDn k u ^ 2 := by
    cases comp <;> simp <;> ring
  rw [h1, h2, jacobiDn_sq hk u]
  have hF1A3 : F1 * (δ 0 * δ 1 * A3 ^ 2) = F1 - 1 := by
    rw [hA3, mul_sub, mul_one, mul_inv_cancel₀ hF1]
  linear_combination jacobiSn k u ^ 2 * hA2 - (1 - k ^ 2 * jacobiSn k u ^ 2) * hF1A3 -
    jacobiSn k u ^ 2 * hksq

/-- `paramA` lies in `cylinder3 δ F3`. -/
theorem paramA_mem_cylinder3 {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 k : ℝ}
    (hP : IsParamASq δ F1 F3 A1 A2 A3 k) (hF3 : F3 ≠ 0) (comp : Bool) (u : ℝ) :
    paramA A1 A2 A3 k comp u ∈ cylinder3 δ F3 := by
  rcases hP with ⟨hA1, hA2, _, _⟩; rw [mem_cylinder3_iff]
  have h0 : paramA A1 A2 A3 k comp u 0 ^ 2 = A1 ^ 2 * jacobiCn k u ^ 2 := by simp; ring
  have h1 : paramA A1 A2 A3 k comp u 1 ^ 2 = A2 ^ 2 * jacobiSn k u ^ 2 := by
    cases comp <;> simp <;> ring
  rw [h0, h1]
  have hF3A2 : F3 * (δ 2 * δ 0 * A2 ^ 2) = F3 - 1 := by
    rw [hA2, mul_sub, mul_one, mul_inv_cancel₀ hF3]
  linear_combination jacobiCn k u ^ 2 * hA1 - jacobiSn k u ^ 2 * hF3A2 +
    (1 - F3) * jacobiSn_sq_add_jacobiCn_sq k u

/-- `paramA` lies in the intersection `cylinder1 δ F1 ∩ cylinder2 δ F2 ∩ cylinder3 δ F3`. -/
theorem paramA_mem_inter_cylinders {δ : Fin 3 → ℝ} {F1 F2 F3 A1 A2 A3 k : ℝ}
    (hP : IsParamASq δ F1 F3 A1 A2 A3 k) (hk : k ^ 2 ≤ 1) (hprod : F1 * F2 * F3 = 1)
    (comp : Bool) (u : ℝ) :
    paramA A1 A2 A3 k comp u ∈ cylinder1 δ F1 ∩ cylinder2 δ F2 ∩ cylinder3 δ F3 := by
  have hc1 := paramA_mem_cylinder1 hP hk (fun h ↦ by simp [h] at hprod) comp u
  have hc3 := paramA_mem_cylinder3 hP (fun h ↦ by simp [h] at hprod) comp u
  exact ⟨⟨hc1, cylinder1_inter_cylinder3_subset_cylinder2 hprod ⟨hc1, hc3⟩⟩, hc3⟩

/-- `paramB` lies in `cylinder1 δ F1`. -/
theorem paramB_mem_cylinder1 {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 k : ℝ}
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 k) (hF1 : F1 ≠ 0) (comp : Bool) (u : ℝ) :
    paramB B1 B2 B3 k comp u ∈ cylinder1 δ F1 := by
  rcases hP with ⟨_, hB2, hB3, _⟩; rw [mem_cylinder1_iff]
  have h1 : paramB B1 B2 B3 k comp u 1 ^ 2 = B2 ^ 2 * jacobiSn k u ^ 2 := by
    cases comp <;> simp <;> ring
  have h2 : paramB B1 B2 B3 k comp u 2 ^ 2 = B3 ^ 2 * jacobiCn k u ^ 2 := by simp; ring
  rw [h1, h2]
  have hF1B3 : F1 * (δ 0 * δ 1 * B3 ^ 2) = F1 - 1 := by
    rw [hB3, mul_sub, mul_one, mul_inv_cancel₀ hF1]
  linear_combination jacobiSn k u ^ 2 * hB2 - jacobiCn k u ^ 2 * hF1B3 +
    (1 - F1) * jacobiSn_sq_add_jacobiCn_sq k u

/-- `paramB` lies in `cylinder3 δ F3`. -/
theorem paramB_mem_cylinder3 {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 k : ℝ}
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 k) (hk : k ^ 2 ≤ 1) (hF3 : F3 ≠ 0)
    (comp : Bool) (u : ℝ) : paramB B1 B2 B3 k comp u ∈ cylinder3 δ F3 := by
  rcases hP with ⟨hB1, hB2, _, hksq⟩; rw [mem_cylinder3_iff]
  have h0 : paramB B1 B2 B3 k comp u 0 ^ 2 = B1 ^ 2 * jacobiDn k u ^ 2 := by
    cases comp <;> simp <;> ring
  have h1 : paramB B1 B2 B3 k comp u 1 ^ 2 = B2 ^ 2 * jacobiSn k u ^ 2 := by
    cases comp <;> simp <;> ring
  rw [h0, h1, jacobiDn_sq hk u]
  have hF3k : F3 * ((1 - F3⁻¹) * k ^ 2) = (F3 - 1) * k ^ 2 := by
    rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hF3]
  have hF3k' : (F3 - 1) * k ^ 2 = F3 * (1 - F1) := by linarith [congrArg (F3 * ·) hksq]
  linear_combination (1 - k ^ 2 * jacobiSn k u ^ 2) * hB1 - F3 * jacobiSn k u ^ 2 * hB2 +
    jacobiSn k u ^ 2 * hF3k'

/-- `paramB` lies in the intersection `cylinder1 δ F1 ∩ cylinder2 δ F2 ∩ cylinder3 δ F3`. -/
theorem paramB_mem_inter_cylinders {δ : Fin 3 → ℝ} {F1 F2 F3 B1 B2 B3 k : ℝ}
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 k) (hk : k ^ 2 ≤ 1) (hprod : F1 * F2 * F3 = 1)
    (comp : Bool) (u : ℝ) :
    paramB B1 B2 B3 k comp u ∈ cylinder1 δ F1 ∩ cylinder2 δ F2 ∩ cylinder3 δ F3 := by
  have hc1 := paramB_mem_cylinder1 hP (fun h ↦ by simp [h] at hprod) comp u
  have hc3 := paramB_mem_cylinder3 hP hk (fun h ↦ by simp [h] at hprod) comp u
  exact ⟨⟨hc1, cylinder1_inter_cylinder3_subset_cylinder2 hprod ⟨hc1, hc3⟩⟩, hc3⟩

private theorem shift_Ico_to_Icc {K u : ℝ} (hu : u ∈ Set.Ico 0 (4 * K)) :
    ∃ v ∈ Set.Icc (-(2 * K)) (2 * K), ∃ n : ℤ, v = u + 4 * n * K := by
  by_cases hle : u ≤ 2 * K
  · exact ⟨u, ⟨by linarith [hu.1], hle⟩, 0, by simp⟩
  · push Not at hle
    exact ⟨u - 4 * K, ⟨by linarith, by linarith [hu.2]⟩, -1, by push_cast; ring⟩

/-- Surjectivity of `paramA` onto `cylinder1 δ F1 ∩ cylinder3 δ F3` on `[0, 4 K_a)`. -/
theorem exists_mem_Ico_paramA_eq {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    {X : Fin 3 → ℝ} (hX : X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    ∃ comp : Bool, ∃ u ∈ Set.Ico 0 (4 * legendreK (modA F1 F3)),
      paramA A1 A2 A3 (modA F1 F3) comp u = X := by
  rcases hP with ⟨hA1sq, hA2sq, hA3sq, hksq⟩; rcases hX with ⟨hX1, hX3⟩
  rw [mem_cylinder1_iff] at hX1; rw [mem_cylinder3_iff] at hX3
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hA1_ne : A1 ≠ 0 := fun h ↦ by simp [h] at hA1sq; linarith
  have hA2_ne : A2 ≠ 0 := fun h ↦ by simp [h] at hA2sq; linarith [inv_lt_one_of_one_lt₀ hF3]
  have hA3_ne : A3 ≠ 0 := fun h ↦ by simp [h] at hA3sq; linarith [(one_lt_inv₀ hF10).2 hF11]
  have hA2F3 : F3 * (δ 2 * δ 0) * A2 ^ 2 = F3 - 1 := by
    rw [mul_assoc, hA2sq, mul_sub, mul_one, mul_inv_cancel₀ (by linarith)]
  have hunit : (X 0 / A1) ^ 2 + (X 1 / A2) ^ 2 = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show 1 - F3 ≠ 0 by linarith)
      (pow_ne_zero 2 hA1_ne)) (pow_ne_zero 2 hA2_ne))
    rw [show (1 - F3) * A1 ^ 2 * A2 ^ 2 * ((X 0 / A1) ^ 2 + (X 1 / A2) ^ 2) =
        (1 - F3) * (A2 ^ 2 * X 0 ^ 2 + A1 ^ 2 * X 1 ^ 2) by field_simp [hA1_ne, hA2_ne], mul_one]
    linear_combination -A2 ^ 2 * X 0 ^ 2 * hA1sq + A1 ^ 2 * X 1 ^ 2 * hA2F3 + A1 ^ 2 * A2 ^ 2 * hX3
  have hF1A3 : F1 * (δ 0 * δ 1) * A3 ^ 2 = F1 - 1 := by
    rw [mul_assoc, hA3sq, mul_sub, mul_one, mul_inv_cancel₀ hF10.ne']
  have hX2sq : (X 2 / A3) ^ 2 = 1 - modA F1 F3 ^ 2 * (X 1 / A2) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show F1 - 1 ≠ 0 by linarith)
      (pow_ne_zero 2 hA3_ne)) (pow_ne_zero 2 hA2_ne))
    rw [show (F1 - 1) * A3 ^ 2 * A2 ^ 2 * (X 2 / A3) ^ 2 = (F1 - 1) * A2 ^ 2 * X 2 ^ 2 by
          field_simp [hA3_ne],
        show (F1 - 1) * A3 ^ 2 * A2 ^ 2 * (1 - modA F1 F3 ^ 2 * (X 1 / A2) ^ 2) =
          (F1 - 1) * A3 ^ 2 * (A2 ^ 2 - modA F1 F3 ^ 2 * X 1 ^ 2) by field_simp [hA2_ne]]
    linear_combination -A2 ^ 2 * X 2 ^ 2 * hF1A3 - A3 ^ 2 * A2 ^ 2 * hX1 +
      A3 ^ 2 * X 1 ^ 2 * hA2sq - A3 ^ 2 * X 1 ^ 2 * hksq
  let comp : Bool := decide (0 ≤ X 2 / A3)
  let s : ℝ := if comp then X 1 / A2 else -(X 1 / A2)
  have hs_sq : s ^ 2 + (X 0 / A1) ^ 2 = 1 := by
    dsimp [s]; split_ifs <;> linarith [neg_sq (X 1 / A2)]
  obtain ⟨u, hu, hsn, hcn⟩ := exists_mem_Ico_jacobiSn_cn_eq hk hs_sq
  refine ⟨comp, u, hu, ?_⟩
  have hdn_sq : jacobiDn (modA F1 F3) u ^ 2 = (X 2 / A3) ^ 2 := by
    rw [jacobiDn_sq hk.le u, hsn, show s ^ 2 = (X 1 / A2) ^ 2 by dsimp [s]; split_ifs <;> ring,
      hX2sq]
  have hdn_abs : jacobiDn (modA F1 F3) u = |X 2 / A3| := by
    have habs := congrArg Real.sqrt hdn_sq
    rwa [Real.sqrt_sq (jacobiDn_pos hk u).le, Real.sqrt_sq_eq_abs] at habs
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, paramA_zero, hcn, mul_div_cancel₀ _ hA1_ne]
  · simp only [Fin.mk_one, Fin.isValue, paramA_one, hsn]
    by_cases hsign : 0 ≤ X 2 / A3
    · simp [show comp = true from decide_eq_true hsign, s, mul_div_cancel₀ _ hA2_ne]
    · simp [show comp = false from decide_eq_false hsign, s, mul_div_cancel₀ _ hA2_ne]
  · simp only [Fin.reduceFinMk, Fin.isValue, paramA_two, hdn_abs]
    by_cases hsign : 0 ≤ X 2 / A3
    · simp [show comp = true from decide_eq_true hsign, abs_of_nonneg hsign,
        mul_div_cancel₀ _ hA3_ne]
    · simp [show comp = false from decide_eq_false hsign, abs_of_neg (lt_of_not_ge hsign),
        mul_div_cancel₀ _ hA3_ne]

/-- Surjectivity of `paramB` onto `cylinder1 δ F1 ∩ cylinder3 δ F3` on `[0, 4 K_b)`. -/
theorem exists_mem_Ico_paramB_eq {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    {X : Fin 3 → ℝ} (hX : X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    ∃ comp : Bool, ∃ u ∈ Set.Ico 0 (4 * legendreK (modB F1 F3)),
      paramB B1 B2 B3 (modB F1 F3) comp u = X := by
  rcases hP with ⟨hB1sq, hB2sq, hB3sq, hksq⟩; rcases hX with ⟨hX1, hX3⟩
  rw [mem_cylinder1_iff] at hX1; rw [mem_cylinder3_iff] at hX3
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hB1_ne : B1 ≠ 0 := fun h ↦ by simp [h] at hB1sq; linarith
  have hB2_ne : B2 ≠ 0 := fun h ↦ by simp [h] at hB2sq; linarith
  have hB3_ne : B3 ≠ 0 := fun h ↦ by simp [h] at hB3sq; linarith [(one_lt_inv₀ hF10).2 hF11]
  have hF1B3 : F1 * (δ 0 * δ 1) * B3 ^ 2 = F1 - 1 := by
    rw [mul_assoc, hB3sq, mul_sub, mul_one, mul_inv_cancel₀ hF10.ne']
  have hunit : (X 2 / B3) ^ 2 + (X 1 / B2) ^ 2 = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show 1 - F1 ≠ 0 by linarith)
      (pow_ne_zero 2 hB3_ne)) (pow_ne_zero 2 hB2_ne))
    rw [show (1 - F1) * B3 ^ 2 * B2 ^ 2 * ((X 2 / B3) ^ 2 + (X 1 / B2) ^ 2) =
        (1 - F1) * (B2 ^ 2 * X 2 ^ 2 + B3 ^ 2 * X 1 ^ 2) by field_simp [hB3_ne, hB2_ne], mul_one]
    linear_combination B2 ^ 2 * X 2 ^ 2 * hF1B3 - B3 ^ 2 * X 1 ^ 2 * hB2sq + B3 ^ 2 * B2 ^ 2 * hX1
  have hF3k : (F3 - 1) * modB F1 F3 ^ 2 = F3 * (1 - F1) := by
    have h1 : F3 * ((1 - F3⁻¹) * modB F1 F3 ^ 2) = (F3 - 1) * modB F1 F3 ^ 2 := by
      rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ (by linarith)]
    linarith [congrArg (F3 * ·) hksq]
  have hX0sq : (X 0 / B1) ^ 2 = 1 - modB F1 F3 ^ 2 * (X 1 / B2) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show 1 - F3 ≠ 0 by linarith)
      (pow_ne_zero 2 hB1_ne)) (pow_ne_zero 2 hB2_ne))
    rw [show (1 - F3) * B1 ^ 2 * B2 ^ 2 * (X 0 / B1) ^ 2 = (1 - F3) * B2 ^ 2 * X 0 ^ 2 by
          field_simp [hB1_ne],
        show (1 - F3) * B1 ^ 2 * B2 ^ 2 * (1 - modB F1 F3 ^ 2 * (X 1 / B2) ^ 2) =
          (1 - F3) * B1 ^ 2 * (B2 ^ 2 - modB F1 F3 ^ 2 * X 1 ^ 2) by field_simp [hB2_ne]]
    linear_combination -B2 ^ 2 * X 0 ^ 2 * hB1sq + B1 ^ 2 * B2 ^ 2 * hX3 +
      F3 * B1 ^ 2 * X 1 ^ 2 * hB2sq - B1 ^ 2 * X 1 ^ 2 * hF3k
  let comp : Bool := decide (0 ≤ X 0 / B1)
  let s : ℝ := if comp then X 1 / B2 else -(X 1 / B2)
  have hs_sq : s ^ 2 + (X 2 / B3) ^ 2 = 1 := by
    dsimp [s]; split_ifs <;> linarith [neg_sq (X 1 / B2)]
  obtain ⟨u, hu, hsn, hcn⟩ := exists_mem_Ico_jacobiSn_cn_eq hk hs_sq
  refine ⟨comp, u, hu, ?_⟩
  have hdn_sq : jacobiDn (modB F1 F3) u ^ 2 = (X 0 / B1) ^ 2 := by
    rw [jacobiDn_sq hk.le u, hsn, show s ^ 2 = (X 1 / B2) ^ 2 by dsimp [s]; split_ifs <;> ring,
      hX0sq]
  have hdn_abs : jacobiDn (modB F1 F3) u = |X 0 / B1| := by
    have habs := congrArg Real.sqrt hdn_sq
    rwa [Real.sqrt_sq (jacobiDn_pos hk u).le, Real.sqrt_sq_eq_abs] at habs
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, paramB_zero, hdn_abs]
    by_cases hsign : 0 ≤ X 0 / B1
    · simp [show comp = true from decide_eq_true hsign, abs_of_nonneg hsign,
        mul_div_cancel₀ _ hB1_ne]
    · simp [show comp = false from decide_eq_false hsign, abs_of_neg (lt_of_not_ge hsign),
        mul_div_cancel₀ _ hB1_ne]
  · simp only [Fin.mk_one, Fin.isValue, paramB_one, hsn]
    by_cases hsign : 0 ≤ X 0 / B1
    · simp [show comp = true from decide_eq_true hsign, s, mul_div_cancel₀ _ hB2_ne]
    · simp [show comp = false from decide_eq_false hsign, s, mul_div_cancel₀ _ hB2_ne]
  · simp only [Fin.reduceFinMk, Fin.isValue, paramB_two, hcn, mul_div_cancel₀ _ hB3_ne]

/-- Every `X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3` in Case (a) equals `paramA ... true u_0` at some
`u_0 ∈ [-2 K_a, 2 K_a]` with signed amplitudes satisfying `IsParamASq` and `0 < A1 * A2 * A3`. -/
theorem exists_mem_Icc_paramA_true_eq {δ : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) {X : Fin 3 → ℝ} (hX : X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    ∃ A1 A2 A3 : ℝ, IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3) ∧ 0 < A1 * A2 * A3 ∧
      ∃ u0 ∈ Set.Icc (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)),
        paramA A1 A2 A3 (modA F1 F3) true u0 = X := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hP0 := isParamASq_of_signed_ampA hδ hF10 hF11 hF3 (s1 := 1) (s2 := 1) (s3 := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [one_mul] at hP0
  obtain ⟨comp, u, hu, hXu⟩ := exists_mem_Ico_paramA_eq hF10 hF11 hF3 hcase hP0 hX
  obtain ⟨u0, hu0, n, hu0_eq⟩ := shift_Ico_to_Icc hu
  have hXu0 : paramA (ampA1 δ F3) (ampA2 δ F3) (ampA3 δ F1) (modA F1 F3) comp u0 = X := by
    rw [show u0 = u + n * (4 * legendreK (modA F1 F3)) by linear_combination hu0_eq,
      (paramA_periodic hk comp).int_mul n u, hXu]
  have hpos1 := ampA1_pos hδ hF3; have hpos2 := ampA2_pos hδ hF3
  have hpos3 := ampA3_pos hδ hF10 hF11
  cases comp
  · have h23 : 0 < (-ampA2 δ F3) * (-ampA3 δ F1) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    refine ⟨ampA1 δ F3, -ampA2 δ F3, -ampA3 δ F1, ?_, by linarith [mul_pos hpos1 h23], u0, hu0, ?_⟩
    · simpa using isParamASq_of_signed_ampA hδ hF10 hF11 hF3 (s1 := 1) (s2 := -1) (s3 := -1)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [← hXu0]; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, paramA_zero, paramA_one,
          paramA_two, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨ampA1 δ F3, ampA2 δ F3, ampA3 δ F1, hP0, mul_pos (mul_pos hpos1 hpos2) hpos3, u0, hu0,
      hXu0⟩

/-- Every `X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3` in Case (b) equals `paramB ... true u_0` at some
`u_0 ∈ [-2 K_b, 2 K_b]` with signed amplitudes satisfying `IsParamBSq` and `0 < B1 * B2 * B3`. -/
theorem exists_mem_Icc_paramB_true_eq {δ : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) {X : Fin 3 → ℝ} (hX : X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    ∃ B1 B2 B3 : ℝ, IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3) ∧ 0 < B1 * B2 * B3 ∧
      ∃ u0 ∈ Set.Icc (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)),
        paramB B1 B2 B3 (modB F1 F3) true u0 = X := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hP0 := isParamBSq_of_signed_ampB hδ hF10 hF11 hF3 (s1 := 1) (s2 := 1) (s3 := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [one_mul] at hP0
  obtain ⟨comp, u, hu, hXu⟩ := exists_mem_Ico_paramB_eq hF10 hF11 hF3 hcase hP0 hX
  obtain ⟨u0, hu0, n, hu0_eq⟩ := shift_Ico_to_Icc hu
  have hXu0 : paramB (ampB1 δ F3) (ampB2 δ F1) (ampB3 δ F1) (modB F1 F3) comp u0 = X := by
    rw [show u0 = u + n * (4 * legendreK (modB F1 F3)) by linear_combination hu0_eq,
      (paramB_periodic hk comp).int_mul n u, hXu]
  have hpos1 := ampB1_pos hδ hF3; have hpos2 := ampB2_pos hδ hF11
  have hpos3 := ampB3_pos hδ hF10 hF11
  cases comp
  · refine ⟨-ampB1 δ F3, -ampB2 δ F1, ampB3 δ F1, ?_,
      mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hpos3, u0, hu0, ?_⟩
    · simpa using isParamBSq_of_signed_ampB hδ hF10 hF11 hF3 (s1 := -1) (s2 := -1) (s3 := 1)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [← hXu0]; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, paramB_zero, paramB_one,
          paramB_two, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨ampB1 δ F3, ampB2 δ F1, ampB3 δ F1, hP0, mul_pos (mul_pos hpos1 hpos2) hpos3, u0, hu0,
      hXu0⟩

/-- Uniform sampling `n ↦ paramA ... (u_0 + n ν)` is periodic with period `N` iff
`N ν = 4 m K(k)`. -/
theorem paramA_sampling_periodic_iff {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (comp : Bool) (u0 ν : ℝ) (N : ℤ) :
    Function.Periodic (fun n : ℤ ↦ paramA A1 A2 A3 k comp (u0 + n * ν)) N ↔
      ∃ m : ℤ, (N : ℝ) * ν = 4 * m * legendreK k := by
  refine ⟨fun hper ↦ ?_,
    fun ⟨m, hm⟩ n ↦ (paramA_eq_iff hk hA1 hA2 comp).2 ⟨m, by push_cast; linarith⟩⟩
  have h0 := hper 0
  simp only [zero_add, Int.cast_zero, zero_mul, add_zero] at h0
  obtain ⟨m, hm⟩ := (paramA_eq_iff hk hA1 hA2 comp).1 h0
  exact ⟨m, by linarith⟩

/-- Uniform sampling `n ↦ paramB ... (u_0 + n ν)` is periodic with period `N` iff
`N ν = 4 m K(k)`. -/
theorem paramB_sampling_periodic_iff {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1)
    (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (comp : Bool) (u0 ν : ℝ) (N : ℤ) :
    Function.Periodic (fun n : ℤ ↦ paramB B1 B2 B3 k comp (u0 + n * ν)) N ↔
      ∃ m : ℤ, (N : ℝ) * ν = 4 * m * legendreK k := by
  refine ⟨fun hper ↦ ?_,
    fun ⟨m, hm⟩ n ↦ (paramB_eq_iff hk hB2 hB3 comp).2 ⟨m, by push_cast; linarith⟩⟩
  have h0 := hper 0
  simp only [zero_add, Int.cast_zero, zero_mul, add_zero] at h0
  obtain ⟨m, hm⟩ := (paramB_eq_iff hk hB2 hB3 comp).1 h0
  exact ⟨m, by linarith⟩

/-- Counterexample showing `N ν = 4 K_a - u_0` is neither sufficient nor necessary for periodicity
of uniform sampling on genuine Case (a) parameters. -/
theorem printed_sampling_periodic_counterexample :
    let δ : Fin 3 → ℝ := ![-1 / 5, 3 / 10, -1 / 4]
    let F1 : ℝ := 1 / 4; let F3 : ℝ := 2
    let k := modA F1 F3; let K := legendreK k
    HasStandardSigns δ ∧ 0 < F1 ∧ F1 < 1 ∧ 1 < F3 ∧ F1 < F3⁻¹ ∧
    ((1 : ℤ) * (√2 * K) = 4 * K - (4 - √2) * K ∧
      ∀ N : ℤ, N ≠ 0 → ¬ Function.Periodic (fun n : ℤ ↦
        paramA (ampA1 δ F3) (ampA2 δ F3) (ampA3 δ F1) k true ((4 - √2) * K + n * (√2 * K))) N) ∧
    (Function.Periodic (fun n : ℤ ↦
        paramA (ampA1 δ F3) (ampA2 δ F3) (ampA3 δ F1) k true (√2 * K + n * (4 * K))) 1 ∧
      ∀ N : ℤ, (N : ℝ) * (4 * K) ≠ 4 * K - √2 * K) := by
  have hδ : HasStandardSigns ![-1 / 5, 3 / 10, -1 / 4] :=
    (hasStandardSigns_iff _).2
      ⟨by norm_num [cons_val_zero], by norm_num [cons_val_one], by norm_num⟩
  have hk : modA (1 / 4) 2 ^ 2 < 1 := modA_sq_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hK : legendreK (modA (1 / 4) 2) ≠ 0 := (legendreK_pos hk).ne'
  have hA1 : ampA1 ![-1 / 5, 3 / 10, -1 / 4] 2 ≠ 0 := (ampA1_pos hδ (by norm_num)).ne'
  have hA2 : ampA2 ![-1 / 5, 3 / 10, -1 / 4] 2 ≠ 0 := (ampA2_pos hδ (by norm_num)).ne'
  refine ⟨hδ, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨by push_cast; ring, fun N hN hper ↦ ?_⟩
    obtain ⟨m, hm⟩ := (paramA_sampling_periodic_iff hk hA1 hA2 true _ _ N).1 hper
    have h1 : (N : ℝ) * √2 = 4 * (m : ℝ) := mul_right_cancel₀ hK (by linear_combination hm)
    have hrat : √2 = ((4 * m : ℚ) / (N : ℚ) : ℚ) := by
      push_cast; rw [eq_div_iff (Int.cast_ne_zero.2 hN)]; linarith
    exact irrational_sqrt_two ⟨(4 * m : ℚ) / (N : ℚ), hrat.symm⟩
  · refine ⟨(paramA_sampling_periodic_iff hk hA1 hA2 true _ _ 1).2 ⟨1, by push_cast; ring⟩,
      fun N hEq ↦ ?_⟩
    have h1 : √2 = 4 - 4 * (N : ℝ) := mul_right_cancel₀ hK (by linear_combination hEq)
    have hrat : √2 = ((4 - 4 * N : ℤ) : ℚ) := by push_cast; linarith
    exact irrational_sqrt_two ⟨((4 - 4 * N : ℤ) : ℚ), hrat.symm⟩

/-! ### Elliptic time step, half-step identities, and discrete flow -/

/-- Elliptic time step `ν = 2 F(arcsin √(1 - F_1), k_a)` in Case (a). -/
def ellipticStepA (F1 F3 : ℝ) : ℝ := 2 * legendreF (Real.arcsin √(1 - F1)) (modA F1 F3)

theorem ellipticStepA_def :
    ellipticStepA = fun F1 F3 ↦ 2 * legendreF (Real.arcsin √(1 - F1)) (modA F1 F3) := by rfl

@[simp] theorem ellipticStepA_apply (F1 F3 : ℝ) :
    ellipticStepA F1 F3 = 2 * legendreF (Real.arcsin √(1 - F1)) (modA F1 F3) := by rfl

/-- Elliptic time step `ν = 2 F(arcsin √(1 - F_3⁻¹), k_b)` in Case (b). -/
def ellipticStepB (F1 F3 : ℝ) : ℝ := 2 * legendreF (Real.arcsin √(1 - F3⁻¹)) (modB F1 F3)

theorem ellipticStepB_def :
    ellipticStepB = fun F1 F3 ↦ 2 * legendreF (Real.arcsin √(1 - F3⁻¹)) (modB F1 F3) := by rfl

@[simp] theorem ellipticStepB_apply (F1 F3 : ℝ) :
    ellipticStepB F1 F3 = 2 * legendreF (Real.arcsin √(1 - F3⁻¹)) (modB F1 F3) := by rfl

/-- Interval, positivity, and half-step values for `ellipticStepA` in Case (a). -/
theorem ellipticStepA_spec {F1 F3 : ℝ} (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) :
    let k := modA F1 F3
    let ν := ellipticStepA F1 F3
    ν ∈ Set.Ioo 0 (2 * legendreK k) ∧
    0 < jacobiSn k (ν / 2) ∧ 0 < jacobiCn k (ν / 2) ∧ 0 < jacobiDn k (ν / 2) ∧
    jacobiSn k (ν / 2) ^ 2 = 1 - F1 ∧ jacobiCn k (ν / 2) ^ 2 = F1 ∧
    jacobiDn k (ν / 2) ^ 2 = F3⁻¹ := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hy0 : 0 < √(1 - F1) := Real.sqrt_pos.2 (by linarith)
  have hy1 : √(1 - F1) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - F1 < 1)
  have hF0 : 0 < legendreF (Real.arcsin √(1 - F1)) (modA F1 F3) := by
    rw [← legendreF_zero (modA F1 F3)]; exact strictMono_legendreF hk (Real.arcsin_pos.2 hy0)
  have hFK : legendreF (Real.arcsin √(1 - F1)) (modA F1 F3) < legendreK (modA F1 F3) := by
    rw [legendreK_def]; exact strictMono_legendreF hk (Real.arcsin_lt_pi_div_two.2 hy1)
  have hhalf : ellipticStepA F1 F3 / 2 = legendreF (Real.arcsin √(1 - F1)) (modA F1 F3) := by
    rw [ellipticStepA_apply]; ring
  have hsn : jacobiSn (modA F1 F3) (ellipticStepA F1 F3 / 2) = √(1 - F1) := by
    rw [hhalf, jacobiSn_def, jacobiAm_legendreF hk, Real.sin_arcsin (by linarith) hy1.le]
  have hsnsq : jacobiSn (modA F1 F3) (ellipticStepA F1 F3 / 2) ^ 2 = 1 - F1 := by
    rw [hsn, Real.sq_sqrt (by linarith)]
  have hcnsq : jacobiCn (modA F1 F3) (ellipticStepA F1 F3 / 2) ^ 2 = F1 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (modA F1 F3) (ellipticStepA F1 F3 / 2)]
  have hdnsq : jacobiDn (modA F1 F3) (ellipticStepA F1 F3 / 2) ^ 2 = F3⁻¹ := by
    rw [jacobiDn_sq hk.le, hsnsq, modA_sq hF11 hF3, div_mul_cancel₀ _ (by linarith)]; ring
  refine ⟨⟨by rw [ellipticStepA_apply]; linarith, by rw [ellipticStepA_apply]; linarith⟩,
    by rw [hsn]; exact hy0, ?_, jacobiDn_pos hk _, hsnsq, hcnsq, hdnsq⟩
  rw [hhalf]; exact jacobiCn_pos_of_mem_Ioo hk (by linarith) hFK

/-- `ellipticStepA F1 F3` is the unique `ν ∈ (0, 2 K_a)` with `sn(ν / 2, k_a)^2 = 1 - F_1`. -/
theorem existsUnique_ellipticStepA {F1 F3 : ℝ} (hF10 : 0 < F1) (hF11 : F1 < 1)
    (hF3 : 1 < F3) (hcase : F1 < F3⁻¹) :
    ∃! ν, ν ∈ Set.Ioo 0 (2 * legendreK (modA F1 F3)) ∧
      jacobiSn (modA F1 F3) (ν / 2) ^ 2 = 1 - F1 := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hspec := ellipticStepA_spec hF10 hF11 hF3 hcase
  refine ⟨ellipticStepA F1 F3, ⟨hspec.1, hspec.2.2.2.2.1⟩, fun ν ⟨⟨hν0, hν2K⟩, hsq⟩ ↦ ?_⟩
  have hy0 : 0 < √(1 - F1) := Real.sqrt_pos.2 (by linarith)
  have hy1 : √(1 - F1) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - F1 < 1)
  have hsn_pos : 0 < jacobiSn (modA F1 F3) (ν / 2) :=
    jacobiSn_pos_of_mem_Ioo hk (by linarith) (by linarith)
  have hsn_eq : jacobiSn (modA F1 F3) (ν / 2) = √(1 - F1) := by
    rw [← Real.sqrt_sq hsn_pos.le, hsq]
  have heu := existsUnique_jacobiSn_eq_of_mem_Ioo hk hy0 hy1
  have h1 : ν / 2 = ellipticStepA F1 F3 / 2 := by
    have ⟨hspec0, hspec2K⟩ := hspec.1
    have hsnA : jacobiSn (modA F1 F3) (ellipticStepA F1 F3 / 2) = √(1 - F1) := by
      rw [← Real.sqrt_sq hspec.2.1.le, hspec.2.2.2.2.1]
    exact heu.unique ⟨⟨by linarith, by linarith⟩, hsn_eq⟩ ⟨⟨by linarith, by linarith⟩, hsnA⟩
  linarith

/-- Interval, positivity, and half-step values for `ellipticStepB` in Case (b). -/
theorem ellipticStepB_spec {F1 F3 : ℝ} (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) :
    let k := modB F1 F3
    let ν := ellipticStepB F1 F3
    ν ∈ Set.Ioo 0 (2 * legendreK k) ∧
    0 < jacobiSn k (ν / 2) ∧ 0 < jacobiCn k (ν / 2) ∧ 0 < jacobiDn k (ν / 2) ∧
    jacobiSn k (ν / 2) ^ 2 = 1 - F3⁻¹ ∧ jacobiCn k (ν / 2) ^ 2 = F3⁻¹ ∧
    jacobiDn k (ν / 2) ^ 2 = F1 := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hF3inv0 : 0 < F3⁻¹ := inv_pos.2 (by linarith)
  have hF3inv1 : F3⁻¹ < 1 := inv_lt_one_of_one_lt₀ hF3
  have hy0 : 0 < √(1 - F3⁻¹) := Real.sqrt_pos.2 (by linarith)
  have hy1 : √(1 - F3⁻¹) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - F3⁻¹ < 1)
  have hF0 : 0 < legendreF (Real.arcsin √(1 - F3⁻¹)) (modB F1 F3) := by
    rw [← legendreF_zero (modB F1 F3)]; exact strictMono_legendreF hk (Real.arcsin_pos.2 hy0)
  have hFK : legendreF (Real.arcsin √(1 - F3⁻¹)) (modB F1 F3) < legendreK (modB F1 F3) := by
    rw [legendreK_def]; exact strictMono_legendreF hk (Real.arcsin_lt_pi_div_two.2 hy1)
  have hhalf : ellipticStepB F1 F3 / 2 = legendreF (Real.arcsin √(1 - F3⁻¹)) (modB F1 F3) := by
    rw [ellipticStepB_apply]; ring
  have hsn : jacobiSn (modB F1 F3) (ellipticStepB F1 F3 / 2) = √(1 - F3⁻¹) := by
    rw [hhalf, jacobiSn_def, jacobiAm_legendreF hk, Real.sin_arcsin (by linarith) hy1.le]
  have hsnsq : jacobiSn (modB F1 F3) (ellipticStepB F1 F3 / 2) ^ 2 = 1 - F3⁻¹ := by
    rw [hsn, Real.sq_sqrt (by linarith)]
  have hcnsq : jacobiCn (modB F1 F3) (ellipticStepB F1 F3 / 2) ^ 2 = F3⁻¹ := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (modB F1 F3) (ellipticStepB F1 F3 / 2)]
  have hdnsq : jacobiDn (modB F1 F3) (ellipticStepB F1 F3 / 2) ^ 2 = F1 := by
    rw [jacobiDn_sq hk.le, hsnsq, modB_sq hF11 hF3, div_mul_cancel₀ _ (by linarith)]; ring
  refine ⟨⟨by rw [ellipticStepB_apply]; linarith, by rw [ellipticStepB_apply]; linarith⟩,
    by rw [hsn]; exact hy0, ?_, jacobiDn_pos hk _, hsnsq, hcnsq, hdnsq⟩
  rw [hhalf]; exact jacobiCn_pos_of_mem_Ioo hk (by linarith) hFK

/-- `ellipticStepB F1 F3` is the unique `ν ∈ (0, 2 K_b)` with `sn(ν / 2, k_b)^2 = 1 - F_3⁻¹`. -/
theorem existsUnique_ellipticStepB {F1 F3 : ℝ} (hF10 : 0 < F1) (hF11 : F1 < 1)
    (hF3 : 1 < F3) (hcase : F3⁻¹ < F1) :
    ∃! ν, ν ∈ Set.Ioo 0 (2 * legendreK (modB F1 F3)) ∧
      jacobiSn (modB F1 F3) (ν / 2) ^ 2 = 1 - F3⁻¹ := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hspec := ellipticStepB_spec hF10 hF11 hF3 hcase
  have hF3inv0 : 0 < F3⁻¹ := inv_pos.2 (by linarith)
  have hF3inv1 : F3⁻¹ < 1 := inv_lt_one_of_one_lt₀ hF3
  refine ⟨ellipticStepB F1 F3, ⟨hspec.1, hspec.2.2.2.2.1⟩, fun ν ⟨⟨hν0, hν2K⟩, hsq⟩ ↦ ?_⟩
  have hy0 : 0 < √(1 - F3⁻¹) := Real.sqrt_pos.2 (by linarith)
  have hy1 : √(1 - F3⁻¹) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - F3⁻¹ < 1)
  have hsn_pos : 0 < jacobiSn (modB F1 F3) (ν / 2) :=
    jacobiSn_pos_of_mem_Ioo hk (by linarith) (by linarith)
  have hsn_eq : jacobiSn (modB F1 F3) (ν / 2) = √(1 - F3⁻¹) := by
    rw [← Real.sqrt_sq hsn_pos.le, hsq]
  have heu := existsUnique_jacobiSn_eq_of_mem_Ioo hk hy0 hy1
  have h1 : ν / 2 = ellipticStepB F1 F3 / 2 := by
    have ⟨hspec0, hspec2K⟩ := hspec.1
    have hsnB : jacobiSn (modB F1 F3) (ellipticStepB F1 F3 / 2) = √(1 - F3⁻¹) := by
      rw [← Real.sqrt_sq hspec.2.1.le, hspec.2.2.2.2.1]
    exact heu.unique ⟨⟨by linarith, by linarith⟩, hsn_eq⟩ ⟨⟨by linarith, by linarith⟩, hsnB⟩
  linarith

private theorem eq_of_sq_eq_of_mul_pos {x y : ℝ} (hsq : x ^ 2 = y ^ 2) (hmul : 0 < x * y) :
    x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · exfalso; rw [h] at hmul; nlinarith [sq_nonneg y]

/-- Half-step identities in Case (a) for signed amplitudes with `0 < A1 * A2 * A3`. -/
theorem halfStep_identities_a {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) :
    let k := modA F1 F3; let ν := ellipticStepA F1 F3
    A1 * jacobiSn k (ν / 2) * jacobiDn k (ν / 2) = -δ 0 * A2 * A3 * jacobiCn k (ν / 2) ∧
    A2 * jacobiSn k (ν / 2) = δ 1 * A1 * A3 * jacobiCn k (ν / 2) * jacobiDn k (ν / 2) ∧
    A3 * k ^ 2 * jacobiSn k (ν / 2) * jacobiCn k (ν / 2) = -δ 2 * A1 * A2 * jacobiDn k (ν / 2) := by
  obtain ⟨hδ0, hδ1, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  rcases hP with ⟨hA1sq, hA2sq, hA3sq, hksq⟩
  obtain ⟨_, hsn0, hcn0, hdn0, hsnsq, hcnsq, hdnsq⟩ := ellipticStepA_spec hF10 hF11 hF3 hcase
  set k := modA F1 F3; set ν := ellipticStepA F1 F3
  have hF30 : F3 ≠ 0 := by linarith
  have h1F1 : (1 - F1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hkpos : 0 < k ^ 2 := modA_sq_pos hF11 hF3
  have hscd : 0 < jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2) :=
    mul_pos (mul_pos hsn0 hcn0) hdn0
  refine ⟨eq_of_sq_eq_of_mul_pos ?_ ?_, eq_of_sq_eq_of_mul_pos ?_ ?_,
    eq_of_sq_eq_of_mul_pos ?_ ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hδ1.ne' hδ2.ne)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsnsq, hcnsq, hdnsq,
      show δ 1 * δ 2 * (A1 ^ 2 * (1 - F1) * F3⁻¹) =
        (δ 1 * δ 2 * A1 ^ 2) * (1 - F1) * F3⁻¹ by ring,
      show δ 1 * δ 2 * ((-δ 0) ^ 2 * A2 ^ 2 * A3 ^ 2 * F1) =
        (δ 2 * δ 0 * A2 ^ 2) * (δ 0 * δ 1 * A3 ^ 2) * F1 by ring, hA1sq, hA2sq, hA3sq]
    field_simp [hF10.ne', hF30]; ring
  · rw [show (A1 * jacobiSn k (ν / 2) * jacobiDn k (ν / 2)) *
        (-δ 0 * A2 * A3 * jacobiCn k (ν / 2)) =
      (A1 * A2 * A3) * (-δ 0) *
        (jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) by ring]
    exact mul_pos (mul_pos hsign (neg_pos.2 hδ0)) hscd
  · apply mul_left_cancel₀ (mul_ne_zero hδ2.ne hδ0.ne)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsnsq, hcnsq, hdnsq,
      show δ 2 * δ 0 * (A2 ^ 2 * (1 - F1)) = (δ 2 * δ 0 * A2 ^ 2) * (1 - F1) by ring,
      show δ 2 * δ 0 * (δ 1 ^ 2 * A1 ^ 2 * A3 ^ 2 * F1 * F3⁻¹) =
        (δ 1 * δ 2 * A1 ^ 2) * (δ 0 * δ 1 * A3 ^ 2) * F1 * F3⁻¹ by ring, hA1sq, hA2sq, hA3sq]
    field_simp [hF10.ne', hF30]; ring
  · rw [show (A2 * jacobiSn k (ν / 2)) *
        (δ 1 * A1 * A3 * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) =
      (A1 * A2 * A3) * δ 1 *
        (jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) by ring]
    exact mul_pos (mul_pos hsign hδ1) hscd
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hδ0.ne hδ1.ne') h1F1)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsnsq, hcnsq, hdnsq,
      show δ 0 * δ 1 * (1 - F1) ^ 2 * (A3 ^ 2 * (k ^ 2) ^ 2 * (1 - F1) * F1) =
        (δ 0 * δ 1 * A3 ^ 2) * ((1 - F1) * k ^ 2) ^ 2 * (1 - F1) * F1 by ring,
      show δ 0 * δ 1 * (1 - F1) ^ 2 * ((-δ 2) ^ 2 * A1 ^ 2 * A2 ^ 2 * F3⁻¹) =
        (1 - F1) ^ 2 * (δ 1 * δ 2 * A1 ^ 2) * (δ 2 * δ 0 * A2 ^ 2) * F3⁻¹ by ring,
      hA1sq, hA2sq, hA3sq, hksq]
    field_simp [hF10.ne', hF30]; ring
  · rw [show (A3 * k ^ 2 * jacobiSn k (ν / 2) * jacobiCn k (ν / 2)) *
        (-δ 2 * A1 * A2 * jacobiDn k (ν / 2)) =
      (A1 * A2 * A3) * (-δ 2) * k ^ 2 *
        (jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) by ring]
    exact mul_pos (mul_pos (mul_pos hsign (neg_pos.2 hδ2)) hkpos) hscd

/-- Half-step identities in Case (b) for signed amplitudes with `0 < B1 * B2 * B3`. -/
theorem halfStep_identities_b {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) :
    let k := modB F1 F3; let ν := ellipticStepB F1 F3
    B1 * k ^ 2 * jacobiSn k (ν / 2) * jacobiCn k (ν / 2) = -δ 0 * B2 * B3 * jacobiDn k (ν / 2) ∧
    B2 * jacobiSn k (ν / 2) = δ 1 * B1 * B3 * jacobiCn k (ν / 2) * jacobiDn k (ν / 2) ∧
    B3 * jacobiSn k (ν / 2) * jacobiDn k (ν / 2) = -δ 2 * B1 * B2 * jacobiCn k (ν / 2) := by
  obtain ⟨hδ0, hδ1, hδ2⟩ := (hasStandardSigns_iff δ).1 hδ
  rcases hP with ⟨hB1sq, hB2sq, hB3sq, hksq⟩
  obtain ⟨_, hsn0, hcn0, hdn0, hsnsq, hcnsq, hdnsq⟩ := ellipticStepB_spec hF10 hF11 hF3 hcase
  set k := modB F1 F3; set ν := ellipticStepB F1 F3
  have hF30 : F3 ≠ 0 := by linarith
  have h1F3 : (1 - F3⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [inv_lt_one_of_one_lt₀ hF3])
  have hkpos : 0 < k ^ 2 := modB_sq_pos hF11 hF3
  have hscd : 0 < jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2) :=
    mul_pos (mul_pos hsn0 hcn0) hdn0
  refine ⟨eq_of_sq_eq_of_mul_pos ?_ ?_, eq_of_sq_eq_of_mul_pos ?_ ?_,
    eq_of_sq_eq_of_mul_pos ?_ ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hδ1.ne' hδ2.ne) h1F3)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsnsq, hcnsq, hdnsq,
      show δ 1 * δ 2 * (1 - F3⁻¹) ^ 2 * (B1 ^ 2 * (k ^ 2) ^ 2 * (1 - F3⁻¹) * F3⁻¹) =
        (δ 1 * δ 2 * B1 ^ 2) * ((1 - F3⁻¹) * k ^ 2) ^ 2 * (1 - F3⁻¹) * F3⁻¹ by ring,
      show δ 1 * δ 2 * (1 - F3⁻¹) ^ 2 * ((-δ 0) ^ 2 * B2 ^ 2 * B3 ^ 2 * F1) =
        (1 - F3⁻¹) ^ 2 * (δ 0 * δ 2 * B2 ^ 2) * (δ 0 * δ 1 * B3 ^ 2) * F1 by ring,
      hB1sq, hB2sq, hB3sq, hksq]
    field_simp [hF10.ne', hF30]; ring
  · rw [show (B1 * k ^ 2 * jacobiSn k (ν / 2) * jacobiCn k (ν / 2)) *
        (-δ 0 * B2 * B3 * jacobiDn k (ν / 2)) =
      (B1 * B2 * B3) * (-δ 0) * k ^ 2 *
        (jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) by ring]
    exact mul_pos (mul_pos (mul_pos hsign (neg_pos.2 hδ0)) hkpos) hscd
  · apply mul_left_cancel₀ (mul_ne_zero hδ0.ne hδ2.ne)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsnsq, hcnsq, hdnsq,
      show δ 0 * δ 2 * (B2 ^ 2 * (1 - F3⁻¹)) = (δ 0 * δ 2 * B2 ^ 2) * (1 - F3⁻¹) by ring,
      show δ 0 * δ 2 * (δ 1 ^ 2 * B1 ^ 2 * B3 ^ 2 * F3⁻¹ * F1) =
        (δ 1 * δ 2 * B1 ^ 2) * (δ 0 * δ 1 * B3 ^ 2) * F3⁻¹ * F1 by ring, hB1sq, hB2sq, hB3sq]
    field_simp [hF10.ne', hF30]; ring
  · rw [show (B2 * jacobiSn k (ν / 2)) *
        (δ 1 * B1 * B3 * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) =
      (B1 * B2 * B3) * δ 1 *
        (jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) by ring]
    exact mul_pos (mul_pos hsign hδ1) hscd
  · apply mul_left_cancel₀ (mul_ne_zero hδ0.ne hδ1.ne')
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsnsq, hcnsq, hdnsq,
      show δ 0 * δ 1 * (B3 ^ 2 * (1 - F3⁻¹) * F1) = (δ 0 * δ 1 * B3 ^ 2) * (1 - F3⁻¹) * F1 by ring,
      show δ 0 * δ 1 * ((-δ 2) ^ 2 * B1 ^ 2 * B2 ^ 2 * F3⁻¹) =
        (δ 1 * δ 2 * B1 ^ 2) * (δ 0 * δ 2 * B2 ^ 2) * F3⁻¹ by ring, hB1sq, hB2sq, hB3sq]
    field_simp [hF10.ne', hF30]; ring
  · rw [show (B3 * jacobiSn k (ν / 2) * jacobiDn k (ν / 2)) *
        (-δ 2 * B1 * B2 * jacobiCn k (ν / 2)) =
      (B1 * B2 * B3) * (-δ 2) *
        (jacobiSn k (ν / 2) * jacobiCn k (ν / 2) * jacobiDn k (ν / 2)) by ring]
    exact mul_pos (mul_pos hsign (neg_pos.2 hδ2)) hscd

/-- Positivity of `detDenom δ` along the Case (a) parametrized curve. -/
theorem detDenom_paramA_pos {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 k : ℝ}
    (hδ : HasStandardSigns δ) (hF3 : 1 < F3) (hP : IsParamASq δ F1 F3 A1 A2 A3 k)
    (comp : Bool) (u : ℝ) : 0 < detDenom δ (paramA A1 A2 A3 k comp u) := by
  apply detDenom_pos_of_standardSigns hδ
  have hsq : paramA A1 A2 A3 k comp u 1 ^ 2 = A2 ^ 2 * jacobiSn k u ^ 2 := by
    cases comp <;> simp <;> ring
  have hle : jacobiSn k u ^ 2 ≤ 1 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k u, sq_nonneg (jacobiCn k u)]
  have hA2 : δ 0 * δ 2 * A2 ^ 2 = 1 - F3⁻¹ := by linarith [hP.2.1]
  have h1F3 : 0 ≤ 1 - F3⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hF3]
  have hprod : δ 0 * δ 2 * paramA A1 A2 A3 k comp u 1 ^ 2 ≤ 1 - F3⁻¹ := by
    rw [hsq, ← mul_assoc, hA2]; nlinarith
  linarith [inv_pos.2 (show 0 < F3 by linarith)]

/-- Positivity of `detDenom δ` along the Case (b) parametrized curve. -/
theorem detDenom_paramB_pos {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 k : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1)
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 k)
    (comp : Bool) (u : ℝ) : 0 < detDenom δ (paramB B1 B2 B3 k comp u) := by
  apply detDenom_pos_of_standardSigns hδ
  have hsq : paramB B1 B2 B3 k comp u 1 ^ 2 = B2 ^ 2 * jacobiSn k u ^ 2 := by
    cases comp <;> simp <;> ring
  have hle : jacobiSn k u ^ 2 ≤ 1 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k u, sq_nonneg (jacobiCn k u)]
  have hB2 := hP.2.1
  have hprod : δ 0 * δ 2 * paramB B1 B2 B3 k comp u 1 ^ 2 ≤ 1 - F1 := by
    rw [hsq, ← mul_assoc, hB2]; nlinarith
  linarith

/-- One step by `ellipticStepA` along `paramA` satisfies the discrete Euler top equations. -/
theorem isDETStep_paramA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (comp : Bool) (u : ℝ) :
    IsDETStep δ (paramA A1 A2 A3 (modA F1 F3) comp u)
      (paramA A1 A2 A3 (modA F1 F3) comp (u + ellipticStepA F1 F3)) := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  obtain ⟨hh1, hh2, hh3⟩ := halfStep_identities_a hδ hF10 hF11 hF3 hcase hP hsign
  set k := modA F1 F3; set ν := ellipticStepA F1 F3; set w := u + ν / 2
  have dc := jacobiCn_add_sub_jacobiCn_sub hk w (ν / 2)
  have ds := jacobiSn_add_sub_jacobiSn_sub hk w (ν / 2)
  have dd := jacobiDn_add_sub_jacobiDn_sub hk w (ν / 2)
  have psd := jacobiSn_add_mul_jacobiDn_sub_add hk w (ν / 2)
  have pcd := jacobiCn_add_mul_jacobiDn_sub_add hk w (ν / 2)
  have pcs := jacobiCn_add_mul_jacobiSn_sub_add hk w (ν / 2)
  rw [isDETStep_iff, show u + ν = w + ν / 2 by dsimp [w]; ring,
    show u = w - ν / 2 by dsimp [w]; ring]
  have e0 : A1 * jacobiCn k (w + ν / 2) - A1 * jacobiCn k (w - ν / 2) =
      δ 0 * (A2 * A3) * (jacobiSn k (w + ν / 2) * jacobiDn k (w - ν / 2) +
        jacobiSn k (w - ν / 2) * jacobiDn k (w + ν / 2)) := by
    rw [psd, show A1 * jacobiCn k (w + ν / 2) - A1 * jacobiCn k (w - ν / 2) =
      A1 * (jacobiCn k (w + ν / 2) - jacobiCn k (w - ν / 2)) by ring, dc,
      show A1 * (-2 * jacobiSn k w * jacobiDn k w * jacobiSn k (ν / 2) * jacobiDn k (ν / 2) /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2)) =
        -2 * (A1 * jacobiSn k (ν / 2) * jacobiDn k (ν / 2)) * jacobiSn k w * jacobiDn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2) by ring, hh1]; ring
  have e1 : A2 * jacobiSn k (w + ν / 2) - A2 * jacobiSn k (w - ν / 2) =
      δ 1 * (A1 * A3) * (jacobiCn k (w + ν / 2) * jacobiDn k (w - ν / 2) +
        jacobiCn k (w - ν / 2) * jacobiDn k (w + ν / 2)) := by
    rw [pcd, show A2 * jacobiSn k (w + ν / 2) - A2 * jacobiSn k (w - ν / 2) =
      A2 * (jacobiSn k (w + ν / 2) - jacobiSn k (w - ν / 2)) by ring, ds,
      show A2 * (2 * jacobiSn k (ν / 2) * jacobiCn k w * jacobiDn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2)) =
        2 * (A2 * jacobiSn k (ν / 2)) * jacobiCn k w * jacobiDn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2) by ring, hh2]; ring
  have e2 : A3 * jacobiDn k (w + ν / 2) - A3 * jacobiDn k (w - ν / 2) =
      δ 2 * (A1 * A2) * (jacobiCn k (w + ν / 2) * jacobiSn k (w - ν / 2) +
        jacobiCn k (w - ν / 2) * jacobiSn k (w + ν / 2)) := by
    rw [pcs, show A3 * jacobiDn k (w + ν / 2) - A3 * jacobiDn k (w - ν / 2) =
      A3 * (jacobiDn k (w + ν / 2) - jacobiDn k (w - ν / 2)) by ring, dd,
      show A3 * (-2 * k ^ 2 * jacobiSn k w * jacobiCn k w * jacobiSn k (ν / 2) *
        jacobiCn k (ν / 2) / (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2)) =
        -2 * (A3 * k ^ 2 * jacobiSn k (ν / 2) * jacobiCn k (ν / 2)) * jacobiSn k w * jacobiCn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2) by ring, hh3]; ring
  cases comp <;> simp only [paramA_zero, paramA_one, paramA_two, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨by linear_combination e0, by linear_combination -e1, by linear_combination -e2⟩
  · exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2⟩

/-- One step by `ellipticStepB` along `paramB` satisfies the discrete Euler top equations. -/
theorem isDETStep_paramB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (comp : Bool) (u : ℝ) :
    IsDETStep δ (paramB B1 B2 B3 (modB F1 F3) comp u)
      (paramB B1 B2 B3 (modB F1 F3) comp (u + ellipticStepB F1 F3)) := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  obtain ⟨hh1, hh2, hh3⟩ := halfStep_identities_b hδ hF10 hF11 hF3 hcase hP hsign
  set k := modB F1 F3; set ν := ellipticStepB F1 F3; set w := u + ν / 2
  have dc := jacobiCn_add_sub_jacobiCn_sub hk w (ν / 2)
  have ds := jacobiSn_add_sub_jacobiSn_sub hk w (ν / 2)
  have dd := jacobiDn_add_sub_jacobiDn_sub hk w (ν / 2)
  have psd := jacobiSn_add_mul_jacobiDn_sub_add hk w (ν / 2)
  have pcd := jacobiCn_add_mul_jacobiDn_sub_add hk w (ν / 2)
  have pcs := jacobiCn_add_mul_jacobiSn_sub_add hk w (ν / 2)
  rw [isDETStep_iff, show u + ν = w + ν / 2 by dsimp [w]; ring,
    show u = w - ν / 2 by dsimp [w]; ring]
  have e0 : B1 * jacobiDn k (w + ν / 2) - B1 * jacobiDn k (w - ν / 2) =
      δ 0 * (B2 * B3) * (jacobiCn k (w + ν / 2) * jacobiSn k (w - ν / 2) +
        jacobiCn k (w - ν / 2) * jacobiSn k (w + ν / 2)) := by
    rw [pcs, show B1 * jacobiDn k (w + ν / 2) - B1 * jacobiDn k (w - ν / 2) =
      B1 * (jacobiDn k (w + ν / 2) - jacobiDn k (w - ν / 2)) by ring, dd,
      show B1 * (-2 * k ^ 2 * jacobiSn k w * jacobiCn k w * jacobiSn k (ν / 2) *
        jacobiCn k (ν / 2) / (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2)) =
        -2 * (B1 * k ^ 2 * jacobiSn k (ν / 2) * jacobiCn k (ν / 2)) * jacobiSn k w * jacobiCn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2) by ring, hh1]; ring
  have e1 : B2 * jacobiSn k (w + ν / 2) - B2 * jacobiSn k (w - ν / 2) =
      δ 1 * (B1 * B3) * (jacobiCn k (w + ν / 2) * jacobiDn k (w - ν / 2) +
        jacobiCn k (w - ν / 2) * jacobiDn k (w + ν / 2)) := by
    rw [pcd, show B2 * jacobiSn k (w + ν / 2) - B2 * jacobiSn k (w - ν / 2) =
      B2 * (jacobiSn k (w + ν / 2) - jacobiSn k (w - ν / 2)) by ring, ds,
      show B2 * (2 * jacobiSn k (ν / 2) * jacobiCn k w * jacobiDn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2)) =
        2 * (B2 * jacobiSn k (ν / 2)) * jacobiCn k w * jacobiDn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2) by ring, hh2]; ring
  have e2 : B3 * jacobiCn k (w + ν / 2) - B3 * jacobiCn k (w - ν / 2) =
      δ 2 * (B1 * B2) * (jacobiSn k (w + ν / 2) * jacobiDn k (w - ν / 2) +
        jacobiSn k (w - ν / 2) * jacobiDn k (w + ν / 2)) := by
    rw [psd, show B3 * jacobiCn k (w + ν / 2) - B3 * jacobiCn k (w - ν / 2) =
      B3 * (jacobiCn k (w + ν / 2) - jacobiCn k (w - ν / 2)) by ring, dc,
      show B3 * (-2 * jacobiSn k w * jacobiDn k w * jacobiSn k (ν / 2) * jacobiDn k (ν / 2) /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2)) =
        -2 * (B3 * jacobiSn k (ν / 2) * jacobiDn k (ν / 2)) * jacobiSn k w * jacobiDn k w /
        (1 - k ^ 2 * jacobiSn k w ^ 2 * jacobiSn k (ν / 2) ^ 2) by ring, hh3]; ring
  cases comp <;> simp only [paramB_zero, paramB_one, paramB_two, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨by linear_combination -e0, by linear_combination -e1, by linear_combination e2⟩
  · exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2⟩

/-- Explicit birational step of `discreteEulerTop` in Case (a) shifts `u` by `ellipticStepA`. -/
theorem discreteEulerTop_paramA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (comp : Bool) (u : ℝ) :
    discreteEulerTop δ (paramA A1 A2 A3 (modA F1 F3) comp u) =
      paramA A1 A2 A3 (modA F1 F3) comp (u + ellipticStepA F1 F3) :=
  ((isDETStep_iff_eq_discreteEulerTop (detDenom_paramA_pos hδ hF3 hP comp u).ne').1
    (isDETStep_paramA hδ hF10 hF11 hF3 hcase hP hsign comp u)).symm

/-- Explicit birational step of `discreteEulerTop` in Case (b) shifts `u` by `ellipticStepB`. -/
theorem discreteEulerTop_paramB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (comp : Bool) (u : ℝ) :
    discreteEulerTop δ (paramB B1 B2 B3 (modB F1 F3) comp u) =
      paramB B1 B2 B3 (modB F1 F3) comp (u + ellipticStepB F1 F3) :=
  ((isDETStep_iff_eq_discreteEulerTop (detDenom_paramB_pos hδ hF10 hF11 hP comp u).ne').1
    (isDETStep_paramB hδ hF10 hF11 hF3 hcase hP hsign comp u)).symm

/-- `n`-step iterate of `discreteEulerTop` in Case (a) shifts `u_0` by `n * ellipticStepA`. -/
theorem discreteEulerTop_iterate_paramA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (comp : Bool) (u0 : ℝ) (n : ℕ) :
    (discreteEulerTop δ)^[n] (paramA A1 A2 A3 (modA F1 F3) comp u0) =
      paramA A1 A2 A3 (modA F1 F3) comp (u0 + n * ellipticStepA F1 F3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      discreteEulerTop_paramA hδ hF10 hF11 hF3 hcase hP hsign comp]
    congr 1; push_cast; ring

/-- `n`-step iterate of `discreteEulerTop` in Case (b) shifts `u_0` by `n * ellipticStepB`. -/
theorem discreteEulerTop_iterate_paramB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (comp : Bool) (u0 : ℝ) (n : ℕ) :
    (discreteEulerTop δ)^[n] (paramB B1 B2 B3 (modB F1 F3) comp u0) =
      paramB B1 B2 B3 (modB F1 F3) comp (u0 + n * ellipticStepB F1 F3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      discreteEulerTop_paramB hδ hF10 hF11 hF3 hcase hP hsign comp]
    congr 1; push_cast; ring

/-- Reversed-orientation symmetry between `paramA ... comp u_0` and `paramA ... (!comp) (-u_0)`. -/
theorem paramA_neg_not_and_discreteEulerTop (δ : Fin 3 → ℝ) (A1 A2 A3 k : ℝ)
    (comp : Bool) (u0 : ℝ) :
    let X := paramA A1 A2 A3 k comp u0
    let Xhat := paramA A1 A2 A3 k (!comp) (-u0)
    Xhat = ![X 0, X 1, -X 2] ∧
    discreteEulerTop δ Xhat =
      ![discreteEulerTop (-δ) X 0, discreteEulerTop (-δ) X 1, -discreteEulerTop (-δ) X 2] := by
  have hXhat : paramA A1 A2 A3 k (!comp) (-u0) =
      ![paramA A1 A2 A3 k comp u0 0, paramA A1 A2 A3 k comp u0 1,
        -paramA A1 A2 A3 k comp u0 2] := by
    ext i; fin_cases i <;> cases comp <;>
      simp [paramA_zero, paramA_one, paramA_two, jacobiCn_neg, jacobiSn_neg, jacobiDn_neg]
  exact ⟨hXhat, by rw [hXhat, discreteEulerTop_reflect_z]⟩

/-- Reversed-orientation symmetry between `paramB ... comp u_0` and `paramB ... (!comp) (-u_0)`. -/
theorem paramB_neg_not_and_discreteEulerTop (δ : Fin 3 → ℝ) (B1 B2 B3 k : ℝ)
    (comp : Bool) (u0 : ℝ) :
    let X := paramB B1 B2 B3 k comp u0
    let Xhat := paramB B1 B2 B3 k (!comp) (-u0)
    Xhat = ![-X 0, X 1, X 2] ∧
    discreteEulerTop δ Xhat =
      ![-discreteEulerTop (-δ) X 0, discreteEulerTop (-δ) X 1, discreteEulerTop (-δ) X 2] := by
  have hXhat : paramB B1 B2 B3 k (!comp) (-u0) =
      ![-paramB B1 B2 B3 k comp u0 0, paramB B1 B2 B3 k comp u0 1,
        paramB B1 B2 B3 k comp u0 2] := by
    ext i; fin_cases i <;> cases comp <;>
      simp [paramB_zero, paramB_one, paramB_two, jacobiCn_neg, jacobiSn_neg, jacobiDn_neg]
  exact ⟨hXhat, by rw [hXhat, discreteEulerTop_reflect_x]⟩

end Papers.arxiv_2206_12003

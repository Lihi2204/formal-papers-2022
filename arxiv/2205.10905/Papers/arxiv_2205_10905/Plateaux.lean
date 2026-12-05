module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v1), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm.Series
public import Papers.arxiv_2205_10905.CDD
public import Papers.arxiv_2205_10905.Cosets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TBA UV and IR Plateaux Equations, Central Charges, and ADE Formulation

Formalization of Section 4.2 (eqs. (964)–(1090)) and the general ADE incidence-matrix plateaux
rewriting (eq. (1349)) from Ahn and LeClair, *On the classification of UV completions of integrable
$T \bar{T}$ deformations of CFT*, arXiv:2205.10905 (v1).

## Main declarations

* `IsPlateauxIR`, `IsPlateauxUV`, `isPlateauxUV_zero_iff_isPlateauxIR`: IR and UV TBA plateaux
  equations for $\hat{x}_a = e^{\hat{\varepsilon}_a} > 0$.
* `cIRFromY`, `cIR`, `cUVFromY`, `cUV`, `cUVFromY_eq_six_div_pi_sq`: Rogers-dilogarithm
  formulas for $c_{\mathrm{IR}}$ and $c_{\mathrm{UV}}$.
* `cIR_nonneg`, `cIR_le_rank`, `cIR_lt_rank`, `cUVFromY_le_saturated`, `cIR_le_cUV_of_le`:
  central-charge bounds and monotonicity comparison ($c$-theorem check).
* `khatFromCDD`, `khatFromCDD_eq`, `khatFromCDD_eq_of_Ioo`: half-integrality of integrated
  massless CDD kernels built from $T_\beta$ and $F_\gamma$ factors.
* `not_isPlateauxUV_saturated`, `cUVFromY_saturated`, `two_mul_rank_sub_gkoCosetCentralCharge_one`,
  `cUVFromY_saturated_coset`: saturation limit $K + \hat{K}_0 = 1$ and $2\,\mathrm{rank}\,G -
  c([G]_1) = c(G_2)$.
* `isPlateauxUV_diagonal_iff`, `cUV_diagonal`, `cUV_diagonal_eq_parafermion`: diagonal solution
  $\hat{K} = -K$, $\hat{x}_a = 1$, and $c_{\mathrm{UV}} = c(\mathrm{Pf}_2) = c(G_2) - c(G_1)$.
* `IsZeroRowSum`, `prod_rpow_eq_one_of_const`, `isPlateauxUV_add_of_const`,
  `isPlateauxUV_add_of_eq_on_support`: null-eigenvector matrix $H$ invariance.
* `adeK`, `adeKhat0`, `adeKhat0_eq_one_sub_adeK`, `two_sub_mul_adeK`, `two_sub_mul_adeKhat0`,
  `isPlateauxUV_ade_iff`: ADE incidence-matrix formulation of $K$, $\hat{K}_0$, and eq. (1349).

## Source correspondence

* Section 4.2, eqs. (964)–(1090) of `AhnAndreFINAL2.tex`: all core plateaux definitions, bounds,
  half-integrality, saturation, diagonal, null-eigenvector invariance, and `adeK`/`adeKhat0`.
* Section 6.2, eq. (1349) of `AhnAndreFINAL2.tex`: `isPlateauxUV_ade_iff`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

/-! ### Plateaux Equations and Central Charges (eqs. (964)–(1013)) -/

/-- The IR TBA plateaux equations `(x a)⁻¹ = ∏ b, (1 + (x b)⁻¹) ^ (K a b)` with `0 < x a`
(eq. (964)). -/
def IsPlateauxIR {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ a, 0 < x a) ∧ (∀ a, (x a)⁻¹ = ∏ b, (1 + (x b)⁻¹) ^ (K a b))

theorem isPlateauxIR_def {n : ℕ} :
    (IsPlateauxIR : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → Prop) =
      fun K x ↦ (∀ a, 0 < x a) ∧ (∀ a, (x a)⁻¹ = ∏ b, (1 + (x b)⁻¹) ^ (K a b)) :=
  (rfl)

@[simp]
theorem isPlateauxIR_iff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    IsPlateauxIR K x ↔
      (∀ a, 0 < x a) ∧ (∀ a, (x a)⁻¹ = ∏ b, (1 + (x b)⁻¹) ^ (K a b)) :=
  (Iff.rfl)

/-- The UV TBA plateaux equations `(xhat a)⁻¹ = ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + Khat a b)`
with `0 < xhat a` (eq. (990)). -/
def IsPlateauxUV {n : ℕ} (K Khat : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℝ) : Prop :=
  (∀ a, 0 < xhat a) ∧ (∀ a, (xhat a)⁻¹ = ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + Khat a b))

theorem isPlateauxUV_def {n : ℕ} :
    (IsPlateauxUV :
        Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → Prop) =
      fun K Khat xhat ↦
        (∀ a, 0 < xhat a) ∧ (∀ a, (xhat a)⁻¹ = ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + Khat a b)) :=
  (rfl)

@[simp]
theorem isPlateauxUV_iff {n : ℕ} (K Khat : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℝ) :
    IsPlateauxUV K Khat xhat ↔
      (∀ a, 0 < xhat a) ∧ (∀ a, (xhat a)⁻¹ = ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + Khat a b)) :=
  (Iff.rfl)

/-- Turning off `Khat` reduces the UV plateaux equations to the IR plateaux equations. -/
theorem isPlateauxUV_zero_iff_isPlateauxIR {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    IsPlateauxUV K 0 x ↔ IsPlateauxIR K x := by
  simp only [isPlateauxUV_iff, isPlateauxIR_iff, Matrix.zero_apply, add_zero]

/-- IR central charge from `y a = (1 + x a)⁻¹`: `(6 / π^2) ∑ a, L(y a)` (eq. (976)). -/
def cIRFromY {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (6 / Real.pi ^ 2) * ∑ a, Real.rogersDilogarithm (y a)

theorem cIRFromY_def {n : ℕ} :
    (cIRFromY : (Fin n → ℝ) → ℝ) = fun y ↦
      (6 / Real.pi ^ 2) * ∑ a, Real.rogersDilogarithm (y a) :=
  (rfl)

@[simp]
theorem cIRFromY_apply {n : ℕ} (y : Fin n → ℝ) :
    cIRFromY y = (6 / Real.pi ^ 2) * ∑ a, Real.rogersDilogarithm (y a) :=
  (rfl)

/-- IR central charge `c_{IR} = (6 / π^2) ∑ a, L((1 + x a)⁻¹)` (eq. (976)). -/
def cIR {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  cIRFromY (fun a ↦ (1 + x a)⁻¹)

theorem cIR_def {n : ℕ} :
    (cIR : (Fin n → ℝ) → ℝ) = fun x ↦ cIRFromY (fun a ↦ (1 + x a)⁻¹) :=
  (rfl)

@[simp]
theorem cIR_apply {n : ℕ} (x : Fin n → ℝ) :
    cIR x = cIRFromY (fun a ↦ (1 + x a)⁻¹) :=
  (rfl)

/-- UV central charge from `y a = (1 + xhat a)⁻¹`: `(12 / π^2) ∑ a, L(y a) - c_{IR}` (eq. (1013)).
-/
def cUVFromY {n : ℕ} (y x : Fin n → ℝ) : ℝ :=
  (12 / Real.pi ^ 2) * ∑ a, Real.rogersDilogarithm (y a) - cIR x

theorem cUVFromY_def {n : ℕ} :
    (cUVFromY : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) = fun y x ↦
      (12 / Real.pi ^ 2) * ∑ a, Real.rogersDilogarithm (y a) - cIR x :=
  (rfl)

@[simp]
theorem cUVFromY_apply {n : ℕ} (y x : Fin n → ℝ) :
    cUVFromY y x = (12 / Real.pi ^ 2) * ∑ a, Real.rogersDilogarithm (y a) - cIR x :=
  (rfl)

/-- UV central charge `c_{UV} = (12 / π^2) ∑ a, L((1 + xhat a)⁻¹) - c_{IR}` (eq. (1013)). -/
def cUV {n : ℕ} (xhat x : Fin n → ℝ) : ℝ :=
  cUVFromY (fun a ↦ (1 + xhat a)⁻¹) x

theorem cUV_def {n : ℕ} :
    (cUV : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) = fun xhat x ↦
      cUVFromY (fun a ↦ (1 + xhat a)⁻¹) x :=
  (rfl)

@[simp]
theorem cUV_apply {n : ℕ} (xhat x : Fin n → ℝ) :
    cUV xhat x = cUVFromY (fun a ↦ (1 + xhat a)⁻¹) x :=
  (rfl)

/-- Equivalence of the two forms of `c_{UV}` in eq. (1013). -/
theorem cUVFromY_eq_six_div_pi_sq {n : ℕ} (y x : Fin n → ℝ) :
    cUVFromY y x =
      (6 / Real.pi ^ 2) *
        ∑ a, (2 * Real.rogersDilogarithm (y a) - Real.rogersDilogarithm ((1 + x a)⁻¹)) := by
  rw [cUVFromY_apply, cIR_apply, cIRFromY_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### Central-Charge Bounds and $c$-Theorem Monotonicity Check -/

private lemma inv_one_add_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    (1 + t)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ 1 + t := by linarith
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩

private lemma inv_one_add_mem_Ioo {t : ℝ} (ht : 0 < t) :
    (1 + t)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) < 1 + t := by linarith
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h1⟩

/-- Nonnegativity of `c_{IR}` whenever `0 ≤ x a` for all `a`. -/
theorem cIR_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ a, 0 ≤ x a) : 0 ≤ cIR x := by
  rw [cIR_apply, cIRFromY_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ ?_)
  obtain ⟨h0, h1⟩ := inv_one_add_mem_Icc (hx a)
  exact Real.rogersDilogarithm_nonneg h0 h1

/-- Upper bound `c_{IR} ≤ n` whenever `0 ≤ x a` for all `a`. -/
theorem cIR_le_rank {n : ℕ} {x : Fin n → ℝ} (hx : ∀ a, 0 ≤ x a) : cIR x ≤ (n : ℝ) := by
  rw [cIR_apply, cIRFromY_apply]
  have hsum : ∑ a : Fin n, Real.rogersDilogarithm ((1 + x a)⁻¹) ≤
      (n : ℝ) * (Real.pi ^ 2 / 6) := by
    calc
      ∑ a : Fin n, Real.rogersDilogarithm ((1 + x a)⁻¹)
        ≤ ∑ _a : Fin n, Real.pi ^ 2 / 6 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hm := inv_one_add_mem_Icc (hx a)
          simpa only [Real.rogersDilogarithm_one] using
            Real.strictMonoOn_rogersDilogarithm.monotoneOn hm ⟨zero_le_one, le_rfl⟩ hm.2
      _ = (n : ℝ) * (Real.pi ^ 2 / 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 6 / Real.pi ^ 2)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (6 / Real.pi ^ 2) * ∑ a : Fin n, Real.rogersDilogarithm ((1 + x a)⁻¹)
      ≤ (6 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 / 6)) := hmul
    _ = (n : ℝ) := by field_simp [hpi]

/-- Strict upper bound `c_{IR} < n` when `0 < n` and `0 < x a` for all `a`. -/
theorem cIR_lt_rank {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ a, 0 < x a) :
    cIR x < (n : ℝ) := by
  rw [cIR_apply, cIRFromY_apply]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : ∑ a : Fin n, Real.rogersDilogarithm ((1 + x a)⁻¹) <
      (n : ℝ) * (Real.pi ^ 2 / 6) := by
    calc
      ∑ a : Fin n, Real.rogersDilogarithm ((1 + x a)⁻¹)
        < ∑ _a : Fin n, Real.pi ^ 2 / 6 := by
          refine Finset.sum_lt_sum_of_nonempty hne fun a _ ↦ ?_
          obtain ⟨h0, h1⟩ := inv_one_add_mem_Ioo (hx a)
          exact Real.rogersDilogarithm_lt_pi_sq_div_six h0.le h1
      _ = (n : ℝ) * (Real.pi ^ 2 / 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  have hmul := mul_lt_mul_of_pos_left hsum hpos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (6 / Real.pi ^ 2) * ∑ a : Fin n, Real.rogersDilogarithm ((1 + x a)⁻¹)
      < (6 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 / 6)) := hmul
    _ = (n : ℝ) := by field_simp [hpi]

/-- Upper bound `c_{UV} ≤ 2 * n - c_{IR}` for any `y a ∈ [0, 1]` (eq. (1036)). -/
theorem cUVFromY_le_saturated {n : ℕ} {y x : Fin n → ℝ} (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    cUVFromY y x ≤ 2 * (n : ℝ) - cIR x := by
  rw [cUVFromY_apply]
  have hsum : ∑ a : Fin n, Real.rogersDilogarithm (y a) ≤ (n : ℝ) * (Real.pi ^ 2 / 6) := by
    calc
      ∑ a : Fin n, Real.rogersDilogarithm (y a)
        ≤ ∑ _a : Fin n, Real.pi ^ 2 / 6 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          simpa only [Real.rogersDilogarithm_one] using
            Real.strictMonoOn_rogersDilogarithm.monotoneOn
              (hy a) ⟨zero_le_one, le_rfl⟩ (hy a).2
      _ = (n : ℝ) * (Real.pi ^ 2 / 6) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 12 / Real.pi ^ 2)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hbound : (12 / Real.pi ^ 2) * ∑ a : Fin n, Real.rogersDilogarithm (y a) ≤ 2 * (n : ℝ) := by
    calc
      (12 / Real.pi ^ 2) * ∑ a : Fin n, Real.rogersDilogarithm (y a)
        ≤ (12 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 / 6)) := hmul
      _ = 2 * (n : ℝ) := by field_simp [hpi]; ring
  linarith

/-- Specialization of `cUVFromY_le_saturated` to `cUV xhat x` for `0 ≤ xhat a`. -/
theorem cUV_le_saturated {n : ℕ} {xhat x : Fin n → ℝ} (hxhat : ∀ a, 0 ≤ xhat a) :
    cUV xhat x ≤ 2 * (n : ℝ) - cIR x := by
  rw [cUV_apply]
  exact cUVFromY_le_saturated fun a ↦ inv_one_add_mem_Icc (hxhat a)

/-- Monotonicity comparison ($c$-theorem check): if `0 ≤ xhat a ≤ x a`, then `c_{IR} ≤ c_{UV}`.
-/
theorem cIR_le_cUV_of_le {n : ℕ} {xhat x : Fin n → ℝ}
    (h : ∀ a, 0 ≤ xhat a ∧ xhat a ≤ x a) : cIR x ≤ cUV xhat x := by
  have hc : cIR x ≤ cIR xhat := by
    rw [cIR_apply, cIRFromY_apply, cIR_apply, cIRFromY_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
    have hmem1 := inv_one_add_mem_Icc (le_trans (h a).1 (h a).2)
    have hmem2 := inv_one_add_mem_Icc (h a).1
    have hinv : (1 + x a)⁻¹ ≤ (1 + xhat a)⁻¹ :=
      inv_anti₀ (by linarith [(h a).1]) (by linarith [(h a).2])
    exact Real.strictMonoOn_rogersDilogarithm.monotoneOn hmem1 hmem2 hinv
  have hcu : cUV xhat x = 2 * cIR xhat - cIR x := by
    simp only [cUV_apply, cUVFromY_apply, cIR_apply, cIRFromY_apply]
    ring
  linarith

/-! ### Half-Integrality of $\hat{K}$ from CDD Factors (eq. (1003)) -/

private lemma integrable_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrable_zero ℝ ℝ MeasureTheory.volume
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    (∫ θ, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hmem : ∀ i ∈ s, MeasureTheory.Integrable (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fun s hmem), ih hmem]

/-- Integrated massless right-left kernel built from finite sets of $T_\beta$ (`sT`) and $F_\gamma$
(`sF`) CDD factors (eqs. (995), (1003)). -/
def khatFromCDD (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∫ θ : ℝ, ((∑ j ∈ sT, kernelT (β j) θ) + (∑ k ∈ sF, kernelF (γ k) θ)) / (2 * Real.pi)

theorem khatFromCDD_def :
    khatFromCDD = fun sT β sF γ ↦
      ∫ θ : ℝ, ((∑ j ∈ sT, kernelT (β j) θ) + (∑ k ∈ sF, kernelF (γ k) θ)) / (2 * Real.pi) :=
  (rfl)

@[simp]
theorem khatFromCDD_apply (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ) :
    khatFromCDD sT β sF γ =
      ∫ θ : ℝ, ((∑ j ∈ sT, kernelT (β j) θ) + (∑ k ∈ sF, kernelF (γ k) θ)) / (2 * Real.pi) :=
  (rfl)

/-- Half-integrality of `khatFromCDD` in additive form when `0 < sin(πγ)` on `sF`. -/
theorem khatFromCDD_eq_add (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ)
    (hsin : ∀ k ∈ sF, 0 < Real.sin (Real.pi * γ k)) :
    khatFromCDD sT β sF γ = (sT.card : ℝ) / 2 + (sF.card : ℝ) := by
  rw [khatFromCDD_apply]
  have hT_int : ∀ j ∈ sT, MeasureTheory.Integrable (fun θ ↦ kernelT (β j) θ / (2 * Real.pi)) :=
    fun j _ ↦ (integrable_kernelT (β j)).div_const (2 * Real.pi)
  have hF_int : ∀ k ∈ sF, MeasureTheory.Integrable (fun θ ↦ kernelF (γ k) θ / (2 * Real.pi)) :=
    fun k hk ↦ (integrable_kernelF (γ k) (hsin k hk).ne').div_const (2 * Real.pi)
  have hrewrite :
      (fun θ : ℝ ↦ ((∑ j ∈ sT, kernelT (β j) θ) + (∑ k ∈ sF, kernelF (γ k) θ)) / (2 * Real.pi)) =
        fun θ : ℝ ↦
          (∑ j ∈ sT, kernelT (β j) θ / (2 * Real.pi)) +
            (∑ k ∈ sF, kernelF (γ k) θ / (2 * Real.pi)) := by
    ext θ
    rw [add_div, Finset.sum_div, Finset.sum_div]
  rw [hrewrite, MeasureTheory.integral_add (integrable_sum_fun sT hT_int)
      (integrable_sum_fun sF hF_int),
    integral_sum_fun sT hT_int, integral_sum_fun sF hF_int]
  have hT_sum : ∑ j ∈ sT, ∫ θ : ℝ, kernelT (β j) θ / (2 * Real.pi) = (sT.card : ℝ) / 2 := by
    calc
      ∑ j ∈ sT, ∫ θ : ℝ, kernelT (β j) θ / (2 * Real.pi)
        = ∑ _j ∈ sT, (1 / 2 : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ integral_kernelT (β j)
      _ = (sT.card : ℝ) / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hF_sum : ∑ k ∈ sF, ∫ θ : ℝ, kernelF (γ k) θ / (2 * Real.pi) = (sF.card : ℝ) := by
    calc
      ∑ k ∈ sF, ∫ θ : ℝ, kernelF (γ k) θ / (2 * Real.pi)
        = ∑ _k ∈ sF, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [integral_kernelF (γ k) (hsin k hk).ne',
            ite_eq_left_iff.mpr fun h ↦ absurd (hsin k hk) h]
      _ = (sF.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [hT_sum, hF_sum]

/-- Half-integrality of `khatFromCDD` as `J / 2` with `J = sT.card + 2 * sF.card` (eq. (1003)). -/
theorem khatFromCDD_eq (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ)
    (hsin : ∀ k ∈ sF, 0 < Real.sin (Real.pi * γ k)) :
    khatFromCDD sT β sF γ = ((sT.card + 2 * sF.card : ℕ) : ℝ) / 2 := by
  rw [khatFromCDD_eq_add sT β sF γ hsin]
  push_cast
  ring

/-- Half-integrality of `khatFromCDD` when every `γ k` with `k ∈ sF` lies in `(0, 1)`. -/
theorem khatFromCDD_eq_of_Ioo (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ)
    (hγ : ∀ k ∈ sF, 0 < γ k ∧ γ k < 1) :
    khatFromCDD sT β sF γ = ((sT.card + 2 * sF.card : ℕ) : ℝ) / 2 := by
  refine khatFromCDD_eq sT β sF γ fun k hk ↦ ?_
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hγ k hk).1)
    (mul_lt_of_lt_one_right Real.pi_pos (hγ k hk).2)

/-! ### Saturation Point and Diagonal Case (eqs. (1030)–(1052)) -/

/-- At the saturation point `Khat = 1 - K` (so `K + Khat = 1`), the plateaux equation
`(xhat a)⁻¹ = 1 + (xhat a)⁻¹` has no solution when `0 < n` (eq. (1030)). -/
theorem not_isPlateauxUV_saturated {n : ℕ} (hn : 0 < n)
    (K : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℝ) :
    ¬ IsPlateauxUV K (1 - K) xhat := by
  rintro ⟨_, heq⟩
  let a : Fin n := ⟨0, hn⟩
  have ha := heq a
  have hprod : ∏ b : Fin n, (1 + (xhat b)⁻¹) ^ (K a b + (1 - K) a b) = 1 + (xhat a)⁻¹ := by
    have hterm : ∀ b : Fin n,
        (1 + (xhat b)⁻¹) ^ (K a b + (1 - K) a b) =
          if b = a then 1 + (xhat b)⁻¹ else 1 := by
      intro b
      have hadd : K a b + (1 - K) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
        rw [Matrix.sub_apply]
        ring
      rw [hadd, Matrix.one_apply]
      by_cases hba : b = a
      · subst hba
        simp [Real.rpow_one]
      · have hab : a ≠ b := Ne.symm hba
        simp [hba, hab, Real.rpow_zero]
    simp_rw [hterm]
    simp [Finset.prod_ite_eq']
  rw [hprod] at ha
  linarith

/-- Saturated UV central charge `c_{UV} = 2 * n - c_{IR}` (eq. (1036)). -/
theorem cUVFromY_saturated {n : ℕ} (x : Fin n → ℝ) :
    cUVFromY (fun _ ↦ 1) x = 2 * (n : ℝ) - cIR x := by
  rw [cUVFromY_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Real.rogersDilogarithm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hpi]
  ring

/-- Universal coset-saturation identity for valid simply-laced Dynkin types:
`2 * rank G - c([G]_1) = c(G_2)`. -/
theorem two_mul_rank_sub_gkoCosetCentralCharge_one {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) :
    2 * (t.rank : ℝ) - gkoCosetCentralCharge t 1 = wzwCentralCharge t 2 := by
  rw [gkoCosetCentralCharge_one hv hsl, wzwCentralCharge_eq_of_isSimplyLaced hv hsl 2]
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have hden : 2 + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-- Saturated `c_{UV}` evaluated on an IR GKO coset `[G]_1` reproduces `c(G_2)`. -/
theorem cUVFromY_saturated_coset {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) {n : ℕ} (hn : n = t.rank)
    {x : Fin n → ℝ} (hx : cIR x = gkoCosetCentralCharge t 1) :
    cUVFromY (fun _ ↦ 1) x = wzwCentralCharge t 2 := by
  subst hn
  rw [cUVFromY_saturated, hx, two_mul_rank_sub_gkoCosetCentralCharge_one hv hsl]

/-- Diagonal case `Khat = -K`: the UV plateaux equations hold iff `xhat a = 1` for all `a`
(eq. (1047)). -/
theorem isPlateauxUV_diagonal_iff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℝ) :
    IsPlateauxUV K (-K) xhat ↔ ∀ a, xhat a = 1 := by
  rw [isPlateauxUV_iff]
  constructor
  · rintro ⟨_, heq⟩ a
    have ha := heq a
    have hprod : ∏ b : Fin n, (1 + (xhat b)⁻¹) ^ (K a b + (-K) a b) = 1 := by
      refine Finset.prod_eq_one fun b _ ↦ ?_
      rw [Matrix.neg_apply, add_neg_cancel, Real.rpow_zero]
    rw [hprod] at ha
    exact inv_eq_one.mp ha
  · intro hx
    refine ⟨fun a ↦ by rw [hx a]; positivity, fun a ↦ ?_⟩
    rw [hx a, inv_one]
    symm
    refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [Matrix.neg_apply, add_neg_cancel, Real.rpow_zero]

/-- Diagonal UV central charge `c_{UV} = n - c_{IR}` (eq. (1052)). -/
theorem cUV_diagonal {n : ℕ} (x : Fin n → ℝ) :
    cUV (fun _ ↦ (1 : ℝ)) x = (n : ℝ) - cIR x := by
  rw [cUV_apply, cUVFromY_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hhalf : (1 + (1 : ℝ))⁻¹ = 1 / 2 := by norm_num
  simp only [hhalf, Real.rogersDilogarithm_one_half, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hpi]

/-- Diagonal `c_{UV}` over an IR `[G]_1` coset equals the level-2 parafermion central charge
`c(Pf_2) = c(G_2) - c(G_1)` (eq. (1052)). -/
theorem cUV_diagonal_eq_parafermion {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) {n : ℕ} (hn : n = t.rank)
    {x : Fin n → ℝ} (hx : cIR x = gkoCosetCentralCharge t 1) :
    cUV (fun _ ↦ (1 : ℝ)) x = parafermionCentralCharge t 2 ∧
      cUV (fun _ ↦ (1 : ℝ)) x = wzwCentralCharge t 2 - wzwCentralCharge t 1 := by
  obtain ⟨_, h2, h3⟩ := parafermionCentralCharge_two_eq hv hsl
  subst hn
  rw [cUV_diagonal, hx, ← h3]
  exact ⟨rfl, h2⟩

/-! ### Null-Eigenvector Matrix $H$ Invariance (eqs. (1065)–(1089)) -/

/-- Predicate expressing that the all-ones vector is a null eigenvector of `H`:
`∑ b, H a b = 0` for every row `a` (eq. (1072)). -/
def IsZeroRowSum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a, ∑ b, H a b = 0

theorem isZeroRowSum_def {n : ℕ} :
    (IsZeroRowSum : Matrix (Fin n) (Fin n) ℝ → Prop) = fun H ↦ ∀ a, ∑ b, H a b = 0 :=
  (rfl)

@[simp]
theorem isZeroRowSum_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    IsZeroRowSum H ↔ ∀ a, ∑ b, H a b = 0 :=
  (Iff.rfl)

private lemma prod_rpow_eq_one_of_sum_mul_log_eq_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {y : Fin n → ℝ} (hy : ∀ b, 0 < y b) {a : Fin n}
    (hsum : ∑ b, H a b * Real.log (y b) = 0) :
    ∏ b, y b ^ (H a b) = 1 := by
  have hexp : ∏ b, y b ^ (H a b) = ∏ b, Real.exp (H a b * Real.log (y b)) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Real.rpow_def_of_pos (hy b), mul_comm]
  rw [hexp, ← Real.exp_sum, hsum, Real.exp_zero]

/-- On constant vectors, a zero-row-sum matrix `H` satisfies `∏ b, c ^ (H a b) = 1` (eq. (1089)).
-/
theorem prod_rpow_eq_one_of_const {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsZeroRowSum H) {c : ℝ} (hc : 0 < c) (a : Fin n) :
    ∏ b, c ^ (H a b) = 1 := by
  refine prod_rpow_eq_one_of_sum_mul_log_eq_zero H (fun _ ↦ hc) ?_
  rw [← Finset.sum_mul, (isZeroRowSum_iff H).mp hH a, zero_mul]

/-- Adding a matrix `H` whose rows vanish against `b ↦ log (1 + (xhat b)⁻¹)` preserves the
UV plateaux equations `IsPlateauxUV` (eqs. (1065), (1089)). -/
theorem isPlateauxUV_add_of_eq_on_support {n : ℕ} (K Khat H : Matrix (Fin n) (Fin n) ℝ)
    (xhat : Fin n → ℝ) (hH : ∀ a, ∑ b, H a b * Real.log (1 + (xhat b)⁻¹) = 0) :
    IsPlateauxUV K Khat xhat ↔ IsPlateauxUV K (Khat + H) xhat := by
  simp only [isPlateauxUV_iff]
  have hcongr : (∀ a, 0 < xhat a) →
      ∀ a, ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + (Khat + H) a b) =
        ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + Khat a b) := by
    intro hx a
    have hy : ∀ b, 0 < 1 + (xhat b)⁻¹ := fun b ↦ by positivity [hx b]
    have hsplit : ∏ b, (1 + (xhat b)⁻¹) ^ (K a b + (Khat + H) a b) =
        (∏ b, (1 + (xhat b)⁻¹) ^ (K a b + Khat a b)) *
          ∏ b, (1 + (xhat b)⁻¹) ^ (H a b) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [Matrix.add_apply, ← add_assoc, Real.rpow_add (hy b)]
    rw [hsplit, prod_rpow_eq_one_of_sum_mul_log_eq_zero H hy (hH a), mul_one]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun a ↦ (hcongr hx a).symm ▸ h a⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun a ↦ hcongr hx a ▸ h a⟩⟩

/-- On a constant vector `fun _ ↦ c`, adding a zero-row-sum matrix `H` preserves `IsPlateauxUV`
(eqs. (1065), (1072)). -/
theorem isPlateauxUV_add_of_const {n : ℕ} {K Khat H : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsZeroRowSum H) {c : ℝ}
    (hUV : IsPlateauxUV K Khat (fun _ ↦ c)) :
    IsPlateauxUV K (Khat + H) (fun _ ↦ c) := by
  refine (isPlateauxUV_add_of_eq_on_support K Khat H (fun _ ↦ c) fun a ↦ ?_).mp hUV
  rw [← Finset.sum_mul, (isZeroRowSum_iff H).mp hH a, zero_mul]

/-- Constant solutions remain impossible for the shifted saturated coupling `1 - K + H` when
`0 < n` and `IsZeroRowSum H` (eq. (1072)). -/
theorem not_isPlateauxUV_saturated_add_of_const {n : ℕ} (hn : 0 < n)
    {K H : Matrix (Fin n) (Fin n) ℝ} (hH : IsZeroRowSum H) (c : ℝ) :
    ¬ IsPlateauxUV K (1 - K + H) (fun _ ↦ c) := by
  intro hUV
  have hUV' : IsPlateauxUV K (1 - K) (fun _ ↦ c) := by
    refine (isPlateauxUV_add_of_eq_on_support K (1 - K) H (fun _ ↦ c) fun a ↦ ?_).mpr hUV
    rw [← Finset.sum_mul, (isZeroRowSum_iff H).mp hH a, zero_mul]
  exact not_isPlateauxUV_saturated hn K (fun _ ↦ c) hUV'

/-! ### ADE Incidence Matrix Formulation (eqs. (1082), (1349)) -/

/-- ADE CFT kernel matrix `K = -I * (2 • 1 - I)⁻¹` (eq. (1082)). -/
def adeK {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -I * (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)⁻¹

theorem adeK_def {n : ℕ} :
    (adeK : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun I ↦ -I * (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)⁻¹ :=
  (rfl)

@[simp]
theorem adeK_apply {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ) :
    adeK I = -I * (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)⁻¹ :=
  (rfl)

/-- ADE saturated UV matrix `Khat_0 = 2 • (2 • 1 - I)⁻¹` (eq. (1082)). -/
def adeKhat0 {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  2 • (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)⁻¹

theorem adeKhat0_def {n : ℕ} :
    (adeKhat0 : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun I ↦ 2 • (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)⁻¹ :=
  (rfl)

@[simp]
theorem adeKhat0_apply {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ) :
    adeKhat0 I = 2 • (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)⁻¹ :=
  (rfl)

/-- Left multiplication by `2 • 1 - I` recovers `-I` from `adeK I` (eq. (1082)). -/
theorem two_sub_mul_adeK {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ)
    (hinv : IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)) :
    (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I) * adeK I = -I := by
  have hdet : IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hinv
  have hcomm : (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I) * (-I) =
      (-I) * (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul]
  rw [adeK_apply, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

/-- Left multiplication by `2 • 1 - I` recovers `2 • 1` from `adeKhat0 I` (eq. (1082)). -/
theorem two_sub_mul_adeKhat0 {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ)
    (hinv : IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)) :
    (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I) * adeKhat0 I =
      2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hdet : IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hinv
  rw [adeKhat0_apply, mul_smul_comm, Matrix.mul_nonsing_inv _ hdet]

/-- `adeKhat0 I = 1 - adeK I` whenever `2 • 1 - I` is invertible (eq. (1082)). -/
theorem adeKhat0_eq_one_sub_adeK {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ)
    (hinv : IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I)) :
    adeKhat0 I = 1 - adeK I := by
  apply hinv.mul_left_cancel
  rw [two_sub_mul_adeKhat0 I hinv, Matrix.mul_sub, Matrix.mul_one, two_sub_mul_adeK I hinv,
    sub_neg_eq_add, two_nsmul, sub_add_cancel]

/-- Uniform ADE incidence-matrix rewriting of the UV plateaux equations for `K = adeK I` and
`Khat = (r / 2) • adeKhat0 I` (eq. (1349)). -/
theorem isPlateauxUV_ade_iff {n : ℕ} (I : Matrix (Fin n) (Fin n) ℝ)
    (hinv : IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I))
    (r : ℝ) (xhat : Fin n → ℝ) :
    IsPlateauxUV (adeK I) ((r / 2) • adeKhat0 I) xhat ↔
      (∀ a, 0 < xhat a) ∧
        ∀ a, ∏ b, xhat b ^ (I a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2) =
          ∏ b, (1 + (xhat b)⁻¹) ^ (r * (1 : Matrix (Fin n) (Fin n) ℝ) a b - I a b) := by
  rw [isPlateauxUV_iff]
  refine and_congr_right fun hx ↦ ?_
  let A : Matrix (Fin n) (Fin n) ℝ := 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - I
  let M : Matrix (Fin n) (Fin n) ℝ := adeK I + (r / 2) • adeKhat0 I
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hinv
  have hAM : A * M = r • (1 : Matrix (Fin n) (Fin n) ℝ) - I := by
    dsimp only [A, M]
    rw [Matrix.mul_add, two_sub_mul_adeK I hinv, mul_smul_comm, two_sub_mul_adeKhat0 I hinv]
    have hsmul : (r / 2) • (2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
      congr 1
      norm_num
    rw [hsmul, add_comm, sub_eq_add_neg]
  let v : Fin n → ℝ := fun b ↦ -Real.log (xhat b)
  let w : Fin n → ℝ := fun b ↦ Real.log (1 + (xhat b)⁻¹)
  have hlhs_eq :
      (∀ a, (xhat a)⁻¹ = ∏ b, (1 + (xhat b)⁻¹) ^ (adeK I a b + ((r / 2) • adeKhat0 I) a b)) ↔
        v = M.mulVec w := by
    constructor
    · intro heq
      ext a
      have ha := heq a
      have hpos_l : 0 < (xhat a)⁻¹ := inv_pos.mpr (hx a)
      have hpos_r : 0 < ∏ b, (1 + (xhat b)⁻¹) ^ (M a b) :=
        Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (by positivity [hx b]) _
      have hlog := congr_arg Real.log ha
      rw [Real.log_inv, Real.log_prod fun b _ ↦
          (Real.rpow_pos_of_pos (by positivity [hx b]) _).ne'] at hlog
      dsimp only [v, Matrix.mulVec, dotProduct, M, w]
      rw [hlog]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.log_rpow (by positivity [hx b]), Matrix.add_apply, mul_comm]
    · intro hvm a
      have ha : v a = M.mulVec w a := congr_fun hvm a
      have hpos_l : 0 < (xhat a)⁻¹ := inv_pos.mpr (hx a)
      have hpos_r : 0 < ∏ b, (1 + (xhat b)⁻¹) ^ (adeK I a b + ((r / 2) • adeKhat0 I) a b) :=
        Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (by positivity [hx b]) _
      refine Real.log_injOn_pos hpos_l hpos_r ?_
      rw [Real.log_inv, Real.log_prod fun b _ ↦
          (Real.rpow_pos_of_pos (by positivity [hx b]) _).ne']
      dsimp only [v, Matrix.mulVec, dotProduct, M, w] at ha
      rw [ha]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.log_rpow (by positivity [hx b]), Matrix.add_apply, mul_comm]
  have hrhs_eq :
      (∀ a, ∏ b, xhat b ^ (I a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2) =
          ∏ b, (1 + (xhat b)⁻¹) ^ (r * (1 : Matrix (Fin n) (Fin n) ℝ) a b - I a b)) ↔
        A.mulVec v = (r • (1 : Matrix (Fin n) (Fin n) ℝ) - I).mulVec w := by
    have hlog_l : ∀ a,
        Real.log (∏ b, xhat b ^ (I a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2)) =
          A.mulVec v a := by
      intro a
      rw [Real.log_prod fun b _ ↦ (Real.rpow_pos_of_pos (hx b) _).ne']
      dsimp only [Matrix.mulVec, dotProduct, A, v]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.log_rpow (hx b), Matrix.sub_apply, Matrix.smul_apply,
        ← Nat.cast_smul_eq_nsmul ℝ 2, smul_eq_mul]
      push_cast
      ring
    have hlog_r : ∀ a,
        Real.log (∏ b, (1 + (xhat b)⁻¹) ^ (r * (1 : Matrix (Fin n) (Fin n) ℝ) a b - I a b)) =
          (r • (1 : Matrix (Fin n) (Fin n) ℝ) - I).mulVec w a := by
      intro a
      rw [Real.log_prod fun b _ ↦
          (Real.rpow_pos_of_pos (by positivity [hx b]) _).ne']
      dsimp only [Matrix.mulVec, dotProduct, w]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.log_rpow (by positivity [hx b]), Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    constructor
    · intro heq
      ext a
      rw [← hlog_l a, ← hlog_r a, heq a]
    · intro heq a
      have hpos_l : 0 < ∏ b, xhat b ^ (I a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2) :=
        Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (hx b) _
      have hpos_r :
          0 < ∏ b, (1 + (xhat b)⁻¹) ^ (r * (1 : Matrix (Fin n) (Fin n) ℝ) a b - I a b) :=
        Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (by positivity [hx b]) _
      refine Real.log_injOn_pos hpos_l hpos_r ?_
      rw [hlog_l a, hlog_r a]
      exact congr_fun heq a
  rw [hlhs_eq, hrhs_eq]
  constructor
  · intro hvm
    calc
      A.mulVec v = A.mulVec (M.mulVec w) := by rw [hvm]
      _ = (A * M).mulVec w := Matrix.mulVec_mulVec w A M
      _ = (r • (1 : Matrix (Fin n) (Fin n) ℝ) - I).mulVec w := by rw [hAM]
  · intro hAv
    have h1 : A⁻¹.mulVec (A.mulVec v) = A⁻¹.mulVec (A.mulVec (M.mulVec w)) := by
      rw [hAv, ← hAM, ← Matrix.mulVec_mulVec]
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1

end Papers.arxiv_2205_10905

end

end

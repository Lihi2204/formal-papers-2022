module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v2), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10905.Plateaux
public import Papers.arxiv_2205_10905.CDD
public import Papers.arxiv_2205_10905.Cosets
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# UV Completions of the Three-State Potts Model: $\mathrm{su}(3)$

Formalization of Section 6.1 (Three-state Potts: $\mathrm{su}(3)$ with
$c_{\mathrm{IR}} = 4/5$, eqs. (1475)–(1612), Table I) together with the omitted
$(0, 2), (2, 0)$ and $(0, 1), (1, 0)$ solutions from Ahn and LeClair, *On the classification of
UV completions of integrable $T \bar{T}$ deformations of CFT*, arXiv:2205.10905 (v2).

## Main declarations

* `su3Inc`, `two_sub_su3Inc_eq_cartan`, `su3K`, `su3Khat0`, `su3H`, `su3Khat0Prime`, `su3Khat`:
  the $A_2$ incidence matrix, $K$, $\hat{K}^{(0)}$, null-eigenvector shift $H$, half-integral
  $\hat{K}^{(0')}$, and the general family $\hat{K}(n_1, n_2)$.
* `isUnit_two_sub_su3Inc`, `su3K_eq_adeK`, `su3Khat0_eq_adeKhat0`, `su3Khat0_add_su3H`,
  `isZeroRowSum_su3H`, `isPlateauxUV_su3Khat0_iff_prime`: ADE kernel identities and $H$-shift
  invariance on symmetric vectors $\hat{x}_0 = \hat{x}_1$.
* `su3XIR`, `isPlateauxIR_su3`, `isPlateauxIR_su3_iff`, `cIR_su3`, `su3_ir_coset_data`:
  the IR plateau $\hat{x}^{\mathrm{IR}}_a = \varphi$, $c_{\mathrm{IR}} = 4/5 = c([\mathrm{su}(3)]_1)
  = c([\mathrm{su}(2)]_3) = c(\mathbb{Z}_3\text{-Pf})$.
* Table I cases: `(0, 0)` (`cUV_su3_zero_zero`), `(1, 1)` (`su3XMin`,
  `isPlateauxUV_su3_minimal`, `isPlateauxUV_su3_diagonal`,
  `su3Khat_one_one_eq_integral_kernelT`, `cUV_su3_minimal`, `su3_minimal_coset_data`),
  `(2, 1), (1, 2)` (`su3XExc`, `isPlateauxUV_su3_two_one`, `isPlateauxUV_su3_one_two`,
  `cUV_su3_exceptional`), and `(2, 2)` (`su3Khat_two_two_eq_integral_kernelF`,
  `not_isPlateauxUV_su3_two_two`, `cUV_su3_saturated`, `cUV_su3_saturated_eq_wzw`).
* Erratum #6 omitted solutions in $\{0, 1, 2\}^2$: `(0, 2), (2, 0)`
  (`isPlateauxUV_su3_zero_two`, `isPlateauxUV_su3_two_zero`) and `(0, 1), (1, 0)`
  (`existsUnique_plasticNumber`, `plasticNumber`, `isPlateauxUV_su3_zero_one`,
  `isPlateauxUV_su3_one_zero`, `cIR_su3_lt_cUV_plastic_lt_minimal`).

## Source correspondence

* Section 6.1, eqs. (1475)–(1612) and Table I of `AhnAndreFINAL2.tex`: `su3K`, `su3Khat0`,
  `su3H`, `su3Khat0Prime`, `su3Khat`, IR data, and all four Table I cases `(0, 0)`, `(1, 1)`,
  `(2, 1)/(1, 2)`, and `(2, 2)`.
* Source erratum #6 (omissions from Table I in `AhnAndreFINAL2.tex` line 1595 and Table I):
  `(0, 2), (2, 0)` give `su3XMin` ($c_{\mathrm{UV}} = 6/5$) and `(0, 1), (1, 0)` give the
  plastic constant `plasticNumber`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

/-! ### `su(3)` Incidence and Kernel Matrices (eqs. (1488)–(1533)) -/

/-- The `A_2` (`su(3)`) Dynkin-diagram incidence matrix `I = !![0, 1; 1, 0]`. -/
def su3Inc : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

theorem su3Inc_def : su3Inc = !![(0 : ℝ), 1; 1, 0] := (rfl)

@[simp]
theorem su3Inc_apply (a b : Fin 2) : su3Inc a b = !![(0 : ℝ), 1; 1, 0] a b := (rfl)

/-- `2 • 1 - su3Inc` matches the `A_2` Cartan matrix `CartanMatrix.A 2` cast to `ℝ`. -/
theorem two_sub_su3Inc_eq_cartan :
    2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - su3Inc = (CartanMatrix.A 2).map Int.cast := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [two_smul, CartanMatrix.A_two] <;> norm_num

/-- The `su(3)` IR TBA kernel matrix `K = -(1 / 3) • !![1, 2; 2, 1]` (eq. (1488)). -/
def su3K : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 / 3 : ℝ) • !![1, 2; 2, 1]

theorem su3K_def : su3K = -(1 / 3 : ℝ) • !![(1 : ℝ), 2; 2, 1] := (rfl)

@[simp]
theorem su3K_apply (a b : Fin 2) :
    su3K a b = -(1 / 3 : ℝ) * !![(1 : ℝ), 2; 2, 1] a b := (rfl)

/-- The canonical saturated `su(3)` matrix `Khat^(0) = (2 / 3) • !![2, 1; 1, 2]` (eq. (1494)). -/
def su3Khat0 : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / 3 : ℝ) • !![2, 1; 1, 2]

theorem su3Khat0_def : su3Khat0 = (2 / 3 : ℝ) • !![(2 : ℝ), 1; 1, 2] := (rfl)

@[simp]
theorem su3Khat0_apply (a b : Fin 2) :
    su3Khat0 a b = (2 / 3 : ℝ) * !![(2 : ℝ), 1; 1, 2] a b := (rfl)

/-- The zero-row-sum shift matrix `H = (1 / 3) • !![-1, 1; 1, -1]` (eq. (1504)). -/
def su3H : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 3 : ℝ) • !![-1, 1; 1, -1]

theorem su3H_def : su3H = (1 / 3 : ℝ) • !![(-1 : ℝ), 1; 1, -1] := (rfl)

@[simp]
theorem su3H_apply (a b : Fin 2) :
    su3H a b = (1 / 3 : ℝ) * !![(-1 : ℝ), 1; 1, -1] a b := (rfl)

/-- The half-integral saturated `su(3)` matrix `Khat^(0') = (1 / 2) • !![2, 2; 2, 2]` (eq. (1514)).
-/
def su3Khat0Prime : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • !![2, 2; 2, 2]

theorem su3Khat0Prime_def : su3Khat0Prime = (1 / 2 : ℝ) • !![(2 : ℝ), 2; 2, 2] := (rfl)

@[simp]
theorem su3Khat0Prime_apply (a b : Fin 2) :
    su3Khat0Prime a b = (1 / 2 : ℝ) * !![(2 : ℝ), 2; 2, 2] a b := (rfl)

/-- The 2-parameter family `Khat(n1, n2) = (1 / 2) • !![n1, n2; n2, n1]` (eq. (1528)). -/
def su3Khat (n1 n2 : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • !![(n1 : ℝ), n2; n2, n1]

theorem su3Khat_def (n1 n2 : ℕ) :
    su3Khat n1 n2 = (1 / 2 : ℝ) • !![(n1 : ℝ), n2; n2, n1] := (rfl)

@[simp]
theorem su3Khat_apply (n1 n2 : ℕ) (a b : Fin 2) :
    su3Khat n1 n2 a b = (1 / 2 : ℝ) * !![(n1 : ℝ), n2; n2, n1] a b := (rfl)

/-- Left multiplication of `su3K` by `2 • 1 - su3Inc` yields `-su3Inc`. -/
theorem two_sub_su3Inc_mul_su3K :
    (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - su3Inc) * su3K = -su3Inc := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [two_smul, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Left multiplication of `su3Khat0` by `2 • 1 - su3Inc` yields `2 • 1`. -/
theorem two_sub_su3Inc_mul_su3Khat0 :
    (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - su3Inc) * su3Khat0 =
      2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [two_smul, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Invertibility of the `A_2` Cartan matrix `2 • 1 - su3Inc` over `ℝ`. -/
theorem isUnit_two_sub_su3Inc :
    IsUnit (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - su3Inc) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
  simp [two_smul]
  norm_num

/-- `su3K` agrees with the general ADE kernel formula `adeK su3Inc`. -/
theorem su3K_eq_adeK : su3K = adeK su3Inc := by
  apply isUnit_two_sub_su3Inc.mul_left_cancel
  rw [two_sub_su3Inc_mul_su3K, two_sub_mul_adeK su3Inc isUnit_two_sub_su3Inc]

/-- `su3Khat0` agrees with the general ADE saturated kernel `adeKhat0 su3Inc`. -/
theorem su3Khat0_eq_adeKhat0 : su3Khat0 = adeKhat0 su3Inc := by
  apply isUnit_two_sub_su3Inc.mul_left_cancel
  rw [two_sub_su3Inc_mul_su3Khat0, two_sub_mul_adeKhat0 su3Inc isUnit_two_sub_su3Inc]

/-- `su3Khat0 = 1 - su3K`. -/
theorem su3Khat0_eq_one_sub_su3K : su3Khat0 = 1 - su3K := by
  rw [su3K_eq_adeK, su3Khat0_eq_adeKhat0,
    adeKhat0_eq_one_sub_adeK su3Inc isUnit_two_sub_su3Inc]

/-- `su3Khat0 + su3H = su3Khat0Prime` (eq. (1514)). -/
theorem su3Khat0_add_su3H : su3Khat0 + su3H = su3Khat0Prime := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-- Every row of `su3H` sums to zero (eq. (1504)). -/
theorem isZeroRowSum_su3H : IsZeroRowSum su3H := by
  rw [isZeroRowSum_iff]
  intro a
  fin_cases a <;> simp [Fin.sum_univ_two]

/-- On symmetric vectors `xhat 0 = xhat 1`, `su3Khat0` and `su3Khat0Prime` give identical UV
plateaux equations (eq. (1521)). -/
theorem isPlateauxUV_su3Khat0_iff_prime {xhat : Fin 2 → ℝ} (hx : xhat 0 = xhat 1) :
    IsPlateauxUV su3K su3Khat0 xhat ↔ IsPlateauxUV su3K su3Khat0Prime xhat := by
  rw [← su3Khat0_add_su3H]
  refine isPlateauxUV_add_of_eq_on_support su3K su3Khat0 su3H xhat fun a ↦ ?_
  rw [Fin.sum_univ_two, hx, ← add_mul]
  have hrow : su3H a 0 + su3H a 1 = 0 := by
    have hz := (isZeroRowSum_iff su3H).mp isZeroRowSum_su3H a
    rwa [Fin.sum_univ_two] at hz
  rw [hrow, zero_mul]

/-- Constant-vector specialization via `isPlateauxUV_add_of_const`. -/
theorem isPlateauxUV_su3Khat0Prime_of_const {c : ℝ}
    (hUV : IsPlateauxUV su3K su3Khat0 (fun _ ↦ c)) :
    IsPlateauxUV su3K su3Khat0Prime (fun _ ↦ c) := by
  rw [← su3Khat0_add_su3H]
  exact isPlateauxUV_add_of_const isZeroRowSum_su3H hUV

/-! ### Reduction Helpers for 2-Particle `su(3)` Plateaux Equations -/

private lemma isPlateauxUV_su3Khat_iff (n1 n2 : ℕ) (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat n1 n2) xhat ↔
      (0 < xhat 0 ∧ 0 < xhat 1) ∧
        (xhat 0)⁻¹ = (1 + (xhat 0)⁻¹) ^ ((n1 : ℝ) / 2 - 1 / 3) *
          (1 + (xhat 1)⁻¹) ^ ((n2 : ℝ) / 2 - 2 / 3) ∧
        (xhat 1)⁻¹ = (1 + (xhat 0)⁻¹) ^ ((n2 : ℝ) / 2 - 2 / 3) *
          (1 + (xhat 1)⁻¹) ^ ((n1 : ℝ) / 2 - 1 / 3) := by
  rw [isPlateauxUV_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Fin.prod_univ_two, su3K_apply, su3Khat_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
  have he1 : -(1 / 3 : ℝ) * 1 + (1 / 2 : ℝ) * (n1 : ℝ) = (n1 : ℝ) / 2 - 1 / 3 := by ring
  have he2 : -(1 / 3 : ℝ) * 2 + (1 / 2 : ℝ) * (n2 : ℝ) = (n2 : ℝ) / 2 - 2 / 3 := by ring
  rw [he1, he2]

private lemma isPlateauxUV_su3Khat_const_iff (n1 n2 : ℕ) (c : ℝ) :
    IsPlateauxUV su3K (su3Khat n1 n2) (fun _ ↦ c) ↔
      0 < c ∧ c⁻¹ = (1 + c⁻¹) ^ (((n1 + n2 : ℕ) : ℝ) / 2 - 1) := by
  rw [isPlateauxUV_su3Khat_iff]
  constructor
  · rintro ⟨⟨hc, _⟩, heq, _⟩
    refine ⟨hc, ?_⟩
    have hpos : 0 < 1 + c⁻¹ := by positivity
    calc
      c⁻¹ = (1 + c⁻¹) ^ ((n1 : ℝ) / 2 - 1 / 3) *
            (1 + c⁻¹) ^ ((n2 : ℝ) / 2 - 2 / 3) := heq
      _ = (1 + c⁻¹) ^ (((n1 + n2 : ℕ) : ℝ) / 2 - 1) := by
          rw [← Real.rpow_add hpos]
          congr 1
          push_cast
          ring
  · rintro ⟨hc, heq⟩
    have hpos : 0 < 1 + c⁻¹ := by positivity
    have hpow : (1 + c⁻¹) ^ ((n1 : ℝ) / 2 - 1 / 3) * (1 + c⁻¹) ^ ((n2 : ℝ) / 2 - 2 / 3) =
        (1 + c⁻¹) ^ (((n1 + n2 : ℕ) : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    exact ⟨⟨hc, hc⟩, heq.trans hpow.symm, heq.trans (by rw [mul_comm, hpow])⟩

private lemma ratio_lt_add_inv_ratio {u0 u1 : ℝ} (h0 : 0 < u0) (hlt : u0 < u1) :
    u0 / u1 < (1 + u0) / (1 + u1) := by
  rw [div_lt_div_iff₀ (h0.trans hlt) (by linarith)]
  nlinarith

private lemma eq_of_plateaux_diff_lt_one {d e u0 u1 : ℝ} (h0 : 0 < u0) (h1 : 0 < u1)
    (hlt : d - e < 1)
    (heq0 : u0 = (1 + u0) ^ d * (1 + u1) ^ e)
    (heq1 : u1 = (1 + u0) ^ e * (1 + u1) ^ d) : u0 = u1 := by
  have hp0 : 0 < 1 + u0 := by linarith
  have hp1 : 0 < 1 + u1 := by linarith
  have hrat : u0 / u1 = ((1 + u0) / (1 + u1)) ^ (d - e) := by
    have hdiv : u0 / u1 =
        ((1 + u0) ^ d * (1 + u1) ^ e) / ((1 + u0) ^ e * (1 + u1) ^ d) := by
      calc u0 / u1 = ((1 + u0) ^ d * (1 + u1) ^ e) / u1 := congrArg (· / u1) heq0
        _ = ((1 + u0) ^ d * (1 + u1) ^ e) / ((1 + u0) ^ e * (1 + u1) ^ d) :=
          congrArg (((1 + u0) ^ d * (1 + u1) ^ e) / ·) heq1
    rw [hdiv, Real.div_rpow hp0.le hp1.le, Real.rpow_sub hp0, Real.rpow_sub hp1]
    have ha0 : (1 + u0) ^ d ≠ 0 := (Real.rpow_pos_of_pos hp0 d).ne'
    have ha1 : (1 + u0) ^ e ≠ 0 := (Real.rpow_pos_of_pos hp0 e).ne'
    have hb0 : (1 + u1) ^ e ≠ 0 := (Real.rpow_pos_of_pos hp1 e).ne'
    have hb1 : (1 + u1) ^ d ≠ 0 := (Real.rpow_pos_of_pos hp1 d).ne'
    field_simp [ha0, ha1, hb0, hb1]
  have hnot_lt : ∀ a b : ℝ, 0 < a → 0 < b →
      a / b = ((1 + a) / (1 + b)) ^ (d - e) → ¬ a < b := by
    intro a b ha hb hr hab
    have hq_pos : 0 < (1 + a) / (1 + b) := div_pos (by linarith) (by linarith)
    have hq_lt1 : (1 + a) / (1 + b) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1 : a / b < (1 + a) / (1 + b) := ratio_lt_add_inv_ratio ha hab
    have h2 : (1 + a) / (1 + b) < ((1 + a) / (1 + b)) ^ (d - e) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt1 hlt
    linarith
  rcases lt_trichotomy u0 u1 with hlt0 | heq | hgt0
  · exact absurd hlt0 (hnot_lt u0 u1 h0 h1 hrat)
  · exact heq
  · have hrat' : u1 / u0 = ((1 + u1) / (1 + u0)) ^ (d - e) := by
      rw [← inv_div u0 u1, hrat, ← Real.inv_rpow (div_pos hp0 hp1).le, inv_div]
    exact absurd hgt0 (hnot_lt u1 u0 h1 h0 hrat')

private lemma eq_const_of_isPlateauxUV_su3Khat_of_le_succ {n1 n2 : ℕ} (hn : n1 ≤ n2 + 1)
    {xhat : Fin 2 → ℝ} (hx : IsPlateauxUV su3K (su3Khat n1 n2) xhat) :
    xhat = fun _ ↦ xhat 0 := by
  rw [isPlateauxUV_su3Khat_iff] at hx
  obtain ⟨⟨hx0, hx1⟩, heq0, heq1⟩ := hx
  have hlt : ((n1 : ℝ) / 2 - 1 / 3) - ((n2 : ℝ) / 2 - 2 / 3) < 1 := by
    have hn' : (n1 : ℝ) ≤ (n2 : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have hsym : xhat 0 = xhat 1 := inv_injective
    (eq_of_plateaux_diff_lt_one (inv_pos.mpr hx0) (inv_pos.mpr hx1) hlt heq0 heq1)
  ext a
  fin_cases a
  · rfl
  · exact hsym.symm

/-! ### IR Solution and Central Charge Identities (eqs. (1475)–(1480)) -/

/-- The `su(3)` IR TBA plateau value `x_a = φ = (√5 + 1) / 2` (Table I, `(0, 0)`). -/
def su3XIR : Fin 2 → ℝ :=
  fun _ ↦ Real.goldenRatio

theorem su3XIR_def : su3XIR = fun (_ : Fin 2) ↦ Real.goldenRatio := (rfl)

@[simp]
theorem su3XIR_apply (a : Fin 2) : su3XIR a = Real.goldenRatio := (rfl)

/-- Algebraic expression `φ = (√5 + 1) / 2`. -/
theorem goldenRatio_eq_sqrt_five_add_one_div_two :
    Real.goldenRatio = (Real.sqrt 5 + 1) / 2 := by
  rw [Real.goldenRatio]
  ring

/-- Golden-ratio IR identity `1 + φ⁻¹ = φ`. -/
theorem one_add_inv_goldenRatio :
    1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hmul : (1 + Real.goldenRatio⁻¹) * Real.goldenRatio =
      Real.goldenRatio * Real.goldenRatio := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hphi, ← sq, Real.goldenRatio_sq, add_comm]
  exact mul_right_cancel₀ hphi hmul

private lemma inv_one_add_goldenRatio :
    (1 + Real.goldenRatio)⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
  rw [add_comm, ← Real.goldenRatio_sq]

/-- `su3XIR` solves the `su(3)` IR TBA plateaux equation. -/
theorem isPlateauxIR_su3 : IsPlateauxIR su3K su3XIR := by
  rw [← isPlateauxUV_zero_iff_isPlateauxIR]
  have h0 : su3Khat 0 0 = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [← h0, su3XIR_def, isPlateauxUV_su3Khat_const_iff]
  refine ⟨Real.goldenRatio_pos, ?_⟩
  rw [one_add_inv_goldenRatio, Nat.cast_zero, zero_div, zero_sub, Real.rpow_neg_one]

/-- Uniqueness of `su3XIR` among all positive solutions of `IsPlateauxIR su3K`. -/
theorem isPlateauxIR_su3_iff (x : Fin 2 → ℝ) :
    IsPlateauxIR su3K x ↔ x = su3XIR := by
  constructor
  · intro hx
    rw [← isPlateauxUV_zero_iff_isPlateauxIR] at hx
    have h0 : su3Khat 0 0 = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [← h0] at hx
    have hconst := eq_const_of_isPlateauxUV_su3Khat_of_le_succ (by decide) hx
    rw [hconst, isPlateauxUV_su3Khat_const_iff] at hx
    obtain ⟨hc, heq⟩ := hx
    have hpos : 0 < 1 + (x 0)⁻¹ := by positivity
    rw [Nat.cast_zero, zero_div, zero_sub, Real.rpow_neg_one] at heq
    have hpoly : (x 0) ^ 2 - x 0 - 1 = 0 := by
      have hmul := congrArg (· * (1 + (x 0)⁻¹) * x 0) heq
      field_simp [hpos.ne', hc.ne'] at hmul
      linarith
    have hfact : (x 0 - Real.goldenRatio) * (x 0 + Real.goldenRatio - 1) = 0 := by
      have hsq : Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
        linarith [Real.goldenRatio_sq]
      linarith [show (x 0 - Real.goldenRatio) * (x 0 + Real.goldenRatio - 1) =
        ((x 0) ^ 2 - x 0 - 1) - (Real.goldenRatio ^ 2 - Real.goldenRatio - 1) by ring]
    have hpos_sum : 0 < x 0 + Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
    have hxeq : x 0 = Real.goldenRatio :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos_sum.ne')
    rw [hconst, hxeq, su3XIR_def]
  · rintro rfl
    exact isPlateauxIR_su3

/-- The `su(3)` IR central charge evaluates to `4 / 5` (eq. (1477)). -/
theorem cIR_su3 : cIR su3XIR = 4 / 5 := by
  simp only [cIR_apply, cIRFromY_apply, Fin.sum_univ_two, su3XIR_apply, inv_one_add_goldenRatio,
    Real.rogersDilogarithm_inv_goldenRatio_sq]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- IR CFT central-charge and perturbation identifications for `[su(3)]_1` (eqs. (1475)–(1480)):
`c_IR = 4 / 5 = c([su(3)]_1) = c([su(2)]_3) = c(su(2)_3 / u(1))`, with `dim Φ^{(0)}_{rel;1} = 4/5`.
-/
theorem su3_ir_coset_data :
    cIR su3XIR = 4 / 5 ∧
      cIR su3XIR = gkoCosetCentralCharge (.A 2) 1 ∧
      cIR su3XIR = gkoCosetCentralCharge (.A 1) 3 ∧
      cIR su3XIR = parafermionCentralCharge (.A 1) 3 ∧
      gkoRelDim (.A 2) 1 = 4 / 5 := by
  obtain ⟨hsu, hpf, _⟩ := su3_one_eq_su2_three_and_z3_parafermion
  refine ⟨cIR_su3, ?_, ?_, ?_, gkoRelDim_su3_one⟩
  · rw [cIR_su3, gko_su3_one]
  · rw [cIR_su3, ← hsu, gko_su3_one]
  · rw [cIR_su3, hpf]

/-! ### Table I `(0, 0)`: Conformal Case (eq. (1535)) -/

/-- `su3Khat 0 0 = 0`. -/
theorem su3Khat_zero_zero : su3Khat 0 0 = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- `su3XIR` solves the `(0, 0)` conformal UV plateaux equation (and uniquely so). -/
theorem isPlateauxUV_su3_zero_zero_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 0 0) xhat ↔ xhat = su3XIR := by
  rw [su3Khat_zero_zero, isPlateauxUV_zero_iff_isPlateauxIR, isPlateauxIR_su3_iff]

theorem isPlateauxUV_su3_zero_zero :
    IsPlateauxUV su3K (su3Khat 0 0) su3XIR :=
  (isPlateauxUV_su3_zero_zero_iff su3XIR).mpr rfl

/-- The `(0, 0)` UV central charge equals `4 / 5 = c_IR`. -/
theorem cUV_su3_zero_zero :
    cUV su3XIR su3XIR = 4 / 5 ∧ cUV su3XIR su3XIR = cIR su3XIR := by
  have h : cUV su3XIR su3XIR = cIR su3XIR := by
    rw [cUV_apply, cUVFromY_apply, cIR_apply, cIRFromY_apply]
    ring
  rw [h, cIR_su3]
  exact ⟨rfl, rfl⟩

/-! ### Table I `(1, 1)`: Minimal = Diagonal Case (eqs. (1540)–(1548), (1576)) -/

/-- The `su(3)` minimal-case UV plateau value `xhat_a = 1` (Table I, `(1, 1)`). -/
def su3XMin : Fin 2 → ℝ :=
  fun _ ↦ 1

theorem su3XMin_def : su3XMin = fun (_ : Fin 2) ↦ (1 : ℝ) := (rfl)

@[simp]
theorem su3XMin_apply (a : Fin 2) : su3XMin a = 1 := (rfl)

/-- `su3XMin` is the unique solution of the minimal `(1, 1)` UV plateaux equation. -/
theorem isPlateauxUV_su3_minimal_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 1 1) xhat ↔ xhat = su3XMin := by
  constructor
  · intro hx
    have hconst := eq_const_of_isPlateauxUV_su3Khat_of_le_succ (by decide) hx
    rw [hconst, isPlateauxUV_su3Khat_const_iff] at hx
    obtain ⟨_, heq⟩ := hx
    norm_num at heq
    rw [hconst, heq, su3XMin_def]
  · rintro rfl
    rw [su3XMin_def, isPlateauxUV_su3Khat_const_iff]
    norm_num

theorem isPlateauxUV_su3_minimal :
    IsPlateauxUV su3K (su3Khat 1 1) su3XMin :=
  (isPlateauxUV_su3_minimal_iff su3XMin).mpr rfl

/-- The diagonal choice `Khat = -su3K` yields the same unique plateau `su3XMin`. -/
theorem isPlateauxUV_su3_diagonal_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (-su3K) xhat ↔ xhat = su3XMin := by
  rw [isPlateauxUV_diagonal_iff]
  exact ⟨fun hx ↦ funext fun a ↦ (hx a).trans (su3XMin_apply a).symm,
    fun hx a ↦ (congrFun hx a).trans (su3XMin_apply a)⟩

theorem isPlateauxUV_su3_diagonal :
    IsPlateauxUV su3K (-su3K) su3XMin :=
  (isPlateauxUV_su3_diagonal_iff su3XMin).mpr rfl

/-- CDD kernel check for the minimal `(1, 1)` case `S_{ab}^{RL}(θ) = T_0(θ)` (eq. (1545)):
every entry of `su3Khat 1 1` equals `∫ θ, kernelT 0 θ / (2π) = 1 / 2`. -/
theorem su3Khat_one_one_eq_integral_kernelT (a b : Fin 2) :
    su3Khat 1 1 a b = ∫ θ : ℝ, kernelT 0 θ / (2 * Real.pi) ∧
      su3Khat 1 1 a b = 1 / 2 := by
  rw [integral_kernelT 0]
  fin_cases a <;> fin_cases b <;> simp

/-- Minimal `(1, 1)` UV central charge `c_UV = 6 / 5` (eq. (1542)). -/
theorem cUV_su3_minimal : cUV su3XMin su3XIR = 6 / 5 := by
  have hhalf : (1 + (1 : ℝ))⁻¹ = 1 / 2 := by norm_num
  simp only [cUV_apply, cUVFromY_apply, Fin.sum_univ_two, su3XMin_apply, hhalf,
    Real.rogersDilogarithm_one_half, cIR_su3]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- Complete coset-flow data for the minimal `(1, 1)` completion: `c_UV = 6 / 5 = c([su(3)]_2)
= c(Pf_2)`, relevant perturbation dimension `dim Φ^{(0)}_{rel;2} = 1`, and fractional SUSY spin
`8 / 5` (eqs. (1541)–(1548), (1576)). -/
theorem su3_minimal_coset_data :
    cUV su3XMin su3XIR = 6 / 5 ∧
      cUV su3XMin su3XIR = gkoCosetCentralCharge (.A 2) 2 ∧
      cUV su3XMin su3XIR = parafermionCentralCharge (.A 2) 2 ∧
      gkoRelDim (.A 2) 2 = 1 ∧
      gkoFsusySpin (.A 2) = 8 / 5 := by
  rw [cUV_su3_minimal, gko_su3_two, parafermion_su3_two, gkoRelDim_su3_two, gkoFsusySpin_su3]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Table I `(2, 1)` and `(1, 2)`: Exceptional Case (eqs. (1592)–(1595), (1605)) -/

/-- The `su(3)` exceptional-case UV plateau value `xhat_a = φ⁻¹ = (√5 - 1) / 2` (Table I). -/
def su3XExc : Fin 2 → ℝ :=
  fun _ ↦ Real.goldenRatio⁻¹

theorem su3XExc_def : su3XExc = fun (_ : Fin 2) ↦ Real.goldenRatio⁻¹ := (rfl)

@[simp]
theorem su3XExc_apply (a : Fin 2) : su3XExc a = Real.goldenRatio⁻¹ := (rfl)

private lemma inv_one_add_inv_goldenRatio :
    (1 + Real.goldenRatio⁻¹)⁻¹ = Real.goldenRatio⁻¹ := by
  rw [one_add_inv_goldenRatio]

private lemma isPlateauxUV_su3_exc_of_sum_three {n1 n2 : ℕ} (hsum : n1 + n2 = 3)
    (hn : n1 ≤ n2 + 1) (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat n1 n2) xhat ↔ xhat = su3XExc := by
  constructor
  · intro hx
    have hconst := eq_const_of_isPlateauxUV_su3Khat_of_le_succ hn hx
    rw [hconst, isPlateauxUV_su3Khat_const_iff, hsum] at hx
    obtain ⟨hc, heq⟩ := hx
    have hexp : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hexp] at heq
    have hnonneg : 0 ≤ 1 + (xhat 0)⁻¹ := by positivity
    have hsq := congrArg (· ^ (2 : ℕ)) heq
    have hrpow : ((1 + (xhat 0)⁻¹) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 1 + (xhat 0)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
      norm_num
    rw [hrpow] at hsq
    have hpoly : (xhat 0) ^ 2 + xhat 0 - 1 = 0 := by
      have hmul := congrArg (· * (xhat 0) ^ 2) hsq
      field_simp [hc.ne'] at hmul
      linarith
    have hphi_poly : (Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio⁻¹ - 1 = 0 := by
      rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
      ring
    have hfact : (xhat 0 - Real.goldenRatio⁻¹) * (xhat 0 + Real.goldenRatio⁻¹ + 1) = 0 := by
      linarith [show (xhat 0 - Real.goldenRatio⁻¹) * (xhat 0 + Real.goldenRatio⁻¹ + 1) =
        ((xhat 0) ^ 2 + xhat 0 - 1) - ((Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio⁻¹ - 1) by ring]
    have hpos_sum : 0 < xhat 0 + Real.goldenRatio⁻¹ + 1 := by
      linarith [inv_pos.mpr Real.goldenRatio_pos]
    have hxeq : xhat 0 = Real.goldenRatio⁻¹ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos_sum.ne')
    rw [hconst, hxeq, su3XExc_def]
  · rintro rfl
    rw [su3XExc_def, isPlateauxUV_su3Khat_const_iff, hsum]
    have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
    refine ⟨inv_pos.mpr hphi, ?_⟩
    have hexp : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hexp, inv_inv, add_comm 1 Real.goldenRatio, ← Real.goldenRatio_sq,
      ← Real.rpow_natCast, ← Real.rpow_mul hphi.le]
    norm_num

/-- `su3XExc` is the unique solution of the `(2, 1)` UV plateaux equation. -/
theorem isPlateauxUV_su3_two_one_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 2 1) xhat ↔ xhat = su3XExc :=
  isPlateauxUV_su3_exc_of_sum_three (by decide) (by decide) xhat

theorem isPlateauxUV_su3_two_one :
    IsPlateauxUV su3K (su3Khat 2 1) su3XExc :=
  (isPlateauxUV_su3_two_one_iff su3XExc).mpr rfl

/-- `su3XExc` is the unique solution of the `(1, 2)` UV plateaux equation. -/
theorem isPlateauxUV_su3_one_two_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 1 2) xhat ↔ xhat = su3XExc :=
  isPlateauxUV_su3_exc_of_sum_three (by decide) (by decide) xhat

theorem isPlateauxUV_su3_one_two :
    IsPlateauxUV su3K (su3Khat 1 2) su3XExc :=
  (isPlateauxUV_su3_one_two_iff su3XExc).mpr rfl

/-- Exceptional `(2, 1), (1, 2)` UV central charge `c_UV = 8 / 5 = 2 * c_IR` (eq. (1593)). -/
theorem cUV_su3_exceptional :
    cUV su3XExc su3XIR = 8 / 5 ∧ cUV su3XExc su3XIR = 2 * cIR su3XIR := by
  have hc : cUV su3XExc su3XIR = 8 / 5 := by
    simp only [cUV_apply, cUVFromY_apply, Fin.sum_univ_two, su3XExc_apply,
      inv_one_add_inv_goldenRatio, Real.rogersDilogarithm_inv_goldenRatio, cIR_su3]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [hc, cIR_su3]
  norm_num

/-! ### Table I `(2, 2)`: Saturated Case (eqs. (1554)–(1560), (1606)) -/

/-- `su3Khat 2 2` coincides with `su3Khat0Prime`. -/
theorem su3Khat_two_two_eq_prime : su3Khat 2 2 = su3Khat0Prime := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- CDD kernel check for the saturated `(2, 2)` case `S_{ab}^{RL}(θ) = F_{1/2}(θ)` (eq. (1557)):
every entry of `su3Khat 2 2` equals `∫ θ, kernelF (1 / 2) θ / (2π) = 1`. -/
theorem su3Khat_two_two_eq_integral_kernelF (a b : Fin 2) :
    su3Khat 2 2 a b = ∫ θ : ℝ, kernelF (1 / 2) θ / (2 * Real.pi) ∧
      su3Khat 2 2 a b = 1 := by
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [← mul_div_assoc, mul_one, Real.sin_pi_div_two]
  have hne : Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 := by rw [hsin]; exact one_ne_zero
  rw [integral_kernelF (1 / 2) hne, hsin]
  norm_num
  fin_cases a <;> fin_cases b <;> simp

/-- Nonexistence of any positive UV plateau solution in the saturated `(2, 2)` case, including
all asymmetric vectors `xhat : Fin 2 → ℝ` (eq. (1560), Table I). -/
theorem not_isPlateauxUV_su3_two_two (xhat : Fin 2 → ℝ) :
    ¬ IsPlateauxUV su3K (su3Khat 2 2) xhat := by
  intro hx
  rw [isPlateauxUV_su3Khat_iff] at hx
  obtain ⟨⟨hx0, hx1⟩, heq0, heq1⟩ := hx
  set u0 : ℝ := (xhat 0)⁻¹
  set u1 : ℝ := (xhat 1)⁻¹
  have hp0 : 0 < 1 + u0 := by positivity
  have hp1 : 0 < 1 + u1 := by positivity
  have hexp1 : ((2 : ℕ) : ℝ) / 2 - 1 / 3 = 2 / 3 := by norm_num
  have hexp2 : ((2 : ℕ) : ℝ) / 2 - 2 / 3 = 1 / 3 := by norm_num
  rw [hexp1, hexp2] at heq0 heq1
  have hcube0 : u0 ^ 3 = (1 + u0) ^ 2 * (1 + u1) := by
    have h3 := congrArg (· ^ (3 : ℕ)) heq0
    rw [mul_pow, ← Real.rpow_natCast ((1 + u0) ^ (2 / 3 : ℝ)),
      ← Real.rpow_natCast ((1 + u1) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hp0.le,
      ← Real.rpow_mul hp1.le] at h3
    norm_num at h3
    exact h3
  have hcube1 : u1 ^ 3 = (1 + u0) * (1 + u1) ^ 2 := by
    have h3 := congrArg (· ^ (3 : ℕ)) heq1
    rw [mul_pow, ← Real.rpow_natCast ((1 + u0) ^ (1 / 3 : ℝ)),
      ← Real.rpow_natCast ((1 + u1) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hp0.le,
      ← Real.rpow_mul hp1.le] at h3
    norm_num at h3
    exact h3
  have hcross : u0 ^ 3 * (1 + u1) = u1 ^ 3 * (1 + u0) := by
    rw [hcube0, hcube1]
    ring
  have hfact : (u0 - u1) * (u0 ^ 2 + u0 * u1 + u1 ^ 2 + u0 * u1 * (u0 + u1)) = 0 := by
    linarith [show (u0 - u1) * (u0 ^ 2 + u0 * u1 + u1 ^ 2 + u0 * u1 * (u0 + u1)) =
      u0 ^ 3 * (1 + u1) - u1 ^ 3 * (1 + u0) by ring]
  have hpos_fac : 0 < u0 ^ 2 + u0 * u1 + u1 ^ 2 + u0 * u1 * (u0 + u1) := by positivity
  have hu_eq : u0 = u1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos_fac.ne')
  rw [hu_eq] at hcube0
  have hpoly : (1 + u1) ^ 3 - u1 ^ 3 = 3 * u1 ^ 2 + 3 * u1 + 1 := by ring
  nlinarith [sq_nonneg u1]

/-- Nonexistence of any positive UV plateau solution for `su3Khat0 = 1 - su3K`. -/
theorem not_isPlateauxUV_su3_khat0 (xhat : Fin 2 → ℝ) :
    ¬ IsPlateauxUV su3K su3Khat0 xhat := by
  rw [su3Khat0_eq_one_sub_su3K]
  exact not_isPlateauxUV_saturated (by decide : 0 < 2) su3K xhat

/-- Saturated boundary UV central charge `c_UV = 16 / 5 = c(su(3)_2)` (eq. (1559)). -/
theorem cUV_su3_saturated : cUVFromY (fun _ ↦ 1) su3XIR = 16 / 5 := by
  rw [cUVFromY_saturated, cIR_su3]
  norm_num

theorem cUV_su3_saturated_eq_wzw :
    cUVFromY (fun _ ↦ 1) su3XIR = wzwCentralCharge (.A 2) 2 := by
  rw [cUV_su3_saturated, wzw_su3_two]

/-! ### Erratum #6: Omitted `(0, 2), (2, 0)` and `(0, 1), (1, 0)` Solutions -/

/-- Omitted Table I case `(0, 2)`: `su3XMin` is the unique positive UV plateau solution. -/
theorem isPlateauxUV_su3_zero_two_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 0 2) xhat ↔ xhat = su3XMin := by
  constructor
  · intro hx
    have hconst := eq_const_of_isPlateauxUV_su3Khat_of_le_succ (by decide) hx
    rw [hconst, isPlateauxUV_su3Khat_const_iff] at hx
    obtain ⟨_, heq⟩ := hx
    norm_num at heq
    rw [hconst, heq, su3XMin_def]
  · rintro rfl
    rw [su3XMin_def, isPlateauxUV_su3Khat_const_iff]
    norm_num

theorem isPlateauxUV_su3_zero_two :
    IsPlateauxUV su3K (su3Khat 0 2) su3XMin :=
  (isPlateauxUV_su3_zero_two_iff su3XMin).mpr rfl

/-- Omitted Table I case `(2, 0)`: `su3XMin` is the unique positive UV plateau solution. -/
theorem isPlateauxUV_su3_two_zero_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 2 0) xhat ↔ xhat = su3XMin := by
  constructor
  · intro hx
    rw [isPlateauxUV_su3Khat_iff] at hx
    obtain ⟨⟨hx0, hx1⟩, heq0, heq1⟩ := hx
    set u0 : ℝ := (xhat 0)⁻¹
    set u1 : ℝ := (xhat 1)⁻¹
    have hu0 : 0 < u0 := inv_pos.mpr hx0
    have hp0 : 0 < 1 + u0 := by linarith
    have hp1 : 0 < 1 + u1 := by positivity
    have hexp1 : ((2 : ℕ) : ℝ) / 2 - 1 / 3 = 2 / 3 := by norm_num
    have hexp2 : ((0 : ℕ) : ℝ) / 2 - 2 / 3 = -(2 / 3 : ℝ) := by norm_num
    rw [hexp1, hexp2] at heq0 heq1
    have hprod : u0 * u1 = 1 := by
      have ha : (1 + u0) ^ (2 / 3 : ℝ) * (1 + u0) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero]
      have hb : (1 + u1) ^ (-(2 / 3 : ℝ)) * (1 + u1) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hp1, neg_add_cancel, Real.rpow_zero]
      calc
        u0 * u1 = ((1 + u0) ^ (2 / 3 : ℝ) * (1 + u1) ^ (-(2 / 3 : ℝ))) * u1 :=
            congrArg (· * u1) heq0
        _ = ((1 + u0) ^ (2 / 3 : ℝ) * (1 + u1) ^ (-(2 / 3 : ℝ))) *
            ((1 + u0) ^ (-(2 / 3 : ℝ)) * (1 + u1) ^ (2 / 3 : ℝ)) :=
            congrArg _ heq1
        _ = ((1 + u0) ^ (2 / 3 : ℝ) * (1 + u0) ^ (-(2 / 3 : ℝ))) *
              ((1 + u1) ^ (-(2 / 3 : ℝ)) * (1 + u1) ^ (2 / 3 : ℝ)) := by ring
        _ = 1 := by rw [ha, hb, mul_one]
    have hu1_eq : u1 = u0⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hquot : (1 + u0) / (1 + u1) = u0 := by
      rw [hu1_eq]
      field_simp [hu0.ne']
      ring
    have hrpow_eq : u0 = u0 ^ (2 / 3 : ℝ) := by
      calc
        u0 = (1 + u0) ^ (2 / 3 : ℝ) * (1 + u1) ^ (-(2 / 3 : ℝ)) := heq0
        _ = ((1 + u0) / (1 + u1)) ^ (2 / 3 : ℝ) := by
            rw [Real.rpow_neg hp1.le, ← div_eq_mul_inv, ← Real.div_rpow hp0.le hp1.le]
        _ = u0 ^ (2 / 3 : ℝ) := by rw [hquot]
    have hcube : u0 ^ 3 = u0 ^ 2 := by
      have h3 := congrArg (· ^ (3 : ℕ)) hrpow_eq
      rw [← Real.rpow_natCast (u0 ^ (2 / 3 : ℝ)), ← Real.rpow_mul hu0.le] at h3
      norm_num at h3
      exact h3
    have hu0_one : u0 = 1 := by nlinarith [sq_pos_of_pos hu0]
    have hx0_one : xhat 0 = 1 := inv_eq_one.mp hu0_one
    have hx1_one : xhat 1 = 1 := inv_eq_one.mp (by change u1 = 1; rw [hu1_eq, hu0_one, inv_one])
    ext a
    fin_cases a <;> simp [hx0_one, hx1_one]
  · rintro rfl
    rw [su3XMin_def, isPlateauxUV_su3Khat_const_iff]
    norm_num

theorem isPlateauxUV_su3_two_zero :
    IsPlateauxUV su3K (su3Khat 2 0) su3XMin :=
  (isPlateauxUV_su3_two_zero_iff su3XMin).mpr rfl

/-- Existence and uniqueness of the positive real root (the plastic constant) of
`p ^ 3 - p - 1 = 0`. -/
theorem existsUnique_plasticNumber : ∃! p : ℝ, 0 < p ∧ p ^ 3 - p - 1 = 0 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 - t - 1
  have hf_cont : Continuous f := ((continuous_pow 3).sub continuous_id).sub continuous_const
  have hf1 : f 1 = -1 := by dsimp [f]; norm_num
  have hf2 : f 2 = 5 := by dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by rw [hf1, hf2]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨p, hpIcc, hfp⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn hmem
  refine ⟨p, ⟨by linarith [hpIcc.1], hfp⟩, ?_⟩
  rintro q ⟨hq0, hfq⟩
  have hp_gt : 1 < p := by
    by_contra hp_le
    push Not at hp_le
    nlinarith [show 0 ≤ p * (1 - p ^ 2) by nlinarith [hpIcc.1], hfp]
  have hq_gt : 1 < q := by
    by_contra hq_le
    push Not at hq_le
    have hq_sq : q ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hfact : (q - p) * (q ^ 2 + q * p + p ^ 2 - 1) = 0 := by
    linarith [show (q - p) * (q ^ 2 + q * p + p ^ 2 - 1) =
      (q ^ 3 - q - 1) - (p ^ 3 - p - 1) by ring]
  have hpos_fac : 0 < q ^ 2 + q * p + p ^ 2 - 1 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos_fac.ne')

/-- The plastic constant: the unique positive real root of `p ^ 3 - p - 1 = 0`. -/
def plasticNumber : ℝ :=
  Classical.choose existsUnique_plasticNumber.exists

theorem plasticNumber_def :
    plasticNumber = Classical.choose existsUnique_plasticNumber.exists := (rfl)

theorem plasticNumber_pos : 0 < plasticNumber :=
  (Classical.choose_spec existsUnique_plasticNumber.exists).1

theorem plasticNumber_cube_sub : plasticNumber ^ 3 - plasticNumber - 1 = 0 :=
  (Classical.choose_spec existsUnique_plasticNumber.exists).2

theorem plasticNumber_gt_one : 1 < plasticNumber := by
  by_contra hle
  push Not at hle
  have hp0 := plasticNumber_pos
  have hp_sq : plasticNumber ^ 2 ≤ 1 := by nlinarith
  have hpeq := plasticNumber_cube_sub
  nlinarith

theorem plasticNumber_lt_goldenRatio : plasticNumber < Real.goldenRatio := by
  have hp := plasticNumber_gt_one
  have hpeq := plasticNumber_cube_sub
  have hphi_eq : Real.goldenRatio ^ 3 - Real.goldenRatio - 1 = Real.goldenRatio := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    calc
      Real.goldenRatio ^ 3 - Real.goldenRatio - 1
        = Real.goldenRatio * Real.goldenRatio ^ 2 - Real.goldenRatio - 1 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) - Real.goldenRatio - 1 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 - 1 := by ring
      _ = Real.goldenRatio := by rw [hsq]; ring
  have hdiff : (Real.goldenRatio - plasticNumber) *
      (Real.goldenRatio ^ 2 + Real.goldenRatio * plasticNumber + plasticNumber ^ 2 - 1) =
      Real.goldenRatio := by
    linarith [show (Real.goldenRatio - plasticNumber) *
        (Real.goldenRatio ^ 2 + Real.goldenRatio * plasticNumber + plasticNumber ^ 2 - 1) =
      (Real.goldenRatio ^ 3 - Real.goldenRatio - 1) -
        (plasticNumber ^ 3 - plasticNumber - 1) by ring]
  have hfac : 0 < Real.goldenRatio ^ 2 + Real.goldenRatio * plasticNumber +
      plasticNumber ^ 2 - 1 := by
    nlinarith [Real.one_lt_goldenRatio]
  nlinarith [Real.goldenRatio_pos]

theorem eq_plasticNumber_of_pos_of_cube_eq {p : ℝ} (hp : 0 < p) (heq : p ^ 3 - p - 1 = 0) :
    p = plasticNumber :=
  existsUnique_plasticNumber.unique ⟨hp, heq⟩ ⟨plasticNumber_pos, plasticNumber_cube_sub⟩

private lemma isPlateauxUV_su3_plastic_of_sum_one {n1 n2 : ℕ} (hsum : n1 + n2 = 1)
    (hn : n1 ≤ n2 + 1) (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat n1 n2) xhat ↔ xhat = fun _ ↦ plasticNumber := by
  constructor
  · intro hx
    have hconst := eq_const_of_isPlateauxUV_su3Khat_of_le_succ hn hx
    rw [hconst, isPlateauxUV_su3Khat_const_iff, hsum] at hx
    obtain ⟨hc, heq⟩ := hx
    have hexp : ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp] at heq
    have hpos : 0 < 1 + (xhat 0)⁻¹ := by positivity
    have hsq := congrArg (· ^ (2 : ℕ)) heq
    have hrpow : ((1 + (xhat 0)⁻¹) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (1 + (xhat 0)⁻¹)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
      exact Real.rpow_neg_one _
    rw [hrpow] at hsq
    have hpoly : (xhat 0) ^ 3 - xhat 0 - 1 = 0 := by
      have hmul := congrArg (· * (1 + (xhat 0)⁻¹) * (xhat 0) ^ 3) hsq
      field_simp [hc.ne', hpos.ne'] at hmul
      linarith
    rw [hconst, eq_plasticNumber_of_pos_of_cube_eq hc hpoly]
  · rintro rfl
    rw [isPlateauxUV_su3Khat_const_iff, hsum]
    have hp := plasticNumber_pos
    refine ⟨hp, ?_⟩
    have hexp : ((1 : ℕ) : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
    have hsq_eq : 1 + plasticNumber⁻¹ = plasticNumber ^ 2 := by
      field_simp [hp.ne']
      linarith [plasticNumber_cube_sub]
    rw [hexp, hsq_eq, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
    exact (Real.rpow_neg_one plasticNumber).symm

/-- Omitted Table I case `(0, 1)`: `fun _ ↦ plasticNumber` is the unique positive UV plateau
solution (Erratum #6). -/
theorem isPlateauxUV_su3_zero_one_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 0 1) xhat ↔ xhat = fun _ ↦ plasticNumber :=
  isPlateauxUV_su3_plastic_of_sum_one (by decide) (by decide) xhat

theorem isPlateauxUV_su3_zero_one :
    IsPlateauxUV su3K (su3Khat 0 1) (fun _ ↦ plasticNumber) :=
  (isPlateauxUV_su3_zero_one_iff _).mpr rfl

/-- Omitted Table I case `(1, 0)`: `fun _ ↦ plasticNumber` is the unique positive UV plateau
solution (Erratum #6). -/
theorem isPlateauxUV_su3_one_zero_iff (xhat : Fin 2 → ℝ) :
    IsPlateauxUV su3K (su3Khat 1 0) xhat ↔ xhat = fun _ ↦ plasticNumber :=
  isPlateauxUV_su3_plastic_of_sum_one (by decide) (by decide) xhat

theorem isPlateauxUV_su3_one_zero :
    IsPlateauxUV su3K (su3Khat 1 0) (fun _ ↦ plasticNumber) :=
  (isPlateauxUV_su3_one_zero_iff _).mpr rfl

/-- The `(0, 1)/(1, 0)` plastic-constant UV central charge satisfies `4 / 5 < c_UV < 6 / 5`. -/
theorem cIR_su3_lt_cUV_plastic_lt_minimal :
    cIR su3XIR < cUV (fun _ ↦ plasticNumber) su3XIR ∧
      cUV (fun _ ↦ plasticNumber) su3XIR < cUV su3XMin su3XIR := by
  have hp1 : 1 < plasticNumber := plasticNumber_gt_one
  have hpphi : plasticNumber < Real.goldenRatio := plasticNumber_lt_goldenRatio
  have hmem_phi : (1 + Real.goldenRatio)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (by linarith [Real.goldenRatio_pos]),
      inv_le_one_of_one_le₀ (by linarith [Real.goldenRatio_pos])⟩
  have hmem_p : (1 + plasticNumber)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hmem_one : (1 + (1 : ℝ))⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL1 := Real.strictMonoOn_rogersDilogarithm hmem_phi hmem_p
    (inv_strictAnti₀ (by linarith) (by linarith))
  have hL2 := Real.strictMonoOn_rogersDilogarithm hmem_p hmem_one
    (inv_strictAnti₀ (by linarith) (by linarith))
  have hc1 : cIR su3XIR < cIR (fun _ : Fin 2 ↦ plasticNumber) := by
    simp only [cIR_apply, cIRFromY_apply, Fin.sum_univ_two, su3XIR_apply]
    exact mul_lt_mul_of_pos_left (add_lt_add hL1 hL1) (by positivity)
  have hc2 : cIR (fun _ : Fin 2 ↦ plasticNumber) < cIR su3XMin := by
    simp only [cIR_apply, cIRFromY_apply, Fin.sum_univ_two, su3XMin_apply]
    exact mul_lt_mul_of_pos_left (add_lt_add hL2 hL2) (by positivity)
  have hcu_p : cUV (fun _ : Fin 2 ↦ plasticNumber) su3XIR =
      2 * cIR (fun _ : Fin 2 ↦ plasticNumber) - cIR su3XIR := by
    simp only [cUV_apply, cUVFromY_apply, cIR_apply, cIRFromY_apply]
    ring
  have hcu_min : cUV su3XMin su3XIR = 2 * cIR su3XMin - cIR su3XIR := by
    simp only [cUV_apply, cUVFromY_apply, cIR_apply, cIRFromY_apply]
    ring
  rw [hcu_p, hcu_min]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2205_10905

end

end

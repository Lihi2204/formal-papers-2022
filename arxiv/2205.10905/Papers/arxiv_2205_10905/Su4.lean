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
public import Papers.arxiv_2205_10905.Cosets
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UV Completions of the $\mathrm{su}(4)$ Coset Model ($c_{\mathrm{IR}} = 1$)

Formalization of Section 6.2 ($\mathrm{su}(4)$ with $c_{\mathrm{IR}} = 1$, eqs. (1622)–(1733),
Table II) together with the corrected heptagonal cubic polynomial and omitted boundary-zero
rational UV completions from Ahn and LeClair, *On the classification of UV completions of
integrable $T \bar{T}$ deformations of CFT*, arXiv:2205.10905 (v2).

## Main declarations

* $A_3$ matrices & ADE/$H$-shift API: `su4Inc`, `two_sub_su4Inc_eq_cartan`, `su4K`, `su4Khat0`,
  `su4H`, `su4Khat0Prime`, `su4Khat`, `isUnit_two_sub_su4Inc`, `su4K_eq_adeK`,
  `su4Khat0_eq_adeKhat0`, `isPlateauxUV_su4Khat0_iff_prime`.
* Heptagonal cubics, Erratum #5 & Abel identities: `heptagonR`, `heptagonA`, `heptagonX8019`,
  `heptagonX18019`, `heptagonX22469`, `heptagonX40489`, `heptagonX8019_not_cubic_literal`,
  `heptagonal_rogers_identities`.
* IR & Table II positive completions: `su4XIR` (`1`), `(0,0,0)` (`1`), `(2,0,0)` (`9/7`),
  `(2,4,0)`/`(0,2,1)` (`7/5`), `(1,2,1)` (`11/7`), `(0,0,2)`/`(1,4,1)` (`9/5`),
  `(2,2,1)` (`13/7`), `(0,2,2)`/`(2,4,1)` (`2`), `(1,0,2)`/`(0,3,2)` (`11/5`),
  `(1,2,2)` (`12/5`), `(1,3,2)` (`13/5`).
* Boundary-zero completions: `(2,2,2)` (`4`), `(2,4,2)` (`5`), and Erratum #6 (`3`, `17/5`,
  `19/5`, `21/5`).

## Source correspondence

* Section 6.2, eqs. (1622)–(1693), Table II (eqs. (1695)–(1733)) of `AhnAndreFINAL2.tex`.
* Source erratum #5 (`AhnAndreFINAL2.tex` line 1679, eq. (1682)): `heptagonX8019` solves
  $x^3 + 2x^2 - x - 1 = 0$ and refutes $x^3 - 2x^2 - x + 1 = 0$
  (`heptagonX8019_not_cubic_literal`); `-heptagonX8019` and `heptagonX22469` solve the literal.
* Source erratum #6 (`AhnAndreFINAL2.tex` lines 1678, 1695–1733): omitted boundary-zero UV
  completions `(0, 4, 2)` (`3`), `(1, 4, 2)` (`17/5`), `(2, 0, 2)` (`19/5`), `(2, 3, 2)` (`21/5`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

/-! ### `su(4)` Incidence and Kernel Matrices (eqs. (1622)–(1676)) -/

/-- The `A_3` (`su(4)`) Dynkin-diagram incidence matrix `I`. -/
def su4Inc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
theorem su4Inc_def : su4Inc = !![(0 : ℝ), 1, 0; 1, 0, 1; 0, 1, 0] := (rfl)
@[simp] theorem su4Inc_apply (a b : Fin 3) :
    su4Inc a b = !![(0 : ℝ), 1, 0; 1, 0, 1; 0, 1, 0] a b := (rfl)

/-- `2 • 1 - su4Inc` matches the `A_3` Cartan matrix `CartanMatrix.A 3` cast to `ℝ`. -/
theorem two_sub_su4Inc_eq_cartan :
    2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc = (CartanMatrix.A 3).map Int.cast := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [two_smul, CartanMatrix.A_three] <;> norm_num

/-- The `su(4)` IR TBA kernel matrix `K` (eq. (1622)). -/
def su4K : Matrix (Fin 3) (Fin 3) ℝ := -(1 / 2 : ℝ) • !![1, 2, 1; 2, 2, 2; 1, 2, 1]
theorem su4K_def : su4K = -(1 / 2 : ℝ) • !![(1 : ℝ), 2, 1; 2, 2, 2; 1, 2, 1] := (rfl)
@[simp] theorem su4K_apply (a b : Fin 3) :
    su4K a b = -(1 / 2 : ℝ) * !![(1 : ℝ), 2, 1; 2, 2, 2; 1, 2, 1] a b := (rfl)

/-- The canonical saturated `su(4)` matrix `Khat^(0)` (eq. (1630)). -/
def su4Khat0 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • !![3, 2, 1; 2, 4, 2; 1, 2, 3]
theorem su4Khat0_def : su4Khat0 = (1 / 2 : ℝ) • !![(3 : ℝ), 2, 1; 2, 4, 2; 1, 2, 3] := (rfl)
@[simp] theorem su4Khat0_apply (a b : Fin 3) :
    su4Khat0 a b = (1 / 2 : ℝ) * !![(3 : ℝ), 2, 1; 2, 4, 2; 1, 2, 3] a b := (rfl)

/-- The zero-row-sum shift matrix `H` (eq. (1642)). -/
def su4H : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • !![-1, 0, 1; 0, 0, 0; 1, 0, -1]
theorem su4H_def : su4H = (1 / 2 : ℝ) • !![(-1 : ℝ), 0, 1; 0, 0, 0; 1, 0, -1] := (rfl)
@[simp] theorem su4H_apply (a b : Fin 3) :
    su4H a b = (1 / 2 : ℝ) * !![(-1 : ℝ), 0, 1; 0, 0, 0; 1, 0, -1] a b := (rfl)

/-- The half-integral saturated `su(4)` matrix `Khat^(0')` (eq. (1654)). -/
def su4Khat0Prime : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 2, 1; 1, 1, 1]
theorem su4Khat0Prime_def : su4Khat0Prime = !![(1 : ℝ), 1, 1; 1, 2, 1; 1, 1, 1] := (rfl)
@[simp] theorem su4Khat0Prime_apply (a b : Fin 3) :
    su4Khat0Prime a b = !![(1 : ℝ), 1, 1; 1, 2, 1; 1, 1, 1] a b := (rfl)

/-- The 3-parameter family `Khat(n1, n2, n3)` (eq. (1670)). -/
def su4Khat (n1 n2 n3 : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • !![(n1 : ℝ), n3, n3; n3, n2, n3; n3, n3, n1]
theorem su4Khat_def (n1 n2 n3 : ℕ) :
    su4Khat n1 n2 n3 = (1 / 2 : ℝ) • !![(n1 : ℝ), n3, n3; n3, n2, n3; n3, n3, n1] := (rfl)
@[simp] theorem su4Khat_apply (n1 n2 n3 : ℕ) (a b : Fin 3) :
    su4Khat n1 n2 n3 a b =
      (1 / 2 : ℝ) * !![(n1 : ℝ), n3, n3; n3, n2, n3; n3, n3, n1] a b := (rfl)

/-- Left multiplication of `su4K` by `2 • 1 - su4Inc` yields `-su4Inc`. -/
theorem two_sub_su4Inc_mul_su4K :
    (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc) * su4K = -su4Inc := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [two_smul, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Left multiplication of `su4Khat0` by `2 • 1 - su4Inc` yields `2 • 1`. -/
theorem two_sub_su4Inc_mul_su4Khat0 :
    (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc) * su4Khat0 =
      2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [two_smul, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Invertibility of the `A_3` Cartan matrix `2 • 1 - su4Inc` over `ℝ`. -/
theorem isUnit_two_sub_su4Inc : IsUnit (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc) := by
  have h1 : (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc) * ((1 / 2 : ℝ) • su4Khat0) = 1 := by
    rw [mul_smul_comm, two_sub_su4Inc_mul_su4Khat0]
    ext a b; fin_cases a <;> fin_cases b <;> simp [two_smul] <;> norm_num
  have h2 : ((1 / 2 : ℝ) • su4Khat0) * (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [two_smul, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  exact ⟨⟨2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - su4Inc, (1 / 2 : ℝ) • su4Khat0, h1, h2⟩, rfl⟩

/-- `su4K` agrees with `adeK su4Inc` (eq. (1082)). -/
theorem su4K_eq_adeK : su4K = adeK su4Inc := by
  apply isUnit_two_sub_su4Inc.mul_left_cancel
  rw [two_sub_su4Inc_mul_su4K, two_sub_mul_adeK su4Inc isUnit_two_sub_su4Inc]

/-- `su4Khat0` agrees with `adeKhat0 su4Inc` (eq. (1082)). -/
theorem su4Khat0_eq_adeKhat0 : su4Khat0 = adeKhat0 su4Inc := by
  apply isUnit_two_sub_su4Inc.mul_left_cancel
  rw [two_sub_su4Inc_mul_su4Khat0, two_sub_mul_adeKhat0 su4Inc isUnit_two_sub_su4Inc]

theorem su4Khat0_eq_one_sub_su4K : su4Khat0 = 1 - su4K := by
  rw [su4K_eq_adeK, su4Khat0_eq_adeKhat0, adeKhat0_eq_one_sub_adeK su4Inc isUnit_two_sub_su4Inc]

/-- `su4Khat0 + su4H = su4Khat0Prime` (eq. (1654)), with zero row sums for `su4H`. -/
theorem su4Khat0_add_su4H : su4Khat0 + su4H = su4Khat0Prime := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
theorem isZeroRowSum_su4H : IsZeroRowSum su4H := by
  rw [isZeroRowSum_iff]; intro a; fin_cases a <;> simp [Fin.sum_univ_three]

/-- On symmetric vectors `xhat 0 = xhat 2`, `su4Khat0` and `su4Khat0Prime` give identical UV
plateaux equations. -/
theorem isPlateauxUV_su4Khat0_iff_prime {xhat : Fin 3 → ℝ} (hx : xhat 0 = xhat 2) :
    IsPlateauxUV su4K su4Khat0 xhat ↔ IsPlateauxUV su4K su4Khat0Prime xhat := by
  rw [← su4Khat0_add_su4H]
  refine isPlateauxUV_add_of_eq_on_support su4K su4Khat0 su4H xhat fun a ↦ ?_
  rw [Fin.sum_univ_three]; fin_cases a <;> simp [hx]

/-- Constant-vector specialization via `isPlateauxUV_add_of_const`. -/
theorem isPlateauxUV_su4Khat0Prime_of_const {c : ℝ}
    (hUV : IsPlateauxUV su4K su4Khat0 (fun _ ↦ c)) :
    IsPlateauxUV su4K su4Khat0Prime (fun _ ↦ c) := by
  rw [← su4Khat0_add_su4H]; exact isPlateauxUV_add_of_const isZeroRowSum_su4H hUV

theorem su4Khat_zero_zero_zero : su4Khat 0 0 0 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp
theorem su4Khat_one_two_one : su4Khat 1 2 1 = (1 / 2 : ℝ) • su4Khat0Prime := by
  ext a b; fin_cases a <;> fin_cases b <;> simp
theorem su4Khat_two_four_two : su4Khat 2 4 2 = su4Khat0Prime := by
  ext a b; fin_cases a <;> fin_cases b <;> simp; norm_num
theorem su4Khat0Prime_eq_one_sub_su4K_add_su4H : su4Khat0Prime = 1 - su4K + su4H := by
  rw [← su4Khat0_add_su4H, su4Khat0_eq_one_sub_su4K]
theorem su4K_add_su4Khat_zero_two_two : su4K + su4Khat 0 2 2 = su4H := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
theorem su4K_add_su4Khat_two_four_one :
    su4K + su4Khat 2 4 1 = (1 / 2 : ℝ) • !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
theorem isZeroRowSum_su4K_add_su4Khat_two_four_one : IsZeroRowSum (su4K + su4Khat 2 4 1) := by
  rw [isZeroRowSum_iff, su4K_add_su4Khat_two_four_one]
  intro a; fin_cases a <;> simp [Fin.sum_univ_three]; norm_num

/-! ### Reduction Helpers for 3-Particle `su(4)` Plateaux Equations -/

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma const_fin3_eq_vec (c : ℝ) : (fun _ : Fin 3 ↦ c) = ![c, c, c] := by
  ext i; fin_cases i <;> rfl

private lemma isPlateauxUV_su4Khat_iff (n1 n2 n3 : ℕ) (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat n1 n2 n3) xhat ↔
      (0 < xhat 0 ∧ 0 < xhat 1 ∧ 0 < xhat 2) ∧
        (xhat 0)⁻¹ = (1 + (xhat 0)⁻¹) ^ (((n1 : ℝ) - 1) / 2) *
          (1 + (xhat 1)⁻¹) ^ (((n3 : ℝ) - 2) / 2) * (1 + (xhat 2)⁻¹) ^ (((n3 : ℝ) - 1) / 2) ∧
        (xhat 1)⁻¹ = (1 + (xhat 0)⁻¹) ^ (((n3 : ℝ) - 2) / 2) *
          (1 + (xhat 1)⁻¹) ^ (((n2 : ℝ) - 2) / 2) * (1 + (xhat 2)⁻¹) ^ (((n3 : ℝ) - 2) / 2) ∧
        (xhat 2)⁻¹ = (1 + (xhat 0)⁻¹) ^ (((n3 : ℝ) - 1) / 2) *
          (1 + (xhat 1)⁻¹) ^ (((n3 : ℝ) - 2) / 2) * (1 + (xhat 2)⁻¹) ^ (((n1 : ℝ) - 1) / 2) := by
  rw [isPlateauxUV_iff, forall_fin_three, forall_fin_three]
  simp only [Fin.prod_univ_three, Fin.isValue, su4K_apply, su4Khat_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  have h1 : -(1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (n1 : ℝ) = ((n1 : ℝ) - 1) / 2 := by ring
  have h2 : -(1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * (n2 : ℝ) = ((n2 : ℝ) - 2) / 2 := by ring
  have h3a : -(1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (n3 : ℝ) = ((n3 : ℝ) - 1) / 2 := by ring
  have h3b : -(1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * (n3 : ℝ) = ((n3 : ℝ) - 2) / 2 := by ring
  rw [h1, h2, h3a, h3b, mul_assoc, mul_assoc, mul_assoc]

private lemma isPlateauxUV_su4Khat_symm_iff (n1 n2 n3 : ℕ) (x1 x2 : ℝ) :
    IsPlateauxUV su4K (su4Khat n1 n2 n3) ![x1, x2, x1] ↔
      (0 < x1 ∧ 0 < x2) ∧
        x1⁻¹ = (1 + x1⁻¹) ^ (((n1 : ℝ) + (n3 : ℝ) - 2) / 2) *
          (1 + x2⁻¹) ^ (((n3 : ℝ) - 2) / 2) ∧
        x2⁻¹ = (1 + x1⁻¹) ^ ((n3 : ℝ) - 2) * (1 + x2⁻¹) ^ (((n2 : ℝ) - 2) / 2) := by
  rw [isPlateauxUV_su4Khat_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpow1 (hp1 : 0 < 1 + x1⁻¹) : (1 + x1⁻¹) ^ (((n1 : ℝ) - 1) / 2) *
      (1 + x2⁻¹) ^ (((n3 : ℝ) - 2) / 2) * (1 + x1⁻¹) ^ (((n3 : ℝ) - 1) / 2) =
      (1 + x1⁻¹) ^ (((n1 : ℝ) + (n3 : ℝ) - 2) / 2) * (1 + x2⁻¹) ^ (((n3 : ℝ) - 2) / 2) := by
    rw [mul_right_comm, ← Real.rpow_add hp1]; congr 2; ring
  have hpow2 (hp1 : 0 < 1 + x1⁻¹) : (1 + x1⁻¹) ^ (((n3 : ℝ) - 2) / 2) *
      (1 + x2⁻¹) ^ (((n2 : ℝ) - 2) / 2) * (1 + x1⁻¹) ^ (((n3 : ℝ) - 2) / 2) =
      (1 + x1⁻¹) ^ ((n3 : ℝ) - 2) * (1 + x2⁻¹) ^ (((n2 : ℝ) - 2) / 2) := by
    rw [mul_right_comm, ← Real.rpow_add hp1]; congr 2; ring
  constructor
  · rintro ⟨⟨hx1, hx2, _⟩, he0, he1, _⟩; have hp1 := add_pos one_pos (inv_pos.mpr hx1)
    exact ⟨⟨hx1, hx2⟩, he0.trans (hpow1 hp1), he1.trans (hpow2 hp1)⟩
  · rintro ⟨⟨hx1, hx2⟩, heq1, heq2⟩; have hp1 := add_pos one_pos (inv_pos.mpr hx1)
    have he0 := heq1.trans (hpow1 hp1).symm
    exact ⟨⟨hx1, hx2, hx1⟩, he0, heq2.trans (hpow2 hp1).symm, he0.trans (by ac_rfl)⟩

private lemma eq_of_plateaux_diff_lt_one {d e u0 u1 : ℝ} (h0 : 0 < u0) (h1 : 0 < u1)
    (hlt : d - e < 1) (heq0 : u0 = (1 + u0) ^ d * (1 + u1) ^ e)
    (heq1 : u1 = (1 + u0) ^ e * (1 + u1) ^ d) : u0 = u1 := by
  have hp0 := add_pos one_pos h0; have hp1 := add_pos one_pos h1
  have hrat : u0 / u1 = ((1 + u0) / (1 + u1)) ^ (d - e) := by
    have hdiv : u0 / u1 = ((1 + u0) ^ d * (1 + u1) ^ e) / ((1 + u0) ^ e * (1 + u1) ^ d) := by
      rw [← heq0, ← heq1]
    rw [hdiv, Real.div_rpow hp0.le hp1.le, Real.rpow_sub hp0, Real.rpow_sub hp1]
    field_simp [(Real.rpow_pos_of_pos hp0 d).ne', (Real.rpow_pos_of_pos hp0 e).ne',
      (Real.rpow_pos_of_pos hp1 e).ne', (Real.rpow_pos_of_pos hp1 d).ne']
  have hnot_lt : ∀ a b : ℝ, 0 < a → 0 < b →
      a / b = ((1 + a) / (1 + b)) ^ (d - e) → ¬ a < b := by
    intro a b ha hb hr hab
    have hq_pos : 0 < (1 + a) / (1 + b) := div_pos (by linarith) (by linarith)
    have hq_lt1 : (1 + a) / (1 + b) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1 : a / b < (1 + a) / (1 + b) := by
      rw [div_lt_div_iff₀ (ha.trans hab) (by linarith)]; nlinarith
    have h2 : (1 + a) / (1 + b) < ((1 + a) / (1 + b)) ^ (d - e) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hq_pos hq_lt1 hlt
    linarith
  rcases lt_trichotomy u0 u1 with hlt0 | heq | hgt0
  · exact absurd hlt0 (hnot_lt u0 u1 h0 h1 hrat)
  · exact heq
  · have hrat' : u1 / u0 = ((1 + u1) / (1 + u0)) ^ (d - e) := by
      rw [← inv_div u0 u1, hrat, ← Real.inv_rpow (div_pos hp0 hp1).le, inv_div]
    exact absurd hgt0 (hnot_lt u1 u0 h1 h0 hrat')

private lemma isPlateauxUV_su4Khat_n3_two_iff (n1 n2 : ℕ) (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat n1 n2 2) xhat ↔
      (0 < xhat 0 ∧ 0 < xhat 1 ∧ 0 < xhat 2) ∧
        (xhat 0)⁻¹ = (1 + (xhat 0)⁻¹) ^ (((n1 : ℝ) - 1) / 2) * (1 + (xhat 2)⁻¹) ^ (1 / 2 : ℝ) ∧
        (xhat 1)⁻¹ = (1 + (xhat 1)⁻¹) ^ (((n2 : ℝ) - 2) / 2) ∧
        (xhat 2)⁻¹ =
          (1 + (xhat 0)⁻¹) ^ (1 / 2 : ℝ) * (1 + (xhat 2)⁻¹) ^ (((n1 : ℝ) - 1) / 2) := by
  rw [isPlateauxUV_su4Khat_iff]
  have hz : (((2 : ℕ) : ℝ) - 2) / 2 = 0 := by norm_num
  have hh : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  simp only [hz, hh, Real.rpow_zero, mul_one, one_mul]

private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one]
private lemma sq_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
private lemma rpow_half_mul_neg_half {a : ℝ} (ha : 0 < a) :
    a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
private lemma rpow_neg_half_mul_self {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * a * a ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [mul_right_comm, ← Real.rpow_add ha, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, inv_mul_cancel₀ ha.ne']

private lemma one_add_inv_goldenRatio : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  refine mul_right_cancel₀ hphi ?_
  rw [add_mul, one_mul, inv_mul_cancel₀ hphi, ← sq, Real.goldenRatio_sq, add_comm]
private lemma inv_one_add_goldenRatio : (1 + Real.goldenRatio)⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
  rw [add_comm, ← Real.goldenRatio_sq]
private lemma inv_one_add_inv_goldenRatio : (1 + Real.goldenRatio⁻¹)⁻¹ = Real.goldenRatio⁻¹ := by
  rw [one_add_inv_goldenRatio]
private lemma one_add_goldenRatio_rpow_half :
    (1 + Real.goldenRatio) ^ (1 / 2 : ℝ) = Real.goldenRatio := by
  rw [add_comm 1 Real.goldenRatio, ← Real.goldenRatio_sq, sq_rpow_half Real.goldenRatio_pos.le]

private lemma eq_sq_add_one_of_rpow_half {u v : ℝ} (hv : 0 < 1 + v)
    (h : u = (1 + v) ^ (1 / 2 : ℝ)) : u ^ 2 = 1 + v := by
  have h2 := congrArg (· ^ (2 : ℕ)) h
  rwa [← Real.rpow_natCast ((1 + v) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hv.le,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h2

private lemma eq_goldenRatio_of_pos_of_sq_sub {u : ℝ} (hu : 0 < u) (heq : u ^ 2 - u - 1 = 0) :
    u = Real.goldenRatio := by
  have hfact : (u - Real.goldenRatio) * (u + Real.goldenRatio - 1) = 0 := by
    linarith [Real.goldenRatio_sq, show (u - Real.goldenRatio) * (u + Real.goldenRatio - 1) =
      u ^ 2 - u - Real.goldenRatio ^ 2 + Real.goldenRatio by ring]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right
    (by linarith [Real.one_lt_goldenRatio]))

private lemma eq_inv_goldenRatio_of_pos_of_sq_add {u : ℝ} (hu : 0 < u)
    (heq : u ^ 2 + u - 1 = 0) : u = Real.goldenRatio⁻¹ := by
  have hphi_poly : (Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio⁻¹ - 1 = 0 := by
    rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]; ring
  have hfact : (u - Real.goldenRatio⁻¹) * (u + Real.goldenRatio⁻¹ + 1) = 0 := by
    linarith [show (u - Real.goldenRatio⁻¹) * (u + Real.goldenRatio⁻¹ + 1) =
      u ^ 2 + u - (Real.goldenRatio⁻¹) ^ 2 - Real.goldenRatio⁻¹ by ring]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right
    (by linarith [inv_pos.mpr Real.goldenRatio_pos]))

private lemma n3_two_outer_zero_iff {u0 u2 : ℝ} (h0 : 0 < u0) (h2 : 0 < u2) :
    (u0 = (1 + u0) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * (1 + u2) ^ (1 / 2 : ℝ) ∧
        u2 = (1 + u0) ^ (1 / 2 : ℝ) * (1 + u2) ^ ((((0 : ℕ) : ℝ) - 1) / 2)) ↔
      u0 = 1 ∧ u2 = 1 := by
  rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num]
  constructor
  · rintro ⟨he0, he2⟩
    have hueq : u0 = u2 := eq_of_plateaux_diff_lt_one h0 h2 (by norm_num) he0 he2
    subst hueq
    rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero] at he0
    exact ⟨he0, he0⟩
  · rintro ⟨rfl, rfl⟩
    have hc := (rpow_half_mul_neg_half (by norm_num : (0 : ℝ) < 1 + 1)).symm
    exact ⟨by rw [mul_comm]; exact hc, hc⟩

private lemma n3_two_outer_one_iff {u0 u2 : ℝ} (h0 : 0 < u0) (h2 : 0 < u2) :
    (u0 = (1 + u0) ^ ((((1 : ℕ) : ℝ) - 1) / 2) * (1 + u2) ^ (1 / 2 : ℝ) ∧
        u2 = (1 + u0) ^ (1 / 2 : ℝ) * (1 + u2) ^ ((((1 : ℕ) : ℝ) - 1) / 2)) ↔
      u0 = Real.goldenRatio ∧ u2 = Real.goldenRatio := by
  simp only [show (((1 : ℕ) : ℝ) - 1) / 2 = 0 by norm_num, Real.rpow_zero, one_mul, mul_one]
  constructor
  · rintro ⟨he0, he2⟩
    have hueq : u0 = u2 := eq_of_plateaux_diff_lt_one (d := 0) (e := 1 / 2) h0 h2 (by norm_num)
      (by simpa [Real.rpow_zero] using he0) (by simpa [Real.rpow_zero] using he2)
    subst hueq
    have heq := eq_goldenRatio_of_pos_of_sq_sub h0
      (by linarith [eq_sq_add_one_of_rpow_half (by linarith) he0])
    exact ⟨heq, heq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨one_add_goldenRatio_rpow_half.symm, one_add_goldenRatio_rpow_half.symm⟩

private lemma n3_two_mid_zero_iff {u : ℝ} (hu : 0 < u) :
    u = (1 + u) ^ ((((0 : ℕ) : ℝ) - 2) / 2) ↔ u = Real.goldenRatio⁻¹ := by
  rw [show (((0 : ℕ) : ℝ) - 2) / 2 = -1 by norm_num, Real.rpow_neg_one]
  constructor
  · intro heq
    have hmul := congrArg (· * (1 + u)) heq
    rw [inv_mul_cancel₀ (by linarith : 1 + u ≠ 0)] at hmul
    exact eq_inv_goldenRatio_of_pos_of_sq_add hu
      (by linarith [show u * (1 + u) = u ^ 2 + u by ring])
  · rintro rfl; rw [one_add_inv_goldenRatio]

private lemma n3_two_mid_two_iff {u : ℝ} :
    u = (1 + u) ^ ((((2 : ℕ) : ℝ) - 2) / 2) ↔ u = 1 := by
  rw [show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_zero]

private lemma n3_two_mid_three_iff {u : ℝ} (hu : 0 < u) :
    u = (1 + u) ^ ((((3 : ℕ) : ℝ) - 2) / 2) ↔ u = Real.goldenRatio := by
  rw [show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num]
  exact ⟨fun h ↦ eq_goldenRatio_of_pos_of_sq_sub hu
    (by linarith [eq_sq_add_one_of_rpow_half (by linarith) h]),
    fun h ↦ h ▸ one_add_goldenRatio_rpow_half.symm⟩

private lemma isPlateauxUV_su4_n3_two_char {n1 n2 : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hOut : ∀ {u0 u2 : ℝ}, 0 < u0 → 0 < u2 →
      ((u0 = (1 + u0) ^ (((n1 : ℝ) - 1) / 2) * (1 + u2) ^ (1 / 2 : ℝ) ∧
        u2 = (1 + u0) ^ (1 / 2 : ℝ) * (1 + u2) ^ (((n1 : ℝ) - 1) / 2)) ↔
        u0 = a⁻¹ ∧ u2 = a⁻¹))
    (hMid : ∀ {u1 : ℝ}, 0 < u1 → (u1 = (1 + u1) ^ (((n2 : ℝ) - 2) / 2) ↔ u1 = b⁻¹))
    (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat n1 n2 2) xhat ↔ xhat = ![a, b, a] := by
  rw [isPlateauxUV_su4Khat_n3_two_iff]
  constructor
  · rintro ⟨⟨hx0, hx1, hx2⟩, he0, he1, he2⟩
    obtain ⟨hu0, hu2⟩ := (hOut (inv_pos.mpr hx0) (inv_pos.mpr hx2)).mp ⟨he0, he2⟩
    have hu1 := (hMid (inv_pos.mpr hx1)).mp he1
    ext i; fin_cases i <;> simp [inv_injective hu0, inv_injective hu1, inv_injective hu2]
  · rintro rfl
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have ho := (hOut (inv_pos.mpr ha) (inv_pos.mpr ha)).mpr ⟨rfl, rfl⟩
    exact ⟨⟨ha, hb, ha⟩, ho.1, (hMid (inv_pos.mpr hb)).mpr rfl, ho.2⟩

/-! ### Heptagonal Cubic Roots, Erratum #5, and Dilogarithm Identities (eq. (1682)) -/

/-- Heptagonal root `r = 2 cos(2π / 7) ≈ 1.2469796`. -/
def heptagonR : ℝ := 2 * Real.cos (2 * Real.pi / 7)
theorem heptagonR_def : heptagonR = 2 * Real.cos (2 * Real.pi / 7) := (rfl)

/-- Heptagonal dilogarithm parameter `a = (1 + r)⁻¹ ≈ 0.4450419`. -/
def heptagonA : ℝ := (1 + heptagonR)⁻¹
theorem heptagonA_def : heptagonA = (1 + heptagonR)⁻¹ := (rfl)

/-- Heptagonal plateau value `2 cos(π / 7) - 1 ≈ 0.8019377` (Table II `(2, 2, 1)`). -/
def heptagonX8019 : ℝ := 2 * Real.cos (Real.pi / 7) - 1
theorem heptagonX8019_def : heptagonX8019 = 2 * Real.cos (Real.pi / 7) - 1 := (rfl)

/-- Heptagonal plateau value `2 cos(π / 7) ≈ 1.8019377` (Table II `(1, 2, 1)`). -/
def heptagonX18019 : ℝ := 2 * Real.cos (Real.pi / 7)
theorem heptagonX18019_def : heptagonX18019 = 2 * Real.cos (Real.pi / 7) := (rfl)

/-- Heptagonal plateau value `r + 1 ≈ 2.2469796` (Table II `(2, 2, 1)`). -/
def heptagonX22469 : ℝ := heptagonR + 1
theorem heptagonX22469_def : heptagonX22469 = heptagonR + 1 := (rfl)

/-- Heptagonal plateau value `r^2 + 2r ≈ 4.0489173` (Table II `(2, 0, 0)`). -/
def heptagonX40489 : ℝ := heptagonR ^ 2 + 2 * heptagonR
theorem heptagonX40489_def : heptagonX40489 = heptagonR ^ 2 + 2 * heptagonR := (rfl)

/-- `heptagonR` satisfies the second cubic of eq. (1682): `r^3 + r^2 - 2r - 1 = 0`. -/
theorem heptagonR_cube_eq : heptagonR ^ 3 + heptagonR ^ 2 - 2 * heptagonR - 1 = 0 := by
  let t : ℝ := Real.pi / 7
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; positivity) (by dsimp [t]; linarith [Real.pi_pos])
  have htel (k : ℕ) : 2 * Real.sin t * Real.cos ((k : ℝ) * t) =
      Real.sin (((k : ℝ) + 1) * t) - Real.sin (((k : ℝ) - 1) * t) := by
    rw [show ((k : ℝ) + 1) * t = (k : ℝ) * t + t by ring,
      show ((k : ℝ) - 1) * t = (k : ℝ) * t - t by ring, Real.sin_add, Real.sin_sub]; ring
  have htel1 := htel 2; have htel2 := htel 4; have htel3 := htel 6; norm_num at htel1 htel2 htel3
  have hsin7 : Real.sin (7 * t) = 0 := by
    rw [show 7 * t = Real.pi by dsimp [t]; ring, Real.sin_pi]
  have hprod : Real.sin t *
      (1 + 2 * Real.cos (2 * t) + 2 * Real.cos (4 * t) + 2 * Real.cos (6 * t)) = 0 := by
    linarith [htel1, htel2, htel3, hsin7]
  have hsum : 1 + 2 * Real.cos (2 * t) + 2 * Real.cos (4 * t) + 2 * Real.cos (6 * t) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hsin_pos.ne'
  have hr : 2 * Real.cos (2 * t) = heptagonR := by rw [heptagonR_def]; congr 2; dsimp [t]; ring
  have hcos2 : 2 * Real.cos (4 * t) = heptagonR ^ 2 - 2 := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, ← hr]; ring
  have hcos3 : 2 * Real.cos (6 * t) = heptagonR ^ 3 - 3 * heptagonR := by
    rw [show 6 * t = 3 * (2 * t) by ring, Real.cos_three_mul, ← hr]; ring
  linarith

theorem heptagonR_gt_one : 1 < heptagonR := by
  rw [heptagonR_def]
  have hcos := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (show 2 * Real.pi / 7 < Real.pi / 3 by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hcos; linarith

theorem heptagonR_lt_two : heptagonR < 2 := by
  rw [heptagonR_def]
  have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (show (0 : ℝ) < 2 * Real.pi / 7 by positivity)
  rw [Real.cos_zero] at hcos; linarith

private lemma heptagon_poly_factor (x y : ℝ) :
    (x ^ 3 + x ^ 2 - 2 * x - 1) - (y ^ 3 + y ^ 2 - 2 * y - 1) =
      (x - y) * (x ^ 2 + x * y + y ^ 2 + x + y - 2) := by ring

/-- Tight rational interval `1.24 < heptagonR < 1.25`. -/
theorem heptagonR_bounds : 1.24 < heptagonR ∧ heptagonR < 1.25 := by
  have hr1 := heptagonR_gt_one; have hrc := heptagonR_cube_eq
  have hlo : 1.246 < heptagonR := by
    by_contra hle; push Not at hle
    have hf := heptagon_poly_factor 1.246 heptagonR; rw [hrc, sub_zero] at hf
    have hfac : 0 < (1.246 : ℝ) ^ 2 + 1.246 * heptagonR + heptagonR ^ 2 +
        1.246 + heptagonR - 2 := by nlinarith
    have hval : (1.246 : ℝ) ^ 3 + 1.246 ^ 2 - 2 * 1.246 - 1 < 0 := by norm_num
    nlinarith
  have hhi : heptagonR < 1.247 := by
    by_contra hle; push Not at hle
    have hf := heptagon_poly_factor heptagonR 1.247; rw [hrc, zero_sub] at hf
    have hfac : 0 < heptagonR ^ 2 + heptagonR * 1.247 + 1.247 ^ 2 +
        heptagonR + 1.247 - 2 := by nlinarith
    have hval : 0 < (1.247 : ℝ) ^ 3 + 1.247 ^ 2 - 2 * 1.247 - 1 := by norm_num
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Algebraic expression `heptagonX18019 = r^2 + r - 1`. -/
theorem heptagonX18019_eq : heptagonX18019 = heptagonR ^ 2 + heptagonR - 1 := by
  have hpos_l : 0 < heptagonX18019 := by
    rw [heptagonX18019_def]
    linarith [Real.cos_pos_of_mem_Ioo (x := Real.pi / 7)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  have hpos_r : 0 < heptagonR ^ 2 + heptagonR - 1 := by nlinarith [heptagonR_gt_one]
  have hsq_l : heptagonX18019 ^ 2 = heptagonR + 2 := by
    rw [heptagonX18019_def, heptagonR_def]
    have h2 := Real.cos_two_mul (Real.pi / 7)
    rw [show 2 * (Real.pi / 7) = 2 * Real.pi / 7 by ring] at h2; nlinarith
  have hsq_r : (heptagonR ^ 2 + heptagonR - 1) ^ 2 = heptagonR + 2 := by
    have hid : (heptagonR ^ 2 + heptagonR - 1) ^ 2 - (heptagonR + 2) =
        (heptagonR + 1) * (heptagonR ^ 3 + heptagonR ^ 2 - 2 * heptagonR - 1) := by ring
    rw [heptagonR_cube_eq, mul_zero] at hid; linarith
  exact (sq_eq_sq₀ hpos_l.le hpos_r.le).mp (hsq_l.trans hsq_r.symm)

/-- `heptagonX8019` equals `heptagonR⁻¹`. -/
theorem heptagonX8019_eq_inv : heptagonX8019 = heptagonR⁻¹ := by
  have hx : heptagonX8019 = heptagonR ^ 2 + heptagonR - 2 := by
    rw [show heptagonX8019 = heptagonX18019 - 1 by rw [heptagonX8019_def, heptagonX18019_def],
      heptagonX18019_eq]; ring
  exact eq_inv_of_mul_eq_one_left (by rw [hx]; linarith [heptagonR_cube_eq])

theorem heptagonX8019_pos : 0 < heptagonX8019 := by
  rw [heptagonX8019_eq_inv]; exact inv_pos.mpr (by linarith [heptagonR_gt_one])
theorem heptagonX18019_pos : 0 < heptagonX18019 := by
  nlinarith [heptagonX18019_eq, heptagonR_gt_one]
theorem heptagonX22469_pos : 0 < heptagonX22469 := by
  rw [heptagonX22469_def]; linarith [heptagonR_gt_one]
theorem heptagonX40489_pos : 0 < heptagonX40489 := by
  rw [heptagonX40489_def]; nlinarith [heptagonR_gt_one]

/-- Tight rational intervals for `heptagonX8019`, `heptagonX18019`, `heptagonX22469`, and
`heptagonX40489`. -/
theorem heptagonX8019_bounds : 0.80 < heptagonX8019 ∧ heptagonX8019 < 0.81 := by
  obtain ⟨hr_lo, hr_hi⟩ := heptagonR_bounds; have hr_pos : 0 < heptagonR := by linarith
  rw [heptagonX8019_eq_inv]
  exact ⟨(lt_inv_comm₀ (by norm_num) hr_pos).mpr (by linarith),
    (inv_lt_comm₀ hr_pos (by norm_num)).mpr (by linarith)⟩
theorem heptagonX18019_bounds : 1.80 < heptagonX18019 ∧ heptagonX18019 < 1.81 := by
  have h1 : heptagonX18019 = heptagonX8019 + 1 := by
    rw [heptagonX18019_def, heptagonX8019_def]; ring
  obtain ⟨hlo, hhi⟩ := heptagonX8019_bounds; exact ⟨by linarith, by linarith⟩
theorem heptagonX22469_bounds : 2.24 < heptagonX22469 ∧ heptagonX22469 < 2.25 := by
  rw [heptagonX22469_def]; obtain ⟨hlo, hhi⟩ := heptagonR_bounds; exact ⟨by linarith, by linarith⟩
theorem heptagonX40489_bounds : 4.01 < heptagonX40489 ∧ heptagonX40489 < 4.07 := by
  rw [heptagonX40489_def]; obtain ⟨hlo, hhi⟩ := heptagonR_bounds
  exact ⟨by nlinarith, by nlinarith⟩

/-- `heptagonX8019` solves `x^3 + 2x^2 - x - 1 = 0`. -/
theorem heptagonX8019_cubic_eq :
    heptagonX8019 ^ 3 + 2 * heptagonX8019 ^ 2 - heptagonX8019 - 1 = 0 := by
  rw [heptagonX8019_eq_inv]
  field_simp [(by linarith [heptagonR_gt_one] : heptagonR ≠ 0)]; linarith [heptagonR_cube_eq]

/-- Source erratum #5 (`AhnAndreFINAL2.tex` line 1679, eq. (1682)): the literal first cubic
`x^3 - 2x^2 - x + 1` is strictly negative at `x = heptagonX8019 ≈ 0.8019`. -/
theorem heptagonX8019_not_cubic_literal :
    heptagonX8019 ^ 3 - 2 * heptagonX8019 ^ 2 - heptagonX8019 + 1 < 0 ∧
      heptagonX8019 ^ 3 - 2 * heptagonX8019 ^ 2 - heptagonX8019 + 1 ≠ 0 := by
  have hval : heptagonX8019 ^ 3 - 2 * heptagonX8019 ^ 2 - heptagonX8019 + 1 =
      2 - 4 * heptagonX8019 ^ 2 := by linarith [heptagonX8019_cubic_eq]
  have hneg : heptagonX8019 ^ 3 - 2 * heptagonX8019 ^ 2 - heptagonX8019 + 1 < 0 := by
    nlinarith [heptagonX8019_bounds.1]
  exact ⟨hneg, hneg.ne⟩

/-- `-heptagonX8019` and `heptagonX22469` solve the literal first cubic `x^3 - 2x^2 - x + 1 = 0`.
-/
theorem neg_heptagonX8019_cubic_eq :
    (-heptagonX8019) ^ 3 - 2 * (-heptagonX8019) ^ 2 - (-heptagonX8019) + 1 = 0 := by
  linarith [heptagonX8019_cubic_eq]
theorem heptagonX22469_cubic_eq :
    heptagonX22469 ^ 3 - 2 * heptagonX22469 ^ 2 - heptagonX22469 + 1 = 0 := by
  rw [heptagonX22469_def]; linarith [heptagonR_cube_eq]

/-- `heptagonA` solves `a^3 - a^2 - 2a + 1 = 0` with `0 < heptagonA < 1 / 2`. -/
theorem heptagonA_cubic_eq : heptagonA ^ 3 - heptagonA ^ 2 - 2 * heptagonA + 1 = 0 := by
  rw [heptagonA_def]
  field_simp [(by linarith [heptagonR_gt_one] : 1 + heptagonR ≠ 0)]; linarith [heptagonR_cube_eq]
theorem heptagonA_bounds : 0 < heptagonA ∧ heptagonA < 1 / 2 := by
  rw [heptagonA_def]; have hr1 := heptagonR_gt_one
  exact ⟨inv_pos.mpr (by linarith),
    (inv_lt_comm₀ (by linarith) (by norm_num)).mpr
      (by linarith : (1 / 2 : ℝ)⁻¹ < 1 + heptagonR)⟩

/-- Three-line Watson/Abel heptagonal dilogarithm identities for `a = heptagonA`. -/
theorem heptagonal_rogers_identities :
    2 * Real.rogersDilogarithm heptagonA + Real.rogersDilogarithm (heptagonA ^ 2) =
        (8 / 7 : ℝ) * (Real.pi ^ 2 / 6) ∧
      2 * Real.rogersDilogarithm heptagonA +
          Real.rogersDilogarithm (heptagonA ^ 2 / (1 - heptagonA)) =
        (9 / 7 : ℝ) * (Real.pi ^ 2 / 6) ∧
      2 * Real.rogersDilogarithm (1 - heptagonA) +
          Real.rogersDilogarithm (heptagonA / (1 + heptagonA)) =
        (10 / 7 : ℝ) * (Real.pi ^ 2 / 6) := by
  let a := heptagonA; let c := a / (1 + a); let d := a ^ 2; let e := a ^ 2 / (1 - a)
  obtain ⟨ha0, ha_half⟩ := heptagonA_bounds
  have ha1 : a < 1 := ha_half.trans (by norm_num); have h1a0 := sub_pos.mpr ha1
  have h1a1 : 1 - a < 1 := sub_lt_self 1 ha0; have h1pa : 1 + a ≠ 0 := (add_pos one_pos ha0).ne'
  have ha_cub := heptagonA_cubic_eq; have he0 := div_pos (sq_pos_of_pos ha0) h1a0
  have he_lt1 : e < 1 := by dsimp [e]; rw [div_lt_one h1a0]; nlinarith
  have hc_eq : (1 - a) * (1 - a) = c := by
    dsimp [c]; rw [eq_div_iff h1pa]; ring_nf; linarith [ha_cub]
  have hab1 := Real.rogersDilogarithm_abel ha0 ha1 ha0 ha1
  have h1_c : a * (1 - a) / (1 - a * a) = c := by
    dsimp [c]; rw [div_eq_div_iff (by nlinarith) h1pa]; ring
  rw [h1_c, show a * a = d from (sq a).symm] at hab1
  have hab2 := Real.rogersDilogarithm_abel h1a0 h1a1 h1a0 h1a1
  have h2_e : (1 - a) * (1 - (1 - a)) / (1 - (1 - a) * (1 - a)) = e := by
    dsimp [e]; rw [div_eq_div_iff (by nlinarith) h1a0.ne']
    have hid : (1 - a) * (1 - (1 - a)) * (1 - a) - a ^ 2 * (1 - (1 - a) * (1 - a)) =
        a * (a ^ 3 - a ^ 2 - 2 * a + 1) := by ring
    rw [ha_cub, mul_zero] at hid; linarith
  rw [h2_e, hc_eq] at hab2
  have hab3 := Real.rogersDilogarithm_abel h1a0 h1a1 he0 he_lt1
  have h3_d : (1 - a) * e = d := mul_div_cancel₀ _ h1a0.ne'
  have h3_a : (1 - a) * (1 - e) / (1 - (1 - a) * e) = a := by
    rw [h3_d, mul_sub, mul_one, h3_d]; dsimp [d]; rw [div_eq_iff (by nlinarith)]
    linarith [ha_cub, show (1 - a - a ^ 2) - a * (1 - a ^ 2) = a ^ 3 - a ^ 2 - 2 * a + 1 by ring]
  have h3_d' : e * (1 - (1 - a)) / (1 - (1 - a) * e) = d := by
    rw [h3_d, show e * (1 - (1 - a)) = a ^ 3 / (1 - a) by dsimp [e]; ring]
    dsimp [d]; rw [div_div, div_eq_iff (mul_ne_zero h1a0.ne' (by nlinarith))]
    have hid : a ^ 3 - a ^ 2 * ((1 - a) * (1 - a ^ 2)) =
        -(a ^ 2) * (a ^ 3 - a ^ 2 - 2 * a + 1) := by ring
    rw [ha_cub, mul_zero] at hid; linarith
  rw [h3_a, h3_d', h3_d] at hab3
  have href := Real.rogersDilogarithm_add_one_sub ha0.le ha1.le
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma inv_one_add_heptagonR : (1 + heptagonR)⁻¹ = heptagonA := by rw [heptagonA_def]
private lemma inv_one_add_heptagonX40489 : (1 + heptagonX40489)⁻¹ = heptagonA ^ 2 := by
  rw [heptagonX40489_def, heptagonA_def, inv_pow]; congr 1; ring
private lemma inv_one_add_heptagonX18019 :
    (1 + heptagonX18019)⁻¹ = heptagonA ^ 2 / (1 - heptagonA) := by
  rw [heptagonX18019_eq, heptagonA_def]
  have hr : 0 < heptagonR := by linarith [heptagonR_gt_one]
  have h1 : 1 + heptagonR ≠ 0 := by positivity
  have hsub : 1 - (1 + heptagonR)⁻¹ = heptagonR / (1 + heptagonR) := by field_simp [h1]; ring
  rw [show 1 + (heptagonR ^ 2 + heptagonR - 1) = heptagonR * (1 + heptagonR) by ring, hsub]
  field_simp [hr.ne', h1]
private lemma inv_one_add_heptagonX8019 : (1 + heptagonX8019)⁻¹ = 1 - heptagonA := by
  rw [heptagonX8019_eq_inv, heptagonA_def]
  have hr : 0 < heptagonR := by linarith [heptagonR_gt_one]
  rw [show 1 + heptagonR⁻¹ = (1 + heptagonR) / heptagonR by field_simp [hr.ne']; ring, inv_div]
  field_simp [(by positivity : 1 + heptagonR ≠ 0)]; ring
private lemma inv_one_add_heptagonX22469 :
    (1 + heptagonX22469)⁻¹ = heptagonA / (1 + heptagonA) := by
  rw [heptagonX22469_def, heptagonA_def, inv_eq_iff_eq_inv, inv_div]
  have hr : 0 < heptagonR := by linarith [heptagonR_gt_one]
  field_simp [(by positivity : 1 + heptagonR ≠ 0),
    (by positivity : 1 + (heptagonR + 1) ≠ 0), (by positivity : 1 + (1 + heptagonR)⁻¹ ≠ 0)]
  ring

/-! ### IR Solution `(0, 0, 0)` and $c_{\mathrm{IR}} = 1$ (Table II, Row 1) -/

/-- The `su(4)` IR TBA plateau vector `x_IR = ![2, 3, 2]` (Table II, `(0, 0, 0)`). -/
def su4XIR : Fin 3 → ℝ := ![2, 3, 2]
theorem su4XIR_def : su4XIR = ![(2 : ℝ), 3, 2] := (rfl)
@[simp] theorem su4XIR_apply (a : Fin 3) : su4XIR a = ![(2 : ℝ), 3, 2] a := (rfl)

/-- `su4XIR` is the unique positive solution of the `su(4)` IR plateaux equation. -/
theorem isPlateauxIR_su4_iff (x : Fin 3 → ℝ) : IsPlateauxIR su4K x ↔ x = su4XIR := by
  rw [← isPlateauxUV_zero_iff_isPlateauxIR, su4K_eq_adeK, ← zero_smul ℝ (adeKhat0 su4Inc),
    show (0 : ℝ) • adeKhat0 su4Inc = ((0 : ℝ) / 2) • adeKhat0 su4Inc by simp,
    isPlateauxUV_ade_iff su4Inc isUnit_two_sub_su4Inc 0 x, forall_fin_three, forall_fin_three]
  simp only [Fin.prod_univ_three, Fin.isValue, su4Inc_apply, Matrix.of_apply, Matrix.one_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]; norm_num; simp only [Real.rpow_neg_one]
  constructor
  · rintro ⟨⟨hx0, hx1, hx2⟩, he0, he1, he2⟩
    have houter {u : ℝ} (hu : u ≠ 0) (he : (u ^ 2)⁻¹ * x 1 = (1 + (x 1)⁻¹)⁻¹) :
        u ^ 2 = 1 + x 1 := by
      have hmul := congrArg (· * u ^ 2 * (1 + (x 1)⁻¹) * x 1) he
      field_simp [hu, hx1.ne', (add_pos one_pos (inv_pos.mpr hx1)).ne'] at hmul; linarith
    have h0 := houter hx0.ne' he0; have h2 := houter hx2.ne' ((mul_comm _ _).trans he2)
    have h02 : x 0 = x 2 := (sq_eq_sq₀ hx0.le hx2.le).mp (by linarith)
    have h1 : x 1 ^ 2 = (1 + x 0) * (1 + x 2) := by
      have hp0 := add_pos one_pos (inv_pos.mpr hx0); have hp2 := add_pos one_pos (inv_pos.mpr hx2)
      have hmul := congrArg (· * x 1 ^ 2 * (1 + (x 0)⁻¹) * (1 + (x 2)⁻¹) * x 0 * x 2) he1
      field_simp [hx0.ne', hx1.ne', hx2.ne', hp0.ne', hp2.ne'] at hmul; linarith
    have h1_lin : x 1 = 1 + x 0 :=
      (sq_eq_sq₀ hx1.le (by linarith)).mp (by rwa [← h02, ← sq] at h1)
    have hx0_eq : x 0 = 2 := sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith :
      (x 0 - 2) * (x 0 + 1) = 0)).resolve_right (by linarith))
    ext i; fin_cases i <;> simp [su4XIR_apply, hx0_eq, h02.symm.trans hx0_eq,
      show x 1 = 3 by linarith]
  · rintro rfl; refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
    simp only [su4XIR_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num

theorem isPlateauxIR_su4 : IsPlateauxIR su4K su4XIR := (isPlateauxIR_su4_iff su4XIR).mpr rfl

/-- Watson/Abel identity from `Abel(1/2, 1/2)`: `2 L(1/3) + L(1/4) = π^2 / 6`. -/
theorem two_mul_rogers_one_third_add_one_fourth :
    2 * Real.rogersDilogarithm (1 / 3) + Real.rogersDilogarithm (1 / 4) = Real.pi ^ 2 / 6 := by
  have hab := Real.rogersDilogarithm_abel (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hab; rw [Real.rogersDilogarithm_one_half] at hab; linarith

/-- The `su(4)` IR central charge `c_IR = 1 = c([su(4)]_1)`. -/
theorem cIR_su4 : cIR su4XIR = 1 := by
  rw [cIR_apply, cIRFromY_apply, Fin.sum_univ_three]
  simp only [su4XIR_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [show (1 + (2 : ℝ))⁻¹ = 1 / 3 by norm_num, show (1 + (3 : ℝ))⁻¹ = 1 / 4 by norm_num]
  field_simp [Real.pi_ne_zero]; linarith [two_mul_rogers_one_third_add_one_fourth]
theorem su4_ir_coset_data : cIR su4XIR = 1 ∧ cIR su4XIR = gkoCosetCentralCharge (.A 3) 1 := by
  rw [cIR_su4, gko_su4_one]; exact ⟨rfl, rfl⟩

private lemma cUVFromY_su4_symm (y1 y2 : ℝ) :
    cUVFromY ![y1, y2, y1] su4XIR =
      (12 / Real.pi ^ 2) * (2 * Real.rogersDilogarithm y1 + Real.rogersDilogarithm y2) - 1 := by
  rw [cUVFromY_apply, Fin.sum_univ_three, cIR_su4]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma cUV_su4_symm (x1 x2 : ℝ) :
    cUV ![x1, x2, x1] su4XIR =
      (12 / Real.pi ^ 2) *
        (2 * Real.rogersDilogarithm (1 + x1)⁻¹ + Real.rogersDilogarithm (1 + x2)⁻¹) - 1 := by
  rw [cUV_apply, cUVFromY_apply, Fin.sum_univ_three, cIR_su4]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `(0, 0, 0)` conformal UV completion: `su4XIR` is the unique positive solution. -/
theorem isPlateauxUV_su4_zero_zero_zero_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 0 0 0) xhat ↔ xhat = su4XIR := by
  rw [su4Khat_zero_zero_zero, isPlateauxUV_zero_iff_isPlateauxIR, isPlateauxIR_su4_iff]
theorem isPlateauxUV_su4_zero_zero_zero : IsPlateauxUV su4K (su4Khat 0 0 0) su4XIR :=
  (isPlateauxUV_su4_zero_zero_zero_iff su4XIR).mpr rfl
theorem cUV_su4_zero_zero_zero : cUV su4XIR su4XIR = 1 ∧ cUV su4XIR su4XIR = cIR su4XIR := by
  rw [show cUV su4XIR su4XIR = cIR su4XIR by
    rw [cUV_apply, cUVFromY_apply, cIR_apply, cIRFromY_apply]; ring, cIR_su4]; exact ⟨rfl, rfl⟩

/-! ### Table II Positive Completions (Heptagonal `1/7` and Golden-Ratio `1/5` Families) -/

/-- `(2, 0, 0)` UV plateau vector `![r, r^2 + 2r, r] ≈ ![1.2469, 4.0489, 1.2469]`. -/
def su4X_two_zero_zero : Fin 3 → ℝ := ![heptagonR, heptagonX40489, heptagonR]
theorem su4X_two_zero_zero_def :
    su4X_two_zero_zero = ![heptagonR, heptagonX40489, heptagonR] := (rfl)
@[simp] theorem su4X_two_zero_zero_apply (a : Fin 3) :
    su4X_two_zero_zero a = ![heptagonR, heptagonX40489, heptagonR] a := (rfl)

/-- Table II `(2, 0, 0)`: `su4X_two_zero_zero` solves the plateaux equation with `c_UV = 9/7`. -/
theorem isPlateauxUV_su4_two_zero_zero :
    IsPlateauxUV su4K (su4Khat 2 0 0) su4X_two_zero_zero := by
  rw [su4X_two_zero_zero_def, isPlateauxUV_su4Khat_symm_iff]
  have hr : 0 < heptagonR := by linarith [heptagonR_gt_one]
  have h1x : 1 + heptagonX40489⁻¹ = (heptagonR + 1) ^ 2 / (heptagonR * (heptagonR + 2)) := by
    rw [heptagonX40489_def]
    field_simp [hr.ne', (by nlinarith : heptagonR ^ 2 + 2 * heptagonR ≠ 0)]; ring
  have h1r : 1 + heptagonR⁻¹ = (heptagonR + 1) / heptagonR := by field_simp [hr.ne']
  refine ⟨⟨hr, heptagonX40489_pos⟩, ?_, ?_⟩
  · rw [show (((2 : ℕ) : ℝ) + (0 : ℕ) - 2) / 2 = 0 by norm_num,
      show (((0 : ℕ) : ℝ) - 2) / 2 = -1 by norm_num, Real.rpow_zero, one_mul,
      Real.rpow_neg_one, h1x, inv_div]; field_simp [hr.ne']; linarith [heptagonR_cube_eq]
  · rw [show (((0 : ℕ) : ℝ) - 2) / 2 = -1 by norm_num, show ((0 : ℕ) : ℝ) - 2 = ((-2 : ℤ) : ℝ)
      by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, Real.rpow_neg_one, h1r, h1x,
      heptagonX40489_def]; field_simp [hr.ne']; nlinarith [heptagonR_cube_eq]
theorem cUV_su4_two_zero_zero : cUV su4X_two_zero_zero su4XIR = 9 / 7 := by
  rw [su4X_two_zero_zero_def, cUV_su4_symm, inv_one_add_heptagonR, inv_one_add_heptagonX40489,
    heptagonal_rogers_identities.1]; field_simp [Real.pi_ne_zero]; norm_num

/-- Constant golden-ratio UV plateau vector `![φ, φ, φ]`. -/
def su4X_phi : Fin 3 → ℝ := fun _ ↦ Real.goldenRatio
theorem su4X_phi_def : su4X_phi = fun (_ : Fin 3) ↦ Real.goldenRatio := (rfl)
@[simp] theorem su4X_phi_apply (a : Fin 3) : su4X_phi a = Real.goldenRatio := (rfl)

/-- Table II `(2, 4, 0)` and `(0, 2, 1)`: `su4X_phi` solves both with `c_UV = 7 / 5`. -/
theorem isPlateauxUV_su4_two_four_zero : IsPlateauxUV su4K (su4Khat 2 4 0) su4X_phi := by
  rw [su4X_phi_def, const_fin3_eq_vec, isPlateauxUV_su4Khat_symm_iff]
  have hphi := Real.goldenRatio_pos
  refine ⟨⟨hphi, hphi⟩, ?_, ?_⟩
  · rw [show (((2 : ℕ) : ℝ) + (0 : ℕ) - 2) / 2 = 0 by norm_num, show (((0 : ℕ) : ℝ) - 2) / 2 =
      -1 by norm_num, Real.rpow_zero, one_mul, Real.rpow_neg_one, one_add_inv_goldenRatio]
  · rw [show ((0 : ℕ) : ℝ) - 2 = ((-2 : ℤ) : ℝ) by norm_num, show (((4 : ℕ) : ℝ) - 2) / 2 =
      1 by norm_num, Real.rpow_intCast, Real.rpow_one, zpow_neg, zpow_two,
      one_add_inv_goldenRatio]; field_simp [hphi.ne']
theorem isPlateauxUV_su4_zero_two_one : IsPlateauxUV su4K (su4Khat 0 2 1) su4X_phi := by
  rw [su4X_phi_def, const_fin3_eq_vec, isPlateauxUV_su4Khat_symm_iff]
  have hphi := Real.goldenRatio_pos
  refine ⟨⟨hphi, hphi⟩, ?_, ?_⟩
  · rw [show (((0 : ℕ) : ℝ) + (1 : ℕ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
      show (((1 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num, one_add_inv_goldenRatio,
      ← Real.rpow_add hphi, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  · rw [show ((1 : ℕ) : ℝ) - 2 = -1 by norm_num, show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by
      norm_num, Real.rpow_zero, mul_one, Real.rpow_neg_one, one_add_inv_goldenRatio]
theorem cUV_su4_seven_fifths : cUV su4X_phi su4XIR = 7 / 5 := by
  rw [su4X_phi_def, const_fin3_eq_vec, cUV_su4_symm, inv_one_add_goldenRatio,
    Real.rogersDilogarithm_inv_goldenRatio_sq]; field_simp [Real.pi_ne_zero]; norm_num

/-- `(1, 2, 1)` minimal UV plateau vector `![r, 2 cos(π / 7), r]`. -/
def su4XMin : Fin 3 → ℝ := ![heptagonR, heptagonX18019, heptagonR]
theorem su4XMin_def : su4XMin = ![heptagonR, heptagonX18019, heptagonR] := (rfl)
@[simp] theorem su4XMin_apply (a : Fin 3) :
    su4XMin a = ![heptagonR, heptagonX18019, heptagonR] a := (rfl)

/-- Table II `(1, 2, 1)`: `su4XMin` solves the minimal UV equation with
`c_UV = 11/7 = c([su(4)]_2)`. -/
theorem isPlateauxUV_su4_minimal : IsPlateauxUV su4K (su4Khat 1 2 1) su4XMin := by
  rw [su4XMin_def, isPlateauxUV_su4Khat_symm_iff]
  have hr : 0 < heptagonR := by linarith [heptagonR_gt_one]
  have hx := heptagonX18019_pos
  have h1r : 1 + heptagonR⁻¹ = heptagonX18019 := by
    field_simp [hr.ne']; rw [heptagonX18019_eq]; linarith [heptagonR_cube_eq]
  have h1x : 1 + heptagonX18019⁻¹ = heptagonR ^ 2 := by
    field_simp [hx.ne']; rw [heptagonX18019_eq]; nlinarith [heptagonR_cube_eq]
  refine ⟨⟨hr, hx⟩, ?_, ?_⟩
  · rw [show (((1 : ℕ) : ℝ) + (1 : ℕ) - 2) / 2 = 0 by norm_num,
      show (((1 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_zero, one_mul, h1x, sq_rpow_neg_half hr.le]
  · rw [show ((1 : ℕ) : ℝ) - 2 = -1 by norm_num, show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by
      norm_num, Real.rpow_zero, mul_one, Real.rpow_neg_one, h1r]
theorem cUV_su4_minimal : cUV su4XMin su4XIR = 11 / 7 := by
  rw [su4XMin_def, cUV_su4_symm, inv_one_add_heptagonR, inv_one_add_heptagonX18019,
    heptagonal_rogers_identities.2.1]; field_simp [Real.pi_ne_zero]; norm_num
theorem su4_minimal_coset_data :
    cUV su4XMin su4XIR = 11 / 7 ∧
      cUV su4XMin su4XIR = gkoCosetCentralCharge (.A 3) 2 ∧
      gkoRelDim (.A 3) 2 = 6 / 7 ∧ gkoFsusySpin (.A 3) = 5 / 3 := by
  rw [cUV_su4_minimal, gko_su4_two, gkoRelDim_su4_two]
  refine ⟨rfl, rfl, rfl, ?_⟩; simp; norm_num

/-- `(0, 0, 2)` UV plateau vector `![1, φ, 1]`. -/
def su4X_one_phi : Fin 3 → ℝ := ![1, Real.goldenRatio, 1]
theorem su4X_one_phi_def : su4X_one_phi = ![(1 : ℝ), Real.goldenRatio, 1] := (rfl)
@[simp] theorem su4X_one_phi_apply (a : Fin 3) :
    su4X_one_phi a = ![(1 : ℝ), Real.goldenRatio, 1] a := (rfl)

/-- Table II `(0, 0, 2)`: `su4X_one_phi` is the unique positive UV plateau solution
(`c_UV = 9/5`). -/
theorem isPlateauxUV_su4_zero_zero_two_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 0 0 2) xhat ↔ xhat = su4X_one_phi := by
  rw [su4X_one_phi_def]
  exact isPlateauxUV_su4_n3_two_char one_pos Real.goldenRatio_pos
    (fun h0 h2 ↦ by rw [inv_one]; exact n3_two_outer_zero_iff h0 h2)
    (fun h1 ↦ n3_two_mid_zero_iff h1) xhat
theorem isPlateauxUV_su4_zero_zero_two : IsPlateauxUV su4K (su4Khat 0 0 2) su4X_one_phi :=
  (isPlateauxUV_su4_zero_zero_two_iff su4X_one_phi).mpr rfl
theorem cUV_su4_zero_zero_two : cUV su4X_one_phi su4XIR = 9 / 5 := by
  rw [su4X_one_phi_def, cUV_su4_symm, show (1 + (1 : ℝ))⁻¹ = 1 / 2 by norm_num,
    inv_one_add_goldenRatio, Real.rogersDilogarithm_one_half,
    Real.rogersDilogarithm_inv_goldenRatio_sq]; field_simp [Real.pi_ne_zero]; norm_num

/-- `(1, 4, 1)` UV plateau vector `![φ, φ⁻¹, φ]`. -/
def su4X_phi_invPhi : Fin 3 → ℝ := ![Real.goldenRatio, Real.goldenRatio⁻¹, Real.goldenRatio]
theorem su4X_phi_invPhi_def :
    su4X_phi_invPhi = ![Real.goldenRatio, Real.goldenRatio⁻¹, Real.goldenRatio] := (rfl)
@[simp] theorem su4X_phi_invPhi_apply (a : Fin 3) :
    su4X_phi_invPhi a = ![Real.goldenRatio, Real.goldenRatio⁻¹, Real.goldenRatio] a := (rfl)

/-- Table II `(1, 4, 1)`: `su4X_phi_invPhi` solves `IsPlateauxUV su4K (su4Khat 1 4 1)`
with `c_UV = 9 / 5`. -/
theorem isPlateauxUV_su4_one_four_one : IsPlateauxUV su4K (su4Khat 1 4 1) su4X_phi_invPhi := by
  rw [su4X_phi_invPhi_def, isPlateauxUV_su4Khat_symm_iff]
  have hphi := Real.goldenRatio_pos
  have h1p : 1 + (Real.goldenRatio⁻¹)⁻¹ = Real.goldenRatio ^ 2 := by
    rw [inv_inv, add_comm, ← Real.goldenRatio_sq]
  refine ⟨⟨hphi, inv_pos.mpr hphi⟩, ?_, ?_⟩
  · rw [show (((1 : ℕ) : ℝ) + (1 : ℕ) - 2) / 2 = 0 by norm_num,
      show (((1 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_zero, one_mul, h1p, sq_rpow_neg_half hphi.le]
  · rw [show ((1 : ℕ) : ℝ) - 2 = -1 by norm_num, show (((4 : ℕ) : ℝ) - 2) / 2 = 1 by
      norm_num, Real.rpow_neg_one, Real.rpow_one, one_add_inv_goldenRatio, h1p, inv_inv,
      sq, inv_mul_cancel_left₀ hphi.ne']
theorem cUV_su4_one_four_one : cUV su4X_phi_invPhi su4XIR = 9 / 5 := by
  rw [su4X_phi_invPhi_def, cUV_su4_symm, inv_one_add_goldenRatio, inv_one_add_inv_goldenRatio,
    Real.rogersDilogarithm_inv_goldenRatio_sq,
    Real.rogersDilogarithm_inv_goldenRatio]; field_simp [Real.pi_ne_zero]; norm_num

/-- `(2, 2, 1)` UV plateau vector `![r⁻¹, r + 1, r⁻¹] ≈ ![0.8019, 2.2469, 0.8019]`. -/
def su4X_two_two_one : Fin 3 → ℝ := ![heptagonX8019, heptagonX22469, heptagonX8019]
theorem su4X_two_two_one_def :
    su4X_two_two_one = ![heptagonX8019, heptagonX22469, heptagonX8019] := (rfl)
@[simp] theorem su4X_two_two_one_apply (a : Fin 3) :
    su4X_two_two_one a = ![heptagonX8019, heptagonX22469, heptagonX8019] a := (rfl)

/-- Table II `(2, 2, 1)`: `su4X_two_two_one` solves `IsPlateauxUV su4K (su4Khat 2 2 1)`
with `c_UV = 13 / 7`. -/
theorem isPlateauxUV_su4_two_two_one : IsPlateauxUV su4K (su4Khat 2 2 1) su4X_two_two_one := by
  rw [su4X_two_two_one_def, isPlateauxUV_su4Khat_symm_iff]
  have hr : 0 < heptagonR := by linarith [heptagonR_gt_one]
  have h1x1 : 1 + heptagonX8019⁻¹ = heptagonR + 1 := by
    rw [heptagonX8019_eq_inv, inv_inv, add_comm]
  have h1x2 : 1 + heptagonX22469⁻¹ = (heptagonR + 2) / (heptagonR + 1) := by
    rw [heptagonX22469_def]; field_simp [(by linarith : heptagonR + 1 ≠ 0)]; ring
  refine ⟨⟨heptagonX8019_pos, heptagonX22469_pos⟩, ?_, ?_⟩
  · rw [show (((2 : ℕ) : ℝ) + (1 : ℕ) - 2) / 2 = 1 / 2 by norm_num,
      show (((1 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
      h1x1, h1x2, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity)]
    have hdiv : (heptagonR + 1) / ((heptagonR + 2) / (heptagonR + 1)) = heptagonR ^ 2 := by
      field_simp [(by linarith : heptagonR + 1 ≠ 0), (by linarith : heptagonR + 2 ≠ 0)]
      linarith [heptagonR_cube_eq]
    rw [hdiv, sq_rpow_half hr.le, heptagonX8019_eq_inv, inv_inv]
  · rw [show ((1 : ℕ) : ℝ) - 2 = -1 by norm_num, show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by
      norm_num, Real.rpow_zero, mul_one, Real.rpow_neg_one, h1x1, heptagonX22469_def]
theorem cUV_su4_two_two_one : cUV su4X_two_two_one su4XIR = 13 / 7 := by
  rw [su4X_two_two_one_def, cUV_su4_symm, inv_one_add_heptagonX8019, inv_one_add_heptagonX22469,
    heptagonal_rogers_identities.2.2]; field_simp [Real.pi_ne_zero]; norm_num

/-- Diagonal UV plateau vector `![1, 1, 1]`. -/
def su4XDiag : Fin 3 → ℝ := fun _ ↦ 1
theorem su4XDiag_def : su4XDiag = fun (_ : Fin 3) ↦ (1 : ℝ) := (rfl)
@[simp] theorem su4XDiag_apply (a : Fin 3) : su4XDiag a = 1 := (rfl)

/-- Table II `(0, 2, 2)`: `su4XDiag` is the unique positive UV plateau solution. -/
theorem isPlateauxUV_su4_zero_two_two_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 0 2 2) xhat ↔ xhat = su4XDiag := by
  rw [su4XDiag_def, const_fin3_eq_vec]
  exact isPlateauxUV_su4_n3_two_char one_pos one_pos
    (fun h0 h2 ↦ by rw [inv_one]; exact n3_two_outer_zero_iff h0 h2)
    (fun _ ↦ by rw [inv_one]; exact n3_two_mid_two_iff) xhat
theorem isPlateauxUV_su4_zero_two_two : IsPlateauxUV su4K (su4Khat 0 2 2) su4XDiag :=
  (isPlateauxUV_su4_zero_two_two_iff su4XDiag).mpr rfl

/-- Table II `(2, 4, 1)`: `su4XDiag` is the unique positive UV plateau solution. -/
theorem isPlateauxUV_su4_two_four_one_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 2 4 1) xhat ↔ xhat = su4XDiag := by
  rw [isPlateauxUV_su4Khat_iff]
  have ⟨ha, hb, hc, hd⟩ : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 ∧
      (((1 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) ∧ (((1 : ℕ) : ℝ) - 1) / 2 = 0 ∧
      (((4 : ℕ) : ℝ) - 2) / 2 = 1 := by norm_num
  constructor
  · rintro ⟨⟨hx0, hx1, hx2⟩, he0, he1, he2⟩
    set u0 := (xhat 0)⁻¹; set u1 := (xhat 1)⁻¹; set u2 := (xhat 2)⁻¹
    have hu0 := inv_pos.mpr hx0; have hp0 := add_pos one_pos hu0
    have hp1 := add_pos one_pos (inv_pos.mpr hx1); have hp2 := add_pos one_pos (inv_pos.mpr hx2)
    simp only [ha, hb, hc, hd, Real.rpow_zero, mul_one, one_mul, Real.rpow_one] at he0 he1 he2
    have hsq {u : ℝ} (hpu : 0 < 1 + u)
        (he : u = (1 + u) ^ (1 / 2 : ℝ) * (1 + u1) ^ (-(1 / 2 : ℝ))) :
        u ^ 2 * (1 + u1) = 1 + u := by
      have h1 := congrArg (· * (1 + u1) ^ (1 / 2 : ℝ)) he
      rw [mul_assoc, mul_comm ((1 + u1) ^ (-(1 / 2 : ℝ))),
        rpow_half_mul_neg_half hp1, mul_one] at h1
      have h2 := eq_sq_add_one_of_rpow_half hpu h1
      rw [mul_pow, eq_sq_add_one_of_rpow_half hp1 rfl] at h2; exact h2
    have hrel0 := hsq hp0 he0; have hrel2 := hsq hp2 (by rw [mul_comm] at he2; exact he2)
    have hcross : (1 + u0) * u2 ^ 2 = (1 + u2) * u0 ^ 2 := by rw [← hrel0, ← hrel2]; ring
    have hu02 : u0 = u2 := (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (u2 - u0) * (u2 + u0 + u0 * u2) = 0)).resolve_right (by positivity))).symm
    have hprod : u0 * u1 * u2 = 1 := by
      have h012 := congrArg₂ (· * ·) (congrArg₂ (· * ·) he0 he1) he2
      have hre : ((1 + u0) ^ (1 / 2 : ℝ) * (1 + u1) ^ (-(1 / 2 : ℝ))) *
            ((1 + u0) ^ (-(1 / 2 : ℝ)) * (1 + u1) * (1 + u2) ^ (-(1 / 2 : ℝ))) *
            ((1 + u1) ^ (-(1 / 2 : ℝ)) * (1 + u2) ^ (1 / 2 : ℝ)) =
          ((1 + u0) ^ (1 / 2 : ℝ) * (1 + u0) ^ (-(1 / 2 : ℝ))) *
            ((1 + u1) ^ (-(1 / 2 : ℝ)) * (1 + u1) * (1 + u1) ^ (-(1 / 2 : ℝ))) *
            ((1 + u2) ^ (1 / 2 : ℝ) * (1 + u2) ^ (-(1 / 2 : ℝ))) := by ring
      rw [h012, hre, rpow_half_mul_neg_half hp0, rpow_neg_half_mul_self hp1,
        rpow_half_mul_neg_half hp2, mul_one, mul_one]
    have hu1_eq : u1 = (u0 ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← hu02] at hprod; linarith)
    rw [hu1_eq, mul_add, mul_one, mul_inv_cancel₀ (sq_pos_of_pos hu0).ne'] at hrel0
    have hu0_one : u0 = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show u0 * (u0 - 1) = 0 by linarith)).resolve_left hu0.ne')
    ext i; fin_cases i <;> simp [su4XDiag_apply, inv_eq_one.mp hu0_one,
      inv_eq_one.mp (by rw [hu1_eq, hu0_one]; norm_num : u1 = 1),
      inv_eq_one.mp (hu02.symm.trans hu0_one)]
  · rintro rfl; have hp : (0 : ℝ) < 1 + 1 := by norm_num
    simp only [su4XDiag_apply, ha, hb, hc, hd, inv_one, Real.rpow_zero, mul_one, one_mul,
      Real.rpow_one]
    exact ⟨⟨one_pos, one_pos, one_pos⟩, (rpow_half_mul_neg_half hp).symm,
      (rpow_neg_half_mul_self hp).symm, by rw [mul_comm]; exact (rpow_half_mul_neg_half hp).symm⟩
theorem isPlateauxUV_su4_two_four_one : IsPlateauxUV su4K (su4Khat 2 4 1) su4XDiag :=
  (isPlateauxUV_su4_two_four_one_iff su4XDiag).mpr rfl

/-- Table II `(0, 2, 2)` and `(2, 4, 1)`: `c_UV = 2 = c(Pf_2) = c(su(4)_2) - c(su(4)_1)`. -/
theorem cUV_su4_diagonal : cUV su4XDiag su4XIR = 2 := by
  rw [su4XDiag_def, cUV_diagonal, cIR_su4]; norm_num
theorem su4_diagonal_coset_data :
    cUV su4XDiag su4XIR = 2 ∧
      cUV su4XDiag su4XIR = parafermionCentralCharge (.A 3) 2 ∧
      cUV su4XDiag su4XIR = wzwCentralCharge (.A 3) 2 - wzwCentralCharge (.A 3) 1 := by
  have h := cUV_diagonal_eq_parafermion (t := .A 3) (n := 3) (x := su4XIR)
    (TauCeti.DynkinType.valid_A.mpr (by decide)) (TauCeti.DynkinType.isSimplyLaced_A 3)
    (by simp) (by rw [cIR_su4, gko_su4_one])
  rw [← su4XDiag_def] at h; exact ⟨cUV_su4_diagonal, h.1, h.2⟩

/-- `(1, 0, 2)` UV plateau vector `![φ⁻¹, φ, φ⁻¹]`. -/
def su4X_invPhi_phi : Fin 3 → ℝ := ![Real.goldenRatio⁻¹, Real.goldenRatio, Real.goldenRatio⁻¹]
theorem su4X_invPhi_phi_def :
    su4X_invPhi_phi = ![Real.goldenRatio⁻¹, Real.goldenRatio, Real.goldenRatio⁻¹] := (rfl)
@[simp] theorem su4X_invPhi_phi_apply (a : Fin 3) :
    su4X_invPhi_phi a = ![Real.goldenRatio⁻¹, Real.goldenRatio, Real.goldenRatio⁻¹] a := (rfl)

/-- Table II `(1, 0, 2)`: `su4X_invPhi_phi` is the unique positive UV plateau solution
(`c_UV = 11 / 5`). -/
theorem isPlateauxUV_su4_one_zero_two_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 1 0 2) xhat ↔ xhat = su4X_invPhi_phi := by
  rw [su4X_invPhi_phi_def]
  exact isPlateauxUV_su4_n3_two_char (inv_pos.mpr Real.goldenRatio_pos) Real.goldenRatio_pos
    (fun h0 h2 ↦ by rw [inv_inv]; exact n3_two_outer_one_iff h0 h2)
    (fun h1 ↦ n3_two_mid_zero_iff h1) xhat
theorem isPlateauxUV_su4_one_zero_two : IsPlateauxUV su4K (su4Khat 1 0 2) su4X_invPhi_phi :=
  (isPlateauxUV_su4_one_zero_two_iff su4X_invPhi_phi).mpr rfl
theorem cUV_su4_one_zero_two : cUV su4X_invPhi_phi su4XIR = 11 / 5 := by
  rw [su4X_invPhi_phi_def, cUV_su4_symm, inv_one_add_inv_goldenRatio, inv_one_add_goldenRatio,
    Real.rogersDilogarithm_inv_goldenRatio,
    Real.rogersDilogarithm_inv_goldenRatio_sq]; field_simp [Real.pi_ne_zero]; norm_num

/-- `(0, 3, 2)` UV plateau vector `![1, φ⁻¹, 1]`. -/
def su4X_one_invPhi : Fin 3 → ℝ := ![1, Real.goldenRatio⁻¹, 1]
theorem su4X_one_invPhi_def : su4X_one_invPhi = ![(1 : ℝ), Real.goldenRatio⁻¹, 1] := (rfl)
@[simp] theorem su4X_one_invPhi_apply (a : Fin 3) :
    su4X_one_invPhi a = ![(1 : ℝ), Real.goldenRatio⁻¹, 1] a := (rfl)

/-- Table II `(0, 3, 2)`: `su4X_one_invPhi` is the unique positive UV plateau solution
(`c_UV = 11 / 5`). -/
theorem isPlateauxUV_su4_zero_three_two_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 0 3 2) xhat ↔ xhat = su4X_one_invPhi := by
  rw [su4X_one_invPhi_def]
  exact isPlateauxUV_su4_n3_two_char one_pos (inv_pos.mpr Real.goldenRatio_pos)
    (fun h0 h2 ↦ by rw [inv_one]; exact n3_two_outer_zero_iff h0 h2)
    (fun h1 ↦ by rw [inv_inv]; exact n3_two_mid_three_iff h1) xhat
theorem isPlateauxUV_su4_zero_three_two : IsPlateauxUV su4K (su4Khat 0 3 2) su4X_one_invPhi :=
  (isPlateauxUV_su4_zero_three_two_iff su4X_one_invPhi).mpr rfl
theorem cUV_su4_zero_three_two : cUV su4X_one_invPhi su4XIR = 11 / 5 := by
  rw [su4X_one_invPhi_def, cUV_su4_symm, show (1 + (1 : ℝ))⁻¹ = 1 / 2 by norm_num,
    inv_one_add_inv_goldenRatio, Real.rogersDilogarithm_one_half,
    Real.rogersDilogarithm_inv_goldenRatio]; field_simp [Real.pi_ne_zero]; norm_num

/-- `(1, 2, 2)` UV plateau vector `![φ⁻¹, 1, φ⁻¹]`. -/
def su4X_invPhi_one : Fin 3 → ℝ := ![Real.goldenRatio⁻¹, 1, Real.goldenRatio⁻¹]
theorem su4X_invPhi_one_def :
    su4X_invPhi_one = ![Real.goldenRatio⁻¹, (1 : ℝ), Real.goldenRatio⁻¹] := (rfl)
@[simp] theorem su4X_invPhi_one_apply (a : Fin 3) :
    su4X_invPhi_one a = ![Real.goldenRatio⁻¹, (1 : ℝ), Real.goldenRatio⁻¹] a := (rfl)

/-- Table II `(1, 2, 2)`: `su4X_invPhi_one` is the unique positive UV plateau solution
(`c_UV = 12 / 5`). -/
theorem isPlateauxUV_su4_one_two_two_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 1 2 2) xhat ↔ xhat = su4X_invPhi_one := by
  rw [su4X_invPhi_one_def]
  exact isPlateauxUV_su4_n3_two_char (inv_pos.mpr Real.goldenRatio_pos) one_pos
    (fun h0 h2 ↦ by rw [inv_inv]; exact n3_two_outer_one_iff h0 h2)
    (fun _ ↦ by rw [inv_one]; exact n3_two_mid_two_iff) xhat
theorem isPlateauxUV_su4_one_two_two : IsPlateauxUV su4K (su4Khat 1 2 2) su4X_invPhi_one :=
  (isPlateauxUV_su4_one_two_two_iff su4X_invPhi_one).mpr rfl
theorem cUV_su4_one_two_two : cUV su4X_invPhi_one su4XIR = 12 / 5 := by
  rw [su4X_invPhi_one_def, cUV_su4_symm, inv_one_add_inv_goldenRatio,
    show (1 + (1 : ℝ))⁻¹ = 1 / 2 by norm_num, Real.rogersDilogarithm_inv_goldenRatio,
    Real.rogersDilogarithm_one_half]; field_simp [Real.pi_ne_zero]; norm_num

/-- `(1, 3, 2)` UV plateau vector `![φ⁻¹, φ⁻¹, φ⁻¹]`. -/
def su4X_invPhi : Fin 3 → ℝ := fun _ ↦ Real.goldenRatio⁻¹
theorem su4X_invPhi_def : su4X_invPhi = fun (_ : Fin 3) ↦ Real.goldenRatio⁻¹ := (rfl)
@[simp] theorem su4X_invPhi_apply (a : Fin 3) : su4X_invPhi a = Real.goldenRatio⁻¹ := (rfl)

/-- Table II `(1, 3, 2)`: `su4X_invPhi` is the unique positive UV plateau solution
(`c_UV = 13 / 5`). -/
theorem isPlateauxUV_su4_one_three_two_iff (xhat : Fin 3 → ℝ) :
    IsPlateauxUV su4K (su4Khat 1 3 2) xhat ↔ xhat = su4X_invPhi := by
  rw [su4X_invPhi_def, const_fin3_eq_vec]
  exact isPlateauxUV_su4_n3_two_char (inv_pos.mpr Real.goldenRatio_pos)
    (inv_pos.mpr Real.goldenRatio_pos)
    (fun h0 h2 ↦ by rw [inv_inv]; exact n3_two_outer_one_iff h0 h2)
    (fun h1 ↦ by rw [inv_inv]; exact n3_two_mid_three_iff h1) xhat
theorem isPlateauxUV_su4_one_three_two : IsPlateauxUV su4K (su4Khat 1 3 2) su4X_invPhi :=
  (isPlateauxUV_su4_one_three_two_iff su4X_invPhi).mpr rfl
theorem cUV_su4_one_three_two : cUV su4X_invPhi su4XIR = 13 / 5 := by
  rw [su4X_invPhi_def, const_fin3_eq_vec, cUV_su4_symm, inv_one_add_inv_goldenRatio,
    Real.rogersDilogarithm_inv_goldenRatio]; field_simp [Real.pi_ne_zero]; norm_num

/-! ### Boundary-Zero Completions (Table II `(2, 2, 2)`, `(2, 4, 2)` and Erratum #6) -/

/-- Boundary limit `y_a = (1 + x_a)⁻¹ → 1` as `x_a → 0⁺`. -/
theorem tendsto_inv_one_add_zero_right :
    Filter.Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hc : ContinuousAt (fun t : ℝ ↦ (1 + t)⁻¹) 0 :=
    (continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num)
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma not_isPlateauxUV_su4_n1_two (n2 : ℕ) (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 2 n2 2) xhat := by
  rw [isPlateauxUV_su4Khat_n3_two_iff]
  rintro ⟨⟨_, _, hx2⟩, he0, _, he2⟩
  rw [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num] at he0 he2
  have hp : 0 < 1 + (xhat 2)⁻¹ := by positivity
  rw [he0.trans he2.symm, ← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one] at he2; linarith

private lemma not_isPlateauxUV_su4_n2_four (n1 : ℕ) (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat n1 4 2) xhat := by
  rw [isPlateauxUV_su4Khat_n3_two_iff]
  rintro ⟨_, _, he1, _⟩
  rw [show (((4 : ℕ) : ℝ) - 2) / 2 = 1 by norm_num, Real.rpow_one] at he1; linarith

private lemma su4_n3_two_row1_iff {n1 n2 : ℕ} {b : ℝ} (hb : 0 < b)
    (hMid : ∀ {u1 : ℝ}, 0 < u1 → (u1 = (1 + u1) ^ (((n2 : ℝ) - 2) / 2) ↔ u1 = b⁻¹))
    (x0 x2 : ℝ) {x1 : ℝ} :
    (0 < x1 ∧
        x1⁻¹ = ∏ j : Fin 3, (1 + (![x0, x1, x2] j)⁻¹) ^ ((su4K + su4Khat n1 n2 2) 1 j)) ↔
      x1 = b := by
  have hz : -(1 / 2 : ℝ) * 2 + 1 / 2 * ((2 : ℕ) : ℝ) = 0 := by norm_num
  have hm : -(1 / 2 : ℝ) * 2 + 1 / 2 * (n2 : ℝ) = ((n2 : ℝ) - 2) / 2 := by ring
  simp only [Fin.prod_univ_three, Fin.isValue, Matrix.add_apply, su4K_apply, su4Khat_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, hz, hm, Real.rpow_zero, one_mul, mul_one]
  exact ⟨fun ⟨hx1, heq⟩ ↦ inv_injective ((hMid (inv_pos.mpr hx1)).mp heq),
    fun h ↦ h ▸ ⟨hb, (hMid (inv_pos.mpr hb)).mpr rfl⟩⟩

private lemma su4_n3_two_rows02_iff {n1 n2 : ℕ} {a : ℝ} (ha : 0 < a)
    (hOut : ∀ {u0 u2 : ℝ}, 0 < u0 → 0 < u2 →
      ((u0 = (1 + u0) ^ (((n1 : ℝ) - 1) / 2) * (1 + u2) ^ (1 / 2 : ℝ) ∧
        u2 = (1 + u0) ^ (1 / 2 : ℝ) * (1 + u2) ^ (((n1 : ℝ) - 1) / 2)) ↔
        u0 = a⁻¹ ∧ u2 = a⁻¹))
    (x1 : ℝ) {x0 x2 : ℝ} :
    ((0 < x0 ∧ 0 < x2) ∧
        (x0⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat n1 n2 2) 0 b)) ∧
        (x2⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat n1 n2 2) 2 b))) ↔
      (x0 = a ∧ x2 = a) := by
  have h0 : -(1 / 2 : ℝ) + 1 / 2 * (n1 : ℝ) = ((n1 : ℝ) - 1) / 2 := by ring
  have hz : -(1 / 2 : ℝ) * 2 + 1 / 2 * ((2 : ℕ) : ℝ) = 0 := by norm_num
  have h1 : -(1 / 2 : ℝ) + 1 / 2 * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  simp only [Fin.prod_univ_three, Fin.isValue, Matrix.add_apply, su4K_apply, su4Khat_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, mul_one, h0, hz, h1, Real.rpow_zero]
  constructor
  · rintro ⟨⟨hx0, hx2⟩, he0, he2⟩
    obtain ⟨hu0, hu2⟩ := (hOut (inv_pos.mpr hx0) (inv_pos.mpr hx2)).mp ⟨he0, he2⟩
    exact ⟨inv_injective hu0, inv_injective hu2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨ha, ha⟩, (hOut (inv_pos.mpr ha) (inv_pos.mpr ha)).mpr ⟨rfl, rfl⟩⟩

/-- Table II `(2, 2, 2)`: no finite positive solution, row `1` characterizes `x1 = 1`, and
`y = ![1, 1/2, 1]` gives `c_UV = 4 = c(su(4)_2) - c(su(2)_1)`. -/
theorem not_isPlateauxUV_su4_two_two_two (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 2 2 2) xhat := not_isPlateauxUV_su4_n1_two 2 xhat
theorem su4_two_two_two_row1 (x0 x2 : ℝ) {x1 : ℝ} :
    (0 < x1 ∧ x1⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 2 2 2) 1 b)) ↔
      x1 = 1 :=
  su4_n3_two_row1_iff one_pos (fun _ ↦ by rw [inv_one]; exact n3_two_mid_two_iff) x0 x2
theorem cUV_su4_two_two_two :
    cUVFromY ![1, 1 / 2, 1] su4XIR = 4 ∧
      cUVFromY ![1, 1 / 2, 1] su4XIR = wzwCentralCharge (.A 3) 2 - wzwCentralCharge (.A 1) 1 := by
  rw [su4_two_sub_su2_one, show cUVFromY ![1, 1 / 2, 1] su4XIR = 4 by
    rw [cUVFromY_su4_symm, Real.rogersDilogarithm_one, Real.rogersDilogarithm_one_half]
    field_simp [Real.pi_ne_zero]; norm_num]; exact ⟨rfl, rfl⟩

/-- Table II `(2, 4, 2)` saturated case: no finite positive solution for `su4Khat 2 4 2` or
`su4Khat0`, and `y = fun _ ↦ 1` gives `c_UV = 5 = c(su(4)_2)`. -/
theorem not_isPlateauxUV_su4_two_four_two (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 2 4 2) xhat := not_isPlateauxUV_su4_n2_four 2 xhat
theorem not_isPlateauxUV_su4_khat0 (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K su4Khat0 xhat := by
  rw [su4Khat0_eq_one_sub_su4K]; exact not_isPlateauxUV_saturated (by decide : 0 < 3) su4K xhat
theorem cUV_su4_saturated :
    cUVFromY (fun _ ↦ 1) su4XIR = 5 ∧
      cUVFromY (fun _ ↦ 1) su4XIR = wzwCentralCharge (.A 3) 2 := by
  rw [show cUVFromY (fun _ ↦ 1) su4XIR = 5 by rw [cUVFromY_saturated, cIR_su4]; norm_num,
    wzw_su4_two]; exact ⟨rfl, rfl⟩

/-- Source erratum #6 (`(0, 4, 2)`): `x1 → 0⁺`, rows `0` and `2` characterize `x0 = x2 = 1`, and
`y = ![1 / 2, 1, 1 / 2]` gives `c_UV = 3`. -/
theorem not_isPlateauxUV_su4_zero_four_two (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 0 4 2) xhat := not_isPlateauxUV_su4_n2_four 0 xhat
theorem su4_zero_four_two_rows02 (x1 : ℝ) {x0 x2 : ℝ} :
    ((0 < x0 ∧ 0 < x2) ∧
        (x0⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 0 4 2) 0 b)) ∧
        (x2⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 0 4 2) 2 b))) ↔
      (x0 = 1 ∧ x2 = 1) :=
  su4_n3_two_rows02_iff one_pos
    (fun h0 h2 ↦ by rw [inv_one]; exact n3_two_outer_zero_iff h0 h2) x1
theorem cUV_su4_zero_four_two : cUVFromY ![1 / 2, 1, 1 / 2] su4XIR = 3 := by
  rw [cUVFromY_su4_symm, Real.rogersDilogarithm_one_half, Real.rogersDilogarithm_one]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Source erratum #6 (`(1, 4, 2)`): `x1 → 0⁺`, rows `0` and `2` characterize `x0 = x2 = φ⁻¹`,
and `y = ![φ⁻¹, 1, φ⁻¹]` gives `c_UV = 17 / 5`. -/
theorem not_isPlateauxUV_su4_one_four_two (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 1 4 2) xhat := not_isPlateauxUV_su4_n2_four 1 xhat
theorem su4_one_four_two_rows02 (x1 : ℝ) {x0 x2 : ℝ} :
    ((0 < x0 ∧ 0 < x2) ∧
        (x0⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 1 4 2) 0 b)) ∧
        (x2⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 1 4 2) 2 b))) ↔
      (x0 = Real.goldenRatio⁻¹ ∧ x2 = Real.goldenRatio⁻¹) :=
  su4_n3_two_rows02_iff (inv_pos.mpr Real.goldenRatio_pos)
    (fun h0 h2 ↦ by rw [inv_inv]; exact n3_two_outer_one_iff h0 h2) x1
theorem cUV_su4_one_four_two :
    cUVFromY ![Real.goldenRatio⁻¹, 1, Real.goldenRatio⁻¹] su4XIR = 17 / 5 := by
  rw [cUVFromY_su4_symm, Real.rogersDilogarithm_inv_goldenRatio, Real.rogersDilogarithm_one]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Source erratum #6 (`(2, 0, 2)`): `x0, x2 → 0⁺`, row `1` characterizes `x1 = φ`, and
`y = ![1, φ⁻², 1]` gives `c_UV = 19 / 5`. -/
theorem not_isPlateauxUV_su4_two_zero_two (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 2 0 2) xhat := not_isPlateauxUV_su4_n1_two 0 xhat
theorem su4_two_zero_two_row1 (x0 x2 : ℝ) {x1 : ℝ} :
    (0 < x1 ∧ x1⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 2 0 2) 1 b)) ↔
      x1 = Real.goldenRatio :=
  su4_n3_two_row1_iff Real.goldenRatio_pos (fun h1 ↦ n3_two_mid_zero_iff h1) x0 x2
theorem cUV_su4_two_zero_two :
    cUVFromY ![1, (Real.goldenRatio ^ 2)⁻¹, 1] su4XIR = 19 / 5 := by
  rw [cUVFromY_su4_symm, Real.rogersDilogarithm_one, Real.rogersDilogarithm_inv_goldenRatio_sq]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Source erratum #6 (`(2, 3, 2)`): `x0, x2 → 0⁺`, row `1` characterizes `x1 = φ⁻¹`, and
`y = ![1, φ⁻¹, 1]` gives `c_UV = 21 / 5`. -/
theorem not_isPlateauxUV_su4_two_three_two (xhat : Fin 3 → ℝ) :
    ¬ IsPlateauxUV su4K (su4Khat 2 3 2) xhat := not_isPlateauxUV_su4_n1_two 3 xhat
theorem su4_two_three_two_row1 (x0 x2 : ℝ) {x1 : ℝ} :
    (0 < x1 ∧ x1⁻¹ = ∏ b : Fin 3, (1 + (![x0, x1, x2] b)⁻¹) ^ ((su4K + su4Khat 2 3 2) 1 b)) ↔
      x1 = Real.goldenRatio⁻¹ :=
  su4_n3_two_row1_iff (inv_pos.mpr Real.goldenRatio_pos)
    (fun h1 ↦ by rw [inv_inv]; exact n3_two_mid_three_iff h1) x0 x2
theorem cUV_su4_two_three_two : cUVFromY ![1, Real.goldenRatio⁻¹, 1] su4XIR = 21 / 5 := by
  rw [cUVFromY_su4_symm, Real.rogersDilogarithm_one, Real.rogersDilogarithm_inv_goldenRatio]
  field_simp [Real.pi_ne_zero]; norm_num

end Papers.arxiv_2205_10905
end
end

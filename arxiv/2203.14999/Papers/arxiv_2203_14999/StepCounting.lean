module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v1), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2203_14999.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Counting Flat and Left Steps in Skew Motzkin Paths

This file formalizes Section 3 of Helmut Prodinger, *Partial Skew Motzkin Paths*
(`arXiv:2203.14999v1`, `main.tex:330-358`), tracking flat (`level`) steps by `t` and left (`red`)
steps by `w` over any commutative ring `R` (adding `[Invertible (2 : R)]` and `[IsDomain R]`
where square-root extraction and kernel cancellation require them):

- Univariate weighted generating functions `fWeightedSeries`, `gWeightedSeries`,
  `hWeightedSeries`, `kWeightedSeries`, and `smWeightedSeries`, together with the five
  power-series recurrences (`main.tex:334-337`).
- Bivariate weighted generating functions `F_wBiv`, `G_wBiv`, `H_wBiv`, `K_wBiv` in
  `(Polynomial R)⟦X⟧`, the four true functional equations (`main.tex:341-344`, repairing the two
  sign typos in the fourth equation), and the disproof `erratum_sec3_eqK_false` of the literal
  fourth equation over `ℚ` at `t = 1, w = 1`.
- The weighted kernel method (`weightedRadicand`, `W_weighted`, `zu2_weighted`, `u2_weighted`),
  the repaired closed form `smWeightedSeries_closed_form` (`main.tex:348-356`), and the disproof
  `erratum_sec3_closed_form_false` of the literal formula missing the factor `z` in `1 + w * t * z`.
- Exact leading coefficients `[z^0]` through `[z^4]` of `smWeightedSeries t w` (`main.tex:350`).
-/

public section

namespace Papers.arxiv_2203_14999

open PowerSeries

/-! ### Univariate Weighted Generating Functions (`main.tex:334-337`) -/

section Univariate

variable {R : Type*} [CommRing R]

/-- Univariate weighted generating function `f_j(z; t, w)` for layer `f` at height `j`. -/
noncomputable def fWeightedSeries (t w : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => fWeighted t w n j

/-- Univariate weighted generating function `g_j(z; t, w)` for layer `g` at height `j`. -/
noncomputable def gWeightedSeries (t w : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => gWeighted t w n j

/-- Univariate weighted generating function `h_j(z; t, w)` for layer `h` at height `j`. -/
noncomputable def hWeightedSeries (t w : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => hWeighted t w n j

/-- Univariate weighted generating function `k_j(z; t, w)` for layer `k` at height `j`. -/
noncomputable def kWeightedSeries (t w : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => kWeighted t w n j

/-- Weighted generating function `1 + g_0 + h_0 + k_0` of skew Motzkin paths returning to the
`x`-axis, marking flat steps by `t` and left steps by `w`. -/
noncomputable def smWeightedSeries (t w : R) : R⟦X⟧ :=
  1 + gWeightedSeries t w 0 + hWeightedSeries t w 0 + kWeightedSeries t w 0

theorem fWeightedSeries_def (t w : R) (j : ℕ) :
    fWeightedSeries t w j = PowerSeries.mk fun n => fWeighted t w n j := by rfl

theorem gWeightedSeries_def (t w : R) (j : ℕ) :
    gWeightedSeries t w j = PowerSeries.mk fun n => gWeighted t w n j := by rfl

theorem hWeightedSeries_def (t w : R) (j : ℕ) :
    hWeightedSeries t w j = PowerSeries.mk fun n => hWeighted t w n j := by rfl

theorem kWeightedSeries_def (t w : R) (j : ℕ) :
    kWeightedSeries t w j = PowerSeries.mk fun n => kWeighted t w n j := by rfl

theorem smWeightedSeries_def (t w : R) :
    smWeightedSeries t w =
      1 + gWeightedSeries t w 0 + hWeightedSeries t w 0 + kWeightedSeries t w 0 := by rfl

@[simp] theorem coeff_fWeightedSeries (t w : R) (j n : ℕ) :
    coeff n (fWeightedSeries t w j) = fWeighted t w n j := by
  simp [fWeightedSeries]

@[simp] theorem coeff_gWeightedSeries (t w : R) (j n : ℕ) :
    coeff n (gWeightedSeries t w j) = gWeighted t w n j := by
  simp [gWeightedSeries]

@[simp] theorem coeff_hWeightedSeries (t w : R) (j n : ℕ) :
    coeff n (hWeightedSeries t w j) = hWeighted t w n j := by
  simp [hWeightedSeries]

@[simp] theorem coeff_kWeightedSeries (t w : R) (j n : ℕ) :
    coeff n (kWeightedSeries t w j) = kWeighted t w n j := by
  simp [kWeightedSeries]

/-- Boundary condition `f_0 = 1`. -/
theorem fWeightedSeries_zero (t w : R) : fWeightedSeries t w 0 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_one]

/-- Total weighted return generating function equals `f_0 + g_0 + h_0 + k_0`. -/
theorem smWeightedSeries_eq_sum (t w : R) :
    smWeightedSeries t w =
      fWeightedSeries t w 0 + gWeightedSeries t w 0 +
        hWeightedSeries t w 0 + kWeightedSeries t w 0 := by
  rw [smWeightedSeries_def, fWeightedSeries_zero]

@[simp] theorem coeff_smWeightedSeries (t w : R) (n : ℕ) :
    coeff n (smWeightedSeries t w) =
      fWeighted t w n 0 + gWeighted t w n 0 + hWeighted t w n 0 + kWeighted t w n 0 := by
  rw [smWeightedSeries_eq_sum]
  simp

/-- Power-series recurrence `f_{j+1} = z f_j + z g_j + z h_j`. -/
theorem fWeightedSeries_succ (t w : R) (j : ℕ) :
    fWeightedSeries t w (j + 1) =
      X * fWeightedSeries t w j + X * gWeightedSeries t w j + X * hWeightedSeries t w j := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [fWeighted_succ_succ]

/-- Power-series recurrence `g_j = z (f_{j+1} + g_{j+1} + h_{j+1} + k_{j+1})`. -/
theorem gWeightedSeries_eq (t w : R) (j : ℕ) :
    gWeightedSeries t w j =
      X * fWeightedSeries t w (j + 1) + X * gWeightedSeries t w (j + 1) +
        X * hWeightedSeries t w (j + 1) + X * kWeightedSeries t w (j + 1) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [gWeighted_succ]

/-- Power-series recurrence `h_j = z t (f_j + g_j + h_j + k_j)`. -/
theorem hWeightedSeries_eq (t w : R) (j : ℕ) :
    hWeightedSeries t w j =
      X * C t *
        (fWeightedSeries t w j + gWeightedSeries t w j +
          hWeightedSeries t w j + kWeightedSeries t w j) := by
  ext n
  cases n with
  | zero => simp [mul_assoc]
  | succ n =>
    simp [mul_assoc, coeff_succ_X_mul, coeff_C_mul, hWeighted_succ]

/-- Power-series recurrence `k_j = z w (g_{j+1} + h_{j+1} + k_{j+1})`. -/
theorem kWeightedSeries_eq (t w : R) (j : ℕ) :
    kWeightedSeries t w j =
      X * C w *
        (gWeightedSeries t w (j + 1) + hWeightedSeries t w (j + 1) +
          kWeightedSeries t w (j + 1)) := by
  ext n
  cases n with
  | zero => simp [mul_assoc]
  | succ n =>
    simp [mul_assoc, coeff_succ_X_mul, coeff_C_mul, kWeighted_succ]

end Univariate

/-! ### Exact Leading Coefficients (`main.tex:350`) -/

section LeadingCoeffs

variable {R : Type*} [CommRing R]

private theorem weighted_eq_zero_of_lt (t w : R) :
    ∀ n j : ℕ, n < j →
      fWeighted t w n j = 0 ∧ gWeighted t w n j = 0 ∧
        hWeighted t w n j = 0 ∧ kWeighted t w n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => simp
  | succ n ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      have h1 := ih j (by omega)
      have h2 := ih (j + 1) (by omega)
      have h3 := ih (j + 2) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fWeighted_succ_succ, h1.1, h1.2.1, h1.2.2.1]; ring
      · rw [gWeighted_succ, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]; ring
      · rw [hWeighted_succ, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]; ring
      · rw [kWeighted_succ, h3.2.1, h3.2.2.1, h3.2.2.2]; ring

private theorem fWeighted_eq_zero_of_lt (t w : R) {n j : ℕ} (hj : n < j) :
    fWeighted t w n j = 0 := (weighted_eq_zero_of_lt t w n j hj).1

private theorem gWeighted_eq_zero_of_lt (t w : R) {n j : ℕ} (hj : n < j) :
    gWeighted t w n j = 0 := (weighted_eq_zero_of_lt t w n j hj).2.1

private theorem hWeighted_eq_zero_of_lt (t w : R) {n j : ℕ} (hj : n < j) :
    hWeighted t w n j = 0 := (weighted_eq_zero_of_lt t w n j hj).2.2.1

private theorem kWeighted_eq_zero_of_lt (t w : R) {n j : ℕ} (hj : n < j) :
    kWeighted t w n j = 0 := (weighted_eq_zero_of_lt t w n j hj).2.2.2

/-- Constant term `[z^0] (1 + g_0 + h_0 + k_0) = 1`. -/
theorem coeff_zero_smWeightedSeries (t w : R) :
    coeff 0 (smWeightedSeries t w) = 1 := by
  simp

/-- Linear coefficient `[z^1] (1 + g_0 + h_0 + k_0) = t`. -/
theorem coeff_one_smWeightedSeries (t w : R) :
    coeff 1 (smWeightedSeries t w) = t := by
  simp [gWeighted_succ, hWeighted_succ, kWeighted_succ]

/-- Quadratic coefficient `[z^2] (1 + g_0 + h_0 + k_0) = t^2 + 1`. -/
theorem coeff_two_smWeightedSeries (t w : R) :
    coeff 2 (smWeightedSeries t w) = t ^ 2 + 1 := by
  simp only [coeff_smWeightedSeries, fWeighted_succ_zero, zero_add]
  rw [gWeighted_succ t w 1 0, hWeighted_succ t w 1 0, kWeighted_succ t w 1 0]
  simp only [fWeighted_succ_succ, gWeighted_succ, hWeighted_succ, kWeighted_succ,
    fWeighted_zero_zero, fWeighted_zero_succ, fWeighted_succ_zero, gWeighted_zero,
    hWeighted_zero, kWeighted_zero]
  ring

/-- Cubic coefficient `[z^3] (1 + g_0 + h_0 + k_0) = t w + 3 t + t^3`. -/
theorem coeff_three_smWeightedSeries (t w : R) :
    coeff 3 (smWeightedSeries t w) = t * w + 3 * t + t ^ 3 := by
  simp only [coeff_smWeightedSeries, fWeighted_succ_zero, zero_add,
    gWeighted_succ, hWeighted_succ, kWeighted_succ, fWeighted_succ_succ,
    fWeighted_zero_zero, fWeighted_zero_succ, gWeighted_zero, hWeighted_zero, kWeighted_zero]
  ring

/-- Quartic coefficient `[z^4] (1 + g_0 + h_0 + k_0) = 2 + 6 t^2 + w + 3 w t^2 + t^4`. -/
theorem coeff_four_smWeightedSeries (t w : R) :
    coeff 4 (smWeightedSeries t w) = 2 + 6 * t ^ 2 + w + 3 * w * t ^ 2 + t ^ 4 := by
  simp only [coeff_smWeightedSeries, fWeighted_succ_zero, zero_add,
    gWeighted_succ, hWeighted_succ, kWeighted_succ, fWeighted_succ_succ,
    fWeighted_zero_zero, fWeighted_zero_succ, gWeighted_zero, hWeighted_zero, kWeighted_zero]
  ring

end LeadingCoeffs

/-! ### Bivariate Weighted Generating Functions (`main.tex:341-344`) -/

section Bivariate

variable {R : Type*} [CommRing R]

/-- Embed a univariate power series in `z` into `(Polynomial R)⟦X⟧` as a constant in `u`. -/
noncomputable def wLiftZ (s : R⟦X⟧) : (Polynomial R)⟦X⟧ :=
  s.map (Polynomial.C : R →+* Polynomial R)

theorem wLiftZ_def (s : R⟦X⟧) :
    wLiftZ s = s.map (Polynomial.C : R →+* Polynomial R) := by rfl

@[simp] theorem coeff_wLiftZ (s : R⟦X⟧) (n : ℕ) :
    coeff n (wLiftZ s) = Polynomial.C (coeff n s) := by
  simp [wLiftZ]

/-- Bivariate weighted generating function `F(z, u; t, w)` in `(Polynomial R)⟦X⟧`. -/
noncomputable def F_wBiv (t w : R) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (fWeighted t w n j)

/-- Bivariate weighted generating function `G(z, u; t, w)` in `(Polynomial R)⟦X⟧`. -/
noncomputable def G_wBiv (t w : R) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (gWeighted t w n j)

/-- Bivariate weighted generating function `H(z, u; t, w)` in `(Polynomial R)⟦X⟧`. -/
noncomputable def H_wBiv (t w : R) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (hWeighted t w n j)

/-- Bivariate weighted generating function `K(z, u; t, w)` in `(Polynomial R)⟦X⟧`. -/
noncomputable def K_wBiv (t w : R) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (kWeighted t w n j)

theorem F_wBiv_def (t w : R) :
    F_wBiv t w = PowerSeries.mk fun n =>
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (fWeighted t w n j) := by rfl

theorem G_wBiv_def (t w : R) :
    G_wBiv t w = PowerSeries.mk fun n =>
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (gWeighted t w n j) := by rfl

theorem H_wBiv_def (t w : R) :
    H_wBiv t w = PowerSeries.mk fun n =>
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (hWeighted t w n j) := by rfl

theorem K_wBiv_def (t w : R) :
    K_wBiv t w = PowerSeries.mk fun n =>
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (kWeighted t w n j) := by rfl

private theorem coeff_sum_monomial_of_vanish (c : ℕ → R) (n j : ℕ)
    (h0 : ∀ k, n < k → c k = 0) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (c i)).coeff j = c j := by
  have hsum : ∀ s : Finset ℕ,
      (∑ i ∈ s, Polynomial.monomial i (c i)).coeff j =
        ∑ i ∈ s, (Polynomial.monomial i (c i)).coeff j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  rw [hsum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (h0 j (by simp at hj; omega)).symm

@[simp] theorem coeff_coeff_F_wBiv (t w : R) (n j : ℕ) :
    (coeff n (F_wBiv t w)).coeff j = fWeighted t w n j := by
  simpa [F_wBiv] using
    coeff_sum_monomial_of_vanish (fWeighted t w n) n j (fun _ hk => fWeighted_eq_zero_of_lt t w hk)

@[simp] theorem coeff_coeff_G_wBiv (t w : R) (n j : ℕ) :
    (coeff n (G_wBiv t w)).coeff j = gWeighted t w n j := by
  simpa [G_wBiv] using
    coeff_sum_monomial_of_vanish (gWeighted t w n) n j (fun _ hk => gWeighted_eq_zero_of_lt t w hk)

@[simp] theorem coeff_coeff_H_wBiv (t w : R) (n j : ℕ) :
    (coeff n (H_wBiv t w)).coeff j = hWeighted t w n j := by
  simpa [H_wBiv] using
    coeff_sum_monomial_of_vanish (hWeighted t w n) n j (fun _ hk => hWeighted_eq_zero_of_lt t w hk)

@[simp] theorem coeff_coeff_K_wBiv (t w : R) (n j : ℕ) :
    (coeff n (K_wBiv t w)).coeff j = kWeighted t w n j := by
  simpa [K_wBiv] using
    coeff_sum_monomial_of_vanish (kWeighted t w n) n j (fun _ hk => kWeighted_eq_zero_of_lt t w hk)

private theorem constantCoeff_F_wBiv_coeff (t w : R) (j : ℕ) :
    (constantCoeff (F_wBiv t w)).coeff j = fWeighted t w 0 j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_F_wBiv]

private theorem constantCoeff_G_wBiv_coeff (t w : R) (j : ℕ) :
    (constantCoeff (G_wBiv t w)).coeff j = gWeighted t w 0 j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_G_wBiv]

private theorem constantCoeff_H_wBiv_coeff (t w : R) (j : ℕ) :
    (constantCoeff (H_wBiv t w)).coeff j = hWeighted t w 0 j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_H_wBiv]

private theorem constantCoeff_K_wBiv_coeff (t w : R) (j : ℕ) :
    (constantCoeff (K_wBiv t w)).coeff j = kWeighted t w 0 j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_K_wBiv]

/-- First bivariate functional equation `F(u) = 1 + z u (F(u) + G(u) + H(u))`. -/
theorem F_wBiv_eq (t w : R) :
    F_wBiv t w = 1 + X * C Polynomial.X * (F_wBiv t w + G_wBiv t w + H_wBiv t w) := by
  ext n j
  cases n with
  | zero =>
    cases j with
    | zero => simp [mul_assoc, constantCoeff_F_wBiv_coeff]
    | succ j => simp [mul_assoc, Polynomial.coeff_one, constantCoeff_F_wBiv_coeff]
  | succ n =>
    cases j with
    | zero => simp [mul_assoc, coeff_succ_X_mul, coeff_C_mul]
    | succ j => simp [mul_assoc, coeff_succ_X_mul, coeff_C_mul, fWeighted_succ_succ]

/-- Second bivariate functional equation
`u G(u) = z (F(u) + G(u) + H(u) + K(u)) - z (1 + g_0 + h_0 + k_0)`. -/
theorem U_mul_G_wBiv_eq (t w : R) :
    C Polynomial.X * G_wBiv t w =
      X * (F_wBiv t w + G_wBiv t w + H_wBiv t w + K_wBiv t w) -
        X * wLiftZ (smWeightedSeries t w) := by
  ext n j
  cases n with
  | zero =>
    cases j with
    | zero => simp [coeff_C_mul]
    | succ j => simp [coeff_C_mul, constantCoeff_G_wBiv_coeff]
  | succ n =>
    cases j with
    | zero => simp [coeff_C_mul, coeff_succ_X_mul]
    | succ j => simp [coeff_C_mul, coeff_succ_X_mul, gWeighted_succ]

/-- Third bivariate functional equation `H(u) = z t (F(u) + G(u) + H(u) + K(u))`. -/
theorem H_wBiv_eq (t w : R) :
    H_wBiv t w =
      X * C (Polynomial.C t) * (F_wBiv t w + G_wBiv t w + H_wBiv t w + K_wBiv t w) := by
  ext n j
  cases n with
  | zero => simp [mul_assoc, constantCoeff_H_wBiv_coeff]
  | succ n => simp [mul_assoc, coeff_succ_X_mul, coeff_C_mul, hWeighted_succ]

/-- Fourth bivariate functional equation (repaired from the sign typo in the source):
`u K(u) = z w (G(u) + H(u) + K(u)) - z w (g_0 + h_0 + k_0)`. -/
theorem U_mul_K_wBiv_eq (t w : R) :
    C Polynomial.X * K_wBiv t w =
      X * C (Polynomial.C w) * (G_wBiv t w + H_wBiv t w + K_wBiv t w) -
        X * C (Polynomial.C w) *
          wLiftZ (gWeightedSeries t w 0 + hWeightedSeries t w 0 + kWeightedSeries t w 0) := by
  ext n j
  cases n with
  | zero =>
    cases j with
    | zero => simp [mul_assoc, coeff_C_mul]
    | succ j => simp [mul_assoc, coeff_C_mul, constantCoeff_K_wBiv_coeff]
  | succ n =>
    cases j with
    | zero => simp [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    | succ j => simp [mul_assoc, coeff_C_mul, coeff_succ_X_mul, kWeighted_succ]

/-- Disproof of the literal fourth functional equation of the weighted system, which writes
`- z w g_0 + z w h_0 + z w k_0` instead of `- z w (g_0 + h_0 + k_0)`, over `ℚ` at `t = 1, w = 1`. -/
theorem erratum_sec3_eqK_false :
    ¬ (C Polynomial.X * K_wBiv (1 : ℚ) 1 =
        X * C (Polynomial.C (1 : ℚ)) * (G_wBiv (1 : ℚ) 1 + H_wBiv (1 : ℚ) 1 + K_wBiv (1 : ℚ) 1) -
          X * C (Polynomial.C (1 : ℚ)) * wLiftZ (gWeightedSeries (1 : ℚ) 1 0) +
          X * C (Polynomial.C (1 : ℚ)) * wLiftZ (hWeightedSeries (1 : ℚ) 1 0) +
          X * C (Polynomial.C (1 : ℚ)) * wLiftZ (kWeightedSeries (1 : ℚ) 1 0)) := by
  intro h
  have h20 := congr_arg (fun P : (Polynomial ℚ)⟦X⟧ => (coeff 2 P).coeff 0) h
  simp only [coeff_C_mul, Polynomial.coeff_X_mul_zero, map_add, map_sub, mul_assoc,
    coeff_succ_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    coeff_coeff_G_wBiv, coeff_coeff_H_wBiv, coeff_coeff_K_wBiv, coeff_wLiftZ, Polynomial.coeff_C,
    ↓reduceIte, coeff_gWeightedSeries, coeff_hWeightedSeries, coeff_kWeightedSeries] at h20
  have hh10 : hWeighted (1 : ℚ) 1 1 0 = 1 := by
    rw [hWeighted_succ]; simp
  have hk10 : kWeighted (1 : ℚ) 1 1 0 = 0 := by
    rw [kWeighted_succ]; simp
  rw [hh10, hk10] at h20
  norm_num at h20

/-- Eliminated bivariate kernel identity relating the total generating function
`F + G + H + K` and `wLiftZ (smWeightedSeries t w)`. -/
theorem weighted_biv_kernel_eq (t w : R) :
    (X * (C Polynomial.X) ^ 2 -
        (1 - C (Polynomial.C t) * X + C (Polynomial.C w) * X ^ 2 +
          C (Polynomial.C (t * w)) * X ^ 3) * C Polynomial.X +
        X * (1 + C (Polynomial.C w) - C (Polynomial.C w) * X ^ 2)) *
      (F_wBiv t w + G_wBiv t w + H_wBiv t w + K_wBiv t w) =
      X * wLiftZ (smWeightedSeries t w) *
        (1 + C (Polynomial.C w) - C (Polynomial.C w) * X ^ 2 -
          C Polynomial.X * X * C (Polynomial.C w)) -
        (1 - C (Polynomial.C w) * X ^ 2) * C Polynomial.X := by
  have hF := F_wBiv_eq t w
  have hG := U_mul_G_wBiv_eq t w
  have hH := H_wBiv_eq t w
  have hK := U_mul_K_wBiv_eq t w
  have hsm : wLiftZ (gWeightedSeries t w 0 + hWeightedSeries t w 0 + kWeightedSeries t w 0) =
      wLiftZ (smWeightedSeries t w) - 1 := by
    rw [smWeightedSeries_def]
    simp only [wLiftZ, map_add, map_one]
    ring
  rw [hsm] at hK
  have htw : C (Polynomial.C (t * w)) = C (Polynomial.C t) * C (Polynomial.C w) := by
    simp [map_mul]
  rw [htw]
  set F := F_wBiv t w
  set G := G_wBiv t w
  set H := H_wBiv t w
  set K := K_wBiv t w
  set U := C (Polynomial.X : Polynomial R)
  set Ct := C (Polynomial.C t)
  set Cw := C (Polynomial.C w)
  set S := wLiftZ (smWeightedSeries t w)
  linear_combination
    -(U - X * Cw) * hF
    - (1 - X ^ 2 * Cw) * hG
    - (1 - X ^ 2 * Cw) * U * hH
    - (1 - X ^ 2 * Cw - X * (U - X * Cw)) * hK

end Bivariate

/-! ### Weighted Kernel Method and Closed Form (`main.tex:348-356`) -/

section KernelMethod

variable {R : Type*} [CommRing R]

/-- The radicand polynomial `(1 - w z^2)(1 - 2 t z + (t^2 - 4 - w) z^2 - 2 t w z^3 - w t^2 z^4)`
appearing in the weighted kernel root `u_2`. -/
noncomputable def weightedRadicand (t w : R) : R⟦X⟧ :=
  (1 - C w * X ^ 2) *
    (1 - 2 * C t * X + C (t ^ 2 - 4 - w) * X ^ 2 - 2 * C (t * w) * X ^ 3 -
      C (w * t ^ 2) * X ^ 4)

theorem weightedRadicand_def (t w : R) :
    weightedRadicand t w =
      (1 - C w * X ^ 2) *
        (1 - 2 * C t * X + C (t ^ 2 - 4 - w) * X ^ 2 - 2 * C (t * w) * X ^ 3 -
          C (w * t ^ 2) * X ^ 4) := by rfl

/-- Constant coefficient of `weightedRadicand t w` is `1`. -/
@[simp] theorem constantCoeff_weightedRadicand (t w : R) :
    constantCoeff (weightedRadicand t w) = 1 := by
  simp [weightedRadicand]

private theorem coeff_one_C_mul_X (r : R) : coeff 1 (C r * X : R⟦X⟧) = r := by
  rw [mul_comm, coeff_succ_X_mul]; simp

private theorem coeff_one_C_mul_X_pow (r : R) {k : ℕ} (hk : 2 ≤ k) :
    coeff 1 (C r * X ^ k : R⟦X⟧) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m = (m + 1) + 1 by omega, pow_succ', ← mul_assoc, mul_comm (C r) X, mul_assoc,
    coeff_succ_X_mul, pow_succ', ← mul_assoc, mul_comm (C r) X, mul_assoc, coeff_zero_X_mul]

private theorem coeff_one_one_ps : coeff 1 (1 : R⟦X⟧) = 0 := by
  simp [coeff_one]

/-- The linear coefficient of `weightedRadicand t w` is `-2 t`. -/
theorem coeff_one_weightedRadicand (t w : R) :
    coeff 1 (weightedRadicand t w) = -(2 * t) := by
  rw [weightedRadicand_def]
  have h1 : coeff 0 (1 - C w * X ^ 2 : R⟦X⟧) = 1 := by simp
  have h2 : coeff 1 (1 - C w * X ^ 2 : R⟦X⟧) = 0 := by
    rw [map_sub, coeff_one_one_ps, coeff_one_C_mul_X_pow w le_rfl, sub_self]
  have h3 : coeff 0 (1 - 2 * C t * X + C (t ^ 2 - 4 - w) * X ^ 2 -
      2 * C (t * w) * X ^ 3 - C (w * t ^ 2) * X ^ 4 : R⟦X⟧) = 1 := by simp
  have h4 : coeff 1 (1 - 2 * C t * X + C (t ^ 2 - 4 - w) * X ^ 2 -
      2 * C (t * w) * X ^ 3 - C (w * t ^ 2) * X ^ 4 : R⟦X⟧) = -(2 * t) := by
    have h2C : (2 : R⟦X⟧) * C t = C (2 * t) := by rw [map_mul, map_ofNat]
    have h2Cw : (2 : R⟦X⟧) * C (t * w) = C (2 * (t * w)) := by
      rw [map_mul C 2 (t * w), map_ofNat]
    rw [h2C, h2Cw, map_sub, map_sub, map_add, map_sub, coeff_one_one_ps, coeff_one_C_mul_X,
      coeff_one_C_mul_X_pow _ (by omega : 2 ≤ 2),
      coeff_one_C_mul_X_pow _ (by omega : 2 ≤ 3),
      coeff_one_C_mul_X_pow _ (by omega : 2 ≤ 4)]
    ring
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, h1, h2, h3, h4]
  ring

/-- Discriminant identity `B^2 - 4 A C = weightedRadicand t w` for the weighted kernel. -/
theorem weightedRadicand_eq_discriminant (t w : R) :
    weightedRadicand t w =
      (1 - C t * X + C w * X ^ 2 + C (t * w) * X ^ 3) ^ 2 -
        4 * X ^ 2 * (1 + C w - C w * X ^ 2) := by
  rw [weightedRadicand_def]
  have h1 : C (t ^ 2 - 4 - w) = C t ^ 2 - 4 - C w := by
    simp [map_sub, map_pow, map_ofNat]
  have h2 : C (t * w) = C t * C w := by simp [map_mul]
  have h3 : C (w * t ^ 2) = C w * C t ^ 2 := by simp [map_mul, map_pow]
  rw [h1, h2, h3]
  ring

/-- The positive square root `W(z; t, w) = sqrt(weightedRadicand t w)` in `R⟦X⟧`. -/
noncomputable def W_weighted [Invertible (2 : R)] (t w : R) : R⟦X⟧ :=
  posSqrt (weightedRadicand t w)

theorem W_weighted_def [Invertible (2 : R)] (t w : R) :
    W_weighted t w = posSqrt (weightedRadicand t w) := by rfl

@[simp] theorem constantCoeff_W_weighted [Invertible (2 : R)] (t w : R) :
    constantCoeff (W_weighted t w) = 1 :=
  constantCoeff_posSqrt _

theorem W_weighted_sq [Invertible (2 : R)] (t w : R) :
    W_weighted t w ^ 2 = weightedRadicand t w :=
  posSqrt_sq (constantCoeff_weightedRadicand t w)

/-- The shifted root `z * u_2(z; t, w)` before cancelling the factor `z`. -/
noncomputable def zu2_weighted [Invertible (2 : R)] (t w : R) : R⟦X⟧ :=
  ⅟(2 : R) • (1 - C t * X + C w * X ^ 2 + C (t * w) * X ^ 3 - W_weighted t w)

theorem zu2_weighted_def [Invertible (2 : R)] (t w : R) :
    zu2_weighted t w =
      ⅟(2 : R) • (1 - C t * X + C w * X ^ 2 + C (t * w) * X ^ 3 - W_weighted t w) := by rfl

/-- The constant coefficient of `zu2_weighted t w` vanishes. -/
@[simp] theorem constantCoeff_zu2_weighted [Invertible (2 : R)] (t w : R) :
    constantCoeff (zu2_weighted t w) = 0 := by
  rw [zu2_weighted_def]
  simp [W_weighted]

/-- The degree-zero coefficient of `zu2_weighted t w` vanishes. -/
theorem coeff_zero_zu2_weighted [Invertible (2 : R)] (t w : R) :
    coeff 0 (zu2_weighted t w) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_zu2_weighted t w

/-- The coefficient of `X^1` in `zu2_weighted t w` vanishes. -/
@[simp] theorem coeff_one_zu2_weighted [Invertible (2 : R)] (t w : R) :
    coeff 1 (zu2_weighted t w) = 0 := by
  rw [zu2_weighted_def]
  have hW1 : coeff 1 (W_weighted t w) = -t := by
    rw [W_weighted_def, coeff_one_posSqrt, coeff_one_weightedRadicand]
    calc ⅟(2 : R) * -(2 * t) = -(⅟(2 : R) * 2 * t) := by ring
      _ = -t := by simp
  rw [map_smul, map_sub, map_add, map_add, map_sub, smul_eq_mul, coeff_one_one_ps,
    coeff_one_C_mul_X, coeff_one_C_mul_X_pow _ (by omega : 2 ≤ 2),
    coeff_one_C_mul_X_pow _ (by omega : 2 ≤ 3), hW1]
  ring

/-- The small root `u_2(z; t, w)` of the weighted kernel quadratic equation. -/
noncomputable def u2_weighted [Invertible (2 : R)] (t w : R) : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (zu2_weighted t w)

theorem u2_weighted_def [Invertible (2 : R)] (t w : R) :
    u2_weighted t w = PowerSeries.mk fun n => coeff (n + 1) (zu2_weighted t w) := by rfl

@[simp] theorem coeff_u2_weighted [Invertible (2 : R)] (t w : R) (n : ℕ) :
    coeff n (u2_weighted t w) = coeff (n + 1) (zu2_weighted t w) := by
  simp [u2_weighted]

/-- `X * u2_weighted t w = zu2_weighted t w`. -/
theorem X_mul_u2_weighted [Invertible (2 : R)] (t w : R) :
    X * u2_weighted t w = zu2_weighted t w := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul]

/-- `constantCoeff (u2_weighted t w) = 0`. -/
@[simp] theorem constantCoeff_u2_weighted [Invertible (2 : R)] (t w : R) :
    constantCoeff (u2_weighted t w) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_u2_weighted]
  exact coeff_one_zu2_weighted t w

/-- `u2_weighted t w` is the unique series satisfying `X * u = zu2_weighted t w` and
`constantCoeff u = 0`. -/
theorem existsUnique_u2_weighted [Invertible (2 : R)] (t w : R) :
    ∃! u : R⟦X⟧, X * u = zu2_weighted t w ∧ constantCoeff u = 0 := by
  refine ⟨u2_weighted t w, ⟨X_mul_u2_weighted t w, constantCoeff_u2_weighted t w⟩, ?_⟩
  rintro u ⟨hu, _⟩
  ext n
  have h := congr_arg (coeff (n + 1)) hu
  simpa [coeff_succ_X_mul] using h

private theorem X_mul_inj {f g : R⟦X⟧} (h : X * f = X * g) : f = g := by
  ext n
  have h' := congr_arg (coeff (n + 1)) h
  simpa [coeff_succ_X_mul] using h'

/-- `u2_weighted t w` is a root of the weighted kernel quadratic equation. -/
theorem u2_weighted_kernel_eq [Invertible (2 : R)] (t w : R) :
    X * u2_weighted t w ^ 2 -
      (1 - C t * X + C w * X ^ 2 + C (t * w) * X ^ 3) * u2_weighted t w +
      X * (1 + C w - C w * X ^ 2) = 0 := by
  set B : R⟦X⟧ := 1 - C t * X + C w * X ^ 2 + C (t * w) * X ^ 3
  have h2 : (2 : R⟦X⟧) = C (2 : R) := (map_ofNat C 2).symm
  have h2zu : (2 : R⟦X⟧) * (X * u2_weighted t w) = B - W_weighted t w := by
    rw [X_mul_u2_weighted, zu2_weighted_def, h2, ← smul_eq_C_mul, smul_smul,
      mul_invOf_self, one_smul]
  have hsq : (2 * (X * u2_weighted t w) - B) ^ 2 = weightedRadicand t w := by
    rw [h2zu]
    have hneg : B - W_weighted t w - B = -W_weighted t w := by ring
    rw [hneg, neg_sq, W_weighted_sq]
  rw [weightedRadicand_eq_discriminant] at hsq
  have h4X : (4 : R⟦X⟧) * (X * (X * u2_weighted t w ^ 2 - B * u2_weighted t w +
      X * (1 + C w - C w * X ^ 2))) = 0 := by
    linear_combination hsq
  have h2inv : (2 : R⟦X⟧) * (2 : R⟦X⟧) * (X * (X * u2_weighted t w ^ 2 - B * u2_weighted t w +
      X * (1 + C w - C w * X ^ 2))) = 0 := by
    linear_combination h4X
  have hcancel2 : ∀ f : R⟦X⟧, (2 : R⟦X⟧) * f = 0 → f = 0 := fun f hf => by
    have := congr_arg (fun y : R⟦X⟧ => ⅟(2 : R) • y) hf
    rw [h2, ← smul_eq_C_mul, smul_smul, invOf_mul_self, one_smul, smul_zero] at this
    exact this
  have hX0 : X * (X * u2_weighted t w ^ 2 - B * u2_weighted t w +
      X * (1 + C w - C w * X ^ 2)) = 0 := by
    apply hcancel2
    apply hcancel2
    rw [← mul_assoc]
    exact h2inv
  exact X_mul_inj (by simpa [mul_zero] using hX0)

/-! #### Evaluating `(Polynomial R)⟦X⟧` at `u : R⟦X⟧` -/

private noncomputable def evalBivFun (u : R⟦X⟧) (P : (Polynomial R)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun m =>
    ∑ p ∈ Finset.antidiagonal m,
      coeff p.2 (Polynomial.eval₂RingHom C u (coeff p.1 P))

private theorem coeff_evalBivFun (u : R⟦X⟧) (P : (Polynomial R)⟦X⟧) (m : ℕ) :
    coeff m (evalBivFun u P) =
      ∑ p ∈ Finset.antidiagonal m,
        coeff p.2 (Polynomial.eval₂RingHom C u (coeff p.1 P)) := by
  simp [evalBivFun]

private theorem sum_antidiagonal_four (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → R) :
    ∑ p ∈ Finset.antidiagonal m,
      ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, f q.1 q.2 r.1 r.2 =
    ∑ p ∈ Finset.antidiagonal m,
      ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, f q.1 r.1 q.2 r.2 := by
  let S (k : ℕ) :=
    (Finset.antidiagonal k).sigma fun p =>
      (Finset.antidiagonal p.1).sigma fun _ => Finset.antidiagonal p.2
  have hEq : ∀ g : ℕ → ℕ → ℕ → ℕ → R,
      (∑ p ∈ Finset.antidiagonal m,
        ∑ q ∈ Finset.antidiagonal p.1,
          ∑ r ∈ Finset.antidiagonal p.2, g q.1 q.2 r.1 r.2) =
      ∑ x ∈ S m, g x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
    intro g
    simp only [S, Finset.sum_sigma]
  rw [hEq f, hEq (fun a b c d => f a c b d)]
  refine Finset.sum_nbij
    (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ⟨(x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)⟩⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    rcases hx with ⟨h1, h2, h3⟩
    exact ⟨by omega, trivial, trivial⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
    rcases x with ⟨⟨x1, x2⟩, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩
    rcases y with ⟨⟨y1, y2⟩, ⟨⟨a', b'⟩, ⟨c', d'⟩⟩⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hxy
    rcases hxy with ⟨⟨_, _⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    have hx1 : x1 = a + b := hx.2.1.symm
    have hx2 : x2 = c + d := hx.2.2.symm
    have hy1 : y1 = a + b := hy.2.1.symm
    have hy2 : y2 = c + d := hy.2.2.symm
    subst hx1; subst hx2; subst hy1; subst hy2
    rfl
  · intro y hy
    rcases y with ⟨⟨r, s⟩, ⟨⟨a, c⟩, ⟨b, d⟩⟩⟩
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    rcases hy with ⟨h1, h2, h3⟩
    refine ⟨⟨(a + b, c + d), ⟨(a, b), (c, d)⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial, trivial⟩
    · simp [h2, h3]
  · intro x _
    rfl

private noncomputable def evalBiv (u : R⟦X⟧) : (Polynomial R)⟦X⟧ →+* R⟦X⟧ where
  toFun := evalBivFun u
  map_one' := by
    ext m
    rw [coeff_evalBivFun]
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m))]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = 0
      · have h2 : p.2 ≠ 0 := by omega
        simp [h1, coeff_one, h2]
      · simp [coeff_one, h1]
  map_mul' P Q := by
    ext m
    rw [coeff_evalBivFun, coeff_mul]
    simp_rw [coeff_evalBivFun, Finset.sum_mul_sum, coeff_mul, map_sum, map_mul, coeff_mul]
    exact sum_antidiagonal_four m fun a b c d =>
      coeff c (Polynomial.eval₂RingHom C u (coeff a P)) *
        coeff d (Polynomial.eval₂RingHom C u (coeff b Q))
  map_zero' := by
    ext m
    simp [coeff_evalBivFun]
  map_add' P Q := by
    ext m
    simp [coeff_evalBivFun, Finset.sum_add_distrib]

private theorem evalBiv_X (u : R⟦X⟧) : evalBiv u (X : (Polynomial R)⟦X⟧) = X := by
  ext m
  change coeff m (evalBivFun u X) = coeff m X
  rw [coeff_evalBivFun]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [coeff_zero_X, map_zero, zero_add]
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [coeff_one_X, map_one, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have hrest : ∑ p ∈ Finset.antidiagonal m,
          coeff p.2 (Polynomial.eval₂RingHom C u
            (coeff (p.1 + 2) (X : (Polynomial R)⟦X⟧))) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [coeff_X, ite_eq_right_iff.mpr (by omega)]
        simp
      rw [hrest, coeff_X, ite_eq_right_iff.mpr (by omega)]

private theorem evalBiv_C (u : R⟦X⟧) (p : Polynomial R) :
    evalBiv u (C p) = Polynomial.eval₂RingHom C u p := by
  ext m
  change coeff m (evalBivFun u (C p)) = _
  rw [coeff_evalBivFun,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff b (Polynomial.eval₂RingHom C u (coeff a (C p))))]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [coeff_C, hb]
  · intro h0; simp at h0

private theorem evalBiv_C_X (u : R⟦X⟧) :
    evalBiv u (C (Polynomial.X : Polynomial R)) = u := by
  rw [evalBiv_C]
  simp

private theorem evalBiv_C_C (u : R⟦X⟧) (r : R) :
    evalBiv u (C (Polynomial.C r)) = C r := by
  rw [evalBiv_C]
  simp

private theorem evalBiv_wLiftZ (u : R⟦X⟧) (s : R⟦X⟧) :
    evalBiv u (wLiftZ s) = s := by
  ext m
  change coeff m (evalBivFun u (wLiftZ s)) = coeff m s
  rw [coeff_evalBivFun,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff b (Polynomial.eval₂RingHom C u (coeff a (wLiftZ s))))]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hb hbm
    have hne : m - b ≠ 0 := by rw [Finset.mem_range] at hb; omega
    simp [coeff_C, hne]
  · intro hm; simp at hm

/-- Repaired weighted return generating function closed form:
`z (1 + w t z) (1 + g_0 + h_0 + k_0) = u_2 - w z`. -/
theorem smWeightedSeries_closed_form [Invertible (2 : R)] [IsDomain R] (t w : R) :
    X * (1 + C (w * t) * X) * smWeightedSeries t w = u2_weighted t w - C w * X := by
  set u := u2_weighted t w
  set S := smWeightedSeries t w
  have heval := congr_arg (evalBiv u) (weighted_biv_kernel_eq t w)
  simp only [map_mul, map_add, map_sub, map_pow, map_one, evalBiv_X, evalBiv_C_X,
    evalBiv_C_C, evalBiv_wLiftZ] at heval
  have hker := u2_weighted_kernel_eq t w
  have htw : C (t * w) = C t * C w := map_mul C t w
  have hker' : X * u ^ 2 - (1 - C t * X + C w * X ^ 2 + C t * C w * X ^ 3) * u +
      X * (1 + C w - C w * X ^ 2) = 0 := by
    simpa [u, htw] using hker
  rw [hker', zero_mul] at heval
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0] at hker'
    have hX : X * (1 + C w - C w * X ^ 2) = 0 := by linear_combination hker'
    have h1 : (1 : R⟦X⟧) + C w - C w * X ^ 2 = 0 := X_mul_inj (by simpa [mul_zero] using hX)
    have hc0 := congr_arg constantCoeff h1
    have hc2 := congr_arg (coeff 2) h1
    simp only [map_sub, map_add, map_one, map_mul, map_pow, constantCoeff_C, constantCoeff_X,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, map_zero] at hc0
    have h2' : coeff 2 (C w * X ^ 2 : R⟦X⟧) = w := by
      rw [sq, mul_comm (C w), mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_C]
    simp only [map_sub, map_add, coeff_one, reduceCtorEq, ↓reduceIte, coeff_C, h2', zero_add,
      zero_sub, map_zero, neg_eq_zero] at hc2
    rw [hc2, add_zero] at hc0
    exact one_ne_zero hc0
  have hstep1 : u * (S * (1 - C t * X + C (t * w) * X ^ 3 - X * u) - (1 - C w * X ^ 2)) = 0 := by
    rw [htw]
    linear_combination -heval - S * hker'
  have hstep2 : S * (1 - C t * X + C (t * w) * X ^ 3 - X * u) = 1 - C w * X ^ 2 := by
    have h0 := (mul_eq_zero.mp hstep1).resolve_left hu_ne
    linear_combination h0
  have hwt : C (w * t) = C w * C t := map_mul C w t
  have hprod : (1 - C t * X + C (t * w) * X ^ 3 - X * u) * (u - C w * X) =
      X * (1 + C (w * t) * X) * (1 - C w * X ^ 2) := by
    rw [htw, hwt]
    linear_combination -hker'
  have hmul : (1 - C w * X ^ 2) * (X * (1 + C (w * t) * X) * S - (u - C w * X)) = 0 := by
    linear_combination -S * hprod + (u - C w * X) * hstep2
  have hunit : IsUnit (1 - C w * X ^ 2 : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hdiff : X * (1 + C (w * t) * X) * S - (u - C w * X) = 0 :=
    hunit.mul_right_eq_zero.mp hmul
  linear_combination hdiff

/-- Equivalent square-root form of the repaired weighted return generating function closed form:
`2 z^2 (1 + w t z) (1 + g_0 + h_0 + k_0) = 1 - t z - w z^2 + t w z^3 - W(z; t, w)`. -/
theorem two_mul_X_sq_mul_smWeightedSeries [Invertible (2 : R)] [IsDomain R] (t w : R) :
    2 * X ^ 2 * (1 + C (w * t) * X) * smWeightedSeries t w =
      1 - C t * X - C w * X ^ 2 + C (t * w) * X ^ 3 - W_weighted t w := by
  have hcf := smWeightedSeries_closed_form t w
  have h2 : (2 : R⟦X⟧) = C (2 : R) := (map_ofNat C 2).symm
  have h2zu : (2 : R⟦X⟧) * (X * u2_weighted t w) =
      1 - C t * X + C w * X ^ 2 + C (t * w) * X ^ 3 - W_weighted t w := by
    rw [X_mul_u2_weighted, zu2_weighted_def, h2, ← smul_eq_C_mul, smul_smul,
      mul_invOf_self, one_smul]
  linear_combination 2 * X * hcf + h2zu

/-- Disproof of the literal closed form writing `z (1 + w t)` instead of `z (1 + w t z)` in the
denominator, which fails over `ℚ` at `t = 1, w = 1` at the coefficient of `z^1` (LHS gives `2`,
RHS gives `1`). -/
theorem erratum_sec3_closed_form_false :
    ¬ (X * (1 + C ((1 : ℚ) * 1)) * smWeightedSeries (1 : ℚ) 1 =
        u2_weighted (1 : ℚ) 1 - C (1 : ℚ) * X) := by
  intro h
  rw [← smWeightedSeries_closed_form (1 : ℚ) 1] at h
  have h1 := congr_arg (coeff 1) h
  have hsm0 : coeff 0 (smWeightedSeries (1 : ℚ) 1) = 1 := coeff_zero_smWeightedSeries 1 1
  simp only [mul_assoc, coeff_succ_X_mul, map_one, one_mul,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_add, constantCoeff_X, add_zero] at h1
  rw [← coeff_zero_eq_constantCoeff_apply, hsm0] at h1
  norm_num at h1

end KernelMethod

end Papers.arxiv_2203_14999

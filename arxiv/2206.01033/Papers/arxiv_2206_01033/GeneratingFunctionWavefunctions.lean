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
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2206_01033.ConditionalShapeInvarianceOne
public import Papers.arxiv_2206_01033.GeneratingFunctionEigenstates

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.LinearCombination

/-!
# General-`m` Generating-Function Eigenfunctions and `L²` Normalizability

Formalization under standard Lean axioms of the general-`m` two-level eigenfunctions `(4.35)`–
`(4.36)` with double-factorial phase integrals, `m = 1` specialization bridges to Section 3.1,
DSUSY annihilation and intertwining identities, deformed Schrödinger eigenvalue equations, and
`L²(0, 1 / √κ)` normalizability when `0 < a m` and `-3 / 2 < L` from C. Quesne, *Quasi-exactly
solvable extensions of the Kepler–Coulomb potential on the sphere*, Annals of Physics **451**
(2023), 169265 (`arXiv:2206.01033v3`), Section 4.2.

## Main declarations

* **Double-factorial phase ratios**: `kcShiftedOddEvenRatio`, `kcShiftedOddEvenRatio_def`,
  `kcEvenOddRatio`, `kcEvenOddRatio_def`.
* **General-`m` phases, wavefunctions, and `m = 1` bridges**: `kcGenPhase₀`,
  `kcGenPhase₀_def`, `kcGenPhase₁`, `kcGenPhase₁_def`, `hasDerivAt_kcGenPhase₀`,
  `hasDerivAt_kcGenPhase₁`, `kcGenGroundState`, `kcGenGroundState_def`,
  `kcGenPartnerGroundState`, `kcGenPartnerGroundState_def`, `kcGenExcitedState`,
  `kcGenExcitedState_def`, `kcGenGroundState_one_eq_extOne`,
  `kcGenPartnerGroundState_one_eq_extOne`, `kcGenExcitedState_one_eq_extOne`.
* **DSUSY intertwining and deformed Schrödinger eigenvalue equations**:
  `dsusyOpNeg_kcGenGroundState`, `dsusyOpNeg_kcGenPartnerGroundState`,
  `dsusyOpPos_kcGenPartnerGroundState`, `deformedSchrodingerOp_kcGenGroundState`,
  `deformedSchrodingerOp_kcGenExcitedState`.
* **Positivity, non-vanishing, and `L²(0, 1 / √κ)` normalizability**: `kcGenGroundState_pos`,
  `exists_kcGenGroundState_ne_zero`, `exists_kcGenExcitedState_ne_zero`,
  `integrableOn_sq_kcGenGroundState`, `integrableOn_sq_kcGenExcitedState`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 4.2 (lines
  970–991): general-`m` bound-state wavefunctions `(4.35)`–`(4.36)` and `L²(0, 1 / √κ)`
  normalizability for `a_m > 0`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. Double-Factorial Ratios and Telescoping Phase Antiderivative -/

/-- Double-factorial ratio `(2 k - 3)‼ / (2 k - 2)‼` (`(-1)‼ = 1` for `k ≤ 1`) appearing in the
even-coefficient phase integral `(4.35)`–`(4.36)`. -/
noncomputable def kcShiftedOddEvenRatio (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 else ((2 * k - 3)‼ : ℝ) / ((2 * k - 2)‼ : ℝ)

/-- Definitional unfolding of `kcShiftedOddEvenRatio`. -/
theorem kcShiftedOddEvenRatio_def (k : ℕ) :
    kcShiftedOddEvenRatio k =
      if k ≤ 1 then 1 else ((2 * k - 3)‼ : ℝ) / ((2 * k - 2)‼ : ℝ) := by rfl

@[simp] lemma kcShiftedOddEvenRatio_zero : kcShiftedOddEvenRatio 0 = 1 := by
  simp [kcShiftedOddEvenRatio_def]

@[simp] lemma kcShiftedOddEvenRatio_one : kcShiftedOddEvenRatio 1 = 1 := by
  simp [kcShiftedOddEvenRatio_def]

/-- Double-factorial ratio `(2 l - 2)‼ / (2 l - 1)‼` (`1` for `l = 0`) appearing in the
even-coefficient phase integral `(4.35)`–`(4.36)`. -/
noncomputable def kcEvenOddRatio (l : ℕ) : ℝ :=
  if l = 0 then 1 else ((2 * l - 2)‼ : ℝ) / ((2 * l - 1)‼ : ℝ)

/-- Definitional unfolding of `kcEvenOddRatio`. -/
theorem kcEvenOddRatio_def (l : ℕ) :
    kcEvenOddRatio l = if l = 0 then 1 else ((2 * l - 2)‼ : ℝ) / ((2 * l - 1)‼ : ℝ) := by rfl

@[simp] lemma kcEvenOddRatio_zero : kcEvenOddRatio 0 = 1 := by
  simp [kcEvenOddRatio_def]

@[simp] lemma kcEvenOddRatio_one : kcEvenOddRatio 1 = 1 := by
  simp [kcEvenOddRatio_def]

private lemma doubleFactorial_pos : ∀ n : ℕ, 0 < n‼
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      rw [Nat.doubleFactorial_add_two]
      exact Nat.mul_pos (Nat.succ_pos _) (doubleFactorial_pos n)

private lemma kcShiftedOddEvenRatio_pos (k : ℕ) : 0 < kcShiftedOddEvenRatio k := by
  rw [kcShiftedOddEvenRatio_def]
  split_ifs
  · exact zero_lt_one
  · exact div_pos (Nat.cast_pos.mpr (doubleFactorial_pos _))
      (Nat.cast_pos.mpr (doubleFactorial_pos _))

private lemma kcEvenOddRatio_pos (l : ℕ) : 0 < kcEvenOddRatio l := by
  rw [kcEvenOddRatio_def]
  split_ifs
  · exact zero_lt_one
  · exact div_pos (Nat.cast_pos.mpr (doubleFactorial_pos _))
      (Nat.cast_pos.mpr (doubleFactorial_pos _))

private lemma mul_kcShiftedOddEvenRatio_mul_kcEvenOddRatio {k : ℕ} (hk : 1 ≤ k) :
    (2 * (k : ℝ) - 1) * kcShiftedOddEvenRatio k * kcEvenOddRatio k = 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp; norm_num
  · have hk_nle : ¬(k ≤ 1) := by omega
    have hk_ne0 : k ≠ 0 := by omega
    rw [kcShiftedOddEvenRatio_def, kcEvenOddRatio_def, ite_eq_right hk_nle, ite_eq_right hk_ne0]
    have h2k1 : (2 * k - 1 : ℕ)‼ = (2 * k - 1) * (2 * k - 3)‼ := by
      have hk3 : 2 * k - 1 = (2 * k - 3) + 2 := by omega
      conv_lhs => rw [hk3, Nat.doubleFactorial_add_two]
      rw [← hk3]
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hmul : ((2 * k - 1)‼ : ℝ) = (2 * (k : ℝ) - 1) * ((2 * k - 3)‼ : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) h2k1
      push_cast at hc; rwa [hcast] at hc
    have hpos1 : ((2 * k - 2)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
    have hpos2 : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
    field_simp [hpos1, hpos2]; linarith

private lemma two_mul_mul_kcShiftedOddEvenRatio_succ {k : ℕ} (hk : 1 ≤ k) :
    2 * (k : ℝ) * kcShiftedOddEvenRatio (k + 1) =
      (2 * (k : ℝ) - 1) * kcShiftedOddEvenRatio k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [kcShiftedOddEvenRatio_def]; norm_num
  · have hk_nle : ¬(k ≤ 1) := by omega
    have hk1_nle : ¬(k + 1 ≤ 1) := by omega
    rw [kcShiftedOddEvenRatio_def, kcShiftedOddEvenRatio_def,
      ite_eq_right hk1_nle, ite_eq_right hk_nle]
    have hodd : (2 * (k + 1) - 3)‼ = (2 * k - 1) * (2 * k - 3)‼ := by
      rw [show 2 * (k + 1) - 3 = (2 * k - 3) + 2 by omega, Nat.doubleFactorial_add_two]
      congr 1; omega
    have heven : (2 * (k + 1) - 2)‼ = (2 * k) * (2 * k - 2)‼ := by
      rw [show 2 * (k + 1) - 2 = (2 * k - 2) + 2 by omega, Nat.doubleFactorial_add_two]
      congr 1; omega
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hodd_r : ((2 * (k + 1) - 3)‼ : ℝ) = (2 * (k : ℝ) - 1) * ((2 * k - 3)‼ : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hodd
      push_cast at hc; rwa [hcast] at hc
    have heven_r : ((2 * (k + 1) - 2)‼ : ℝ) = 2 * (k : ℝ) * ((2 * k - 2)‼ : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) heven
      push_cast at hc; exact hc
    have hpos1 : ((2 * k - 2)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hodd_r, heven_r]
    field_simp [hpos1, hk_ne]

private lemma hasDerivAt_evenDoubleFactSum {κ : ℝ} (M : ℕ) (a : ℕ → ℝ) {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.Icc 1 M,
        kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k M, kcEvenOddRatio l * a (2 * l))
      (∑ l ∈ Finset.Icc 1 M, a (2 * l) / sphereFactor κ r ^ (2 * l + 1)) r := by
  have hf_ne : sphereFactor κ r ≠ 0 := sphereFactor_ne_zero hκ hr
  have hκr2 : κ * r ^ 2 = 1 - sphereFactor κ r ^ 2 := mul_sq_eq_one_sub_sq_sphereFactor hκ hr
  let C : ℕ → ℝ := fun k ↦
    kcShiftedOddEvenRatio k * ∑ l ∈ Finset.Icc k M, kcEvenOddRatio l * a (2 * l)
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      HasDerivAt (fun s ↦ C k * (s / sphereFactor κ s ^ (2 * k - 1)))
        (C k * ((2 * (k : ℝ) - 1) / sphereFactor κ r ^ (2 * k + 1)) -
          C k * ((2 * (k : ℝ) - 2) / sphereFactor κ r ^ (2 * k - 1))) r := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hd := (hasDerivAt_div_pow_sphereFactor hκ hr (2 * k - 1)).const_mul (C k)
    refine hd.congr_deriv ?_
    have hcast : ((2 * k - 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hpow_add : sphereFactor κ r ^ ((2 * k - 1) + 2) = sphereFactor κ r ^ (2 * k + 1) := by
      congr 1; omega
    have hpow_split : sphereFactor κ r ^ (2 * k + 1) =
        sphereFactor κ r ^ (2 * k - 1) * sphereFactor κ r ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hcast, hpow_add]
    have hnum : 1 + (2 * (k : ℝ) - 2) * (κ * r ^ 2) =
        (2 * (k : ℝ) - 1) - (2 * (k : ℝ) - 2) * sphereFactor κ r ^ 2 := by
      linear_combination (2 * (k : ℝ) - 2) * hκr2
    rw [show 1 + (2 * (k : ℝ) - 2) * κ * r ^ 2 = 1 + (2 * (k : ℝ) - 2) * (κ * r ^ 2) by ring,
      hnum, hpow_split]
    field_simp [hf_ne]
  have hfun_eq : (fun s ↦ ∑ k ∈ Finset.Icc 1 M,
        kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k M, kcEvenOddRatio l * a (2 * l)) =
      fun s ↦ ∑ k ∈ Finset.Icc 1 M, C k * (s / sphereFactor κ s ^ (2 * k - 1)) := by
    ext s; refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [C]; ring
  rw [hfun_eq]
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_sub_distrib]
  rcases M with _ | N
  · simp
  · have hIcc_split : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub_shift : (∑ k ∈ Finset.Icc 1 (N + 1),
          C k * ((2 * (k : ℝ) - 2) / sphereFactor κ r ^ (2 * k - 1))) =
        ∑ j ∈ Finset.Icc 1 N,
          C (j + 1) * (2 * (j : ℝ) / sphereFactor κ r ^ (2 * j + 1)) := by
      rw [hIcc_split, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, mul_one, sub_self, zero_div, mul_zero, zero_add]
      symm
      refine Finset.sum_nbij (· + 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ _ j₂ _ heq ↦ by dsimp only at heq; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩)
        fun j _ ↦ by
          rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
          push_cast; ring_nf
    rw [hsub_shift, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
      have hIcc_j : Finset.Icc j (N + 1) = insert j (Finset.Icc (j + 1) (N + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hdiff_sum : (∑ l ∈ Finset.Icc j (N + 1), kcEvenOddRatio l * a (2 * l)) -
          (∑ l ∈ Finset.Icc (j + 1) (N + 1), kcEvenOddRatio l * a (2 * l)) =
          kcEvenOddRatio j * a (2 * j) := by
        rw [hIcc_j, Finset.sum_insert (by simp)]; ring
      have hstep := two_mul_mul_kcShiftedOddEvenRatio_succ hj1
      have hratio := mul_kcShiftedOddEvenRatio_mul_kcEvenOddRatio hj1
      dsimp only [C]
      calc kcShiftedOddEvenRatio j * (∑ l ∈ Finset.Icc j (N + 1), kcEvenOddRatio l * a (2 * l)) *
              ((2 * (j : ℝ) - 1) / sphereFactor κ r ^ (2 * j + 1)) -
            kcShiftedOddEvenRatio (j + 1) *
              (∑ l ∈ Finset.Icc (j + 1) (N + 1), kcEvenOddRatio l * a (2 * l)) *
              (2 * (j : ℝ) / sphereFactor κ r ^ (2 * j + 1))
          = (2 * (j : ℝ) - 1) * kcShiftedOddEvenRatio j *
              ((∑ l ∈ Finset.Icc j (N + 1), kcEvenOddRatio l * a (2 * l)) -
                ∑ l ∈ Finset.Icc (j + 1) (N + 1), kcEvenOddRatio l * a (2 * l)) /
              sphereFactor κ r ^ (2 * j + 1) := by
                linear_combination -(∑ l ∈ Finset.Icc (j + 1) (N + 1),
                  kcEvenOddRatio l * a (2 * l)) / sphereFactor κ r ^ (2 * j + 1) * hstep
        _ = ((2 * (j : ℝ) - 1) * kcShiftedOddEvenRatio j * kcEvenOddRatio j) * a (2 * j) /
              sphereFactor κ r ^ (2 * j + 1) := by rw [hdiff_sum]; ring
        _ = a (2 * j) / sphereFactor κ r ^ (2 * j + 1) := by rw [hratio, one_mul]
    · have hratio := mul_kcShiftedOddEvenRatio_mul_kcEvenOddRatio (k := N + 1) (by omega)
      dsimp only [C]
      rw [Finset.Icc_self, Finset.sum_singleton]
      calc kcShiftedOddEvenRatio (N + 1) * (kcEvenOddRatio (N + 1) * a (2 * (N + 1))) *
            ((2 * ((N + 1 : ℕ) : ℝ) - 1) / sphereFactor κ r ^ (2 * (N + 1) + 1))
          = ((2 * ((N + 1 : ℕ) : ℝ) - 1) * kcShiftedOddEvenRatio (N + 1) *
              kcEvenOddRatio (N + 1)) * a (2 * (N + 1)) / sphereFactor κ r ^ (2 * (N + 1) + 1) :=
              by ring
        _ = a (2 * (N + 1)) / sphereFactor κ r ^ (2 * (N + 1) + 1) := by rw [hratio, one_mul]

/-! ### 2. Phase Functions, Wavefunctions, `m = 1` Bridges, and Eigenvalue Equations -/

/-- Antiderivative phase `Φ₀(r) = ∫ W(r)/f(r) dr` for the general-`m` ground state `(4.35)`. -/
noncomputable def kcGenPhase₀ (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  -(L + 1) * Real.log r -
    ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) * Real.log (sphereFactor κ r) +
    𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r) +
    (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
    (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)

/-- Definitional unfolding of `kcGenPhase₀`. -/
theorem kcGenPhase₀_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenPhase₀ κ L 𝒬 m a r =
      -(L + 1) * Real.log r -
        ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) * Real.log (sphereFactor κ r) +
        𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r) +
        (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
          kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
            ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l) := by rfl

/-- Antiderivative phase `Φ₁(r) = ∫ W'(r)/f(r) dr` for the partner ground state `(4.36)`. -/
noncomputable def kcGenPhase₁ (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  -(L + 2) * Real.log r -
    ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) * Real.log (sphereFactor κ r) +
    𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) +
    (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
    (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)

/-- Definitional unfolding of `kcGenPhase₁`. -/
theorem kcGenPhase₁_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenPhase₁ κ L 𝒬 m a r =
      -(L + 2) * Real.log r -
        ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) * Real.log (sphereFactor κ r) +
        𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) +
        (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
          kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
            ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l) := by rfl

private lemma hasDerivAt_kcGenPhase_core {κ L : ℝ} (m : ℕ) (a : ℕ → ℝ) (c₁ c₂ c₃ : ℝ) {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt
      (fun s ↦ c₁ * Real.log s - c₂ * Real.log (sphereFactor κ s) +
        c₃ / √κ * Real.arcsin (√κ * s) +
        (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k)) +
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
          kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
            ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l))
      ((c₁ * sphereFactor κ r / r + c₃ + c₂ * κ * r / sphereFactor κ r +
        (1 / 2 : ℝ) * κ * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1) +
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
          a (2 * k) / sphereFactor κ r ^ (2 * k)) / sphereFactor κ r) r := by
  have hfpos := sphereFactor_pos hκ hr
  have hfne := hfpos.ne'
  have hrne := hr.1.ne'
  have hsq : √κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have h1 := (Real.hasDerivAt_log hrne).const_mul c₁
  have h2 := ((hasDerivAt_sphereFactor hκ hr).log hfne).const_mul c₂
  have h3 := (hasDerivAt_arcsin_sqrt_mul hκ hr).const_mul (c₃ / √κ)
  have h4 : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * (2 * L + 3) *
        ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k)))
      ((1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / (k : ℝ) * (2 * (k : ℝ) * κ * r / sphereFactor κ r ^ (2 * k + 2))) r := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
    rw [show (fun s ↦ a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k))) =
      fun s ↦ (a (2 * k + 1) / (k : ℝ)) * (1 / sphereFactor κ s ^ (2 * k)) from
      funext fun _ ↦ by ring]
    exact ((hasDerivAt_inv_pow_sphereFactor hκ hr (2 * k)).const_mul _).congr_deriv
      (by push_cast; ring)
  have h5 := (hasDerivAt_evenDoubleFactSum (m / 2) a hκ hr).const_mul ((1 / 2 : ℝ) * (2 * L + 3))
  refine ((((h1.fun_sub h2).fun_add h3).fun_add h4).fun_add h5).congr_deriv ?_
  have h4_eq : (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / (k : ℝ) * (2 * (k : ℝ) * κ * r / sphereFactor κ r ^ (2 * k + 2)) =
      ((1 / 2 : ℝ) * κ * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1)) / sphereFactor κ r := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    field_simp [hk_ne, hfne]; ring
  have h5_eq : (1 / 2 : ℝ) * (2 * L + 3) *
        ∑ l ∈ Finset.Icc 1 (m / 2), a (2 * l) / sphereFactor κ r ^ (2 * l + 1) =
      ((1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        a (2 * k) / sphereFactor κ r ^ (2 * k)) / sphereFactor κ r := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; field_simp [hfne]
  have hhead : c₁ * r⁻¹ - c₂ * (-κ * r / sphereFactor κ r / sphereFactor κ r) +
      c₃ / √κ * (√κ / sphereFactor κ r) =
      (c₁ * sphereFactor κ r / r + c₃ + c₂ * κ * r / sphereFactor κ r) / sphereFactor κ r := by
    field_simp [hrne, hfne, hsq]; ring
  rw [h4_eq, h5_eq, hhead]; ring

/-- Exact derivative `Φ₀'(r) = W(r) / f(r)` on `(0, 1 / √κ)` (`0 < κ`). -/
theorem hasDerivAt_kcGenPhase₀ {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (kcGenPhase₀ κ L 𝒬 m a)
      (kcGenSuperpotential₁ κ L 𝒬 m a r / sphereFactor κ r) r := by
  have heq : kcGenPhase₀ κ L 𝒬 m a = fun s ↦ -(L + 1) * Real.log s -
      ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) * Real.log (sphereFactor κ s) +
      ((1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 + 1)) / √κ * Real.arcsin (√κ * s) +
      (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k)) +
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l) :=
    funext fun s ↦ by rw [kcGenPhase₀_def]; ring
  rw [heq]
  refine (hasDerivAt_kcGenPhase_core (L := L) m a (-(L + 1))
    ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ)))
    ((1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 + 1)) hκ hr).congr_deriv ?_
  rw [kcGenSuperpotential₁_def]; ring

/-- Exact derivative `Φ₁'(r) = W'(r) / f(r)` on `(0, 1 / √κ)` (`0 < κ`). -/
theorem hasDerivAt_kcGenPhase₁ {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (kcGenPhase₁ κ L 𝒬 m a)
      (kcGenSuperpotential₂ κ L 𝒬 m a r / sphereFactor κ r) r := by
  have heq : kcGenPhase₁ κ L 𝒬 m a = fun s ↦ -(L + 2) * Real.log s -
      ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) * Real.log (sphereFactor κ s) +
      ((1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 - 1)) / √κ * Real.arcsin (√κ * s) +
      (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k)) +
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l) :=
    funext fun s ↦ by rw [kcGenPhase₁_def]; ring
  rw [heq]
  refine (hasDerivAt_kcGenPhase_core (L := L) m a (-(L + 2))
    ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ)))
    ((1 / 2 : ℝ) * 𝒬 * ((2 * L + 3) * a 0 - 1)) hκ hr).congr_deriv ?_
  rw [kcGenSuperpotential₂_def]; ring

/-- General `m`-member ground-state wavefunction `ψ₀(r)` from Eq. `(4.35)`. -/
noncomputable def kcGenGroundState (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  r ^ (L + 1) * sphereFactor κ r ^ (((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2) *
    Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r) -
      (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l))

/-- Definitional unfolding of `kcGenGroundState`. -/
theorem kcGenGroundState_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenGroundState κ L 𝒬 m a r =
      r ^ (L + 1) * sphereFactor κ r ^ (((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2) *
        Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r) -
          (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
            a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
          (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
            kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
              ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) := by rfl

/-- General `m`-member partner ground-state wavefunction `ψ'₀(r)` appearing in `(4.36)`. -/
noncomputable def kcGenPartnerGroundState (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  r ^ (L + 2) * sphereFactor κ r ^ (((2 * L + 3) * a 1 + (m : ℝ) - 1) / 2) *
    Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) -
      (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l))

/-- Definitional unfolding of `kcGenPartnerGroundState`. -/
theorem kcGenPartnerGroundState_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenPartnerGroundState κ L 𝒬 m a r =
      r ^ (L + 2) * sphereFactor κ r ^ (((2 * L + 3) * a 1 + (m : ℝ) - 1) / 2) *
        Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) -
          (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
            a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
          (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
            kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
              ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) := by rfl

/-- General `m`-member first-excited-state wavefunction `ψ₁(r) = W_+(r) ψ'₀(r)` from `(4.36)`. -/
noncomputable def kcGenExcitedState (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  kcGenWPos κ L 𝒬 m a r * kcGenPartnerGroundState κ L 𝒬 m a r

/-- Definitional unfolding of `kcGenExcitedState`. -/
theorem kcGenExcitedState_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenExcitedState κ L 𝒬 m a r =
      kcGenWPos κ L 𝒬 m a r * kcGenPartnerGroundState κ L 𝒬 m a r := by rfl

private lemma exp_neg_kcGenPhase₀_eq {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    1 * sphereFactor κ r ^ (-(1 / 2 : ℝ)) * Real.exp (-kcGenPhase₀ κ L 𝒬 m a r) =
      kcGenGroundState κ L 𝒬 m a r := by
  have hfpos := sphereFactor_pos hκ hr
  rw [kcGenPhase₀_def, kcGenGroundState_def, one_mul]
  set E : ℝ := -𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r) -
    (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
    (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)
  have harg : -(-(L + 1) * Real.log r -
        ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) * Real.log (sphereFactor κ r) +
        𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r) +
        (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
          kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
            ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) =
      Real.log r * (L + 1) +
        Real.log (sphereFactor κ r) * ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) + E := by
    dsimp only [E]; ring
  rw [harg, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hr.1, ← Real.rpow_def_of_pos hfpos]
  rw [show sphereFactor κ r ^ (-(1 / 2 : ℝ)) *
        (r ^ (L + 1) * sphereFactor κ r ^ ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) *
          Real.exp E) =
      r ^ (L + 1) * (sphereFactor κ r ^ ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ))) *
        sphereFactor κ r ^ (-(1 / 2 : ℝ))) * Real.exp E by ring,
    ← Real.rpow_add hfpos,
    show (1 / 2 : ℝ) * ((2 * L + 3) * a 1 - (m : ℝ)) + -(1 / 2 : ℝ) =
      ((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2 by ring]

private lemma exp_neg_kcGenPhase₁_eq {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    1 * sphereFactor κ r ^ (-(1 / 2 : ℝ)) * Real.exp (-kcGenPhase₁ κ L 𝒬 m a r) =
      kcGenPartnerGroundState κ L 𝒬 m a r := by
  have hfpos := sphereFactor_pos hκ hr
  rw [kcGenPhase₁_def, kcGenPartnerGroundState_def, one_mul]
  set E : ℝ := -𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) -
    (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
    (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)
  have harg : -(-(L + 2) * Real.log r -
        ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) * Real.log (sphereFactor κ r) +
        𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) +
        (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
        (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
          kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
            ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) =
      Real.log r * (L + 2) +
        Real.log (sphereFactor κ r) * ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) + E := by
    dsimp only [E]; ring
  rw [harg, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hr.1, ← Real.rpow_def_of_pos hfpos]
  rw [show sphereFactor κ r ^ (-(1 / 2 : ℝ)) *
        (r ^ (L + 2) * sphereFactor κ r ^ ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) *
          Real.exp E) =
      r ^ (L + 2) * (sphereFactor κ r ^ ((1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ))) *
        sphereFactor κ r ^ (-(1 / 2 : ℝ))) * Real.exp E by ring,
    ← Real.rpow_add hfpos,
    show (1 / 2 : ℝ) * ((2 * L + 3) * a 1 + (m : ℝ)) + -(1 / 2 : ℝ) =
      ((2 * L + 3) * a 1 + (m : ℝ) - 1) / 2 by ring]

/-- Section 4.1 bridge for the `m = 1` ground-state wavefunction: `kcGenGroundState` at `m = 1`
matches `extOneGroundState` for `L ≠ -1` and `L ≠ -2`. -/
theorem kcGenGroundState_one_eq_extOne {κ L Q r : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    kcGenGroundState κ L (kcReducedCharge L Q) 1 kcGenCoeffOne r = extOneGroundState κ L Q r := by
  rw [kcGenGroundState_def, extOneGroundState_def, show (1 - 1 : ℕ) / 2 = 0 by decide]
  simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, mul_zero, sub_zero,
    kcGenCoeffOne_zero, kcGenCoeffOne_one, Nat.cast_one, mul_one]
  rw [show (2 * L + 3 - 1 - 1) / 2 = L + 1 / 2 by ring,
    show 2 * L + 3 + 1 = 2 * (L + 2) by ring]
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL₁ (by linarith)
  have hL2 : L + 2 ≠ 0 := fun h ↦ hL₂ (by linarith)
  have hexp : -(kcReducedCharge L Q) / (2 * √κ) * (2 * (L + 2)) * Real.arcsin (√κ * r) =
      -Q / (2 * √κ * (L + 1)) * Real.arcsin (√κ * r) := by
    have hdiv : Q / (2 * (L + 1) * (L + 2)) * (2 * (L + 2)) = Q / (L + 1) := by
      field_simp [hL1, hL2]
    rw [kcReducedCharge_def,
      show -(Q / (2 * (L + 1) * (L + 2))) / (2 * √κ) * (2 * (L + 2)) =
        -(Q / (2 * (L + 1) * (L + 2)) * (2 * (L + 2))) / (2 * √κ) by ring,
      hdiv, neg_div, div_div, mul_comm (L + 1) (2 * √κ), ← neg_div]
  rw [hexp]; ring

/-- Section 4.1 bridge for the `m = 1` partner ground-state wavefunction:
`kcGenPartnerGroundState` at `m = 1` matches `extOnePartnerGroundState` for `L ≠ -1` and
`L ≠ -2`. -/
theorem kcGenPartnerGroundState_one_eq_extOne {κ L Q r : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    kcGenPartnerGroundState κ L (kcReducedCharge L Q) 1 kcGenCoeffOne r =
      extOnePartnerGroundState κ L Q r := by
  rw [kcGenPartnerGroundState_def, extOnePartnerGroundState_def,
    show (1 - 1 : ℕ) / 2 = 0 by decide]
  simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, mul_zero, sub_zero,
    kcGenCoeffOne_zero, kcGenCoeffOne_one, Nat.cast_one, mul_one]
  rw [show (2 * L + 3 + 1 - 1) / 2 = L + 3 / 2 by ring,
    show 2 * L + 3 - 1 = 2 * (L + 1) by ring]
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL₁ (by linarith)
  have hL2 : L + 2 ≠ 0 := fun h ↦ hL₂ (by linarith)
  have hexp : -(kcReducedCharge L Q) / (2 * √κ) * (2 * (L + 1)) * Real.arcsin (√κ * r) =
      -Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r) := by
    have hdiv : Q / (2 * (L + 1) * (L + 2)) * (2 * (L + 1)) = Q / (L + 2) := by
      field_simp [hL1, hL2]
    rw [kcReducedCharge_def,
      show -(Q / (2 * (L + 1) * (L + 2))) / (2 * √κ) * (2 * (L + 1)) =
        -(Q / (2 * (L + 1) * (L + 2)) * (2 * (L + 1))) / (2 * √κ) by ring,
      hdiv, neg_div, div_div, mul_comm (L + 2) (2 * √κ), ← neg_div]
  rw [hexp]; ring

/-- Section 4.1 bridge for the `m = 1` first-excited-state wavefunction on `(0, 1 / √κ)`:
`kcGenExcitedState` at `m = 1` equals `(2 * L + 3) * extOneExcitedState` for `L ≠ -1`, `L ≠ -2`.
-/
theorem kcGenExcitedState_one_eq_extOne {κ L Q r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    kcGenExcitedState κ L (kcReducedCharge L Q) 1 kcGenCoeffOne r =
      (2 * L + 3) * extOneExcitedState κ L Q r := by
  have hrpos := hr.1
  have hfpos := sphereFactor_pos hκ hr
  have hf2 := sq_sphereFactor_of_mem_Ioo hκ hr
  rw [kcGenExcitedState_def, kcGenWPos_one, kcGenPartnerGroundState_one_eq_extOne hL₁ hL₂,
    extOnePartnerGroundState_def, extOneExcitedState_def]
  have hr_split : r ^ (L + 2) = r ^ (L + 1) * r := by
    rw [show L + 2 = (L + 1) + 1 by ring, Real.rpow_add_one hrpos.ne']
  have hf_split : sphereFactor κ r ^ (L + 3 / 2) =
      sphereFactor κ r ^ (L + 1 / 2) * sphereFactor κ r := by
    rw [show L + 3 / 2 = (L + 1 / 2) + 1 by ring, Real.rpow_add_one hfpos.ne']
  rw [hr_split, hf_split, kcReducedCharge_def]
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL₁ (by linarith)
  have hL2 : L + 2 ≠ 0 := fun h ↦ hL₂ (by linarith)
  have hfac : (-sphereFactor κ r / r + Q / (2 * (L + 1) * (L + 2)) + κ * r / sphereFactor κ r) *
      (r * sphereFactor κ r) =
      -1 + 2 * κ * r ^ 2 + Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r := by
    field_simp [hrpos.ne', hfpos.ne', hL1, hL2]
    linear_combination -hf2 * (2 * (L + 1) * (L + 2))
  calc (2 * L + 3) * (-sphereFactor κ r / r + Q / (2 * (L + 1) * (L + 2)) +
          κ * r / sphereFactor κ r) *
        (r ^ (L + 1) * r * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
          (sphereFactor κ r ^ (L + 1 / 2) * sphereFactor κ r))
      = (2 * L + 3) * (r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
          sphereFactor κ r ^ (L + 1 / 2) *
          ((-sphereFactor κ r / r + Q / (2 * (L + 1) * (L + 2)) + κ * r / sphereFactor κ r) *
            (r * sphereFactor κ r))) := by ring
    _ = (2 * L + 3) * (r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
          sphereFactor κ r ^ (L + 1 / 2) *
          (-1 + 2 * κ * r ^ 2 + Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r)) := by
        rw [hfac]

/-- Annihilation `Â⁻_W ψ₀ = 0` on `(0, 1 / √κ)` for `kcGenSuperpotential₁` and
`kcGenGroundState`. -/
theorem dsusyOpNeg_kcGenGroundState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (kcGenSuperpotential₁ κ L 𝒬 m a)
      (kcGenGroundState κ L 𝒬 m a) r = 0 := by
  have hann : dsusyOpNeg (sphereFactor κ) (kcGenSuperpotential₁ κ L 𝒬 m a)
      (fun t ↦ 1 * sphereFactor κ t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-kcGenPhase₀ κ L 𝒬 m a t)) r = 0 :=
    dsusyOpNeg_exp_groundState_eq_zero isOpen_Ioo
      (fun _ hs ↦ sphereFactor_pos hκ hs)
      (fun _ hs ↦ hasDerivAt_kcGenPhase₀ hκ hs) 1 r hr
  rwa [dsusyOpNeg_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
    fun _ hs ↦ exp_neg_kcGenPhase₀_eq hκ hs)] at hann

/-- Annihilation `Â⁻_{W'} ψ'₀ = 0` on `(0, 1 / √κ)` for `kcGenSuperpotential₂` and
`kcGenPartnerGroundState`. -/
theorem dsusyOpNeg_kcGenPartnerGroundState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (kcGenSuperpotential₂ κ L 𝒬 m a)
      (kcGenPartnerGroundState κ L 𝒬 m a) r = 0 := by
  have hann : dsusyOpNeg (sphereFactor κ) (kcGenSuperpotential₂ κ L 𝒬 m a)
      (fun t ↦ 1 * sphereFactor κ t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-kcGenPhase₁ κ L 𝒬 m a t)) r = 0 :=
    dsusyOpNeg_exp_groundState_eq_zero isOpen_Ioo
      (fun _ hs ↦ sphereFactor_pos hκ hs)
      (fun _ hs ↦ hasDerivAt_kcGenPhase₁ hκ hs) 1 r hr
  rwa [dsusyOpNeg_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
    fun _ hs ↦ exp_neg_kcGenPhase₁_eq hκ hs)] at hann

/-- Intertwining action `Â⁺_W ψ'₀(r) = ψ₁(r)` on `(0, 1 / √κ)` relating `kcGenPartnerGroundState`
and `kcGenExcitedState`. -/
theorem dsusyOpPos_kcGenPartnerGroundState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpPos (sphereFactor κ) (kcGenSuperpotential₁ κ L 𝒬 m a)
      (kcGenPartnerGroundState κ L 𝒬 m a) r = kcGenExcitedState κ L 𝒬 m a r := by
  rw [dsusyOpPos_eq_of_dsusyOpNeg_eq_zero (dsusyOpNeg_kcGenPartnerGroundState hκ hr),
    ← genSuperpotential₂_eq_kcGenSuperpotential₂, ← genSuperpotential₁_eq_kcGenSuperpotential₁,
    genSuperpotential₂_add_genSuperpotential₁, kcGenExcitedState_def]

private lemma contDiffOn_kcGenWPos {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (kcGenWPos κ L 𝒬 m a) (Set.Ioo 0 (1 / √κ)) := fun r hr ↦ by
  have hf := contDiffAt_sphereFactor (n := 1) hκ hr
  have hfne := sphereFactor_ne_zero hκ hr
  have hrne := hr.1.ne'
  have heq : kcGenWPos κ L 𝒬 m a = fun s ↦ (2 * L + 3) * (-sphereFactor κ s / s + 𝒬 * a 0 +
      κ * (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * s / sphereFactor κ s ^ (2 * k + 1)) +
      ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ s ^ (2 * k)) :=
    funext fun s ↦ kcGenWPos_def κ L 𝒬 m a s
  rw [heq]
  have h1 : ContDiffAt ℝ 1 (fun s ↦ -sphereFactor κ s / s + 𝒬 * a 0) r :=
    ((hf.neg.div contDiffAt_id hrne).add contDiffAt_const)
  have h2 : ContDiffAt ℝ 1 (fun s ↦ ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      a (2 * k + 1) * s / sphereFactor κ s ^ (2 * k + 1)) r :=
    ContDiffAt.sum fun k _ ↦
      (contDiffAt_const.mul contDiffAt_id).div (hf.pow (2 * k + 1)) (pow_ne_zero _ hfne)
  have h3 : ContDiffAt ℝ 1 (fun s ↦ ∑ k ∈ Finset.Icc 1 (m / 2),
      a (2 * k) / sphereFactor κ s ^ (2 * k)) r :=
    ContDiffAt.sum fun k _ ↦
      contDiffAt_const.div (hf.pow (2 * k)) (pow_ne_zero _ hfne)
  exact (contDiffAt_const.mul ((h1.add (contDiffAt_const.mul h2)).add h3)).contDiffWithinAt

private lemma contDiffOn_kcGenWNeg {κ 𝒬 : ℝ} {m : ℕ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (kcGenWNeg κ 𝒬 m) (Set.Ioo 0 (1 / √κ)) := fun r hr ↦ by
  have hf := contDiffAt_sphereFactor (n := 1) hκ hr
  have hfne := sphereFactor_ne_zero hκ hr
  have hrne := hr.1.ne'
  have heq : kcGenWNeg κ 𝒬 m = fun s ↦ -sphereFactor κ s / s - 𝒬 +
      (m : ℝ) * κ * s / sphereFactor κ s :=
    funext fun s ↦ kcGenWNeg_def κ 𝒬 m s
  rw [heq]
  exact (((hf.neg.div contDiffAt_id hrne).sub contDiffAt_const).add
    ((contDiffAt_const.mul contDiffAt_id).div hf hfne)).contDiffWithinAt

private lemma contDiffOn_kcGenSuperpotential₁ {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (kcGenSuperpotential₁ κ L 𝒬 m a) (Set.Ioo 0 (1 / √κ)) := by
  have heq : kcGenSuperpotential₁ κ L 𝒬 m a =
      genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m) :=
    funext fun r ↦ (genSuperpotential₁_eq_kcGenSuperpotential₁ κ L 𝒬 m a r).symm
  rw [heq]
  exact ((contDiffOn_kcGenWPos hκ).sub (contDiffOn_kcGenWNeg hκ)).div_const 2

/-- **General-`m` ground-state eigenvalue equation** (Eq. `(4.35)`): when `1 ≤ m`, `0 < κ`, and
`a` solves `IsKCGeneratingCoeffSystem κ 𝒬 m a`, `kcGenGroundState κ L 𝒬 m a` solves the deformed
Schrödinger equation on `(0, 1 / √κ)` with energy `kcGenEnergy₀ κ L 𝒬 m (a 0)`. -/
theorem deformedSchrodingerOp_kcGenGroundState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hsys : IsKCGeneratingCoeffSystem κ 𝒬 m a) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ)
        (extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) m (kcGenPotentialCoeff κ L 𝒬 m a))
        (kcGenGroundState κ L 𝒬 m a) r =
        kcGenEnergy₀ κ L 𝒬 m (a 0) * kcGenGroundState κ L 𝒬 m a r := by
  intro r hr
  have hV : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) m (kcGenPotentialCoeff κ L 𝒬 m a) s =
        dsusyPartnerPot₁ (sphereFactor κ) (kcGenSuperpotential₁ κ L 𝒬 m a) s +
          kcGenEnergy₀ κ L 𝒬 m (a 0) :=
    fun s hs ↦ (dsusyPartnerPot₁_kcGenSuperpotential₁_eq hm hκ hsys s hs).symm
  have hgs := deformedSchrodingerOp_exp_groundState isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ)
    (contDiffOn_kcGenSuperpotential₁ hκ) hV (fun _ hs ↦ hasDerivAt_kcGenPhase₀ hκ hs) 1 r hr
  rw [deformedSchrodingerOp_congr Filter.EventuallyEq.rfl rfl
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
        fun _ hs ↦ (exp_neg_kcGenPhase₀_eq hκ hs).symm),
    hgs, exp_neg_kcGenPhase₀_eq hκ hr]

/-- **General-`m` first-excited-state eigenvalue equation** (Eq. `(4.36)`): when `1 ≤ m`, `0 < κ`,
and `a` solves `IsKCGeneratingCoeffSystem κ 𝒬 m a`, `kcGenExcitedState κ L 𝒬 m a` solves the
deformed Schrödinger equation on `(0, 1 / √κ)` with energy `kcGenEnergy₁ κ L 𝒬 m (a 0)`. -/
theorem deformedSchrodingerOp_kcGenExcitedState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hsys : IsKCGeneratingCoeffSystem κ 𝒬 m a) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ)
        (extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) m (kcGenPotentialCoeff κ L 𝒬 m a))
        (kcGenExcitedState κ L 𝒬 m a) r =
        kcGenEnergy₁ κ L 𝒬 m (a 0) * kcGenExcitedState κ L 𝒬 m a r := by
  have hgen : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ s * deriv (kcGenWPos κ L 𝒬 m a) s =
        kcGenWPos κ L 𝒬 m a s * kcGenWNeg κ 𝒬 m s +
          kcGenEnergy₁ κ L 𝒬 m (a 0) - kcGenEnergy₀ κ L 𝒬 m (a 0) := fun s hs ↦ by
    have hode := kcGenWPos_ode_of_isKCGeneratingCoeffSystem (L := L) hm hκ hsys s hs
    have hgap := kcGenEnergy₁_sub_kcGenEnergy₀ κ L 𝒬 m (a 0)
    linarith
  have hΦ : ∀ s ∈ Set.Ioo 0 (1 / √κ), HasDerivAt (kcGenPhase₀ κ L 𝒬 m a)
      (genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m) s / sphereFactor κ s) s :=
    fun s hs ↦ by
      rw [genSuperpotential₁_eq_kcGenSuperpotential₁]
      exact hasDerivAt_kcGenPhase₀ hκ hs
  have hΦ' : ∀ s ∈ Set.Ioo 0 (1 / √κ), HasDerivAt (kcGenPhase₁ κ L 𝒬 m a)
      (genSuperpotential₂ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m) s / sphereFactor κ s) s :=
    fun s hs ↦ by
      rw [genSuperpotential₂_eq_kcGenSuperpotential₂]
      exact hasDerivAt_kcGenPhase₁ hκ hs
  obtain ⟨-, hψ₁_eq, -, hψ₁_eig⟩ := generatingFunction_eigenstates isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ)
    (contDiffOn_kcGenWPos hκ) (contDiffOn_kcGenWNeg hκ) hgen hΦ hΦ' 1 1
  intro r hr
  have hψ_ev : dsusyOpPos (sphereFactor κ)
        (genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m))
        (fun t ↦ 1 * sphereFactor κ t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-kcGenPhase₁ κ L 𝒬 m a t)) =ᶠ[𝓝 r] kcGenExcitedState κ L 𝒬 m a := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [hψ₁_eq s hs]; dsimp only
    rw [exp_neg_kcGenPhase₁_eq hκ hs, kcGenExcitedState_def]
  have hV : extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) m
        (kcGenPotentialCoeff κ L 𝒬 m a) r =
      dsusyPartnerPot₁ (sphereFactor κ)
        (genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m)) r +
        kcGenEnergy₀ κ L 𝒬 m (a 0) := by
    rw [show genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m) =
        kcGenSuperpotential₁ κ L 𝒬 m a from
      funext (genSuperpotential₁_eq_kcGenSuperpotential₁ κ L 𝒬 m a)]
    exact (dsusyPartnerPot₁_kcGenSuperpotential₁_eq hm hκ hsys r hr).symm
  have heig := hψ₁_eig r hr
  rw [dsusyHamiltonian₁_def] at heig
  rw [deformedSchrodingerOp_congr
      (V₂ := fun t ↦ dsusyPartnerPot₁ (sphereFactor κ)
        (genSuperpotential₁ (kcGenWPos κ L 𝒬 m a) (kcGenWNeg κ 𝒬 m)) t +
        kcGenEnergy₀ κ L 𝒬 m (a 0))
      Filter.EventuallyEq.rfl hV hψ_ev.symm, heig, hψ_ev.self_of_nhds]

/-! ### 3. Positivity, Non-Vanishing, and `L²(0, 1 / √κ)` Normalizability -/

/-- Strict positivity of `kcGenGroundState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem kcGenGroundState_pos {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    0 < kcGenGroundState κ L 𝒬 m a r := by
  rw [kcGenGroundState_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _)
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)) (Real.exp_pos _)

/-- Non-vanishing of `kcGenGroundState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem exists_kcGenGroundState_ne_zero {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} (hκ : 0 < κ) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), kcGenGroundState κ L 𝒬 m a r ≠ 0 := by
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hr : (1 / √κ) / 2 ∈ Set.Ioo 0 (1 / √κ) := ⟨half_pos hb, half_lt_self hb⟩
  exact ⟨(1 / √κ) / 2, hr, (kcGenGroundState_pos hκ hr).ne'⟩

private lemma continuousAt_finset_sum_mem {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_mem {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y ↦ ∑ i ∈ s, f i y) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_finset_sum_mem s fun i hi ↦ (h i hi).continuousAt

/-- Non-vanishing of `kcGenExcitedState` on `(0, 1 / √κ)` for `0 < κ` and `2 * L + 3 ≠ 0`. -/
theorem exists_kcGenExcitedState_ne_zero {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hκ : 0 < κ) (hL : 2 * L + 3 ≠ 0) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), kcGenExcitedState κ L 𝒬 m a r ≠ 0 := by
  let P : ℝ → ℝ := fun r ↦ (2 * L + 3) * (-sphereFactor κ r + 𝒬 * a 0 * r +
    κ * (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      a (2 * k + 1) * r ^ 2 / sphereFactor κ r ^ (2 * k + 1)) +
    ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) * r / sphereFactor κ r ^ (2 * k))
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hP_cont : ContinuousWithinAt P (Set.Ico 0 (1 / √κ)) 0 := by
    have hf : ContinuousAt (sphereFactor κ) 0 := (continuous_sphereFactor κ).continuousAt
    have hf0 : sphereFactor κ 0 ≠ 0 := by simp
    have h1 : ContinuousAt (fun r ↦ -sphereFactor κ r + 𝒬 * a 0 * r) 0 :=
      hf.neg.add (continuousAt_const.mul continuousAt_id)
    have h2 : ContinuousAt (fun r ↦ ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * r ^ 2 / sphereFactor κ r ^ (2 * k + 1)) 0 :=
      continuousAt_finset_sum_mem _ fun k _ ↦
        (continuousAt_const.mul (continuousAt_id.pow 2)).div
          (hf.pow (2 * k + 1)) (pow_ne_zero _ hf0)
    have h3 : ContinuousAt (fun r ↦ ∑ k ∈ Finset.Icc 1 (m / 2),
        a (2 * k) * r / sphereFactor κ r ^ (2 * k)) 0 :=
      continuousAt_finset_sum_mem _ fun k _ ↦
        (continuousAt_const.mul continuousAt_id).div (hf.pow (2 * k)) (pow_ne_zero _ hf0)
    exact (continuousAt_const.mul ((h1.add (continuousAt_const.mul h2)).add h3)).continuousWithinAt
  have hP0 : P 0 ≠ 0 := by
    dsimp only [P]
    simp only [sphereFactor_zero_right, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, div_one, Finset.sum_const_zero, mul_neg, mul_one,
      neg_add_rev]
    exact fun h ↦ hL (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hP_cont.eventually_ne hP0)
  let r₀ : ℝ := min ((1 / √κ) / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hb) (half_pos hδ_pos)
  have hr₀_lt : r₀ < 1 / √κ := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hr₀_mem : r₀ ∈ Set.Ioo 0 (1 / √κ) := ⟨hr₀_pos, hr₀_lt⟩
  have hr₀_P : P r₀ ≠ 0 := hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos), ⟨hr₀_pos.le, hr₀_lt⟩⟩
  have hrW : r₀ * kcGenWPos κ L 𝒬 m a r₀ = P r₀ := by
    have hrne := hr₀_pos.ne'
    rw [kcGenWPos_def]; dsimp only [P]
    rw [mul_left_comm r₀ (2 * L + 3)]
    congr 1
    rw [mul_add, mul_add, mul_add]
    have hhead : r₀ * (-sphereFactor κ r₀ / r₀) = -sphereFactor κ r₀ := by field_simp
    rw [hhead, show r₀ * (𝒬 * a 0) = 𝒬 * a 0 * r₀ by ring, mul_left_comm r₀ κ, Finset.mul_sum]
    congr 1
    · congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hW_ne : kcGenWPos κ L 𝒬 m a r₀ ≠ 0 := fun hW0 ↦
    hr₀_P (by rw [← hrW, hW0, mul_zero])
  have hpart_pos : 0 < kcGenPartnerGroundState κ L 𝒬 m a r₀ := by
    rw [kcGenPartnerGroundState_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr₀_mem.1 _)
      (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr₀_mem) _)) (Real.exp_pos _)
  refine ⟨r₀, hr₀_mem, ?_⟩
  rw [kcGenExcitedState_def]
  exact mul_ne_zero hW_ne hpart_pos.ne'

private noncomputable def kcGenDampingTail (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (σ r : ℝ) : ℝ :=
  𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + σ) * Real.arcsin (√κ * r) +
    (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) +
    (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)

private noncomputable def kcGenDampingScaled (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (σ r : ℝ) : ℝ :=
  𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + σ) * Real.arcsin (√κ * r) *
      sphereFactor κ r ^ (m - 1) +
    (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / (k : ℝ) * sphereFactor κ r ^ (m - 1 - 2 * k) +
    (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * r * sphereFactor κ r ^ (m - 1 - (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)

private lemma sphereFactor_at_edge {κ : ℝ} (hκ : 0 < κ) : sphereFactor κ (1 / √κ) = 0 := by
  rw [sphereFactor_def, one_div, inv_pow, Real.sq_sqrt hκ.le, mul_inv_cancel₀ hκ.ne',
    sub_self, Real.sqrt_zero]

private lemma sphereFactor_ne_zero_of_mem_Ico {κ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ico 0 (1 / √κ)) : sphereFactor κ r ≠ 0 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · simp
  · exact sphereFactor_ne_zero hκ ⟨hpos, hr.2⟩

private lemma continuousOn_kcGenDampingTail {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ} {σ : ℝ}
    (hκ : 0 < κ) :
    ContinuousOn (kcGenDampingTail κ L 𝒬 m a σ) (Set.Ico 0 (1 / √κ)) := fun r hr ↦ by
  have hf : ContinuousAt (sphereFactor κ) r := (continuous_sphereFactor κ).continuousAt
  have hfne := sphereFactor_ne_zero_of_mem_Ico hκ hr
  have h1 : ContinuousAt (fun s ↦ 𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + σ) *
      Real.arcsin (√κ * s)) r :=
    continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))
  have h2 : ContinuousAt (fun s ↦ (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k))) r := by
    refine continuousAt_const.mul (continuousAt_finset_sum_mem _ fun k hk ↦ ?_)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
    exact continuousAt_const.div (continuousAt_const.mul (hf.pow _))
      (mul_ne_zero hk_ne (pow_ne_zero _ hfne))
  have h3 : ContinuousAt (fun s ↦ (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) r :=
    continuousAt_const.mul (continuousAt_finset_sum_mem _ fun k _ ↦
      (continuousAt_const.mul (continuousAt_id.div (hf.pow _) (pow_ne_zero _ hfne))).mul
        continuousAt_const)
  change ContinuousWithinAt (fun s ↦ 𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + σ) *
      Real.arcsin (√κ * s) +
      (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / ((k : ℝ) * sphereFactor κ s ^ (2 * k)) +
      (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
        kcShiftedOddEvenRatio k * (s / sphereFactor κ s ^ (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) (Set.Ico 0 (1 / √κ)) r
  exact ((h1.add h2).add h3).continuousWithinAt

private lemma continuous_kcGenDampingScaled (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (σ : ℝ) :
    Continuous (kcGenDampingScaled κ L 𝒬 m a σ) := by
  have hf := continuous_sphereFactor κ
  have h1 : Continuous (fun r ↦ 𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + σ) *
      Real.arcsin (√κ * r) * sphereFactor κ r ^ (m - 1)) :=
    (continuous_const.mul (Real.continuous_arcsin.comp (continuous_const.mul continuous_id))).mul
      (hf.pow _)
  have h2 : Continuous (fun r ↦ (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
      a (2 * k + 1) / (k : ℝ) * sphereFactor κ r ^ (m - 1 - 2 * k)) :=
    continuous_const.mul (continuous_finset_sum_mem _ fun k _ ↦ continuous_const.mul (hf.pow _))
  have h3 : Continuous (fun r ↦ (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
      kcShiftedOddEvenRatio k * r * sphereFactor κ r ^ (m - 1 - (2 * k - 1)) *
        ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) :=
    continuous_const.mul (continuous_finset_sum_mem _ fun k _ ↦
      ((continuous_const.mul continuous_id).mul (hf.pow _)).mul continuous_const)
  exact (h1.add h2).add h3

private lemma kcGenDampingTail_mul_eq {κ L 𝒬 : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (a : ℕ → ℝ) (σ : ℝ) {r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    kcGenDampingTail κ L 𝒬 m a σ r * sphereFactor κ r ^ (m - 1) =
      kcGenDampingScaled κ L 𝒬 m a σ r := by
  have hfne : sphereFactor κ r ≠ 0 := sphereFactor_ne_zero hκ hr
  rw [kcGenDampingTail, kcGenDampingScaled, add_mul, add_mul]
  congr 1
  · congr 1
    rw [mul_assoc ((1 / 4 : ℝ) * (2 * L + 3)), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 2 * k ≤ m - 1 := by simp only [Finset.mem_Icc] at hk; omega
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
    have hpow : sphereFactor κ r ^ (m - 1) =
        sphereFactor κ r ^ (m - 1 - 2 * k) * sphereFactor κ r ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [hpow]; field_simp [hk_ne, hfne]
  · rw [mul_assoc ((1 / 2 : ℝ) * (2 * L + 3)), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 2 * k - 1 ≤ m - 1 := by simp only [Finset.mem_Icc] at hk; omega
    have hpow : sphereFactor κ r ^ (m - 1) =
        sphereFactor κ r ^ (m - 1 - (2 * k - 1)) * sphereFactor κ r ^ (2 * k - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [hpow]; field_simp [hfne]

private lemma kcGenDampingScaled_at_edge_pos {κ L 𝒬 : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {a : ℕ → ℝ} {σ : ℝ} (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (ha : 0 < a m) :
    0 < kcGenDampingScaled κ L 𝒬 m a σ (1 / √κ) := by
  have h2L3 : 0 < 2 * L + 3 := by linarith
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hfe : sphereFactor κ (1 / √κ) = 0 := sphereFactor_at_edge hκ
  rw [kcGenDampingScaled, hfe, zero_pow (by omega : m - 1 ≠ 0), mul_zero, zero_add]
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · set μ : ℕ := m / 2
    have hμ : 1 ≤ μ := by omega
    have hm_eq : m = 2 * μ := by omega
    have hodd0 : (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        a (2 * k + 1) / (k : ℝ) * (0 : ℝ) ^ (m - 1 - 2 * k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [zero_pow (by omega), mul_zero]
    have hIcc_split : Finset.Icc 1 (m / 2) = insert μ (Finset.Icc 1 (μ - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hμ_notin : μ ∉ Finset.Icc 1 (μ - 1) := by simp only [Finset.mem_Icc]; omega
    have hrest0 : (∑ k ∈ Finset.Icc 1 (μ - 1),
        kcShiftedOddEvenRatio k * (1 / √κ) * (0 : ℝ) ^ (m - 1 - (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [zero_pow (by omega), mul_zero, zero_mul]
    rw [hodd0, mul_zero, zero_add, hIcc_split, Finset.sum_insert hμ_notin, hrest0, add_zero,
      show m - 1 - (2 * μ - 1) = 0 by omega, pow_zero, mul_one,
      show Finset.Icc μ (m / 2) = {μ} by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
      Finset.sum_singleton, ← hm_eq]
    have hr1 : 0 < kcShiftedOddEvenRatio μ := kcShiftedOddEvenRatio_pos μ
    have hr2 : 0 < kcEvenOddRatio μ := kcEvenOddRatio_pos μ
    positivity
  · set μ : ℕ := (m - 1) / 2
    have hμ : 1 ≤ μ := by omega
    have hm_eq : m = 2 * μ + 1 := by omega
    have heven0 : (∑ k ∈ Finset.Icc 1 (m / 2),
        kcShiftedOddEvenRatio k * (1 / √κ) * (0 : ℝ) ^ (m - 1 - (2 * k - 1)) *
          ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [zero_pow (by omega), mul_zero, zero_mul]
    have hIcc_split : Finset.Icc 1 ((m - 1) / 2) = insert μ (Finset.Icc 1 (μ - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hμ_notin : μ ∉ Finset.Icc 1 (μ - 1) := by simp only [Finset.mem_Icc]; omega
    have hrest0 : (∑ k ∈ Finset.Icc 1 (μ - 1),
        a (2 * k + 1) / (k : ℝ) * (0 : ℝ) ^ (m - 1 - 2 * k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        rw [zero_pow (by omega), mul_zero]
    rw [heven0, mul_zero, add_zero, hIcc_split, Finset.sum_insert hμ_notin, hrest0, add_zero,
      show m - 1 - 2 * μ = 0 by omega, pow_zero, mul_one, ← hm_eq]
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
    positivity

private noncomputable def kcGenWPosCleared (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  (2 * L + 3) * (-sphereFactor κ r ^ (m + 1) + 𝒬 * a 0 * r * sphereFactor κ r ^ m +
    κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      a (2 * k + 1) * r ^ 2 * sphereFactor κ r ^ (m - (2 * k + 1)) +
    ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) * r * sphereFactor κ r ^ (m - 2 * k))

private lemma continuous_kcGenWPosCleared (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    Continuous (kcGenWPosCleared κ L 𝒬 m a) := by
  have hf := continuous_sphereFactor κ
  have h1 : Continuous (fun r ↦ -sphereFactor κ r ^ (m + 1) +
      𝒬 * a 0 * r * sphereFactor κ r ^ m) :=
    (hf.pow _).neg.add ((continuous_const.mul continuous_id).mul (hf.pow _))
  have h2 : Continuous (fun r ↦ κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      a (2 * k + 1) * r ^ 2 * sphereFactor κ r ^ (m - (2 * k + 1))) :=
    continuous_const.mul (continuous_finset_sum_mem _ fun k _ ↦
      (continuous_const.mul (continuous_id.pow 2)).mul (hf.pow _))
  have h3 : Continuous (fun r ↦ ∑ k ∈ Finset.Icc 1 (m / 2),
      a (2 * k) * r * sphereFactor κ r ^ (m - 2 * k)) :=
    continuous_finset_sum_mem _ fun k _ ↦ (continuous_const.mul continuous_id).mul (hf.pow _)
  exact continuous_const.mul ((h1.add h2).add h3)

private lemma kcGenWPos_mul_eq_cleared {κ L 𝒬 : ℝ} {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℝ) {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    kcGenWPos κ L 𝒬 m a r * (r * sphereFactor κ r ^ m) = kcGenWPosCleared κ L 𝒬 m a r := by
  have hrne := hr.1.ne'
  have hfne := sphereFactor_ne_zero hκ hr
  rw [kcGenWPos_def, kcGenWPosCleared, mul_assoc (2 * L + 3)]
  congr 1
  rw [add_mul, add_mul, add_mul]
  congr 1
  · congr 1
    · congr 1
      · rw [pow_succ']; field_simp [hrne]
      · ring
    · rw [mul_assoc κ, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : 2 * k + 1 ≤ m := by simp only [Finset.mem_range] at hk; omega
      have hpow : sphereFactor κ r ^ m =
          sphereFactor κ r ^ (m - (2 * k + 1)) * sphereFactor κ r ^ (2 * k + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hpow]; field_simp [hfne]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 2 * k ≤ m := by simp only [Finset.mem_Icc] at hk; omega
    have hpow : sphereFactor κ r ^ m =
        sphereFactor κ r ^ (m - 2 * k) * sphereFactor κ r ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [hpow]; field_simp [hfne]

/-- **Normalizability of the general-`m` ground state**: for `1 ≤ m`, `0 < κ`, `-3 / 2 < L`, and
`0 < a m`, `kcGenGroundState κ L 𝒬 m a` belongs to `L²(0, 1 / √κ)`. -/
theorem integrableOn_sq_kcGenGroundState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (ha : 0 < a m) :
    MeasureTheory.IntegrableOn (fun r ↦ (kcGenGroundState κ L 𝒬 m a r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h2L3 : 0 < 2 * L + 3 := by linarith
    have hβ : (-1 : ℝ) < ((2 * L + 3) * a 1 - ((1 : ℕ) : ℝ) - 1) / 2 := by
      have ha1 : 0 < a 1 := ha
      nlinarith
    let g : ℝ → ℝ := fun r ↦
      Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + 1) * Real.arcsin (√κ * r))
    have hg_cont : Continuous g :=
      Real.continuous_exp.comp (continuous_const.mul (Real.continuous_arcsin.comp
        (continuous_const.mul continuous_id)))
    refine (integrableOn_sq_rpow_mul_sphereFactor_rpow hκ (by linarith : -(1 / 2 : ℝ) < L + 1)
      hβ hg_cont.continuousOn).congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only [g]
    rw [kcGenGroundState_def, show (1 - 1 : ℕ) / 2 = 0 by decide]
    simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, mul_zero, sub_zero]
  · have hc : 0 < kcGenDampingScaled κ L 𝒬 m a 1 (1 / √κ) :=
      kcGenDampingScaled_at_edge_pos hm2 hκ hL ha
    have hh_lim : Filter.Tendsto
        (fun r ↦ kcGenDampingTail κ L 𝒬 m a 1 r * sphereFactor κ r ^ (m - 1))
        (𝓝[<] (1 / √κ)) (𝓝 (kcGenDampingScaled κ L 𝒬 m a 1 (1 / √κ))) := by
      have hcongr : (fun r ↦ kcGenDampingTail κ L 𝒬 m a 1 r * sphereFactor κ r ^ (m - 1)) =ᶠ[
          𝓝[<] (1 / √κ)] kcGenDampingScaled κ L 𝒬 m a 1 := by
        filter_upwards [Ioo_mem_nhdsLT hb] with r hr
        exact kcGenDampingTail_mul_eq hm2 a 1 hκ hr
      rw [tendsto_congr' hcongr]
      exact (continuous_kcGenDampingScaled κ L 𝒬 m a 1).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hg_reg : ContinuousOn (fun r ↦ (1 : ℝ) * sphereFactor κ r ^ 0) (Set.Icc 0 (1 / √κ)) := by
      simpa only [pow_zero, mul_one] using continuousOn_const
    refine (integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg_of_tendsto
      (γ := ((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2) hκ (by linarith : -(1 / 2 : ℝ) < L + 1)
      (by omega : 1 ≤ m - 1) hc (continuousOn_kcGenDampingTail hκ) hh_lim hg_reg).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [kcGenGroundState_def, kcGenDampingTail, mul_one]
    congr 1; congr 1; congr 1; ring

/-- **Normalizability of the general-`m` first excited state**: for `1 ≤ m`, `0 < κ`,
`-3 / 2 < L`, and `0 < a m`, `kcGenExcitedState κ L 𝒬 m a` belongs to `L²(0, 1 / √κ)`. -/
theorem integrableOn_sq_kcGenExcitedState {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (ha : 0 < a m) :
    MeasureTheory.IntegrableOn (fun r ↦ (kcGenExcitedState κ L 𝒬 m a r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hpoint : ∀ r ∈ Set.Ioo 0 (1 / √κ),
      kcGenExcitedState κ L 𝒬 m a r =
        r ^ (L + 1) * sphereFactor κ r ^ (((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2) *
          Real.exp (-kcGenDampingTail κ L 𝒬 m a (-1) r) * kcGenWPosCleared κ L 𝒬 m a r := by
    intro r hr
    have hrne := hr.1.ne'
    have hfpos := sphereFactor_pos hκ hr
    have hr_split : r ^ (L + 2) = r ^ (L + 1) * r := by
      rw [show L + 2 = (L + 1) + 1 by ring, Real.rpow_add_one hrne]
    have hf_split : sphereFactor κ r ^ (((2 * L + 3) * a 1 + (m : ℝ) - 1) / 2) =
        sphereFactor κ r ^ (((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2) *
          sphereFactor κ r ^ m := by
      rw [show ((2 * L + 3) * a 1 + (m : ℝ) - 1) / 2 =
          ((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2 + (m : ℕ) by ring,
        Real.rpow_add hfpos, Real.rpow_natCast]
    have hexp : Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) -
          (1 / 4 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
            a (2 * k + 1) / ((k : ℝ) * sphereFactor κ r ^ (2 * k)) -
          (1 / 2 : ℝ) * (2 * L + 3) * ∑ k ∈ Finset.Icc 1 (m / 2),
            kcShiftedOddEvenRatio k * (r / sphereFactor κ r ^ (2 * k - 1)) *
              ∑ l ∈ Finset.Icc k (m / 2), kcEvenOddRatio l * a (2 * l)) =
        Real.exp (-kcGenDampingTail κ L 𝒬 m a (-1) r) := by
      rw [kcGenDampingTail]; congr 1; ring
    rw [kcGenExcitedState_def, kcGenPartnerGroundState_def, hr_split, hf_split, hexp,
      ← kcGenWPos_mul_eq_cleared hm a hκ hr]
    ring
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h2L3 : 0 < 2 * L + 3 := by linarith
    have hβ : (-1 : ℝ) < ((2 * L + 3) * a 1 - ((1 : ℕ) : ℝ) - 1) / 2 := by
      have ha1 : 0 < a 1 := ha
      nlinarith
    let g : ℝ → ℝ := fun r ↦
      Real.exp (-𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r)) *
        kcGenWPosCleared κ L 𝒬 1 a r
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_arcsin.comp
        (continuous_const.mul continuous_id)))).mul
        (continuous_kcGenWPosCleared κ L 𝒬 1 a)
    refine (integrableOn_sq_rpow_mul_sphereFactor_rpow hκ (by linarith : -(1 / 2 : ℝ) < L + 1)
      hβ hg_cont.continuousOn).congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only [g]
    rw [hpoint r hr, kcGenDampingTail, show (1 - 1 : ℕ) / 2 = 0 by decide]
    simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, mul_zero, add_zero]
    rw [show -(𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 + -1) * Real.arcsin (√κ * r)) =
        -𝒬 / (2 * √κ) * ((2 * L + 3) * a 0 - 1) * Real.arcsin (√κ * r) by ring]
    ring
  · have hc : 0 < kcGenDampingScaled κ L 𝒬 m a (-1) (1 / √κ) :=
      kcGenDampingScaled_at_edge_pos hm2 hκ hL ha
    have hh_lim : Filter.Tendsto
        (fun r ↦ kcGenDampingTail κ L 𝒬 m a (-1) r * sphereFactor κ r ^ (m - 1))
        (𝓝[<] (1 / √κ)) (𝓝 (kcGenDampingScaled κ L 𝒬 m a (-1) (1 / √κ))) := by
      have hcongr : (fun r ↦ kcGenDampingTail κ L 𝒬 m a (-1) r * sphereFactor κ r ^ (m - 1)) =ᶠ[
          𝓝[<] (1 / √κ)] kcGenDampingScaled κ L 𝒬 m a (-1) := by
        filter_upwards [Ioo_mem_nhdsLT hb] with r hr
        exact kcGenDampingTail_mul_eq hm2 a (-1) hκ hr
      rw [tendsto_congr' hcongr]
      exact (continuous_kcGenDampingScaled κ L 𝒬 m a (-1)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hg_reg : ContinuousOn (fun r ↦ kcGenWPosCleared κ L 𝒬 m a r * sphereFactor κ r ^ 0)
        (Set.Icc 0 (1 / √κ)) := by
      simpa only [pow_zero, mul_one] using (continuous_kcGenWPosCleared κ L 𝒬 m a).continuousOn
    refine (integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg_of_tendsto
      (γ := ((2 * L + 3) * a 1 - (m : ℝ) - 1) / 2) hκ (by linarith : -(1 / 2 : ℝ) < L + 1)
      (by omega : 1 ≤ m - 1) hc (continuousOn_kcGenDampingTail hκ) hh_lim hg_reg).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hpoint r hr]

end Papers.arxiv_2206_01033

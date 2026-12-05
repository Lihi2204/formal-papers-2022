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

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Papers.arxiv_2205_10905.Cosets
public import Papers.arxiv_2205_10905.Plateaux

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $A_n = \mathrm{su}(n+1)$ Minimal UV Completions and Dilogarithm Sums

Formalization of Section 6.3 (Remarks on general $\mathrm{su}(n+1)$, eqs. (1770)–(1804)) together
with the general $A_n$ conformal ($k = 1$) and minimal ($k = 2$) plateaux solutions and exact
Rogers dilogarithm evaluations from Ahn and LeClair, *On the classification of UV completions of
integrable $T \bar{T}$ deformations of CFT*, arXiv:2205.10905 (v1).

## Main declarations

* `anInc`, `anK`, `anKhat0`, `anKhatMin`: $A_n$ incidence matrix, IR kernel $K = -I / (2 - I)$,
  saturated UV coupling $\hat{K}_0 = 2 / (2 - I)$, and minimal half-integer coupling
  $\hat{K}_{\min}$ (eq. (1788)).
* `two_sub_anInc_eq_cartan`, `two_sub_anInc_mul_anK`, `two_sub_anInc_mul_anKhat0`,
  `isUnit_two_sub_anInc`, `anK_eq_adeK`, `anKhat0_eq_adeKhat0`, `two_mul_anKhatMin_nat`,
  `two_sub_anInc_mul_anKhatMin`: explicit algebraic verification of $K$, $\hat{K}_0$, and
  $(2 \cdot 1 - I) \hat{K}_{\min} = \tfrac{1}{2}(\delta_{ij} + \delta_{i, n-1-j})$.
* `cr`, `cr_mem_Ioo`, `ptolemy_sin`, `rogersDilogarithm_cr_cocycle`: trigonometric cross-ratio,
  Ptolemy relation, and five-term Rogers dilogarithm cocycle.
* `anXIR`, `isPlateauxIR_anXIR`, `sum_rogersDilogarithm_an_conformal`, `cIR_anXIR`: conformal
  $k = 1$ IR plateau solution for all $n \ge 1$ with $c_{\mathrm{IR}} = 2n / (n + 3) =
  c([\mathrm{su}(n+1)]_1)$.
* `anXMin`, `anXMin_symm`, `isPlateauxUV_anXMin`, `sum_rogersDilogarithm_an_minimal`,
  `cUV_anXMin`: minimal $k = 2$ UV plateau solution for all $n \ge 1$ with
  $c_{\mathrm{UV}} = 2n(2n + 5) / ((n + 3)(n + 4)) = c([\mathrm{su}(n+1)]_2)$.

## Source correspondence

* Section 4.2, eq. (1082) and Section 6.2, eq. (1349) of `AhnAndreFINAL2.tex`: specialization of
  `adeK`, `adeKhat0`, and `isPlateauxUV_ade_iff` to the $A_n$ incidence matrix `anInc`.
* Section 6.3, eqs. (1770)–(1804) of `AhnAndreFINAL2.tex`: `anInc`, `anK`, `anKhat0`,
  `anKhatMin`, `anXIR`, `anXMin`, `cIR_anXIR`, and `cUV_anXMin`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

/-! ### General $A_n = \mathrm{su}(n+1)$ Matrices and Algebraic Identities -/

/-- Incidence matrix of the `A_n` Dynkin diagram (`n × n`). -/
def anInc (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

theorem anInc_def (n : ℕ) :
    anInc n = fun (i j : Fin n) ↦ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (1 : ℝ) else 0 :=
  (rfl)

@[simp]
theorem anInc_apply (n : ℕ) (i j : Fin n) :
    anInc n i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 :=
  (rfl)

/-- Closed-form `A_n` IR TBA kernel matrix `K = -I * (2 • 1 - I)⁻¹`. -/
def anK (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    (if i = j then (1 : ℝ) else 0) -
      2 * (((min (i : ℕ) (j : ℕ) : ℝ) + 1) * ((n : ℝ) - (max (i : ℕ) (j : ℕ) : ℝ))) /
        ((n : ℝ) + 1)

theorem anK_def (n : ℕ) :
    anK n = fun (i j : Fin n) ↦
      (if i = j then (1 : ℝ) else 0) -
        2 * (((min (i : ℕ) (j : ℕ) : ℝ) + 1) * ((n : ℝ) - (max (i : ℕ) (j : ℕ) : ℝ))) /
          ((n : ℝ) + 1) :=
  (rfl)

@[simp]
theorem anK_apply (n : ℕ) (i j : Fin n) :
    anK n i j =
      (if i = j then (1 : ℝ) else 0) -
        2 * (((min (i : ℕ) (j : ℕ) : ℝ) + 1) * ((n : ℝ) - (max (i : ℕ) (j : ℕ) : ℝ))) /
          ((n : ℝ) + 1) :=
  (rfl)

/-- Saturated `A_n` UV coupling matrix `Khat_0 = 1 - anK n = 2 • (2 • 1 - anInc n)⁻¹`. -/
def anKhat0 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - anK n

theorem anKhat0_def (n : ℕ) :
    anKhat0 n = (1 : Matrix (Fin n) (Fin n) ℝ) - anK n :=
  (rfl)

@[simp]
theorem anKhat0_apply (n : ℕ) (i j : Fin n) :
    anKhat0 n i j = ((1 : Matrix (Fin n) (Fin n) ℝ) - anK n) i j :=
  (rfl)

/-- Explicit entry formula for `anKhat0 n`. -/
theorem anKhat0_entry (n : ℕ) (i j : Fin n) :
    anKhat0 n i j =
      2 * (((min (i : ℕ) (j : ℕ) : ℝ) + 1) * ((n : ℝ) - (max (i : ℕ) (j : ℕ) : ℝ))) /
        ((n : ℝ) + 1) := by
  rw [anKhat0_apply, Matrix.sub_apply, Matrix.one_apply, anK_apply]
  ring

/-- Minimal `A_n` UV coupling matrix `Khat_min` with half-integer nested entries (eq. (1788)). -/
def anKhatMin (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ((min ((min (i : ℕ) (j : ℕ)) + 1) (n - max (i : ℕ) (j : ℕ)) : ℕ) : ℝ) / 2

theorem anKhatMin_def (n : ℕ) :
    anKhatMin n = fun (i j : Fin n) ↦
      ((min ((min (i : ℕ) (j : ℕ)) + 1) (n - max (i : ℕ) (j : ℕ)) : ℕ) : ℝ) / 2 :=
  (rfl)

@[simp]
theorem anKhatMin_apply (n : ℕ) (i j : Fin n) :
    anKhatMin n i j =
      ((min ((min (i : ℕ) (j : ℕ)) + 1) (n - max (i : ℕ) (j : ℕ)) : ℕ) : ℝ) / 2 :=
  (rfl)

/-- Identification of `2 • 1 - anInc n` with the Mathlib Cartan matrix `CartanMatrix.A n`. -/
theorem two_sub_anInc_eq_cartan (n : ℕ) (i j : Fin n) :
    (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) i j = ((CartanMatrix.A n i j : ℤ) : ℝ) := by
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, anInc_apply, CartanMatrix.A,
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · simp [hij, h]
    · simp [hij, h]

private lemma sum_ite_pred {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ k : Fin n, if (k : ℕ) + 1 = (i : ℕ) then f k else 0) =
      if hi0 : 0 < (i : ℕ) then f ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  split_ifs with hi0
  · refine (Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ?_
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · intro k _ hk
      have hk_ne : (k : ℕ) + 1 ≠ (i : ℕ) := by
        intro heq; apply hk; ext; dsimp at heq ⊢; omega
      simp [hk_ne]
    · have hval : ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1 = (i : ℕ) := by dsimp; omega
      simp [hval]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [show (k : ℕ) + 1 ≠ (i : ℕ) by omega]

private lemma sum_ite_succ {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ k : Fin n, if (i : ℕ) + 1 = (k : ℕ) then f k else 0) =
      if hi1 : (i : ℕ) + 1 < n then f ⟨(i : ℕ) + 1, hi1⟩ else 0 := by
  split_ifs with hi1
  · refine (Finset.sum_eq_single (⟨(i : ℕ) + 1, hi1⟩ : Fin n) ?_
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · intro k _ hk
      have hk_ne : (i : ℕ) + 1 ≠ (k : ℕ) := by
        intro heq; apply hk; ext; dsimp at heq ⊢; omega
      simp [hk_ne]
    · simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [show (i : ℕ) + 1 ≠ (k : ℕ) by omega]

private lemma two_sub_anInc_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ((2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) * M) i j =
      2 * M i j - (if hi0 : 0 < (i : ℕ) then M ⟨(i : ℕ) - 1, by omega⟩ j else 0) -
        if hi1 : (i : ℕ) + 1 < n then M ⟨(i : ℕ) + 1, hi1⟩ j else 0 := by
  rw [Matrix.mul_apply]
  have hsplit :
      (∑ k : Fin n, (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) i k * M k j) =
        2 * (∑ k : Fin n, if i = k then M k j else 0) -
          ((∑ k : Fin n, if (k : ℕ) + 1 = (i : ℕ) then M k j else 0) +
            ∑ k : Fin n, if (i : ℕ) + 1 = (k : ℕ) then M k j else 0) := by
    have h1 : ∀ k : Fin n,
        (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) i k * M k j =
          2 * (if i = k then M k j else 0) -
            ((if (k : ℕ) + 1 = (i : ℕ) then M k j else 0) +
              if (i : ℕ) + 1 = (k : ℕ) then M k j else 0) := by
      intro k
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, anInc_apply]
      by_cases hik : i = k
      · subst hik; simp
      · by_cases hlt : (k : ℕ) + 1 = (i : ℕ)
        · have hnot2 : ¬ ((i : ℕ) + 1 = (k : ℕ)) := by omega
          simp [hik, hlt, hnot2]
        · by_cases hgt : (i : ℕ) + 1 = (k : ℕ) <;> simp [hik, hlt, hgt]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, sum_ite_pred i (fun k ↦ M k j), sum_ite_succ i (fun k ↦ M k j)]
  have hs0 : (∑ k : Fin n, if i = k then M k j else 0) = M i j := by simp
  rw [hs0]
  ring

private lemma anInv_recurrence (n j i : ℤ) :
    let g : ℤ → ℤ := fun k ↦ if k ≤ j then (k + 1) * (n - j) else (j + 1) * (n - k)
    2 * g i - g (i - 1) - g (i + 1) = if i = j then n + 1 else 0 := by
  intro g; dsimp [g]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · split_ifs <;> first | omega | ring
  · split_ifs <;> first | omega | ring
  · rcases eq_or_lt_of_le (by omega : j + 1 ≤ i) with rfl | hgt2 <;>
      split_ifs <;> first | omega | ring

/-- Left multiplication by `2 • 1 - anInc n` recovers `2 • 1` from `anKhat0 n`. -/
theorem two_sub_anInc_mul_anKhat0 (n : ℕ) :
    (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) * anKhat0 n =
      2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [two_sub_anInc_mul_apply, Matrix.smul_apply, Matrix.one_apply]
  let g : ℤ → ℤ := fun k ↦
    if k ≤ (j : ℤ) then (k + 1) * ((n : ℤ) - j) else ((j : ℤ) + 1) * ((n : ℤ) - k)
  have hg_entry : ∀ k : Fin n, anKhat0 n k j = 2 * (g k : ℝ) / ((n : ℝ) + 1) := by
    intro k; rw [anKhat0_entry]; dsimp [g]
    split_ifs with hk1
    · have hkj : (k : ℕ) ≤ (j : ℕ) := by omega
      rw [min_eq_left (Nat.cast_le.mpr hkj), max_eq_right (Nat.cast_le.mpr hkj)]; push_cast; ring
    · have hjk : (j : ℕ) ≤ (k : ℕ) := by omega
      rw [min_eq_right (Nat.cast_le.mpr hjk), max_eq_left (Nat.cast_le.mpr hjk)]; push_cast; ring
  have hprev : (if hi0 : 0 < (i : ℕ) then anKhat0 n ⟨(i : ℕ) - 1, by omega⟩ j else 0) =
      2 * (g ((i : ℤ) - 1) : ℝ) / ((n : ℝ) + 1) := by
    split_ifs with hi0
    · rw [hg_entry]
      have hcast : ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℤ) = (i : ℤ) - 1 := by dsimp; omega
      rw [hcast]
    · have hgj : g (-1) = 0 := by
        dsimp [g]; ring
      rw [show (i : ℤ) = 0 by omega, show (0 : ℤ) - 1 = -1 by rfl, hgj]; simp
  have hnext : (if hi1 : (i : ℕ) + 1 < n then anKhat0 n ⟨(i : ℕ) + 1, hi1⟩ j else 0) =
      2 * (g ((i : ℤ) + 1) : ℝ) / ((n : ℝ) + 1) := by
    split_ifs with hi1
    · rw [hg_entry]
      have hcast : ((⟨(i : ℕ) + 1, hi1⟩ : Fin n) : ℤ) = (i : ℤ) + 1 := by dsimp
      rw [hcast]
    · have hjlt : (j : ℤ) < n := by exact_mod_cast j.isLt
      have hgn : g n = 0 := by
        dsimp [g]; split_ifs <;> omega
      rw [show (i : ℤ) + 1 = n by omega, hgn]; simp
  have hij_iff : (i : ℤ) = (j : ℤ) ↔ i = j :=
    ⟨fun h ↦ by ext; omega, fun h ↦ by subst h; rfl⟩
  have hrec : 2 * (g i : ℝ) - (g ((i : ℤ) - 1) : ℝ) - (g ((i : ℤ) + 1) : ℝ) =
      if i = j then (n : ℝ) + 1 else 0 := by
    have h0 : (2 * g i - g ((i : ℤ) - 1) - g ((i : ℤ) + 1) : ℤ) =
        if i = j then (n : ℤ) + 1 else 0 := by
      simpa only [hij_iff] using anInv_recurrence n j i
    exact_mod_cast h0
  rw [hg_entry i, hprev, hnext]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  calc
    2 * (2 * (g i : ℝ) / ((n : ℝ) + 1)) - 2 * (g ((i : ℤ) - 1) : ℝ) / ((n : ℝ) + 1) -
        2 * (g ((i : ℤ) + 1) : ℝ) / ((n : ℝ) + 1)
      = 2 * (2 * (g i : ℝ) - (g ((i : ℤ) - 1) : ℝ) - (g ((i : ℤ) + 1) : ℝ)) /
          ((n : ℝ) + 1) := by ring
    _ = 2 * (if i = j then (n : ℝ) + 1 else 0) / ((n : ℝ) + 1) := by rw [hrec]
    _ = 2 • (if i = j then (1 : ℝ) else 0) := by
        split_ifs
        · field_simp [hden]; norm_num
        · simp

/-- Left multiplication by `2 • 1 - anInc n` recovers `-anInc n` from `anK n`. -/
theorem two_sub_anInc_mul_anK (n : ℕ) :
    (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) * anK n = -anInc n := by
  have hK : anK n = (1 : Matrix (Fin n) (Fin n) ℝ) - anKhat0 n := by
    rw [anKhat0_def, sub_sub_cancel]
  rw [hK, Matrix.mul_sub, Matrix.mul_one, two_sub_anInc_mul_anKhat0]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply]
  ring

private lemma anInc_transpose (n : ℕ) : Matrix.transpose (anInc n) = anInc n := by
  ext i j; simp only [Matrix.transpose_apply, anInc_apply, or_comm]

private lemma anKhat0_transpose (n : ℕ) : Matrix.transpose (anKhat0 n) = anKhat0 n := by
  ext i j; simp only [Matrix.transpose_apply, anKhat0_entry, min_comm, max_comm]

/-- `2 • 1 - anInc n` is a unit in `Matrix (Fin n) (Fin n) ℝ` for every `n : ℕ`. -/
theorem isUnit_two_sub_anInc (n : ℕ) :
    IsUnit (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) := by
  have hmul : (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) *
      ((1 / 2 : ℝ) • anKhat0 n) = 1 := by
    rw [mul_smul_comm, two_sub_anInc_mul_anKhat0]
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> norm_num
  have hmul' : ((1 / 2 : ℝ) • anKhat0 n) *
      (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) = 1 := by
    have ht := congr_arg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_smul, anKhat0_transpose, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, anInc_transpose] at ht
    exact ht
  exact ⟨⟨2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n, (1 / 2 : ℝ) • anKhat0 n, hmul, hmul'⟩, rfl⟩

/-- `anK n` equals the ADE CFT kernel `adeK (anInc n)`. -/
theorem anK_eq_adeK (n : ℕ) : anK n = adeK (anInc n) := by
  apply (isUnit_two_sub_anInc n).mul_left_cancel
  rw [two_sub_anInc_mul_anK, two_sub_mul_adeK (anInc n) (isUnit_two_sub_anInc n)]

/-- `anKhat0 n` equals the ADE saturated UV matrix `adeKhat0 (anInc n)`. -/
theorem anKhat0_eq_adeKhat0 (n : ℕ) : anKhat0 n = adeKhat0 (anInc n) := by
  apply (isUnit_two_sub_anInc n).mul_left_cancel
  rw [two_sub_anInc_mul_anKhat0, two_sub_mul_adeKhat0 (anInc n) (isUnit_two_sub_anInc n)]

/-- Half-integrality of `anKhatMin n`: `2 * anKhatMin n i j` is a natural number. -/
theorem two_mul_anKhatMin_nat (n : ℕ) (i j : Fin n) :
    ∃ m : ℕ, 2 * anKhatMin n i j = (m : ℝ) := by
  refine ⟨min ((min (i : ℕ) (j : ℕ)) + 1) (n - max (i : ℕ) (j : ℕ)), ?_⟩
  rw [anKhatMin_apply]; ring

private lemma anKhatMin_recurrence (n j i : ℤ) :
    let h : ℤ → ℤ := fun k ↦ min (min k j + 1) (n - max k j)
    2 * h i - h (i - 1) - h (i + 1) =
      (if i = j then 1 else 0) + (if i + j + 1 = n then 1 else 0) := by
  intro h; dsimp [h]; omega

/-- Action of `2 • 1 - anInc n` on `anKhatMin n` gives `(δ_{ij} + δ_{i, n-1-j}) / 2`. -/
theorem two_sub_anInc_mul_anKhatMin (n : ℕ) (i j : Fin n) :
    ((2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) * anKhatMin n) i j =
      ((if i = j then (1 : ℝ) else 0) + (if (i : ℕ) + (j : ℕ) + 1 = n then 1 else 0)) / 2 := by
  rw [two_sub_anInc_mul_apply]
  let h : ℤ → ℤ := fun k ↦ min (min k (j : ℤ) + 1) ((n : ℤ) - max k j)
  have hh_entry : ∀ k : Fin n, anKhatMin n k j = (h k : ℝ) / 2 := by
    intro k; rw [anKhatMin_apply]; dsimp [h]
    have hle : max (k : ℕ) (j : ℕ) ≤ n := by omega
    congr 1; zify [hle]
  have hprev : (if hi0 : 0 < (i : ℕ) then anKhatMin n ⟨(i : ℕ) - 1, by omega⟩ j else 0) =
      (h ((i : ℤ) - 1) : ℝ) / 2 := by
    split_ifs with hi0
    · rw [hh_entry, show ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℤ) = (i : ℤ) - 1 by dsimp; omega]
    · have hhj : h (-1) = 0 := by dsimp [h]; omega
      rw [show (i : ℤ) = 0 by omega, show (0 : ℤ) - 1 = -1 by rfl, hhj]; simp
  have hnext : (if hi1 : (i : ℕ) + 1 < n then anKhatMin n ⟨(i : ℕ) + 1, hi1⟩ j else 0) =
      (h ((i : ℤ) + 1) : ℝ) / 2 := by
    split_ifs with hi1
    · rw [hh_entry, show ((⟨(i : ℕ) + 1, hi1⟩ : Fin n) : ℤ) = (i : ℤ) + 1 by dsimp]
    · have hhn : h n = 0 := by dsimp [h]; omega
      rw [show (i : ℤ) + 1 = n by omega, hhn]; simp
  have hij1 : (i : ℤ) = (j : ℤ) ↔ i = j :=
    ⟨fun h1 ↦ by ext; omega, fun h1 ↦ by subst h1; rfl⟩
  have hij2 : (i : ℤ) + (j : ℤ) + 1 = (n : ℤ) ↔ (i : ℕ) + (j : ℕ) + 1 = n := by omega
  have hrec : 2 * (h i : ℝ) - (h ((i : ℤ) - 1) : ℝ) - (h ((i : ℤ) + 1) : ℝ) =
      (if i = j then (1 : ℝ) else 0) + (if (i : ℕ) + (j : ℕ) + 1 = n then 1 else 0) := by
    have h0 : (2 * h i - h ((i : ℤ) - 1) - h ((i : ℤ) + 1) : ℤ) =
        (if i = j then 1 else 0) + (if (i : ℕ) + (j : ℕ) + 1 = n then 1 else 0) := by
      simpa only [hij1, hij2] using anKhatMin_recurrence n j i
    exact_mod_cast h0
  rw [hh_entry i, hprev, hnext]
  calc
    2 * ((h i : ℝ) / 2) - (h ((i : ℤ) - 1) : ℝ) / 2 - (h ((i : ℤ) + 1) : ℝ) / 2
      = (2 * (h i : ℝ) - (h ((i : ℤ) - 1) : ℝ) - (h ((i : ℤ) + 1) : ℝ)) / 2 := by ring
    _ = ((if i = j then (1 : ℝ) else 0) +
          (if (i : ℕ) + (j : ℕ) + 1 = n then 1 else 0)) / 2 := by rw [hrec]

/-! ### Trigonometric Cross-Ratio, Ptolemy Relation, and Five-Term Cocycle -/

/-- Trigonometric cross-ratio
`cr θ a b c d = sin((b - a) * θ) * sin((d - c) * θ) / (sin((c - a) * θ) * sin((d - b) * θ))`.
-/
def cr (θ a b c d : ℝ) : ℝ :=
  Real.sin ((b - a) * θ) * Real.sin ((d - c) * θ) /
    (Real.sin ((c - a) * θ) * Real.sin ((d - b) * θ))

theorem cr_def :
    cr = fun θ a b c d ↦
      Real.sin ((b - a) * θ) * Real.sin ((d - c) * θ) /
        (Real.sin ((c - a) * θ) * Real.sin ((d - b) * θ)) :=
  (rfl)

@[simp]
theorem cr_apply (θ a b c d : ℝ) :
    cr θ a b c d =
      Real.sin ((b - a) * θ) * Real.sin ((d - c) * θ) /
        (Real.sin ((c - a) * θ) * Real.sin ((d - b) * θ)) :=
  (rfl)

/-- Trigonometric Ptolemy identity for four points on a circle of spacing `θ`. -/
theorem ptolemy_sin (θ a b c d : ℝ) :
    Real.sin ((c - a) * θ) * Real.sin ((d - b) * θ) =
      Real.sin ((b - a) * θ) * Real.sin ((d - c) * θ) +
        Real.sin ((d - a) * θ) * Real.sin ((c - b) * θ) := by
  let u : ℝ := (b - a) * θ
  let v : ℝ := (c - b) * θ
  let w : ℝ := (d - c) * θ
  have hca : (c - a) * θ = u + v := by dsimp [u, v]; ring
  have hdb : (d - b) * θ = v + w := by dsimp [v, w]; ring
  have hda : (d - a) * θ = (u + v) + w := by dsimp [u, v, w]; ring
  rw [hca, hdb, hda]
  change Real.sin (u + v) * Real.sin (v + w) =
    Real.sin u * Real.sin w + Real.sin ((u + v) + w) * Real.sin v
  rw [Real.sin_add u v, Real.sin_add v w, Real.sin_add (u + v) w, Real.sin_add u v,
    Real.cos_add u v]
  have hsq : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  linear_combination (Real.sin u * Real.sin w) * hsq

private lemma cr_shift (θ a b c d s : ℝ) :
    cr θ (a + s) (b + s) (c + s) (d + s) = cr θ a b c d := by
  simp only [cr_apply, add_sub_add_right_eq_sub]

private lemma sin_diff_pos {θ x y : ℝ} (hθ : 0 < θ) (hxy : x < y)
    (hpi : (y - x) * θ < Real.pi) : 0 < Real.sin ((y - x) * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr hxy) hθ) hpi

private lemma one_sub_cr {θ a b c d : ℝ}
    (hden : Real.sin ((c - a) * θ) * Real.sin ((d - b) * θ) ≠ 0) :
    1 - cr θ a b c d =
      Real.sin ((d - a) * θ) * Real.sin ((c - b) * θ) /
        (Real.sin ((c - a) * θ) * Real.sin ((d - b) * θ)) := by
  rw [cr_apply, one_sub_div hden, ptolemy_sin θ a b c d]
  ring

/-- For ordered points `a < b < c < d` with `(d - a) * θ < π`, `cr θ a b c d ∈ Set.Ioo 0 1`. -/
theorem cr_mem_Ioo {θ a b c d : ℝ} (hθ : 0 < θ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpi : (d - a) * θ < Real.pi) : cr θ a b c d ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsba := sin_diff_pos hθ hab (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)
  have hsdc := sin_diff_pos hθ hcd (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)
  have hsca := sin_diff_pos hθ (hab.trans hbc) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)
  have hsdb := sin_diff_pos hθ (hbc.trans hcd) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)
  have hsda := sin_diff_pos hθ ((hab.trans hbc).trans hcd) hpi
  have hscb := sin_diff_pos hθ hbc (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)
  have hpos : 0 < cr θ a b c d := div_pos (mul_pos hsba hsdc) (mul_pos hsca hsdb)
  have hsub : 0 < 1 - cr θ a b c d := by
    rw [one_sub_cr (mul_pos hsca hsdb).ne']
    exact div_pos (mul_pos hsda hscb) (mul_pos hsca hsdb)
  exact ⟨hpos, by linarith⟩

/-- Five-term Abel cocycle for trigonometric cross-ratios on `t0 < t1 < t2 < t3 < t4`. -/
theorem rogersDilogarithm_cr_cocycle {θ t0 t1 t2 t3 t4 : ℝ} (hθ : 0 < θ)
    (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (hpi : (t4 - t0) * θ < Real.pi) :
    Real.rogersDilogarithm (cr θ t0 t1 t2 t4) +
        Real.rogersDilogarithm (cr θ t0 t2 t3 t4) =
      Real.rogersDilogarithm (cr θ t0 t1 t3 t4) +
        Real.rogersDilogarithm (cr θ t0 t1 t2 t3) +
        Real.rogersDilogarithm (cr θ t1 t2 t3 t4) := by
  have hx := cr_mem_Ioo hθ h01 h12 (h23.trans h34) hpi
  have hy := cr_mem_Ioo hθ (h01.trans h12) h23 h34 hpi
  have habel := Real.rogersDilogarithm_abel hx.1 hx.2 hy.1 hy.2
  have s02 := (sin_diff_pos hθ (h01.trans h12) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)).ne'
  have s03 := (sin_diff_pos hθ ((h01.trans h12).trans h23) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)).ne'
  have s13 := (sin_diff_pos hθ (h12.trans h23) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)).ne'
  have s14 := (sin_diff_pos hθ ((h12.trans h23).trans h34) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)).ne'
  have s24 := (sin_diff_pos hθ (h23.trans h34) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) hθ.le) hpi)).ne'
  have s04 := (sin_diff_pos hθ (((h01.trans h12).trans h23).trans h34) hpi).ne'
  have hxy : cr θ t0 t1 t2 t4 * cr θ t0 t2 t3 t4 = cr θ t0 t1 t3 t4 := by
    simp only [cr_apply]
    rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero s02 s14) (mul_ne_zero s03 s24))
        (mul_ne_zero s03 s14)]
    ring
  have h1xy : 1 - cr θ t0 t1 t2 t4 * cr θ t0 t2 t3 t4 =
      Real.sin ((t4 - t0) * θ) * Real.sin ((t3 - t1) * θ) /
        (Real.sin ((t3 - t0) * θ) * Real.sin ((t4 - t1) * θ)) := by
    rw [hxy, one_sub_cr (mul_ne_zero s03 s14)]
  have h1y : 1 - cr θ t0 t2 t3 t4 =
      Real.sin ((t4 - t0) * θ) * Real.sin ((t3 - t2) * θ) /
        (Real.sin ((t3 - t0) * θ) * Real.sin ((t4 - t2) * θ)) :=
    one_sub_cr (mul_ne_zero s03 s24)
  have h1x : 1 - cr θ t0 t1 t2 t4 =
      Real.sin ((t4 - t0) * θ) * Real.sin ((t2 - t1) * θ) /
        (Real.sin ((t2 - t0) * θ) * Real.sin ((t4 - t1) * θ)) :=
    one_sub_cr (mul_ne_zero s02 s14)
  have hden : 1 - cr θ t0 t1 t2 t4 * cr θ t0 t2 t3 t4 ≠ 0 := by
    rw [h1xy]
    exact div_ne_zero (mul_ne_zero s04 s13) (mul_ne_zero s03 s14)
  have hxv : cr θ t0 t1 t2 t4 * (1 - cr θ t0 t2 t3 t4) /
      (1 - cr θ t0 t1 t2 t4 * cr θ t0 t2 t3 t4) = cr θ t0 t1 t2 t3 := by
    rw [div_eq_iff hden, h1y, h1xy]
    simp only [cr_apply]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero s02 s14) (mul_ne_zero s03 s24))
        (mul_ne_zero (mul_ne_zero s02 s13) (mul_ne_zero s03 s14))]
    ring
  have hyv : cr θ t0 t2 t3 t4 * (1 - cr θ t0 t1 t2 t4) /
      (1 - cr θ t0 t1 t2 t4 * cr θ t0 t2 t3 t4) = cr θ t1 t2 t3 t4 := by
    rw [div_eq_iff hden, h1x, h1xy]
    simp only [cr_apply]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero s03 s24) (mul_ne_zero s02 s14))
        (mul_ne_zero (mul_ne_zero s13 s24) (mul_ne_zero s03 s14))]
    ring
  rw [hxv, hyv, hxy] at habel
  exact habel

/-! ### Conformal $k = 1$ ($N = n + 3$) Solution and Exact Central Charge -/

/-- Closed-form $A_n$ conformal ($k = 1$) IR plateau solution `anXIR n a` for `n ≥ 1`. -/
def anXIR (n : ℕ) (a : Fin n) : ℝ :=
  Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 3))) *
      Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 3))) /
    (Real.sin (Real.pi / ((n : ℝ) + 3))) ^ 2

theorem anXIR_def (n : ℕ) :
    anXIR n = fun (a : Fin n) ↦
      Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 3))) *
          Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 3))) /
        (Real.sin (Real.pi / ((n : ℝ) + 3))) ^ 2 :=
  (rfl)

@[simp]
theorem anXIR_apply (n : ℕ) (a : Fin n) :
    anXIR n a =
      Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 3))) *
          Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 3))) /
        (Real.sin (Real.pi / ((n : ℝ) + 3))) ^ 2 :=
  (rfl)

private lemma anXIR_pos {n : ℕ} (a : Fin n) : 0 < anXIR n a := by
  have hN : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hθ : 0 < Real.pi / ((n : ℝ) + 3) := div_pos Real.pi_pos hN
  have hs0 : 0 < Real.sin (Real.pi / ((n : ℝ) + 3)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ (div_lt_self Real.pi_pos (by linarith))
  have hs1 : 0 < Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 3))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hθ) ?_
    have ha : ((a : ℕ) : ℝ) + 1 < (n : ℝ) + 3 := by exact_mod_cast show (a : ℕ) + 1 < n + 3 by omega
    rw [← mul_div_assoc, div_lt_iff₀ hN, mul_comm _ Real.pi]
    exact mul_lt_mul_of_pos_left ha Real.pi_pos
  have hs3 : 0 < Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 3))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hθ) ?_
    have ha : ((a : ℕ) : ℝ) + 3 < (n : ℝ) + 3 := by exact_mod_cast show (a : ℕ) + 3 < n + 3 by omega
    rw [← mul_div_assoc, div_lt_iff₀ hN, mul_comm _ Real.pi]
    exact mul_lt_mul_of_pos_left ha Real.pi_pos
  rw [anXIR_apply]
  exact div_pos (mul_pos hs1 hs3) (sq_pos_of_pos hs0)

private lemma one_add_anXIR {n : ℕ} (a : Fin n) :
    1 + anXIR n a =
      (Real.sin (((a : ℕ) + 2 : ℝ) * (Real.pi / ((n : ℝ) + 3))) /
        Real.sin (Real.pi / ((n : ℝ) + 3))) ^ 2 := by
  have hN : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hs0 : Real.sin (Real.pi / ((n : ℝ) + 3)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN)
      (div_lt_self Real.pi_pos (by linarith))).ne'
  have hpt := ptolemy_sin (Real.pi / ((n : ℝ) + 3)) 0 1 ((a : ℕ) + 2 : ℝ) ((a : ℕ) + 3 : ℝ)
  have h1 : (((a : ℕ) : ℝ) + 2 - 0) * (Real.pi / ((n : ℝ) + 3)) =
      (((a : ℕ) : ℝ) + 2) * (Real.pi / ((n : ℝ) + 3)) := by ring
  have h2 : (((a : ℕ) : ℝ) + 3 - 1) * (Real.pi / ((n : ℝ) + 3)) =
      (((a : ℕ) : ℝ) + 2) * (Real.pi / ((n : ℝ) + 3)) := by ring
  have h3 : ((1 : ℝ) - 0) * (Real.pi / ((n : ℝ) + 3)) = Real.pi / ((n : ℝ) + 3) := by ring
  have h4 : (((a : ℕ) : ℝ) + 3 - ((a : ℕ) + 2)) * (Real.pi / ((n : ℝ) + 3)) =
      Real.pi / ((n : ℝ) + 3) := by ring
  have h5 : (((a : ℕ) : ℝ) + 3 - 0) * (Real.pi / ((n : ℝ) + 3)) =
      (((a : ℕ) : ℝ) + 3) * (Real.pi / ((n : ℝ) + 3)) := by ring
  have h6 : (((a : ℕ) : ℝ) + 2 - 1) * (Real.pi / ((n : ℝ) + 3)) =
      (((a : ℕ) : ℝ) + 1) * (Real.pi / ((n : ℝ) + 3)) := by ring
  rw [h1, h2, h3, h4, h5, h6] at hpt
  rw [anXIR_apply, div_pow, one_add_div (pow_ne_zero 2 hs0)]
  congr 1
  linarith [hpt]

private lemma inv_one_add_anXIR_eq_cr {n : ℕ} (a : Fin n) :
    (1 + anXIR n a)⁻¹ =
      cr (Real.pi / ((n : ℝ) + 3)) 0 1 ((a : ℕ) + 2 : ℝ) ((a : ℕ) + 3 : ℝ) := by
  rw [one_add_anXIR, cr_apply]
  have h1 : ((1 : ℝ) - 0) * (Real.pi / ((n : ℝ) + 3)) = Real.pi / ((n : ℝ) + 3) := by ring
  have h2 : (((a : ℕ) : ℝ) + 3 - ((a : ℕ) + 2)) * (Real.pi / ((n : ℝ) + 3)) =
      Real.pi / ((n : ℝ) + 3) := by ring
  have h3 : (((a : ℕ) : ℝ) + 2 - 0) * (Real.pi / ((n : ℝ) + 3)) =
      (((a : ℕ) : ℝ) + 2) * (Real.pi / ((n : ℝ) + 3)) := by ring
  have h4 : (((a : ℕ) : ℝ) + 3 - 1) * (Real.pi / ((n : ℝ) + 3)) =
      (((a : ℕ) : ℝ) + 2) * (Real.pi / ((n : ℝ) + 3)) := by ring
  rw [h1, h2, h3, h4, div_pow, inv_div, sq, sq]

private lemma anXIR_sq_eq_prod {n : ℕ} (a : Fin n) :
    (anXIR n a) ^ 2 =
      (if h0 : 0 < (a : ℕ) then 1 + anXIR n ⟨(a : ℕ) - 1, by omega⟩ else 1) *
        (if h1 : (a : ℕ) + 1 < n then 1 + anXIR n ⟨(a : ℕ) + 1, h1⟩ else 1) := by
  have hN : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hθ : 0 < Real.pi / ((n : ℝ) + 3) := div_pos Real.pi_pos hN
  have hs0 : Real.sin (Real.pi / ((n : ℝ) + 3)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ (div_lt_self Real.pi_pos (by linarith))).ne'
  have ha_left : (if h0 : 0 < (a : ℕ) then 1 + anXIR n ⟨(a : ℕ) - 1, by omega⟩ else 1) =
      (Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 3))) /
        Real.sin (Real.pi / ((n : ℝ) + 3))) ^ 2 := by
    split_ifs with h0
    · rw [one_add_anXIR]
      congr 2
      have hcast : (((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 2 = ((a : ℕ) : ℝ) + 1 := by
        change (((a : ℕ) - 1 : ℕ) : ℝ) + 2 = ((a : ℕ) : ℝ) + 1
        have h1 : 1 ≤ (a : ℕ) := h0
        have h2 : ((a : ℕ) - 1 : ℕ) + 2 = (a : ℕ) + 1 := by omega
        exact_mod_cast h2
      rw [hcast]
    · have ha0 : (a : ℕ) = 0 := by omega
      rw [ha0, Nat.cast_zero, zero_add, one_mul, div_self hs0, one_pow]
  have ha_right : (if h1 : (a : ℕ) + 1 < n then 1 + anXIR n ⟨(a : ℕ) + 1, h1⟩ else 1) =
      (Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 3))) /
        Real.sin (Real.pi / ((n : ℝ) + 3))) ^ 2 := by
    split_ifs with h1
    · rw [one_add_anXIR]
      congr 2
      have hcast : (((⟨(a : ℕ) + 1, h1⟩ : Fin n) : ℕ) : ℝ) + 2 = ((a : ℕ) : ℝ) + 3 := by
        dsimp; push_cast; ring
      rw [hcast]
    · have han : (a : ℕ) + 1 = n := by omega
      have hsub : ((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 3)) =
          Real.pi - Real.pi / ((n : ℝ) + 3) := by
        have han' : ((a : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast han
        field_simp [hN.ne']
        linarith
      rw [hsub, Real.sin_pi_sub, div_self hs0, one_pow]
  rw [ha_left, ha_right, anXIR_apply]
  ring

private lemma sum_anInc_mul {n : ℕ} (a : Fin n) (f : Fin n → ℝ) :
    ∑ b : Fin n, anInc n a b * f b =
      (if h0 : 0 < (a : ℕ) then f ⟨(a : ℕ) - 1, by omega⟩ else 0) +
        (if h1 : (a : ℕ) + 1 < n then f ⟨(a : ℕ) + 1, h1⟩ else 0) := by
  have h1 : ∀ b : Fin n, anInc n a b * f b =
      (if (b : ℕ) + 1 = (a : ℕ) then f b else 0) +
        (if (a : ℕ) + 1 = (b : ℕ) then f b else 0) := by
    intro b
    rw [anInc_apply]
    by_cases hlt : (b : ℕ) + 1 = (a : ℕ)
    · have hnot : ¬ ((a : ℕ) + 1 = (b : ℕ)) := by omega
      simp [hlt, hnot]
    · by_cases hgt : (a : ℕ) + 1 = (b : ℕ) <;> simp [hlt, hgt]
  simp_rw [h1, Finset.sum_add_distrib, sum_ite_pred, sum_ite_succ]

/-- `anXIR n` solves the $A_n$ IR TBA plateaux equation `IsPlateauxIR (anK n)` for every `n`. -/
theorem isPlateauxIR_anXIR (n : ℕ) : IsPlateauxIR (anK n) (anXIR n) := by
  rw [← isPlateauxUV_zero_iff_isPlateauxIR, anK_eq_adeK n]
  have hzero : (0 : Matrix (Fin n) (Fin n) ℝ) = ((0 : ℝ) / 2) • adeKhat0 (anInc n) := by simp
  rw [hzero, isPlateauxUV_ade_iff (anInc n) (isUnit_two_sub_anInc n) 0 (anXIR n)]
  refine ⟨fun a ↦ anXIR_pos a, fun a ↦ ?_⟩
  have hpos_l : 0 < ∏ b : Fin n,
      anXIR n b ^ (anInc n a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2) :=
    Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (anXIR_pos b) _
  have hpos_r : 0 < ∏ b : Fin n,
      (1 + (anXIR n b)⁻¹) ^ (0 * (1 : Matrix (Fin n) (Fin n) ℝ) a b - anInc n a b) :=
    Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (by positivity [anXIR_pos b]) _
  refine Real.log_injOn_pos hpos_l hpos_r ?_
  rw [Real.log_prod fun b _ ↦ (Real.rpow_pos_of_pos (anXIR_pos b) _).ne',
    Real.log_prod fun b _ ↦ (Real.rpow_pos_of_pos (by positivity [anXIR_pos b]) _).ne']
  have hlhs :
      ∑ b : Fin n, Real.log (anXIR n b ^ (anInc n a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2)) =
        (∑ b : Fin n, anInc n a b * Real.log (anXIR n b)) - 2 * Real.log (anXIR n a) := by
    have hterm : ∀ b : Fin n,
        Real.log (anXIR n b ^ (anInc n a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b * 2)) =
          anInc n a b * Real.log (anXIR n b) -
            (if a = b then 2 * Real.log (anXIR n b) else 0) := by
      intro b
      rw [Real.log_rpow (anXIR_pos b), Matrix.one_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hrhs :
      ∑ b : Fin n, Real.log
          ((1 + (anXIR n b)⁻¹) ^ (0 * (1 : Matrix (Fin n) (Fin n) ℝ) a b - anInc n a b)) =
        ∑ b : Fin n, anInc n a b * (Real.log (anXIR n b) - Real.log (1 + anXIR n b)) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hlog_inv : Real.log (1 + (anXIR n b)⁻¹) =
        Real.log (1 + anXIR n b) - Real.log (anXIR n b) := by
      rw [show (1 + (anXIR n b)⁻¹) = (1 + anXIR n b) / anXIR n b by
        rw [add_div, div_self (anXIR_pos b).ne', one_div, add_comm],
        Real.log_div (by positivity [anXIR_pos b]) (anXIR_pos b).ne']
    rw [Real.log_rpow (by positivity [anXIR_pos b]), zero_mul, zero_sub, hlog_inv]
    ring
  rw [hlhs, hrhs, sum_anInc_mul a (fun b ↦ Real.log (anXIR n b) - Real.log (1 + anXIR n b)),
    sum_anInc_mul a (fun b ↦ Real.log (anXIR n b))]
  have hlog_sq := congr_arg Real.log (anXIR_sq_eq_prod a)
  have hneL :
      (if h0 : 0 < (a : ℕ) then 1 + anXIR n ⟨(a : ℕ) - 1, by omega⟩ else 1) ≠ 0 := by
    split_ifs with h0
    · exact (add_pos one_pos (anXIR_pos ⟨(a : ℕ) - 1, by omega⟩)).ne'
    · exact one_ne_zero
  have hneR :
      (if h1 : (a : ℕ) + 1 < n then 1 + anXIR n ⟨(a : ℕ) + 1, h1⟩ else 1) ≠ 0 := by
    split_ifs with h1
    · exact (add_pos one_pos (anXIR_pos ⟨(a : ℕ) + 1, h1⟩)).ne'
    · exact one_ne_zero
  rw [Real.log_pow, Real.log_mul hneL hneR] at hlog_sq
  have hL : (if h0 : 0 < (a : ℕ) then Real.log (1 + anXIR n ⟨(a : ℕ) - 1, by omega⟩) else 0) =
      Real.log (if h0 : 0 < (a : ℕ) then 1 + anXIR n ⟨(a : ℕ) - 1, by omega⟩ else 1) := by
    split_ifs <;> simp
  have hR : (if h1 : (a : ℕ) + 1 < n then Real.log (1 + anXIR n ⟨(a : ℕ) + 1, h1⟩) else 0) =
      Real.log (if h1 : (a : ℕ) + 1 < n then 1 + anXIR n ⟨(a : ℕ) + 1, h1⟩ else 1) := by
    split_ifs <;> simp
  push_cast at hlog_sq
  split_ifs with h0 h1 <;> simp_all; linarith

private lemma sum_Icc_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  induction b with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hab with rfl | rfl <;> simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    · have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
      ring

private lemma cr_zero_one_symm {N : ℕ} (hN : 0 < N) (r : ℕ) :
    cr (Real.pi / (N : ℝ)) 0 1 ((N - r : ℕ) : ℝ) (((N - r : ℕ) + 1 : ℕ) : ℝ) =
      if r ≤ N then cr (Real.pi / (N : ℝ)) 0 1 (r : ℝ) ((r + 1 : ℕ) : ℝ)
      else cr (Real.pi / (N : ℝ)) 0 1 ((N - r : ℕ) : ℝ) (((N - r : ℕ) + 1 : ℕ) : ℝ) := by
  split_ifs with hr
  · have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hcast1 : ((N - r : ℕ) : ℝ) = (N : ℝ) - r := by rw [Nat.cast_sub hr]
    have hcast2 : (((N - r : ℕ) + 1 : ℕ) : ℝ) = (N : ℝ) - r + 1 := by push_cast [hr]; ring
    simp only [cr_apply, hcast1, hcast2, sub_zero, add_sub_cancel_left]
    have harg : ((N : ℝ) - r) * (Real.pi / (N : ℝ)) = Real.pi - (r : ℝ) * (Real.pi / (N : ℝ)) := by
      field_simp [hN0]
    have harg2 : ((N : ℝ) - r + 1 - 1) * (Real.pi / (N : ℝ)) =
        Real.pi - (r : ℝ) * (Real.pi / (N : ℝ)) := by
      field_simp [hN0]
      ring
    have harg3 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
    have harg4 : ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1 := by push_cast; ring
    rw [harg, harg2, harg3, harg4, Real.sin_pi_sub]
  · rfl

private lemma cr_conformal_refl {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m + 2 ≤ N) :
    1 - cr (Real.pi / (N : ℝ)) 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ) =
      cr (Real.pi / (N : ℝ)) 0 1 ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hθ : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hN
  have h1N : 1 ≤ N := by omega
  have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub h1N]; norm_num
  have hs1 : Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ))) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hθ) ?_).ne'
    have hmN1 : ((m + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast show m + 1 < N by omega
    rw [← mul_div_assoc, div_lt_iff₀ hN, mul_comm _ Real.pi]
    exact mul_lt_mul_of_pos_left hmN1 Real.pi_pos
  have hs2 : Real.sin ((((N - 1 : ℕ) : ℝ) - m) * (Real.pi / (N : ℝ))) ≠ 0 := by
    rw [hcastN]
    have harg : ((N : ℝ) - 1 - m) * (Real.pi / (N : ℝ)) =
        Real.pi - ((m + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) := by
      push_cast; field_simp [hN.ne']; ring
    rw [harg, Real.sin_pi_sub]
    exact hs1
  rw [one_sub_cr (by simp only [sub_zero]; exact mul_ne_zero hs1 hs2)]
  rw [hcastN]
  have ha1 : ((N : ℝ) - 1 - 0) * (Real.pi / (N : ℝ)) = Real.pi - Real.pi / (N : ℝ) := by
    field_simp [hN.ne']; ring
  have ha2 : (((m + 1 : ℕ) : ℝ) - m) * (Real.pi / (N : ℝ)) = Real.pi / (N : ℝ) := by
    push_cast; ring
  have ha3 : (((m + 1 : ℕ) : ℝ) - 0) * (Real.pi / (N : ℝ)) =
      (((m + 1 : ℕ) : ℝ)) * (Real.pi / (N : ℝ)) := by ring
  have ha4 : ((N : ℝ) - 1 - m) * (Real.pi / (N : ℝ)) =
      Real.pi - ((m + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) := by
    push_cast; field_simp [hN.ne']; ring
  rw [ha1, ha2, ha3, ha4, Real.sin_pi_sub, Real.sin_pi_sub]
  simp only [cr_apply, sub_zero, one_mul]
  have hb1 : (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * (Real.pi / (N : ℝ)) =
      Real.pi / (N : ℝ) := by push_cast; ring
  have hb2 : (((m + 2 : ℕ) : ℝ) - 1) * (Real.pi / (N : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (Real.pi / (N : ℝ)) := by push_cast; ring
  rw [hb1, hb2]

private lemma sum_Icc_cr_conformal {N : ℕ} (hN : 4 ≤ N) :
    ∑ j ∈ Finset.Icc 2 (N - 2),
        Real.rogersDilogarithm (cr (Real.pi / (N : ℝ)) 0 1 (j : ℝ) ((j + 1 : ℕ) : ℝ)) =
      (2 * ((N : ℝ) - 3) / (N : ℝ)) * (Real.pi ^ 2 / 6) := by
  let θ : ℝ := Real.pi / (N : ℝ)
  let f : ℕ → ℝ := fun j ↦ Real.rogersDilogarithm (cr θ 0 1 (j : ℝ) ((j + 1 : ℕ) : ℝ))
  let S1 : ℝ := ∑ j ∈ Finset.Icc 2 (N - 2), f j
  let T : ℕ → ℝ := fun m ↦
    ∑ j ∈ Finset.Icc (m + 1) (N - 2),
      Real.rogersDilogarithm (cr θ 0 (m : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ))
  have hθ : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hT1 : T 1 = S1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f]
  have hTN2 : T (N - 2) = 0 := by
    dsimp [T]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hT_step : ∀ m ∈ Finset.Icc 1 (N - 3),
      T m - T (m + 1) =
        Real.pi ^ 2 / 6 - f (m + 1) - ∑ r ∈ Finset.Icc 2 (N - 2 - m), f r := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_split : T m =
        Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Icc (m + 2) (N - 2),
            Real.rogersDilogarithm (cr θ 0 (m : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ)) := by
      dsimp [T]
      have hIcc : Finset.Icc (m + 1) (N - 2) = insert (m + 1) (Finset.Icc (m + 2) (N - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc (m + 2) (N - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) by
        push_cast; ring]
    have hcocycle : ∀ j ∈ Finset.Icc (m + 2) (N - 2),
        Real.rogersDilogarithm (cr θ 0 (m : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ)) -
            Real.rogersDilogarithm (cr θ 0 ((m + 1 : ℕ) : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ)) =
          (Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((j + 1 : ℕ) : ℝ)) -
              Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) (j : ℝ))) -
            f (j - m) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hpi : (((j + 1 : ℕ) : ℝ) - 0) * θ < Real.pi := by
        have hjN : ((j + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast show j + 1 < N by omega
        rw [sub_zero, ← mul_div_assoc, div_lt_iff₀ hNpos, mul_comm _ Real.pi]
        exact mul_lt_mul_of_pos_left hjN Real.pi_pos
      have h0m : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      have hm1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast show m < m + 1 by omega
      have hmj : ((m + 1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast show m + 1 < j by omega
      have hj1 : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast show j < j + 1 by omega
      have hc := rogersDilogarithm_cr_cocycle hθ h0m hm1 hmj hj1 hpi
      have hsh : cr θ (m : ℝ) ((m + 1 : ℕ) : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ) =
          cr θ 0 1 ((j - m : ℕ) : ℝ) (((j - m : ℕ) + 1 : ℕ) : ℝ) := by
        have hm_le : m ≤ j := by omega
        have h1 : cr θ 0 1 ((j - m : ℕ) : ℝ) (((j - m : ℕ) + 1 : ℕ) : ℝ) =
            cr θ (0 + m) (1 + m) (((j - m : ℕ) : ℝ) + m) ((((j - m : ℕ) + 1 : ℕ) : ℝ) + m) :=
          (cr_shift θ _ _ _ _ m).symm
        rw [h1]
        congr 1 <;> push_cast [hm_le] <;> ring
      rw [hsh] at hc
      dsimp only [f]
      linarith
    have htel :
        ∑ j ∈ Finset.Icc (m + 2) (N - 2),
            (Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((j + 1 : ℕ) : ℝ)) -
              Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) (j : ℝ))) =
          Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ)) -
            Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) := by
      have hneg := sum_Icc_telescope
        (fun j ↦ -Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) (j : ℝ)))
        (m + 2) (N - 2) (by omega)
      have heq :
          ∑ j ∈ Finset.Icc (m + 2) (N - 2),
              (Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((j + 1 : ℕ) : ℝ)) -
                Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) (j : ℝ))) =
            ∑ j ∈ Finset.Icc (m + 2) (N - 2),
              (-Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) (j : ℝ)) -
                -Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((j + 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, hneg, show N - 2 + 1 = N - 1 by omega]
      ring
    have hrefl :
        Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ)) =
          Real.pi ^ 2 / 6 - f (m + 1) := by
      have hmem : cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        have h0m : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
        have hm1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast show m < m + 1 by omega
        have hmN : ((m + 1 : ℕ) : ℝ) < ((N - 1 : ℕ) : ℝ) := by
          exact_mod_cast show m + 1 < N - 1 by omega
        have hN1 : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast show N - 1 < N by omega
        refine cr_mem_Ioo hθ h0m hm1 hmN ?_
        rw [sub_zero, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)),
          mul_comm _ Real.pi]
        exact mul_lt_mul_of_pos_left hN1 Real.pi_pos
      have hadd := Real.rogersDilogarithm_add_one_sub hmem.1.le hmem.2.le
      rw [cr_conformal_refl hm.1 (by omega)] at hadd
      dsimp only [f]
      rw [show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) by push_cast; ring]
      linarith
    have hreindex : ∑ j ∈ Finset.Icc (m + 2) (N - 2), f (j - m) =
        ∑ r ∈ Finset.Icc 2 (N - 2 - m), f r := by
      refine Finset.sum_bij (fun j _ ↦ j - m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hdiff : T m - T (m + 1) =
        Real.rogersDilogarithm (cr θ 0 (m : ℝ) ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Icc (m + 2) (N - 2),
            (Real.rogersDilogarithm (cr θ 0 (m : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ)) -
              Real.rogersDilogarithm (cr θ 0 ((m + 1 : ℕ) : ℝ) (j : ℝ) ((j + 1 : ℕ) : ℝ))) := by
      rw [hm_split]
      dsimp [T]
      rw [Finset.sum_sub_distrib, show m + 1 + 1 = m + 2 by omega]
      ring
    rw [hdiff, Finset.sum_congr rfl hcocycle, Finset.sum_sub_distrib, htel, hrefl, hreindex]
    ring
  have hsum_lhs : ∑ m ∈ Finset.Icc 1 (N - 3), (T m - T (m + 1)) = S1 := by
    rw [sum_Icc_telescope T 1 (N - 3) (by omega), show N - 3 + 1 = N - 2 by omega, hT1, hTN2,
      sub_zero]
  have hsum_rhs1 : ∑ _m ∈ Finset.Icc 1 (N - 3), (Real.pi ^ 2 / 6) =
      ((N : ℝ) - 3) * (Real.pi ^ 2 / 6) := by
    rw [Finset.sum_const, Nat.card_Icc, show N - 3 + 1 - 1 = N - 3 by omega, nsmul_eq_mul]
    congr 1
    exact_mod_cast Nat.cast_sub (by omega : 3 ≤ N)
  have hsum_rhs2 : ∑ m ∈ Finset.Icc 1 (N - 3), f (m + 1) = S1 := by
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro a _ b _ hab; omega
    · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega⟩
  have hdouble :
      2 * (∑ m ∈ Finset.Icc 1 (N - 3), ∑ r ∈ Finset.Icc 2 (N - 2 - m), f r) =
        ((N : ℝ) - 4) * S1 := by
    have hswap :
        ∑ m ∈ Finset.Icc 1 (N - 3), ∑ r ∈ Finset.Icc 2 (N - 2 - m), f r =
          ∑ r ∈ Finset.Icc 2 (N - 2), ((N - 2 - r : ℕ) : ℝ) * f r := by
      have h1 : ∀ m ∈ Finset.Icc 1 (N - 3),
          ∑ r ∈ Finset.Icc 2 (N - 2 - m), f r =
            ∑ r ∈ Finset.Icc 2 (N - 2), if m ≤ N - 2 - r then f r else 0 := by
        intro m hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : (Finset.Icc 1 (N - 3)).filter (fun m ↦ m ≤ N - 2 - r) =
          Finset.Icc 1 (N - 2 - r) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc, show N - 2 - r + 1 - 1 = N - 2 - r by omega]
    have hsymm_f : ∀ r ∈ Finset.Icc 2 (N - 2), f (N - r) = f r := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      dsimp only [f]
      have h0 : cr θ 0 1 ((N - r : ℕ) : ℝ) (((N - r : ℕ) + 1 : ℕ) : ℝ) =
          cr θ 0 1 (r : ℝ) ((r + 1 : ℕ) : ℝ) := by
        have hc := cr_zero_one_symm (by omega : 0 < N) r
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))] at hc
        exact hc
      rw [h0]
    have hrev :
        ∑ r ∈ Finset.Icc 2 (N - 2), ((N - 2 - r : ℕ) : ℝ) * f r =
          ∑ r ∈ Finset.Icc 2 (N - 2), ((r - 2 : ℕ) : ℝ) * f r := by
      refine Finset.sum_bij (fun r _ ↦ N - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨N - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [hsymm_f r (Finset.mem_Icc.mpr hr), show (N - r) - 2 = N - 2 - r by omega]
    rw [hswap]
    have hadd :
        2 * ∑ r ∈ Finset.Icc 2 (N - 2), ((N - 2 - r : ℕ) : ℝ) * f r =
          ∑ r ∈ Finset.Icc 2 (N - 2), (((N - 2 - r : ℕ) : ℝ) + ((r - 2 : ℕ) : ℝ)) * f r := by
      conv_lhs => rw [two_mul]
      nth_rw 2 [hrev]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hadd]
    have hcoeff : ∀ r ∈ Finset.Icc 2 (N - 2),
        (((N - 2 - r : ℕ) : ℝ) + ((r - 2 : ℕ) : ℝ)) * f r = ((N : ℝ) - 4) * f r := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hcast : ((N - 2 - r : ℕ) : ℝ) + ((r - 2 : ℕ) : ℝ) = (N : ℝ) - 4 := by
        have hnat : (N - 2 - r) + (r - 2) + 4 = N := by omega
        have hr' : ((N - 2 - r : ℕ) : ℝ) + ((r - 2 : ℕ) : ℝ) + 4 = (N : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hcast]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum]
  have hcomb := Finset.sum_congr rfl hT_step
  conv_rhs at hcomb => simp only [Finset.sum_sub_distrib]
  rw [hsum_lhs, hsum_rhs1, hsum_rhs2] at hcomb
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hS1 : (N : ℝ) * S1 = 2 * ((N : ℝ) - 3) * (Real.pi ^ 2 / 6) := by linarith
  have hS1' : S1 = 2 * ((N : ℝ) - 3) * (Real.pi ^ 2 / 6) / (N : ℝ) :=
    (eq_div_iff hN0).mpr (by linarith)
  change S1 = (2 * ((N : ℝ) - 3) / (N : ℝ)) * (Real.pi ^ 2 / 6)
  rw [hS1']; ring

/-- Exact Rogers dilogarithm sum for the $A_n$ conformal ($k = 1$) IR solution for all `n ≥ 1`. -/
theorem sum_rogersDilogarithm_an_conformal {n : ℕ} (hn : 1 ≤ n) :
    ∑ a : Fin n, Real.rogersDilogarithm ((1 + anXIR n a)⁻¹) =
      (2 * (n : ℝ) / ((n : ℝ) + 3)) * (Real.pi ^ 2 / 6) := by
  have hsum : ∑ a : Fin n, Real.rogersDilogarithm ((1 + anXIR n a)⁻¹) =
      ∑ j ∈ Finset.Icc 2 (n + 1), Real.rogersDilogarithm
        (cr (Real.pi / ((n + 3 : ℕ) : ℝ)) 0 1 (j : ℝ) ((j + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun a _ ↦ (a : ℕ) + 2) ?_ ?_ ?_ ?_
    · intro a _; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; ext; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨⟨j - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro a _
      rw [inv_one_add_anXIR_eq_cr]
      push_cast
      ring_nf
  rw [hsum, show n + 1 = (n + 3) - 2 by omega, sum_Icc_cr_conformal (by omega)]
  push_cast
  ring_nf

/-- $A_n$ conformal ($k = 1$) IR central charge `c_IR = 2n / (n + 3) = c([su(n+1)]_1)`. -/
theorem cIR_anXIR {n : ℕ} (hn : 1 ≤ n) :
    cIR (anXIR n) = 2 * (n : ℝ) / ((n : ℝ) + 3) ∧
      cIR (anXIR n) = gkoCosetCentralCharge (.A n) 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : cIR (anXIR n) = 2 * (n : ℝ) / ((n : ℝ) + 3) := by
    rw [cIR_apply, cIRFromY_apply, sum_rogersDilogarithm_an_conformal hn]
    field_simp [hpi]
  exact ⟨hc, hc.trans (gkoCosetCentralCharge_A_one hn).symm⟩

/-! ### Minimal $k = 2$ ($N = n + 4$) Solution and Exact Central Charge -/

/-- Closed-form $A_n$ minimal ($k = 2$) UV plateau solution `anXMin n a` for `n ≥ 1`
(RG flow from `[su(n+1)]_1` to `[su(n+1)]_2`). -/
def anXMin (n : ℕ) (a : Fin n) : ℝ :=
  Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
      Real.sin (((n : ℝ) - (a : ℕ)) * (Real.pi / ((n : ℝ) + 4))) /
    (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4))))

theorem anXMin_def (n : ℕ) :
    anXMin n = fun (a : Fin n) ↦
      Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
          Real.sin (((n : ℝ) - (a : ℕ)) * (Real.pi / ((n : ℝ) + 4))) /
        (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4)))) :=
  (rfl)

@[simp]
theorem anXMin_apply (n : ℕ) (a : Fin n) :
    anXMin n a =
      Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
          Real.sin (((n : ℝ) - (a : ℕ)) * (Real.pi / ((n : ℝ) + 4))) /
        (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4)))) :=
  (rfl)

/-- Palindromic reflection symmetry `anXMin n ⟨n - 1 - a, _⟩ = anXMin n a`. -/
theorem anXMin_symm (n : ℕ) (a : Fin n) :
    anXMin n ⟨n - 1 - (a : ℕ), by omega⟩ = anXMin n a := by
  rw [anXMin_apply, anXMin_apply]
  have ha : (a : ℕ) < n := a.isLt
  have h1 : (((⟨n - 1 - (a : ℕ), by omega⟩ : Fin n) : ℕ) : ℝ) + 1 = (n : ℝ) - (a : ℕ) := by
    change ((n - 1 - (a : ℕ) : ℕ) : ℝ) + 1 = (n : ℝ) - (a : ℕ)
    have hnat : (n - 1 - (a : ℕ)) + 1 + (a : ℕ) = n := by omega
    have hr : ((n - 1 - (a : ℕ) : ℕ) : ℝ) + 1 + (a : ℕ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  have h2 : (n : ℝ) - ((⟨n - 1 - (a : ℕ), by omega⟩ : Fin n) : ℕ) = ((a : ℕ) : ℝ) + 1 := by
    change (n : ℝ) - ((n - 1 - (a : ℕ) : ℕ) : ℝ) = ((a : ℕ) : ℝ) + 1
    have hnat : (n - 1 - (a : ℕ)) + 1 + (a : ℕ) = n := by omega
    have hr : ((n - 1 - (a : ℕ) : ℕ) : ℝ) + 1 + (a : ℕ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  rw [h1, h2, mul_comm (Real.sin (((n : ℝ) - (a : ℕ)) * (Real.pi / ((n : ℝ) + 4))))]

private lemma anXMin_eq_shift (n : ℕ) (a : Fin n) :
    anXMin n a =
      Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
          Real.sin (((a : ℕ) + 4 : ℝ) * (Real.pi / ((n : ℝ) + 4))) /
        (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4)))) := by
  have hN : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hsub : ((n : ℝ) - (a : ℕ)) * (Real.pi / ((n : ℝ) + 4)) =
      Real.pi - ((a : ℕ) + 4 : ℝ) * (Real.pi / ((n : ℝ) + 4)) := by
    field_simp [hN.ne']
    ring
  rw [anXMin_apply, hsub, Real.sin_pi_sub]

private lemma anXMin_pos {n : ℕ} (a : Fin n) : 0 < anXMin n a := by
  have hN : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hθ : 0 < Real.pi / ((n : ℝ) + 4) := div_pos Real.pi_pos hN
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hθ (div_lt_self Real.pi_pos (by linarith))
  have hs2 : 0 < Real.sin (2 * (Real.pi / ((n : ℝ) + 4))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos two_pos hθ) ?_
    rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hsa1 : 0 < Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 4))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hθ) ?_
    have ha : ((a : ℕ) : ℝ) + 1 < (n : ℝ) + 4 := by
      exact_mod_cast show (a : ℕ) + 1 < n + 4 by omega
    rw [← mul_div_assoc, div_lt_iff₀ hN, mul_comm _ Real.pi]
    exact mul_lt_mul_of_pos_left ha Real.pi_pos
  have hsan : 0 < Real.sin (((n : ℝ) - (a : ℕ)) * (Real.pi / ((n : ℝ) + 4))) := by
    have ha : (a : ℕ) < n := a.isLt
    have hpos : (0 : ℝ) < (n : ℝ) - (a : ℕ) := by
      have : ((a : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast ha
      linarith
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hpos hθ) ?_
    have hlt : (n : ℝ) - (a : ℕ) < (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) (a : ℕ)]
    rw [← mul_div_assoc, div_lt_iff₀ hN, mul_comm _ Real.pi]
    exact mul_lt_mul_of_pos_left hlt Real.pi_pos
  rw [anXMin_apply]
  exact div_pos (mul_pos hsa1 hsan) (mul_pos hs1 hs2)

private lemma one_add_anXMin {n : ℕ} (a : Fin n) :
    1 + anXMin n a =
      Real.sin (((a : ℕ) + 2 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
          Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 4))) /
        (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4)))) := by
  have hN : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hθ : 0 < Real.pi / ((n : ℝ) + 4) := div_pos Real.pi_pos hN
  have hs1 : Real.sin (Real.pi / ((n : ℝ) + 4)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ (div_lt_self Real.pi_pos (by linarith))).ne'
  have hs2 : Real.sin (2 * (Real.pi / ((n : ℝ) + 4))) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos two_pos hθ) ?_).ne'
    rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have hpt := ptolemy_sin (Real.pi / ((n : ℝ) + 4)) 0 1 ((a : ℕ) + 2 : ℝ) ((a : ℕ) + 4 : ℝ)
  have h1 : (((a : ℕ) : ℝ) + 2 - 0) * (Real.pi / ((n : ℝ) + 4)) =
      (((a : ℕ) : ℝ) + 2) * (Real.pi / ((n : ℝ) + 4)) := by ring
  have h2 : (((a : ℕ) : ℝ) + 4 - 1) * (Real.pi / ((n : ℝ) + 4)) =
      (((a : ℕ) : ℝ) + 3) * (Real.pi / ((n : ℝ) + 4)) := by ring
  have h3 : ((1 : ℝ) - 0) * (Real.pi / ((n : ℝ) + 4)) = Real.pi / ((n : ℝ) + 4) := by ring
  have h4 : (((a : ℕ) : ℝ) + 4 - ((a : ℕ) + 2)) * (Real.pi / ((n : ℝ) + 4)) =
      2 * (Real.pi / ((n : ℝ) + 4)) := by ring
  have h5 : (((a : ℕ) : ℝ) + 4 - 0) * (Real.pi / ((n : ℝ) + 4)) =
      (((a : ℕ) : ℝ) + 4) * (Real.pi / ((n : ℝ) + 4)) := by ring
  have h6 : (((a : ℕ) : ℝ) + 2 - 1) * (Real.pi / ((n : ℝ) + 4)) =
      (((a : ℕ) : ℝ) + 1) * (Real.pi / ((n : ℝ) + 4)) := by ring
  rw [h1, h2, h3, h4, h5, h6] at hpt
  rw [anXMin_eq_shift, one_add_div (mul_ne_zero hs1 hs2)]
  congr 1
  linarith [hpt]

private lemma inv_one_add_anXMin_eq_cr {n : ℕ} (a : Fin n) :
    (1 + anXMin n a)⁻¹ =
      cr (Real.pi / ((n : ℝ) + 4)) 0 1 ((a : ℕ) + 2 : ℝ) ((a : ℕ) + 4 : ℝ) := by
  rw [one_add_anXMin, cr_apply]
  have h1 : ((1 : ℝ) - 0) * (Real.pi / ((n : ℝ) + 4)) = Real.pi / ((n : ℝ) + 4) := by ring
  have h2 : (((a : ℕ) : ℝ) + 4 - ((a : ℕ) + 2)) * (Real.pi / ((n : ℝ) + 4)) =
      2 * (Real.pi / ((n : ℝ) + 4)) := by ring
  have h3 : (((a : ℕ) : ℝ) + 2 - 0) * (Real.pi / ((n : ℝ) + 4)) =
      (((a : ℕ) : ℝ) + 2) * (Real.pi / ((n : ℝ) + 4)) := by ring
  have h4 : (((a : ℕ) : ℝ) + 4 - 1) * (Real.pi / ((n : ℝ) + 4)) =
      (((a : ℕ) : ℝ) + 3) * (Real.pi / ((n : ℝ) + 4)) := by ring
  rw [h1, h2, h3, h4, inv_div]

private lemma anXMin_mul_one_add_eq_prod {n : ℕ} (a : Fin n) :
    anXMin n a * (1 + anXMin n a) =
      (if h0 : 0 < (a : ℕ) then 1 + anXMin n ⟨(a : ℕ) - 1, by omega⟩ else 1) *
        (if h1 : (a : ℕ) + 1 < n then 1 + anXMin n ⟨(a : ℕ) + 1, h1⟩ else 1) := by
  have hN : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hθ : 0 < Real.pi / ((n : ℝ) + 4) := div_pos Real.pi_pos hN
  have hs1 : Real.sin (Real.pi / ((n : ℝ) + 4)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ (div_lt_self Real.pi_pos (by linarith))).ne'
  have hs2 : Real.sin (2 * (Real.pi / ((n : ℝ) + 4))) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos two_pos hθ) ?_).ne'
    rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
  have ha_left : (if h0 : 0 < (a : ℕ) then 1 + anXMin n ⟨(a : ℕ) - 1, by omega⟩ else 1) =
      Real.sin (((a : ℕ) + 1 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
          Real.sin (((a : ℕ) + 2 : ℝ) * (Real.pi / ((n : ℝ) + 4))) /
        (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4)))) := by
    split_ifs with h0
    · rw [one_add_anXMin]
      have hc1 : (((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 2 = ((a : ℕ) : ℝ) + 1 := by
        change (((a : ℕ) - 1 : ℕ) : ℝ) + 2 = ((a : ℕ) : ℝ) + 1
        have hnat : (a : ℕ) - 1 + 2 = (a : ℕ) + 1 := by omega
        exact_mod_cast hnat
      have hc2 : (((⟨(a : ℕ) - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 3 = ((a : ℕ) : ℝ) + 2 := by
        change (((a : ℕ) - 1 : ℕ) : ℝ) + 3 = ((a : ℕ) : ℝ) + 2
        have hnat : (a : ℕ) - 1 + 3 = (a : ℕ) + 2 := by omega
        exact_mod_cast hnat
      rw [hc1, hc2]
    · have ha0 : (a : ℕ) = 0 := by omega
      rw [ha0, Nat.cast_zero, zero_add, one_mul, zero_add, div_self (mul_ne_zero hs1 hs2)]
  have ha_right : (if h1 : (a : ℕ) + 1 < n then 1 + anXMin n ⟨(a : ℕ) + 1, h1⟩ else 1) =
      Real.sin (((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 4))) *
          Real.sin (((a : ℕ) + 4 : ℝ) * (Real.pi / ((n : ℝ) + 4))) /
        (Real.sin (Real.pi / ((n : ℝ) + 4)) * Real.sin (2 * (Real.pi / ((n : ℝ) + 4)))) := by
    split_ifs with h1
    · rw [one_add_anXMin]
      have hc1 : (((⟨(a : ℕ) + 1, h1⟩ : Fin n) : ℕ) : ℝ) + 2 = ((a : ℕ) : ℝ) + 3 := by
        dsimp; push_cast; ring
      have hc2 : (((⟨(a : ℕ) + 1, h1⟩ : Fin n) : ℕ) : ℝ) + 3 = ((a : ℕ) : ℝ) + 4 := by
        dsimp; push_cast; ring
      rw [hc1, hc2]
    · have han : (a : ℕ) + 1 = n := by omega
      have han' : ((a : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast han
      have hsub1 : ((a : ℕ) + 3 : ℝ) * (Real.pi / ((n : ℝ) + 4)) =
          Real.pi - 2 * (Real.pi / ((n : ℝ) + 4)) := by
        field_simp [hN.ne']; linarith
      have hsub2 : ((a : ℕ) + 4 : ℝ) * (Real.pi / ((n : ℝ) + 4)) =
          Real.pi - Real.pi / ((n : ℝ) + 4) := by
        field_simp [hN.ne']; linarith
      rw [hsub1, hsub2, Real.sin_pi_sub, Real.sin_pi_sub, mul_comm (Real.sin (2 * _)),
        div_self (mul_ne_zero hs1 hs2)]
  rw [ha_left, ha_right, one_add_anXMin, anXMin_eq_shift]
  ring

/-- `anXMin n` solves the minimal $A_n$ UV TBA plateaux equation
`IsPlateauxUV (anK n) (anKhatMin n)`. -/
theorem isPlateauxUV_anXMin (n : ℕ) : IsPlateauxUV (anK n) (anKhatMin n) (anXMin n) := by
  rw [isPlateauxUV_iff]
  refine ⟨fun a ↦ anXMin_pos a, ?_⟩
  let A : Matrix (Fin n) (Fin n) ℝ := 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n
  let M : Matrix (Fin n) (Fin n) ℝ := anK n + anKhatMin n
  have hinv := isUnit_two_sub_anInc n
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hinv
  let v : Fin n → ℝ := fun b ↦ -Real.log (anXMin n b)
  let w : Fin n → ℝ := fun b ↦ Real.log (1 + (anXMin n b)⁻¹)
  have hw_symm : ∀ j : Fin n, w ⟨n - 1 - (j : ℕ), by omega⟩ = w j := by
    intro j
    dsimp [w]
    rw [anXMin_symm]
  have hAM_mulVec : (A * M).mulVec w = w - (anInc n).mulVec w := by
    ext i
    have hK_mul : A * anK n = -anInc n := two_sub_anInc_mul_anK n
    have hM_mul : (A * M) = -anInc n + A * anKhatMin n := by
      dsimp [M]
      rw [Matrix.mul_add, hK_mul]
    rw [hM_mul, Matrix.add_mulVec, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Pi.sub_apply]
    have hmin_mul : (A * anKhatMin n).mulVec w i = w i := by
      dsimp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin n, (A * anKhatMin n) i j * w j =
          ((if i = j then w j else 0) + (if (i : ℕ) + (j : ℕ) + 1 = n then w j else 0)) / 2 := by
        intro j
        rw [two_sub_anInc_mul_anKhatMin]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      have hs1 : (∑ j : Fin n, if i = j then w j else 0) = w i := by simp
      have hs2 : (∑ j : Fin n, if (i : ℕ) + (j : ℕ) + 1 = n then w j else 0) = w i := by
        refine (Finset.sum_eq_single (⟨n - 1 - (i : ℕ), by omega⟩ : Fin n) ?_
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
        · intro j _ hj
          have hne : (i : ℕ) + (j : ℕ) + 1 ≠ n := by
            intro heq
            apply hj
            ext
            dsimp
            omega
          simp [hne]
        · have heq : (i : ℕ) + (⟨n - 1 - (i : ℕ), by omega⟩ : Fin n).val + 1 = n := by
            change (i : ℕ) + (n - 1 - (i : ℕ)) + 1 = n
            omega
          simp only [heq, ite_true]
          exact hw_symm i
      rw [hs1, hs2]
      ring
    rw [hmin_mul]
    ring
  have hAv : A.mulVec v = (A * M).mulVec w := by
    rw [hAM_mulVec]
    ext a
    have hA_row : A.mulVec v a =
        2 * v a - (∑ b : Fin n, anInc n a b * v b) := by
      dsimp only [Matrix.mulVec, dotProduct, A]
      have h1 : ∀ b : Fin n, (2 • (1 : Matrix (Fin n) (Fin n) ℝ) - anInc n) a b * v b =
          (if a = b then 2 * v b else 0) - anInc n a b * v b := by
        intro b
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hinc_row : (anInc n).mulVec w a = ∑ b : Fin n, anInc n a b * w b := rfl
    rw [Pi.sub_apply, hA_row, hinc_row, sum_anInc_mul a v, sum_anInc_mul a w]
    have hw_eq : ∀ b : Fin n, w b = Real.log (1 + anXMin n b) - Real.log (anXMin n b) := by
      intro b
      dsimp [w]
      rw [show (1 + (anXMin n b)⁻¹) = (1 + anXMin n b) / anXMin n b by
        rw [add_div, div_self (anXMin_pos b).ne', one_div, add_comm],
        Real.log_div (by positivity [anXMin_pos b]) (anXMin_pos b).ne']
    have hlog_eq := congr_arg Real.log (anXMin_mul_one_add_eq_prod a)
    have hneL :
        (if h0 : 0 < (a : ℕ) then 1 + anXMin n ⟨(a : ℕ) - 1, by omega⟩ else 1) ≠ 0 := by
      split_ifs with h0
      · exact (add_pos one_pos (anXMin_pos ⟨(a : ℕ) - 1, by omega⟩)).ne'
      · exact one_ne_zero
    have hneR :
        (if h1 : (a : ℕ) + 1 < n then 1 + anXMin n ⟨(a : ℕ) + 1, h1⟩ else 1) ≠ 0 := by
      split_ifs with h1
      · exact (add_pos one_pos (anXMin_pos ⟨(a : ℕ) + 1, h1⟩)).ne'
      · exact one_ne_zero
    rw [Real.log_mul (anXMin_pos a).ne' (by positivity [anXMin_pos a]),
      Real.log_mul hneL hneR] at hlog_eq
    have hL : (if h0 : 0 < (a : ℕ) then Real.log (1 + anXMin n ⟨(a : ℕ) - 1, by omega⟩) else 0) =
        Real.log (if h0 : 0 < (a : ℕ) then 1 + anXMin n ⟨(a : ℕ) - 1, by omega⟩ else 1) := by
      split_ifs <;> simp
    have hR : (if h1 : (a : ℕ) + 1 < n then Real.log (1 + anXMin n ⟨(a : ℕ) + 1, h1⟩) else 0) =
        Real.log (if h1 : (a : ℕ) + 1 < n then 1 + anXMin n ⟨(a : ℕ) + 1, h1⟩ else 1) := by
      split_ifs <;> simp
    dsimp [v]
    simp only [hw_eq]
    split_ifs with h0 h1 <;> simp_all <;> linarith
  have hv : v = M.mulVec w := by
    have h1 : A⁻¹.mulVec (A.mulVec v) = A⁻¹.mulVec (A.mulVec (M.mulVec w)) := by
      rw [hAv, ← Matrix.mulVec_mulVec]
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
  intro a
  have ha : v a = M.mulVec w a := congr_fun hv a
  have hpos_l : 0 < (anXMin n a)⁻¹ := inv_pos.mpr (anXMin_pos a)
  have hpos_r : 0 < ∏ b : Fin n, (1 + (anXMin n b)⁻¹) ^ (anK n a b + anKhatMin n a b) :=
    Finset.prod_pos fun b _ ↦ Real.rpow_pos_of_pos (by positivity [anXMin_pos b]) _
  refine Real.log_injOn_pos hpos_l hpos_r ?_
  rw [Real.log_inv, Real.log_prod fun b _ ↦
    (Real.rpow_pos_of_pos (by positivity [anXMin_pos b]) _).ne']
  dsimp only [v, Matrix.mulVec, dotProduct, M, w] at ha
  rw [ha]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Real.log_rpow (by positivity [anXMin_pos b]), Matrix.add_apply, mul_comm]

/-- Exact Rogers dilogarithm sum for the $A_n$ minimal ($k = 2$) UV solution for all `n ≥ 1`. -/
theorem sum_rogersDilogarithm_an_minimal {n : ℕ} (hn : 1 ≤ n) :
    ∑ a : Fin n, Real.rogersDilogarithm ((1 + anXMin n a)⁻¹) =
      (3 * (n : ℝ) / ((n : ℝ) + 4)) * (Real.pi ^ 2 / 6) := by
  let N : ℕ := n + 4
  let θ : ℝ := Real.pi / (N : ℝ)
  let f1 : ℕ → ℝ := fun j ↦ Real.rogersDilogarithm (cr θ 0 1 (j : ℝ) ((j + 1 : ℕ) : ℝ))
  let f2 : ℕ → ℝ := fun j ↦ Real.rogersDilogarithm (cr θ 0 1 (j : ℝ) ((j + 2 : ℕ) : ℝ))
  let g : ℕ → ℝ :=
    fun j ↦ Real.rogersDilogarithm (cr θ 0 (j : ℝ) ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ))
  have hθ : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hsum : ∑ a : Fin n, Real.rogersDilogarithm ((1 + anXMin n a)⁻¹) =
      ∑ j ∈ Finset.Icc 2 (N - 3), f2 j := by
    refine Finset.sum_bij (fun a _ ↦ (a : ℕ) + 2) ?_ ?_ ?_ ?_
    · intro a _; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; ext; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨⟨j - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro a _
      rw [inv_one_add_anXMin_eq_cr]
      dsimp only [f2, θ, N]
      push_cast
      ring_nf
  have hcocycle : ∀ j ∈ Finset.Icc 2 (N - 3),
      f2 j = f1 j + f1 (j + 1) + (g (j - 1) - g j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hpi : (((j + 2 : ℕ) : ℝ) - 0) * θ < Real.pi := by
      have hjN : ((j + 2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast show j + 2 < N by omega
      rw [sub_zero, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)),
        mul_comm _ Real.pi]
      exact mul_lt_mul_of_pos_left hjN Real.pi_pos
    have h1j : (1 : ℝ) < (j : ℝ) := by exact_mod_cast show 1 < j by omega
    have hj1 : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast show j < j + 1 by omega
    have hj2 : ((j + 1 : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast show j + 1 < j + 2 by omega
    have hc := rogersDilogarithm_cr_cocycle hθ zero_lt_one h1j hj1 hj2 hpi
    have hcr1 : cr θ 1 (j : ℝ) ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ) =
        cr θ 0 ((j - 1 : ℕ) : ℝ) (((j - 1 : ℕ) + 1 : ℕ) : ℝ) (((j - 1 : ℕ) + 2 : ℕ) : ℝ) := by
      have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast show j = (j - 1) + 1 by omega
      have h2 : ((j + 1 : ℕ) : ℝ) = (((j - 1 : ℕ) + 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast show j + 1 = ((j - 1) + 1) + 1 by omega
      have h3 : ((j + 2 : ℕ) : ℝ) = (((j - 1 : ℕ) + 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast show j + 2 = ((j - 1) + 2) + 1 by omega
      rw [show (1 : ℝ) = 0 + 1 by ring, h1, h2, h3, cr_shift]
    rw [hcr1] at hc
    dsimp only [f1, f2, g]
    rw [show j + 1 + 1 = j + 2 by omega]
    linarith
  have hf1_sum : ∑ j ∈ Finset.Icc 2 (N - 2), f1 j =
      (2 * ((N : ℝ) - 3) / (N : ℝ)) * (Real.pi ^ 2 / 6) :=
    sum_Icc_cr_conformal (by omega : 4 ≤ N)
  have hf1_symm : f1 (N - 2) = f1 2 := by
    have hc := cr_zero_one_symm (by omega : 0 < N) 2
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))] at hc
    dsimp only [f1]
    exact congrArg Real.rogersDilogarithm hc
  have hsum1 : ∑ j ∈ Finset.Icc 2 (N - 3), f1 j =
      ∑ j ∈ Finset.Icc 2 (N - 2), f1 j - f1 (N - 2) := by
    have hIcc : Finset.Icc 2 (N - 2) = insert (N - 2) (Finset.Icc 2 (N - 3)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N - 2 ∉ Finset.Icc 2 (N - 3) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    ring
  have hsum2 : ∑ j ∈ Finset.Icc 2 (N - 3), f1 (j + 1) =
      ∑ j ∈ Finset.Icc 2 (N - 2), f1 j - f1 2 := by
    have hshift : ∑ j ∈ Finset.Icc 2 (N - 3), f1 (j + 1) =
        ∑ r ∈ Finset.Icc 3 (N - 2), f1 r := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hIcc : Finset.Icc 2 (N - 2) = insert 2 (Finset.Icc 3 (N - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 2 ∉ Finset.Icc 3 (N - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hshift, hIcc, Finset.sum_insert hnot]
    ring
  have hg_tel : ∑ j ∈ Finset.Icc 2 (N - 3), (g (j - 1) - g j) = g 1 - g (N - 3) := by
    have hshift : ∑ j ∈ Finset.Icc 2 (N - 3), (g (j - 1) - g j) =
        ∑ k ∈ Finset.Icc 1 (N - 4), (g k - g (k + 1)) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [show j - 1 + 1 = j by omega]
    rw [hshift, sum_Icc_telescope g 1 (N - 4) (by omega), show N - 4 + 1 = N - 3 by omega]
  have hg1 : g 1 = f1 2 := by
    dsimp only [g, f1]
    norm_num
  have hgN3 : g (N - 3) = Real.pi ^ 2 / 6 - f1 2 := by
    have hmem : cr θ 0 ((N - 3 : ℕ) : ℝ) (((N - 3 : ℕ) + 1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ) ∈
        Set.Ioo (0 : ℝ) 1 := by
      have h0N : (0 : ℝ) < ((N - 3 : ℕ) : ℝ) := by exact_mod_cast show 0 < N - 3 by omega
      have hN31 : ((N - 3 : ℕ) : ℝ) < (((N - 3 : ℕ) + 1 : ℕ) : ℝ) := by
        exact_mod_cast show N - 3 < (N - 3) + 1 by omega
      have hN3N1 : (((N - 3 : ℕ) + 1 : ℕ) : ℝ) < ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast show (N - 3) + 1 < N - 1 by omega
      have hN1N : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast show N - 1 < N by omega
      refine cr_mem_Ioo hθ h0N hN31 hN3N1 ?_
      rw [sub_zero, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)),
        mul_comm _ Real.pi]
      exact mul_lt_mul_of_pos_left hN1N Real.pi_pos
    have hadd := Real.rogersDilogarithm_add_one_sub hmem.1.le hmem.2.le
    rw [cr_conformal_refl (by omega : 1 ≤ N - 3) (by omega : (N - 3) + 2 ≤ N)] at hadd
    have hg_eq : g (N - 3) =
        Real.rogersDilogarithm
          (cr θ 0 ((N - 3 : ℕ) : ℝ) (((N - 3 : ℕ) + 1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ)) := by
      dsimp only [g]
      rw [show (N - 3) + 2 = N - 1 by omega]
    have hf_eq : f1 (N - 2) =
        Real.rogersDilogarithm
          (cr θ 0 1 (((N - 3 : ℕ) + 1 : ℕ) : ℝ) (((N - 3 : ℕ) + 2 : ℕ) : ℝ)) := by
      dsimp only [f1]
      rw [show (N - 3) + 1 = N - 2 by omega, show (N - 3) + 2 = (N - 2) + 1 by omega]
    rw [← hg_eq, ← hf_eq, hf1_symm] at hadd
    linarith
  have hcomb : ∑ j ∈ Finset.Icc 2 (N - 3), f2 j =
      2 * (∑ j ∈ Finset.Icc 2 (N - 2), f1 j) - Real.pi ^ 2 / 6 := by
    rw [Finset.sum_congr rfl hcocycle, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum1, hsum2, hg_tel, hf1_symm, hg1, hgN3]
    ring
  rw [hsum, hcomb, hf1_sum]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hn4 : (N : ℝ) = (n : ℝ) + 4 := by dsimp [N]; push_cast; ring
  rw [hn4]
  have hden : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- $A_n$ minimal ($k = 2$) UV central charge
`c_UV = 2n(2n + 5) / ((n + 3)(n + 4)) = c([su(n+1)]_2)`. -/
theorem cUV_anXMin {n : ℕ} (hn : 1 ≤ n) :
    cUV (anXMin n) (anXIR n) =
        2 * (n : ℝ) * (2 * (n : ℝ) + 5) / (((n : ℝ) + 3) * ((n : ℝ) + 4)) ∧
      cUV (anXMin n) (anXIR n) = gkoCosetCentralCharge (.A n) 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have hc : cUV (anXMin n) (anXIR n) =
      2 * (n : ℝ) * (2 * (n : ℝ) + 5) / (((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    rw [cUV_apply, cUVFromY_apply, sum_rogersDilogarithm_an_minimal hn, (cIR_anXIR hn).1]
    field_simp [hpi, hn3, hn4]
    ring
  exact ⟨hc, hc.trans (gkoCosetCentralCharge_A_two hn).symm⟩

/-- Monotonicity (`c`-theorem check) along the $A_n$ minimal flow: `c_IR < c_UV` for all `n ≥ 1`.
-/
theorem cIR_anXIR_lt_cUV_anXMin {n : ℕ} (hn : 1 ≤ n) :
    cIR (anXIR n) < cUV (anXMin n) (anXIR n) := by
  rw [(cIR_anXIR hn).1, (cUV_anXMin hn).1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h3 : 0 < (n : ℝ) + 3 := by positivity
  have h4 : 0 < (n : ℝ) + 4 := by positivity
  have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  rw [div_lt_div_iff₀ h3 (mul_pos h3 h4)]
  nlinarith

end Papers.arxiv_2205_10905

end

end

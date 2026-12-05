module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_04462.Exponentiation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Trotterization in ZXW Calculus (Section 7.2.3)

This module formalizes Section 7.2.3 ("Trotterization") of Shaikh–Wang–Yeung (`arXiv:2212.04462`),
establishing:

- The ordered single-step product `orderedExpProd H s = ∏_k exp((-i s / 2) H_k)` and the
  `n`-step ZXW Trotterization diagram `trotterDiag α P t n` constructed by composing `n` copies
  of `commutingExpDiag α P (t / n)` (without assuming termwise commutation).
- A fully quantitative Lie–Trotter error bound in the `L∞` operator norm (`Matrix.Norms.Operator`):
  for any finite sum of Hamiltonians `H = ∑_k H_k`, setting `S = ∑_k ‖H_k‖`, for every `n ≥ 1`,
  `‖exp((-i t / 2) H) - (∏_k exp((-i t / (2 n)) H_k))^n‖ ≤ (S² exp(|t| S / 2) / 4) * (t² / n)`,
  confirming the paper's `O(t² / n)` approximation order and convergence as `n → ∞`.
- The paper's 5-step Trotterization example for `H = 3 ZY + 2 ZZ`.

## Main definitions

- `ZXWDiag.compPow`: `n`-fold sequential composition of an endomorphism ZXW diagram.
- `ZXWDiag.orderedExpProd`: ordered matrix product `∏_k exp((-i s / 2) H_k)`.
- `ZXWDiag.trotterDiag`: `n`-step ZXW Trotterization diagram for a real-weighted Pauli Hamiltonian.

## Main results

- `ZXWDiag.interp_commutingExpDiag_ordered`: exact ordered product semantics of `commutingExpDiag`
  even when the Pauli strings do not commute.
- `ZXWDiag.interp_trotterDiag`: exact semantics of `trotterDiag α P t n`.
- `ZXWDiag.norm_opug_sub_orderedExpProd_pow_le`: quantitative `O(t² / n)` Lie–Trotter bound for
  general Hamiltonians `H = ∑_k H_k`.
- `ZXWDiag.norm_trotterDiag_sub_opug_le`, `ZXWDiag.tendsto_trotterDiag`: quantitative `O(t² / n)`
  error bound and convergence for `trotterDiag α P t n`.
- `ZXWDiag.example_trotter_3ZY_2ZZ`: Section 7.2.3 example (`H = 3 ZY + 2 ZZ`, `n = 5` steps).
-/

public section

namespace Papers.arxiv_2212_04462

namespace ZXWDiag

/-! ### Ordered Exponential Products and Trotter Diagrams -/

/-- `n`-fold sequential composition `d ∘ d ∘ ⋯ ∘ d` of an `m`-qubit ZXW diagram. -/
noncomputable def compPow {m : ℕ} (d : ZXWDiag m m) : ℕ → ZXWDiag m m
  | 0 => idN m
  | n + 1 => d.comp (compPow d n)

/-- Exact semantics of `compPow d n`: equals `d.interp ^ n`. -/
theorem interp_compPow {m : ℕ} (d : ZXWDiag m m) (n : ℕ) :
    (compPow d n).interp = d.interp ^ n := by
  induction n with
  | zero => rw [compPow, interp_idN, pow_zero]
  | succ n ih => rw [compPow, interp_comp, ih, pow_succ']

/-- Ordered matrix product `∏_{i : Fin k} exp((-i s / 2) H i)` in index order `0, 1, …, k - 1`. -/
noncomputable def orderedExpProd {m : ℕ} : {k : ℕ} → (Fin k → QMatrix m m) → ℝ → QMatrix m m
  | 0, _, _ => (1 : QMatrix m m)
  | _ + 1, H, s => opug (H 0) s * orderedExpProd (fun i ↦ H i.succ) s

/-- Even when Pauli terms do not commute, `commutingExpDiag α P s` always evaluates to the
ordered product `orderedExpProd (fun i ↦ (α i : ℂ) • pauliStringMatrix (P i)) s`. -/
theorem interp_commutingExpDiag_ordered {k m : ℕ} (α : Fin k → ℝ) (P : Fin k → Fin m → PauliOp)
    (s : ℝ) :
    (commutingExpDiag α P s).interp =
      orderedExpProd (fun i ↦ (α i : ℂ) • pauliStringMatrix (P i)) s := by
  induction k with
  | zero => rw [commutingExpDiag_zero, orderedExpProd, interp_idN]
  | succ k ih =>
    rw [commutingExpDiag_succ, orderedExpProd, interp_comp, interp_pauliExpDiag,
      ih (fun i ↦ α i.succ) (fun i ↦ P i.succ), opug_real_smul]

/-- Section 7.2.3: `n`-step ZXW Trotterization diagram for `H = ∑_j α_j P_j` at time `t`, built as
`n` sequential repetitions of the single-step phase-gadget product
`commutingExpDiag α P (t / n)`. -/
noncomputable def trotterDiag {k m : ℕ} (α : Fin k → ℝ) (P : Fin k → Fin m → PauliOp) (t : ℝ)
    (n : ℕ) : ZXWDiag m m :=
  compPow (commutingExpDiag α P (t / (n : ℝ))) n

/-- Exact semantics of `trotterDiag α P t n`: equals `(∏_j exp((-i t / (2 n)) α_j P_j))^n`. -/
theorem interp_trotterDiag {k m : ℕ} (α : Fin k → ℝ) (P : Fin k → Fin m → PauliOp) (t : ℝ)
    (n : ℕ) :
    (trotterDiag α P t n).interp =
      (orderedExpProd (fun i ↦ (α i : ℂ) • pauliStringMatrix (P i)) (t / (n : ℝ))) ^ n := by
  rw [trotterDiag, interp_compPow, interp_commutingExpDiag_ordered]

/-! ### Quantitative Lie–Trotter `O(t² / n)` Error Bound -/

/-- Ordered product of exponentials `∏_i exp (B i)`. -/
private noncomputable def orderedMatExpProd {m : ℕ} :
    {k : ℕ} → (Fin k → QMatrix m m) → QMatrix m m
  | 0, _ => (1 : QMatrix m m)
  | _ + 1, B => NormedSpace.exp (B 0) * orderedMatExpProd (fun i ↦ B i.succ)

section NormBounds

open scoped Matrix.Norms.Operator

/-- Helper: `‖exp X‖ ≤ Real.exp ‖X‖` in the `L∞` matrix operator norm. -/
private theorem norm_exp_le_real_exp {m : ℕ} (X : QMatrix m m) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ :=
  TauCeti.norm_exp_le_exp_norm (le_of_eq norm_one) X

/-- Helper: `‖exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖` in the `L∞` matrix operator norm. -/
private theorem norm_exp_sub_one_sub_le {m : ℕ} (X : QMatrix m m) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  have hhas : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ • X ^ n)) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have hsum2 : ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℂ)⁻¹ • X ^ i) = 1 + X := by
    simp [Finset.sum_range_succ]
  rw [hsum2, sub_add_eq_sub_sub] at hshift
  have hreal : HasSum (fun n : ℕ ↦ ‖X‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖X‖) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.congr_fun fun n ↦ by simp only [smul_eq_mul, div_eq_inv_mul]
  have hreal_shift := (hasSum_nat_add_iff' 2).mpr hreal
  have hrsum2 : ∑ i ∈ Finset.range 2, ‖X‖ ^ i / (Nat.factorial i : ℝ) = 1 + ‖X‖ := by
    simp [Finset.sum_range_succ]
  rw [hrsum2, sub_add_eq_sub_sub] at hreal_shift
  have htendL : Filter.Tendsto
      (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, ((Nat.factorial (k + 2) : ℂ)⁻¹ • X ^ (k + 2))‖)
      Filter.atTop (nhds ‖NormedSpace.exp X - 1 - X‖) :=
    hshift.tendsto_sum_nat.norm
  have htendR : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖X‖ ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))
      Filter.atTop (nhds (Real.exp ‖X‖ - 1 - ‖X‖)) :=
    hreal_shift.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto htendL htendR (Filter.Eventually.of_forall fun N ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le X (k + 2)

/-- Helper: `Real.exp r - 1 - r ≤ (r ^ 2 / 2) * Real.exp r` for `0 ≤ r`. -/
private theorem real_exp_sub_one_sub_le {r : ℝ} (hr : 0 ≤ r) :
    Real.exp r - 1 - r ≤ r ^ 2 / 2 * Real.exp r := by
  have hreal : HasSum (fun n : ℕ ↦ r ^ n / (Nat.factorial n : ℝ)) (Real.exp r) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.congr_fun fun n ↦ by simp only [smul_eq_mul, div_eq_inv_mul]
  have hshift := (hasSum_nat_add_iff' 2).mpr hreal
  have hrsum2 : ∑ i ∈ Finset.range 2, r ^ i / (Nat.factorial i : ℝ) = 1 + r := by
    simp [Finset.sum_range_succ]
  rw [hrsum2, sub_add_eq_sub_sub] at hshift
  have hmul : HasSum (fun n : ℕ ↦ r ^ 2 / 2 * (r ^ n / (Nat.factorial n : ℝ)))
      (r ^ 2 / 2 * Real.exp r) := hreal.mul_left (r ^ 2 / 2)
  refine le_of_tendsto_of_tendsto hshift.tendsto_sum_nat hmul.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N ↦ Finset.sum_le_sum fun k _ ↦ ?_)
  have hfac_nat : 2 * Nat.factorial k ≤ Nat.factorial (k + 2) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc]
    have hge : 2 ≤ (k + 2) * (k + 1) := by nlinarith
    exact Nat.mul_le_mul_right _ hge
  have hfac_pos : (0 : ℝ) < (2 : ℝ) * (Nat.factorial k : ℝ) := by positivity
  have hfac : (2 : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    exact_mod_cast hfac_nat
  calc
    r ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
      ≤ r ^ (k + 2) / ((2 : ℝ) * (Nat.factorial k : ℝ)) := by
          exact div_le_div_of_nonneg_left (pow_nonneg hr _) hfac_pos hfac
    _ = r ^ 2 / 2 * (r ^ k / (Nat.factorial k : ℝ)) := by
          rw [pow_add]; ring

/-- Helper: `r ↦ Real.exp r - 1 - r` is monotone on `[0, ∞)`. -/
private theorem real_exp_sub_one_sub_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    Real.exp r - 1 - r ≤ Real.exp s - 1 - s := by
  have hdiff : (Real.exp s - 1 - s) - (Real.exp r - 1 - r) =
      Real.exp r * (Real.exp (s - r) - 1) - (s - r) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]; ring
  have hsr : 0 ≤ s - r := sub_nonneg.mpr hrs
  have h1 : 1 ≤ Real.exp r := Real.one_le_exp hr
  have h2 : s - r ≤ Real.exp (s - r) - 1 := by linarith [Real.add_one_le_exp (s - r)]
  have h3 : 0 ≤ Real.exp (s - r) - 1 := by linarith
  have h4 : s - r ≤ Real.exp r * (Real.exp (s - r) - 1) :=
    calc s - r ≤ 1 * (Real.exp (s - r) - 1) := by linarith
      _ ≤ Real.exp r * (Real.exp (s - r) - 1) := mul_le_mul_of_nonneg_right h1 h3
  linarith

/-- Norm bound for the ordered product of matrix exponentials. -/
private theorem norm_orderedMatExpProd_le {k m : ℕ} (B : Fin k → QMatrix m m) :
    ‖orderedMatExpProd B‖ ≤ Real.exp (∑ i : Fin k, ‖B i‖) := by
  induction k with
  | zero => simp [orderedMatExpProd]
  | succ k ih =>
    rw [orderedMatExpProd, Fin.sum_univ_succ, Real.exp_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_exp_le_real_exp (B 0)) (ih (fun i ↦ B i.succ))
        (norm_nonneg _) (Real.exp_pos _).le)

/-- Second-order remainder bound for the ordered product of exponentials:
`‖∏_i exp(B_i) - 1 - ∑_i B_i‖ ≤ Real.exp (∑_i ‖B_i‖) - 1 - ∑_i ‖B_i‖`. -/
private theorem norm_orderedMatExpProd_sub_one_sub_sum_le {k m : ℕ} (B : Fin k → QMatrix m m) :
    ‖orderedMatExpProd B - 1 - ∑ i : Fin k, B i‖ ≤
      Real.exp (∑ i : Fin k, ‖B i‖) - 1 - ∑ i : Fin k, ‖B i‖ := by
  induction k with
  | zero => simp [orderedMatExpProd]
  | succ k ih =>
    let X : QMatrix m m := B 0
    let Y : QMatrix m m := ∑ i : Fin k, B i.succ
    let E' : QMatrix m m := orderedMatExpProd (fun i ↦ B i.succ)
    let r : ℝ := ‖X‖
    let s : ℝ := ∑ i : Fin k, ‖B i.succ‖
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hdecomp : orderedMatExpProd B - 1 - ∑ i : Fin (k + 1), B i =
        (NormedSpace.exp X - 1 - X) * E' + (1 + X) * (E' - 1 - Y) + X * Y := by
      rw [orderedMatExpProd, Fin.sum_univ_succ]
      change NormedSpace.exp X * E' - 1 - (X + Y) = _
      noncomm_ring
    rw [hdecomp, Fin.sum_univ_succ]
    have h1 : ‖(NormedSpace.exp X - 1 - X) * E'‖ ≤ (Real.exp r - 1 - r) * Real.exp s :=
      (norm_mul_le _ _).trans (mul_le_mul (norm_exp_sub_one_sub_le X)
        (norm_orderedMatExpProd_le (fun i ↦ B i.succ)) (norm_nonneg _)
        (by linarith [Real.add_one_le_exp r]))
    have h1X : ‖(1 : QMatrix m m) + X‖ ≤ 1 + r := by
      calc ‖(1 : QMatrix m m) + X‖ ≤ ‖(1 : QMatrix m m)‖ + ‖X‖ := norm_add_le _ _
        _ = 1 + r := by rw [norm_one]
    have h2 : ‖(1 + X) * (E' - 1 - Y)‖ ≤ (1 + r) * (Real.exp s - 1 - s) :=
      (norm_mul_le _ _).trans (mul_le_mul h1X (ih (fun i ↦ B i.succ)) (norm_nonneg _)
        (by positivity))
    have hY : ‖Y‖ ≤ s := norm_sum_le _ _
    have h3 : ‖X * Y‖ ≤ r * s :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
    have htri : ‖(NormedSpace.exp X - 1 - X) * E' + (1 + X) * (E' - 1 - Y) + X * Y‖ ≤
        ‖(NormedSpace.exp X - 1 - X) * E'‖ + ‖(1 + X) * (E' - 1 - Y)‖ + ‖X * Y‖ := by
      have ht1 := norm_add_le ((NormedSpace.exp X - 1 - X) * E' + (1 + X) * (E' - 1 - Y)) (X * Y)
      have ht2 := norm_add_le ((NormedSpace.exp X - 1 - X) * E') ((1 + X) * (E' - 1 - Y))
      linarith
    have hid : (Real.exp r - 1 - r) * Real.exp s + (1 + r) * (Real.exp s - 1 - s) + r * s =
        Real.exp (r + s) - 1 - (r + s) := by
      rw [Real.exp_add]; ring
    linarith

/-- Telescoping bound: `‖A ^ n - C ^ n‖ ≤ n * K ^ (n - 1) * ‖A - C‖` whenever
`‖A‖ ≤ K` and `‖C‖ ≤ K`. -/
private theorem norm_pow_sub_pow_le {m : ℕ} {A C : QMatrix m m} {K : ℝ}
    (hK : 0 ≤ K) (hA : ‖A‖ ≤ K) (hC : ‖C‖ ≤ K) (n : ℕ) :
    ‖A ^ n - C ^ n‖ ≤ (n : ℝ) * K ^ (n - 1) * ‖A - C‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hdecomp : A ^ (n + 2) - C ^ (n + 2) =
          A * (A ^ (n + 1) - C ^ (n + 1)) + (A - C) * C ^ (n + 1) := by
        rw [pow_succ' A (n + 1), pow_succ' C (n + 1), mul_sub, sub_mul]
        abel
      rw [hdecomp]
      have h1 : ‖A * (A ^ (n + 1) - C ^ (n + 1))‖ ≤
          K * ((n + 1 : ℕ) * K ^ n * ‖A - C‖) := by
        refine (norm_mul_le _ _).trans (mul_le_mul hA ?_ (norm_nonneg _) hK)
        simpa using ih
      have h2 : ‖(A - C) * C ^ (n + 1)‖ ≤ ‖A - C‖ * K ^ (n + 1) := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_pow_le C (n + 1)).trans (pow_le_pow_left₀ (norm_nonneg _) hC _)
      have htri := norm_add_le (A * (A ^ (n + 1) - C ^ (n + 1))) ((A - C) * C ^ (n + 1))
      have hpow : K * ((n + 1 : ℕ) * K ^ n * ‖A - C‖) + ‖A - C‖ * K ^ (n + 1) =
          ((n + 2 : ℕ) : ℝ) * K ^ (n + 1) * ‖A - C‖ := by
        push_cast
        rw [pow_succ']
        ring
      simpa only [Nat.add_sub_cancel] using htri.trans (by linarith)

/-- Section 7.2.3 (Quantitative Lie–Trotter `O(t² / n)` bound for arbitrary Hamiltonians):
For any finite family `H : Fin k → QMatrix m m`, setting `S = ∑_j ‖H_j‖` (in the `L∞` operator
norm), for all `t : ℝ` and `n ≥ 1`,
`‖opug (∑_j H_j) t - (orderedExpProd H (t / n))^n‖ ≤ (S² exp(|t| S / 2) / 4) * (t² / n)`. -/
theorem norm_opug_sub_orderedExpProd_pow_le {k m : ℕ} (H : Fin k → QMatrix m m) (t : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    let S : ℝ := ∑ i : Fin k, ‖H i‖
    ‖opug (∑ i : Fin k, H i) t - (orderedExpProd H (t / (n : ℝ))) ^ n‖ ≤
      (S ^ 2 * Real.exp (|t| * S / 2) / 4) * (t ^ 2 / (n : ℝ)) := by
  intro S
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  let B : Fin k → QMatrix m m := fun i ↦
    (-(Complex.I * ((t / (n : ℝ) : ℝ) : ℂ) / 2)) • H i
  have hord : orderedExpProd H (t / (n : ℝ)) = orderedMatExpProd B := by
    clear S
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [orderedExpProd, orderedMatExpProd, opug_eq_exp, ih (fun i ↦ H i.succ)]
  let A : QMatrix m m := NormedSpace.exp (∑ i : Fin k, B i)
  let C : QMatrix m m := orderedMatExpProd B
  have hAn : A ^ n = opug (∑ i : Fin k, H i) t := by
    rw [show A = NormedSpace.exp (∑ i : Fin k, B i) from rfl, ← Matrix.exp_nsmul, opug_eq_exp]
    congr 1
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul]
    congr 1
    push_cast
    field_simp [hn_ne]
  have hBnorm : ∀ i : Fin k, ‖B i‖ = (|t| / (2 * (n : ℝ))) * ‖H i‖ := fun i ↦ by
    rw [show B i = (-(Complex.I * ((t / (n : ℝ) : ℝ) : ℂ) / 2)) • H i from rfl, norm_smul,
      norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, Nat.abs_cast, Complex.norm_ofNat]
    congr 1
    ring
  let M : ℝ := ∑ i : Fin k, ‖B i‖
  have hM_eq : M = |t| * S / (2 * (n : ℝ)) := by
    simp only [M, hBnorm, ← Finset.mul_sum, S]
    ring
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hA_le : ‖A‖ ≤ Real.exp M :=
    (norm_exp_le_real_exp _).trans (Real.exp_le_exp.mpr (norm_sum_le _ _))
  have hC_le : ‖C‖ ≤ Real.exp M := norm_orderedMatExpProd_le B
  have hstep : ‖A - C‖ ≤ M ^ 2 * Real.exp M := by
    have hsplit : A - C =
        (A - 1 - ∑ i : Fin k, B i) - (C - 1 - ∑ i : Fin k, B i) := by abel
    rw [hsplit]
    have hsum_le : ‖∑ i : Fin k, B i‖ ≤ M := norm_sum_le _ _
    have h1 : ‖A - 1 - ∑ i : Fin k, B i‖ ≤ Real.exp M - 1 - M :=
      (norm_exp_sub_one_sub_le _).trans
        (real_exp_sub_one_sub_mono (norm_nonneg _) hsum_le)
    have h2 : ‖C - 1 - ∑ i : Fin k, B i‖ ≤ Real.exp M - 1 - M :=
      norm_orderedMatExpProd_sub_one_sub_sum_le B
    have htri := norm_sub_le (A - 1 - ∑ i : Fin k, B i) (C - 1 - ∑ i : Fin k, B i)
    have hquad := real_exp_sub_one_sub_le hM_nonneg
    linarith
  rw [hord, ← hAn]
  have htel := norm_pow_sub_pow_le (Real.exp_pos M).le hA_le hC_le n
  have hpow_exp : (Real.exp M) ^ (n - 1) * Real.exp M = Real.exp (|t| * S / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hn, ← Real.exp_nat_mul, hM_eq]
    congr 1
    field_simp [hn_pos.ne']
  calc
    ‖A ^ n - C ^ n‖ ≤ (n : ℝ) * (Real.exp M) ^ (n - 1) * ‖A - C‖ := htel
    _ ≤ (n : ℝ) * (Real.exp M) ^ (n - 1) * (M ^ 2 * Real.exp M) := by
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (n : ℝ) * ((Real.exp M) ^ (n - 1) * Real.exp M) * M ^ 2 := by ring
    _ = (n : ℝ) * Real.exp (|t| * S / 2) * (|t| * S / (2 * (n : ℝ))) ^ 2 := by
          rw [hpow_exp, hM_eq]
    _ = (S ^ 2 * Real.exp (|t| * S / 2) / 4) * (t ^ 2 / (n : ℝ)) := by
          have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
          field_simp [hn_pos.ne']
          rw [hsq]
          ring

/-- Section 7.2.3 (Quantitative `O(t² / n)` bound for ZXW Trotter diagrams):
for any real-weighted Pauli Hamiltonian `H = ∑_j α_j P_j`, the `n`-step ZXW Trotterization
diagram `trotterDiag α P t n` approximates `opug H t` with error `≤ C · t² / n`. -/
theorem norm_trotterDiag_sub_opug_le {k m : ℕ} (α : Fin k → ℝ) (P : Fin k → Fin m → PauliOp)
    (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let H : Fin k → QMatrix m m := fun i ↦ (α i : ℂ) • pauliStringMatrix (P i)
    let S : ℝ := ∑ i : Fin k, ‖H i‖
    ‖opug (∑ i : Fin k, H i) t - (trotterDiag α P t n).interp‖ ≤
      (S ^ 2 * Real.exp (|t| * S / 2) / 4) * (t ^ 2 / (n : ℝ)) := by
  intro H S
  rw [interp_trotterDiag]
  exact norm_opug_sub_orderedExpProd_pow_le H t hn

/-- Section 7.2.3 (Convergence of ZXW Trotterization): as the number of Trotter steps `n → ∞`,
`(trotterDiag α P t n).interp` converges to `exp((-i t / 2) ∑_j α_j P_j)`. -/
theorem tendsto_trotterDiag {k m : ℕ} (α : Fin k → ℝ) (P : Fin k → Fin m → PauliOp) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (trotterDiag α P t n).interp) Filter.atTop
      (nhds (opug (∑ i : Fin k, (α i : ℂ) • pauliStringMatrix (P i)) t)) := by
  let H : Fin k → QMatrix m m := fun i ↦ (α i : ℂ) • pauliStringMatrix (P i)
  let S : ℝ := ∑ i : Fin k, ‖H i‖
  let C : ℝ := (S ^ 2 * Real.exp (|t| * S / 2) / 4) * t ^ 2
  refine tendsto_pi_nhds.mpr fun y ↦ tendsto_pi_nhds.mpr fun x ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hbound := norm_trotterDiag_sub_opug_le α P t hn1
  rw [Complex.dist_eq, norm_sub_rev]
  have hentry : ‖opug (∑ i : Fin k, H i) t y x - (trotterDiag α P t n).interp y x‖ ≤
      ‖opug (∑ i : Fin k, H i) t - (trotterDiag α P t n).interp‖ :=
    Matrix.norm_apply_le_linfty_opNorm (opug (∑ i : Fin k, H i) t - (trotterDiag α P t n).interp)
      y x
  calc
    ‖opug (∑ i : Fin k, H i) t y x - (trotterDiag α P t n).interp y x‖
      ≤ ‖opug (∑ i : Fin k, H i) t - (trotterDiag α P t n).interp‖ := hentry
    _ ≤ (S ^ 2 * Real.exp (|t| * S / 2) / 4) * (t ^ 2 / (n : ℝ)) := hbound
    _ = C / (n : ℝ) := by simp only [C]; ring
    _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have hlt : C / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
        have := (div_lt_iff₀ hε).mp hlt
        linarith

end NormBounds

/-! ### Section 7.2.3 Example (`H = 3 ZY + 2 ZZ`, `5` Trotter steps) -/

/-- Section 7.2.3 Example: 5-step Trotterization diagram for the non-commuting 2-qubit Hamiltonian
`H = 3 ZY + 2 ZZ` evaluates to `(Φ_{3 ZY}(t / 5) · Φ_{2 ZZ}(t / 5))^5`. -/
theorem example_trotter_3ZY_2ZZ (t : ℝ) :
    (trotterDiag ![3, 2] ![![.Z, .Y], ![.Z, .Z]] t 5).interp =
      (opug ((3 : ℂ) • pauliStringMatrix ![.Z, .Y]) (t / 5) *
        opug ((2 : ℂ) • pauliStringMatrix ![.Z, .Z]) (t / 5)) ^ 5 := by
  rw [interp_trotterDiag]
  congr 1
  simp only [orderedExpProd, mul_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Nat.cast_ofNat, Complex.ofReal_ofNat]

end ZXWDiag

end Papers.arxiv_2212_04462

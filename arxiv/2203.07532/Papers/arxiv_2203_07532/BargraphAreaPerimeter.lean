module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Statistics
   on bargraphs of inversion sequences of permutations", arXiv:2203.07532,
   https://arxiv.org/abs/2203.07532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_07532.PermInversion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bargraph Area, Semi-Perimeter, and Refined Recurrences

This module formalizes the geometric bargraph statistics and polynomial recurrences from Section 2
(lines 135--162 and 239--260) of Mansour and Shattuck (`arXiv:2203.07532`):

1. **Bargraph area, perimeter, and semi-perimeter**: `bargraphArea`, `bargraphPerimeter`, and
   `bargraphSemiPerimeter` on `Combinatorics.InversionSequence n`, proving that the perimeter is
   twice the semi-perimeter (`bargraphPerimeter_eq_two_mul_semiPerimeter`,
   `even_bargraphPerimeter`), establishing `snoc` recurrences (`bargraphArea_snoc`,
   `bargraphSemiPerimeter_snoc`), and verifying the Figure 1 benchmark
   $\pi = 524613 \in \mathfrak{S}_6$ (`bargraphArea_fig1`, `bargraphSemiPerimeter_fig1`).
2. **Joint area/semi-perimeter generating polynomials**: the refined polynomial
   `areaSperRefinedPoly R n i p q` ($a_{n,i}(p, q)$) over $I_{n,i}$ and the univariate polynomial
   `areaSperPoly R n y p q` ($a_n(y; p, q)$), together with small-$n$ evaluations
   (`areaSperPoly_one`, `areaSperPoly_two`, `areaSperPoly_three`).
3. **Recurrences and functional equation**:
   - Lemma 2.1 (`\label{lem1}`, `\label{lem1e1}`): `areaSperRefinedPoly_one_one` and
     `areaSperRefinedPoly_succ`.
   - Equation (2) (`\label{perime2}`): `areaSperPoly_succ_eq`.
   - Proposition 2.6 (`\label{perprop}`, `\label{aeq2}`, `\label{aeq3}`):
     `areaSperRefinedPoly_succ_one`, `areaSperRefinedPoly_sub_mul_eq`,
     `areaSperRefinedPoly_succ_two`, and `areaSperRefinedPoly_three_term`.

## Main declarations

- `Papers.«arxiv-2203.07532».bargraphArea`, `Papers.«arxiv-2203.07532».bargraphPerimeter`,
  `Papers.«arxiv-2203.07532».bargraphSemiPerimeter`,
  `Papers.«arxiv-2203.07532».bargraphPerimeter_eq_two_mul_semiPerimeter`,
  `Papers.«arxiv-2203.07532».even_bargraphPerimeter`,
  `Papers.«arxiv-2203.07532».bargraphArea_snoc`,
  `Papers.«arxiv-2203.07532».bargraphSemiPerimeter_snoc`,
  `Papers.«arxiv-2203.07532».bargraphArea_fig1`,
  `Papers.«arxiv-2203.07532».bargraphSemiPerimeter_fig1`:
  bargraph area, perimeter, and semi-perimeter statistics and `snoc` behavior.
- `Papers.«arxiv-2203.07532».areaSperRefinedPoly`, `Papers.«arxiv-2203.07532».areaSperPoly`,
  `Papers.«arxiv-2203.07532».areaSperPoly_eq_sum`,
  `Papers.«arxiv-2203.07532».areaSperPoly_one`, `Papers.«arxiv-2203.07532».areaSperPoly_two`,
  `Papers.«arxiv-2203.07532».areaSperPoly_three`:
  joint area/semi-perimeter distribution polynomials on $I_{n,i}$ and $I_n$.
- `Papers.«arxiv-2203.07532».areaSperRefinedPoly_one_one`,
  `Papers.«arxiv-2203.07532».areaSperRefinedPoly_succ`,
  `Papers.«arxiv-2203.07532».areaSperPoly_succ_eq`,
  `Papers.«arxiv-2203.07532».areaSperRefinedPoly_succ_one`,
  `Papers.«arxiv-2203.07532».areaSperRefinedPoly_sub_mul_eq`,
  `Papers.«arxiv-2203.07532».areaSperRefinedPoly_succ_two`,
  `Papers.«arxiv-2203.07532».areaSperRefinedPoly_three_term`:
  Lemma 2.1, Equation (2), and Proposition 2.6 of Mansour and Shattuck.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.07532`):
- Section 2 (lines 135--162): bargraph area and semi-perimeter definitions, Figure 1 values
  (`bargraphArea_fig1`, `bargraphSemiPerimeter_fig1`), Lemma 2.1 (`\label{lem1}`, `\label{lem1e1}`),
  small-$n$ polynomials (line 152), and Equation (2) (`\label{perime2}`).
- Section 2 (lines 239--260): Proposition 2.2 (`\label{perprop}`, `\label{aeq2}`, `\label{aeq3}`).
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset

/-! ### Bargraph area, perimeter, and semi-perimeter -/

section BargraphStats

/-- The **area** of the bargraph representation of `ρ : InversionSequence n`, equal to the total
number of unit cells $\sum_{i=0}^{n-1} \rho_{i+1}$ subtended by the bargraph. -/
def bargraphArea {n : ℕ} (ρ : InversionSequence n) : ℕ :=
  ∑ i : Fin n, entry ρ i

/-- Definitional unfolding of `bargraphArea`. -/
theorem bargraphArea_def {n : ℕ} (ρ : InversionSequence n) :
    bargraphArea ρ = ∑ i : Fin n, entry ρ i := rfl

/-- The empty inversion sequence has bargraph area `0`. -/
@[simp, grind =]
theorem bargraphArea_zero (ρ : InversionSequence 0) : bargraphArea ρ = 0 := by
  simp [bargraphArea_def]

/-- Appending a column of height `(v : ℕ) + 1` increases `bargraphArea` by `(v : ℕ) + 1`. -/
@[simp, grind =]
theorem bargraphArea_snoc {n : ℕ} (ρ : InversionSequence n) (v : Fin (n + 1)) :
    bargraphArea (snoc ρ v) = bargraphArea ρ + ((v : ℕ) + 1) := by
  rw [bargraphArea_def, Fin.sum_univ_castSucc, bargraphArea_def, entry_snoc_last]
  simp only [entry_snoc_castSucc]

/-- The **perimeter** of the bargraph representation of `ρ : InversionSequence n`: the sum of the
bottom boundary (`n`), the top horizontal steps (`n`), the left vertical edge (`ρ_1`), the right
vertical edge (`ρ_n`), and the vertical step differences $|\rho_{i+1} - \rho_i|$ between adjacent
columns. -/
def bargraphPerimeter : ∀ {n : ℕ}, InversionSequence n → ℕ
  | 0, _ => 0
  | m + 1, ρ =>
      2 * (m + 1) + entry ρ 0 + entry ρ (Fin.last m) +
        ∑ i : Fin m,
          ((entry ρ i.succ - entry ρ i.castSucc) + (entry ρ i.castSucc - entry ρ i.succ))

/-- The **semi-perimeter** of the bargraph representation of `ρ : InversionSequence n`, equal to
$n + \rho_1 + \sum_{i=0}^{n-2} (\rho_{i+1} - \rho_i)$ (with truncated `ℕ` subtraction) for
$n \ge 1$ and `0` for $n = 0$. -/
def bargraphSemiPerimeter : ∀ {n : ℕ}, InversionSequence n → ℕ
  | 0, _ => 0
  | m + 1, ρ =>
      (m + 1) + entry ρ 0 + ∑ i : Fin m, (entry ρ i.succ - entry ρ i.castSucc)

/-- Definitional unfolding of `bargraphPerimeter` on `InversionSequence 0`. -/
@[simp, grind =]
theorem bargraphPerimeter_zero (ρ : InversionSequence 0) : bargraphPerimeter ρ = 0 := rfl

/-- Definitional unfolding of `bargraphPerimeter` on `InversionSequence (m + 1)`. -/
theorem bargraphPerimeter_succ_def {m : ℕ} (ρ : InversionSequence (m + 1)) :
    bargraphPerimeter ρ =
      2 * (m + 1) + entry ρ 0 + entry ρ (Fin.last m) +
        ∑ i : Fin m,
          ((entry ρ i.succ - entry ρ i.castSucc) + (entry ρ i.castSucc - entry ρ i.succ)) := rfl

/-- Definitional unfolding of `bargraphSemiPerimeter` on `InversionSequence 0`. -/
@[simp, grind =]
theorem bargraphSemiPerimeter_zero (ρ : InversionSequence 0) : bargraphSemiPerimeter ρ = 0 := rfl

/-- Definitional unfolding of `bargraphSemiPerimeter` on `InversionSequence (m + 1)`. -/
theorem bargraphSemiPerimeter_succ_def {m : ℕ} (ρ : InversionSequence (m + 1)) :
    bargraphSemiPerimeter ρ =
      (m + 1) + entry ρ 0 + ∑ i : Fin m, (entry ρ i.succ - entry ρ i.castSucc) := rfl

private lemma telescoping_up_down {m : ℕ} (f : Fin (m + 1) → ℕ) :
    f 0 + ∑ i : Fin m, (f i.succ - f i.castSucc) =
      f (Fin.last m) + ∑ i : Fin m, (f i.castSucc - f i.succ) := by
  have hpoint : ∀ i : Fin m,
      (f i.succ - f i.castSucc) + f i.castSucc = f i.succ + (f i.castSucc - f i.succ) := by
    intro i
    omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpoint i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hhead : f 0 + ∑ i : Fin m, f i.succ = ∑ i : Fin (m + 1), f i :=
    (Fin.sum_univ_succ f).symm
  have hlast : (∑ i : Fin m, f i.castSucc) + f (Fin.last m) = ∑ i : Fin (m + 1), f i :=
    (Fin.sum_univ_castSucc f).symm
  omega

/-- The perimeter of a bargraph is twice its semi-perimeter. -/
theorem bargraphPerimeter_eq_two_mul_semiPerimeter {n : ℕ} (ρ : InversionSequence n) :
    bargraphPerimeter ρ = 2 * bargraphSemiPerimeter ρ := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [bargraphPerimeter_succ_def, bargraphSemiPerimeter_succ_def, Finset.sum_add_distrib]
    have htel := telescoping_up_down (entry ρ)
    omega

/-- The perimeter of any inversion-sequence bargraph is always even. -/
theorem even_bargraphPerimeter {n : ℕ} (ρ : InversionSequence n) :
    Even (bargraphPerimeter ρ) :=
  ⟨bargraphSemiPerimeter ρ, by rw [bargraphPerimeter_eq_two_mul_semiPerimeter, two_mul]⟩

/-- Appending the single column `(v : ℕ) + 1` to the empty sequence yields semi-perimeter
`(v : ℕ) + 2` (which equals `2` since `v : Fin 1`). -/
theorem bargraphSemiPerimeter_snoc_zero (ρ : InversionSequence 0) (v : Fin 1) :
    bargraphSemiPerimeter (snoc ρ v) = (v : ℕ) + 2 := by
  rw [bargraphSemiPerimeter_succ_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, entry_snoc_last]
  omega

/-- Appending a final column of height `(v : ℕ) + 1` to a nonempty inversion sequence increases the
semi-perimeter by `1 + (((v : ℕ) + 1) - lastEntry hn ρ)`. -/
theorem bargraphSemiPerimeter_snoc {n : ℕ} (hn : 0 < n) (ρ : InversionSequence n)
    (v : Fin (n + 1)) :
    bargraphSemiPerimeter (snoc ρ v) =
      bargraphSemiPerimeter ρ + 1 + (((v : ℕ) + 1) - lastEntry hn ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [bargraphSemiPerimeter_succ_def, bargraphSemiPerimeter_succ_def]
  have hzero : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  rw [hzero, entry_snoc_castSucc, Fin.sum_univ_castSucc]
  simp only [← Fin.castSucc_succ, Fin.succ_last, entry_snoc_castSucc, entry_snoc_last]
  rw [lastEntry_succ, lastVal_def]
  simp only [entry_apply]
  omega

/-- Figure 1 benchmark (`\label{figaa}`, line 137): the bargraph of `inversionTable fig1Perm`
($\pi = 524613 \in \mathfrak{S}_6$, $x = 121353$) has area `15`. -/
theorem bargraphArea_fig1 : bargraphArea (inversionTable fig1Perm) = 15 := by
  rw [bargraphArea_def, inversionTable_fig1Perm_entry]
  decide

/-- Figure 1 benchmark (`\label{figaa}`, line 137): the bargraph of `inversionTable fig1Perm`
($\pi = 524613 \in \mathfrak{S}_6$, $x = 121353$) has semi-perimeter `12`. -/
theorem bargraphSemiPerimeter_fig1 : bargraphSemiPerimeter (inversionTable fig1Perm) = 12 := by
  rw [bargraphSemiPerimeter_succ_def, inversionTable_fig1Perm_entry]
  decide

end BargraphStats

/-! ### Refined and univariate area/semi-perimeter polynomials -/

section AreaSperPolynomials

/-- The refined joint area/semi-perimeter polynomial $a_{n,i}(p, q) =
\sum_{\rho \in I_{n,i}} p^{\mathrm{area}(\rho)} q^{\mathrm{sper}(\rho)}$ over inversion sequences
of length `n` ending in `i` (Section 2, line 137). -/
def areaSperRefinedPoly (R : Type*) [CommRing R] (n i : ℕ) (p q : R) : R :=
  ∑ ρ ∈ Finset.univ.filter (fun ρ : InversionSequence n ↦ ∃ hn : 0 < n, lastEntry hn ρ = i),
    p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ

/-- Definitional unfolding of `areaSperRefinedPoly`. -/
theorem areaSperRefinedPoly_def (R : Type*) [CommRing R] (n i : ℕ) (p q : R) :
    areaSperRefinedPoly R n i p q =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : InversionSequence n ↦ ∃ hn : 0 < n, lastEntry hn ρ = i),
        p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ := rfl

/-- The joint area/semi-perimeter generating polynomial
$a_n(y; p, q) = \sum_{i=1}^n a_{n,i}(p, q) y^i$ (Section 2, line 152). -/
def areaSperPoly (R : Type*) [CommRing R] (n : ℕ) (y p q : R) : R :=
  ∑ i ∈ Finset.Icc 1 n, areaSperRefinedPoly R n i p q * y ^ i

/-- Definitional unfolding of `areaSperPoly`. -/
theorem areaSperPoly_def (R : Type*) [CommRing R] (n : ℕ) (y p q : R) :
    areaSperPoly R n y p q =
      ∑ i ∈ Finset.Icc 1 n, areaSperRefinedPoly R n i p q * y ^ i := rfl

/-- For `n = 0`, `areaSperRefinedPoly` vanishes for every `i`. -/
@[simp, grind =]
theorem areaSperRefinedPoly_zero (R : Type*) [CommRing R] (i : ℕ) (p q : R) :
    areaSperRefinedPoly R 0 i p q = 0 := by
  rw [areaSperRefinedPoly_def]
  refine Finset.sum_eq_zero fun _ hρ ↦ ?_
  obtain ⟨hn, _⟩ := (Finset.mem_filter.mp hρ).2
  exact False.elim (Nat.not_lt_zero 0 hn)

/-- For `n < i`, no inversion sequence of length `n` can have terminal entry `i`, so
`areaSperRefinedPoly R n i p q = 0`. -/
theorem areaSperRefinedPoly_eq_zero_of_lt (R : Type*) [CommRing R] {n i : ℕ} (hi : n < i)
    (p q : R) :
    areaSperRefinedPoly R n i p q = 0 := by
  rw [areaSperRefinedPoly_def]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨hn, hlast⟩ := (Finset.mem_filter.mp hρ).2
  have hle := lastEntry_le hn ρ
  omega

/-- For `n = 0`, `areaSperPoly R 0 y p q = 0`. -/
@[simp, grind =]
theorem areaSperPoly_zero (R : Type*) [CommRing R] (y p q : R) :
    areaSperPoly R 0 y p q = 0 := by
  simp [areaSperPoly_def]

/-- Fiberwise expansion of `areaSperPoly` as a sum over all `ρ : InversionSequence n` for
`0 < n`. -/
theorem areaSperPoly_eq_sum (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (y p q : R) :
    areaSperPoly R n y p q =
      ∑ ρ : InversionSequence n,
        p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ := by
  rw [areaSperPoly_def]
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      areaSperRefinedPoly R n i p q * y ^ i =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : InversionSequence n ↦ lastEntry hn ρ = i),
          p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ := by
    intro i _
    rw [areaSperRefinedPoly_def, Finset.sum_mul]
    refine Finset.sum_bij (fun ρ _ ↦ ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      exact hρ.2
    · intro _ _ _ _ h
      exact h
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      exact ⟨ρ, ⟨hn, hρ⟩, rfl⟩
    · intro ρ hρ
      obtain ⟨_, hlast⟩ := (Finset.mem_filter.mp hρ).2
      rw [hlast]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_fiberwise_of_maps_to
    (g := lastEntry hn)
    (t := Finset.Icc 1 n)
    (f := fun ρ : InversionSequence n ↦
      p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn ρ)
    (fun ρ _ ↦ Finset.mem_Icc.mpr ⟨one_le_lastEntry hn ρ, lastEntry_le hn ρ⟩)

/-- Evaluating `areaSperPoly` at `y = 1` for `0 < n` yields the total joint weight over
`InversionSequence n` (line 161). -/
theorem areaSperPoly_eval_one (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (p q : R) :
    areaSperPoly R n 1 p q =
      ∑ ρ : InversionSequence n, p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ := by
  rw [areaSperPoly_eq_sum R hn 1 p q]
  simp only [one_pow, mul_one]

/-! ### Lemma 2.1 (`\label{lem1}`, `\label{lem1e1}`) and small-`n` examples -/

/-- Base case of Lemma 2.1 (`\label{lem1}`): $a_{1,1}(p, q) = p q^2$. -/
theorem areaSperRefinedPoly_one_one (R : Type*) [CommRing R] (p q : R) :
    areaSperRefinedPoly R 1 1 p q = p * q ^ 2 := by
  rw [areaSperRefinedPoly_def]
  have hsub : Subsingleton (InversionSequence 1) := by
    refine ⟨fun ρ₁ ρ₂ ↦ ext_entry fun i ↦ ?_⟩
    fin_cases i
    rw [entry_zero ρ₁ Nat.one_pos, entry_zero ρ₂ Nat.one_pos]
  have hne : Nonempty (InversionSequence 1) := ⟨⊥⟩
  have hbij :
      ∑ ρ ∈ Finset.univ.filter (fun ρ : InversionSequence 1 ↦ ∃ hn : 0 < 1, lastEntry hn ρ = 1),
        p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ =
      p ^ bargraphArea (default : InversionSequence 1) *
        q ^ bargraphSemiPerimeter (default : InversionSequence 1) := by
    rw [← Finset.sum_singleton (fun ρ : InversionSequence 1 ↦
      p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ) default]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim ρ default, fun _ ↦ ⟨Nat.one_pos, entry_zero ρ Nat.one_pos⟩⟩
  rw [hbij]
  have hz : entry (default : InversionSequence 1) 0 = 1 :=
    entry_zero (default : InversionSequence 1) Nat.one_pos
  have harea : bargraphArea (default : InversionSequence 1) = 1 := by
    rw [bargraphArea_def, Fin.sum_univ_one, hz]
  have hsper : bargraphSemiPerimeter (default : InversionSequence 1) = 2 := by
    rw [bargraphSemiPerimeter_succ_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hz]
  rw [harea, hsper, pow_one]

/-- **Lemma 2.1** (`\label{lem1}`, Equation `\eqref{lem1e1}`): for $n \ge 2$ and $1 \le i \le n$,
$$a_{n,i}(p,q) = p^i q \sum_{j=i}^{n-1} a_{n-1,j}(p,q) +
  p^i q \sum_{j=1}^{i-1} q^{i-j} a_{n-1,j}(p,q).$$ -/
theorem areaSperRefinedPoly_succ (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 2 ≤ n) (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) (p q : R) :
    areaSperRefinedPoly R n i p q =
      p ^ i * q * ∑ j ∈ Finset.Icc i (n - 1), areaSperRefinedPoly R (n - 1) j p q +
        p ^ i * q *
          ∑ j ∈ Finset.Icc 1 (i - 1), q ^ (i - j) * areaSperRefinedPoly R (n - 1) j p q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : m + 2 - 1 = m + 1 := rfl
  rw [hm]
  let v₀ : Fin (m + 2) := ⟨i - 1, by omega⟩
  have hv₀ : (v₀ : ℕ) + 1 = i := by simp [v₀]; omega
  let S := Finset.univ.filter fun ρ : InversionSequence (m + 2) ↦
    ∃ h : 0 < m + 2, lastEntry h ρ = i
  have hbij :
      ∑ ρ ∈ S, p ^ bargraphArea ρ * q ^ bargraphSemiPerimeter ρ =
        ∑ ρ' : InversionSequence (m + 1),
          p ^ bargraphArea (snoc ρ' v₀) * q ^ bargraphSemiPerimeter (snoc ρ' v₀) := by
    refine (Finset.sum_bij (fun ρ' _ ↦ snoc ρ' v₀) ?_ ?_ ?_ ?_).symm
    · intro ρ' _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.succ_pos (m + 1), by rw [lastEntry_snoc, hv₀]⟩
    · intro ρ₁ _ ρ₂ _ heq
      simpa using congrArg init heq
    · intro ρ hρ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      obtain ⟨_, hlast⟩ := hρ
      refine ⟨init ρ, Finset.mem_univ _, ?_⟩
      have hval : lastVal ρ = v₀ := by
        ext
        rw [lastEntry_succ] at hlast
        omega
      rw [← hval, snoc_init_lastVal]
    · intro _ _
      rfl
  rw [areaSperRefinedPoly_def, hbij]
  have hterm : ∀ ρ' : InversionSequence (m + 1),
      p ^ bargraphArea (snoc ρ' v₀) * q ^ bargraphSemiPerimeter (snoc ρ' v₀) =
        p ^ i * q * q ^ (i - lastEntry (Nat.succ_pos m) ρ') *
          (p ^ bargraphArea ρ' * q ^ bargraphSemiPerimeter ρ') := by
    intro ρ'
    rw [bargraphArea_snoc, hv₀, bargraphSemiPerimeter_snoc (Nat.succ_pos m), hv₀]
    rw [pow_add, pow_add, pow_add, pow_one]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := lastEntry (Nat.succ_pos m))
    (t := Finset.Icc 1 (m + 1))
    (fun ρ' _ ↦ Finset.mem_Icc.mpr
      ⟨one_le_lastEntry (Nat.succ_pos m) ρ', lastEntry_le (Nat.succ_pos m) ρ'⟩)]
  have hinner : ∀ j ∈ Finset.Icc 1 (m + 1),
      ∑ ρ' ∈ Finset.univ.filter (fun ρ' : InversionSequence (m + 1) ↦
          lastEntry (Nat.succ_pos m) ρ' = j),
        p ^ i * q * q ^ (i - lastEntry (Nat.succ_pos m) ρ') *
          (p ^ bargraphArea ρ' * q ^ bargraphSemiPerimeter ρ') =
      p ^ i * q * q ^ (i - j) * areaSperRefinedPoly R (m + 1) j p q := by
    intro j _
    have hconst :
        ∑ ρ' ∈ Finset.univ.filter (fun ρ' : InversionSequence (m + 1) ↦
            lastEntry (Nat.succ_pos m) ρ' = j),
          p ^ i * q * q ^ (i - lastEntry (Nat.succ_pos m) ρ') *
            (p ^ bargraphArea ρ' * q ^ bargraphSemiPerimeter ρ') =
        ∑ ρ' ∈ Finset.univ.filter (fun ρ' : InversionSequence (m + 1) ↦
            lastEntry (Nat.succ_pos m) ρ' = j),
          p ^ i * q * q ^ (i - j) *
            (p ^ bargraphArea ρ' * q ^ bargraphSemiPerimeter ρ') := by
      refine Finset.sum_congr rfl fun ρ' hρ' ↦ ?_
      rw [(Finset.mem_filter.mp hρ').2]
    rw [hconst, ← Finset.mul_sum, areaSperRefinedPoly_def]
    congr 1
  rw [Finset.sum_congr rfl hinner]
  have hunion : Finset.Icc 1 (m + 1) = Finset.Icc 1 (i - 1) ∪ Finset.Icc i (m + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc i (m + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  rw [hunion, Finset.sum_union hdisj, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hsub : i - j = 0 := by omega
    rw [hsub, pow_zero, mul_one]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Small-$n$ example for $n = 1$ (Section 2, line 152): $a_1(y; p, q) = y p q^2$. -/
theorem areaSperPoly_one (R : Type*) [CommRing R] (y p q : R) :
    areaSperPoly R 1 y p q = y * p * q ^ 2 := by
  rw [areaSperPoly_def, Finset.Icc_self, Finset.sum_singleton, areaSperRefinedPoly_one_one, pow_one]
  ring

/-- Small-$n$ example for $n = 2$ (Section 2, line 152):
$a_2(y; p, q) = y p^2 q^3 + y^2 p^3 q^4$. -/
theorem areaSperPoly_two (R : Type*) [CommRing R] (y p q : R) :
    areaSperPoly R 2 y p q = y * p ^ 2 * q ^ 3 + y ^ 2 * p ^ 3 * q ^ 4 := by
  have ha21 : areaSperRefinedPoly R 2 1 p q = p ^ 2 * q ^ 3 := by
    rw [areaSperRefinedPoly_succ R le_rfl (by omega) (by omega) p q]
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, areaSperRefinedPoly_one_one]
    ring
  have ha22 : areaSperRefinedPoly R 2 2 p q = p ^ 3 * q ^ 4 := by
    rw [areaSperRefinedPoly_succ R le_rfl (by omega) (by omega) p q]
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, areaSperRefinedPoly_one_one]
    ring
  rw [areaSperPoly_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), ha21, ha22, pow_one]
  ring

/-- Small-$n$ example for $n = 3$ (Section 2, line 152):
$a_3(y; p, q) = y p^3 q^4 (1 + p q) + y^2 p^4 q^5 (1 + p) + y^3 p^5 q^6 (1 + p)$. -/
theorem areaSperPoly_three (R : Type*) [CommRing R] (y p q : R) :
    areaSperPoly R 3 y p q =
      y * p ^ 3 * q ^ 4 * (1 + p * q) +
        y ^ 2 * p ^ 4 * q ^ 5 * (1 + p) +
        y ^ 3 * p ^ 5 * q ^ 6 * (1 + p) := by
  have ha21 : areaSperRefinedPoly R 2 1 p q = p ^ 2 * q ^ 3 := by
    rw [areaSperRefinedPoly_succ R le_rfl (by omega) (by omega) p q]
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, areaSperRefinedPoly_one_one]
    ring
  have ha22 : areaSperRefinedPoly R 2 2 p q = p ^ 3 * q ^ 4 := by
    rw [areaSperRefinedPoly_succ R le_rfl (by omega) (by omega) p q]
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, areaSperRefinedPoly_one_one]
    ring
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have ha31 : areaSperRefinedPoly R 3 1 p q = p ^ 3 * q ^ 4 * (1 + p * q) := by
    rw [areaSperRefinedPoly_succ R (by omega) (by omega) (by omega) p q]
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty, hIcc12, Finset.sum_pair (by decide), ha21, ha22]
    ring
  have ha32 : areaSperRefinedPoly R 3 2 p q = p ^ 4 * q ^ 5 * (1 + p) := by
    rw [areaSperRefinedPoly_succ R (by omega) (by omega) (by omega) p q]
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton, ha21, ha22]
    ring
  have ha33 : areaSperRefinedPoly R 3 3 p q = p ^ 5 * q ^ 6 * (1 + p) := by
    rw [areaSperRefinedPoly_succ R (by omega) (by omega) (by omega) p q]
    have hemp : Finset.Icc 3 2 = ∅ := by decide
    rw [hemp, Finset.sum_empty, hIcc12, Finset.sum_pair (by decide), ha21, ha22]
    ring
  rw [areaSperPoly_def]
  have hIcc13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc13]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [ha31, ha32, ha33, pow_one]
  ring

/-! ### Equation (2) (`\label{perime2}`) -/

private lemma sum_Icc_upper_interchange {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc i (n - 1), f i j =
      ∑ j ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 j, f i j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂; cases heq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    omega
  · intro _ _
    rfl

private lemma sum_Icc_lower_interchange {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (i - 1), f i j =
      ∑ j ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc (j + 1) n, f i j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂; cases heq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    omega
  · intro _ _
    rfl

private lemma geom_sum_Icc_one {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    (1 - r) * ∑ i ∈ Finset.Icc 1 k, r ^ i = r - r ^ (k + 1) := by
  induction k with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty, mul_zero, pow_one, sub_self]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]
    ring

private lemma geom_sum_Icc_succ {R : Type*} [CommRing R] (r : R) {j n : ℕ} (hjn : j ≤ n) :
    (1 - r) * ∑ i ∈ Finset.Icc (j + 1) n, r ^ i = r ^ (j + 1) - r ^ (n + 1) := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 j ∪ Finset.Icc (j + 1) n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    omega
  have htot := geom_sum_Icc_one r n
  rw [hunion, Finset.sum_union hdisj, mul_add, geom_sum_Icc_one] at htot
  linear_combination htot

/-- **Equation (2)** (`\label{perime2}`): for $n \ge 2$ over a field `K` with $q \ne 0$,
$1 - y p \ne 0$, and $1 - y p q \ne 0$,
$$a_n(y) = \frac{y p q}{1 - y p}(a_{n-1}(1) - a_{n-1}(y p)) +
  \frac{y p q^2}{1 - y p q}(a_{n-1}(y p) - (y p q)^n a_{n-1}(q^{-1})).$$ -/
theorem areaSperPoly_succ_eq (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    {y p q : K} (hq : q ≠ 0) (hyp : 1 - y * p ≠ 0) (hypq : 1 - y * p * q ≠ 0) :
    areaSperPoly K n y p q =
      y * p * q / (1 - y * p) *
          (areaSperPoly K (n - 1) 1 p q - areaSperPoly K (n - 1) (y * p) p q) +
        y * p * q ^ 2 / (1 - y * p * q) *
          (areaSperPoly K (n - 1) (y * p) p q -
            (y * p * q) ^ n * areaSperPoly K (n - 1) q⁻¹ p q) := by
  rw [areaSperPoly_def]
  have hstep1 : ∀ i ∈ Finset.Icc 1 n,
      areaSperRefinedPoly K n i p q * y ^ i =
        q * ∑ j ∈ Finset.Icc i (n - 1), (y * p) ^ i * areaSperRefinedPoly K (n - 1) j p q +
          q * ∑ j ∈ Finset.Icc 1 (i - 1),
            (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [areaSperRefinedPoly_succ K hn hi.1 hi.2 p q]
    simp only [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
  rw [Finset.sum_congr rfl hstep1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_upper_interchange, sum_Icc_lower_interchange]
  have hpart1 :
      q * ∑ j ∈ Finset.Icc 1 (n - 1),
          ∑ i ∈ Finset.Icc 1 j, (y * p) ^ i * areaSperRefinedPoly K (n - 1) j p q =
        y * p * q / (1 - y * p) *
          (areaSperPoly K (n - 1) 1 p q - areaSperPoly K (n - 1) (y * p) p q) := by
    have hinner1 : ∀ j ∈ Finset.Icc 1 (n - 1),
        (1 - y * p) *
            ∑ i ∈ Finset.Icc 1 j, (y * p) ^ i * areaSperRefinedPoly K (n - 1) j p q =
          y * p * (areaSperRefinedPoly K (n - 1) j p q * 1 ^ j -
            areaSperRefinedPoly K (n - 1) j p q * (y * p) ^ j) := by
      intro j _
      rw [← Finset.sum_mul, ← mul_assoc, geom_sum_Icc_one]
      ring
    have hsum1 :
        (1 - y * p) * ∑ j ∈ Finset.Icc 1 (n - 1),
            ∑ i ∈ Finset.Icc 1 j, (y * p) ^ i * areaSperRefinedPoly K (n - 1) j p q =
          y * p * (areaSperPoly K (n - 1) 1 p q - areaSperPoly K (n - 1) (y * p) p q) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hinner1, ← Finset.mul_sum, Finset.sum_sub_distrib,
        areaSperPoly_def, areaSperPoly_def]
    calc
      q * ∑ j ∈ Finset.Icc 1 (n - 1),
          ∑ i ∈ Finset.Icc 1 j, (y * p) ^ i * areaSperRefinedPoly K (n - 1) j p q
        = q / (1 - y * p) * ((1 - y * p) * ∑ j ∈ Finset.Icc 1 (n - 1),
            ∑ i ∈ Finset.Icc 1 j, (y * p) ^ i * areaSperRefinedPoly K (n - 1) j p q) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hyp]
      _ = y * p * q / (1 - y * p) *
            (areaSperPoly K (n - 1) 1 p q - areaSperPoly K (n - 1) (y * p) p q) := by
          rw [hsum1]
          ring
  have hpart2 :
      q * ∑ j ∈ Finset.Icc 1 (n - 1),
          ∑ i ∈ Finset.Icc (j + 1) n,
            (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q =
        y * p * q ^ 2 / (1 - y * p * q) *
          (areaSperPoly K (n - 1) (y * p) p q -
            (y * p * q) ^ n * areaSperPoly K (n - 1) q⁻¹ p q) := by
    have hinner2 : ∀ j ∈ Finset.Icc 1 (n - 1),
        (1 - y * p * q) *
            ∑ i ∈ Finset.Icc (j + 1) n,
              (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q =
          y * p * q * (areaSperRefinedPoly K (n - 1) j p q * (y * p) ^ j -
            (y * p * q) ^ n * (areaSperRefinedPoly K (n - 1) j p q * (q⁻¹) ^ j)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hterm2 : ∀ i ∈ Finset.Icc (j + 1) n,
          (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q =
            (y * p * q) ^ i * ((q⁻¹) ^ j * areaSperRefinedPoly K (n - 1) j p q) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hij : i = (i - j) + j := by omega
        have hinv : q ^ j * (q⁻¹) ^ j = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
        have hpow_q : q ^ i = q ^ (i - j) * q ^ j := by
          nth_rw 1 [hij]
          rw [pow_add]
        rw [mul_pow (y * p) q i, hpow_q]
        calc
          (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q
            = (y * p) ^ i * q ^ (i - j) * (q ^ j * (q⁻¹) ^ j) *
                areaSperRefinedPoly K (n - 1) j p q := by rw [hinv, mul_one]
          _ = (y * p) ^ i * (q ^ (i - j) * q ^ j) *
                ((q⁻¹) ^ j * areaSperRefinedPoly K (n - 1) j p q) := by ring
      rw [Finset.sum_congr rfl hterm2, ← Finset.sum_mul, ← mul_assoc,
        geom_sum_Icc_succ (y * p * q) (by omega)]
      have hpow_j : (y * p * q) ^ (j + 1) * (q⁻¹) ^ j = y * p * q * (y * p) ^ j := by
        rw [pow_succ, mul_pow]
        have hinv : q ^ j * (q⁻¹) ^ j = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
        calc
          (y * p) ^ j * q ^ j * (y * p * q) * (q⁻¹) ^ j
            = y * p * q * (y * p) ^ j * (q ^ j * (q⁻¹) ^ j) := by ring
          _ = y * p * q * (y * p) ^ j := by rw [hinv, mul_one]
      have hpow_n : (y * p * q) ^ (n + 1) = y * p * q * (y * p * q) ^ n := by
        rw [pow_succ]
        ring
      calc
        ((y * p * q) ^ (j + 1) - (y * p * q) ^ (n + 1)) *
            ((q⁻¹) ^ j * areaSperRefinedPoly K (n - 1) j p q)
          = areaSperRefinedPoly K (n - 1) j p q * ((y * p * q) ^ (j + 1) * (q⁻¹) ^ j) -
              (y * p * q) ^ (n + 1) * (areaSperRefinedPoly K (n - 1) j p q * (q⁻¹) ^ j) := by
            ring
        _ = y * p * q * (areaSperRefinedPoly K (n - 1) j p q * (y * p) ^ j -
              (y * p * q) ^ n * (areaSperRefinedPoly K (n - 1) j p q * (q⁻¹) ^ j)) := by
            rw [hpow_j, hpow_n]
            ring
    have hsum2 :
        (1 - y * p * q) * ∑ j ∈ Finset.Icc 1 (n - 1),
            ∑ i ∈ Finset.Icc (j + 1) n,
              (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q =
          y * p * q * (areaSperPoly K (n - 1) (y * p) p q -
            (y * p * q) ^ n * areaSperPoly K (n - 1) q⁻¹ p q) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hinner2, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, areaSperPoly_def, areaSperPoly_def]
    calc
      q * ∑ j ∈ Finset.Icc 1 (n - 1),
          ∑ i ∈ Finset.Icc (j + 1) n,
            (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q
        = q / (1 - y * p * q) * ((1 - y * p * q) * ∑ j ∈ Finset.Icc 1 (n - 1),
            ∑ i ∈ Finset.Icc (j + 1) n,
              (y * p) ^ i * q ^ (i - j) * areaSperRefinedPoly K (n - 1) j p q) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hypq]
      _ = y * p * q ^ 2 / (1 - y * p * q) *
            (areaSperPoly K (n - 1) (y * p) p q -
              (y * p * q) ^ n * areaSperPoly K (n - 1) q⁻¹ p q) := by
          rw [hsum2]
          ring
  rw [hpart1, hpart2]

/-! ### Proposition 2.6 (`\label{perprop}`, `\label{aeq2}`, `\label{aeq3}`) -/

/-- Boundary formula $a_{n,1}(p, q) = p q a_{n-1}(1; p, q)$ for $n \ge 2$ (Proposition 2.6,
`\label{perprop}`). -/
theorem areaSperRefinedPoly_succ_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (p q : R) :
    areaSperRefinedPoly R n 1 p q = p * q * areaSperPoly R (n - 1) 1 p q := by
  rw [areaSperRefinedPoly_succ R hn le_rfl (by omega) p q]
  have hemp : Finset.Icc 1 0 = ∅ := by decide
  rw [hemp, Finset.sum_empty, mul_zero, add_zero, pow_one, areaSperPoly_def]
  simp only [one_pow, mul_one]

/-- First-difference identity (`\label{aeq3}`, line 252) in the proof of Proposition 2.6: for
$2 \le i \le n$,
$$a_{n,i}(p, q) - p a_{n,i-1}(p, q) =
  p^i q (q - 1) \sum_{j=1}^{i-1} q^{i-j-1} a_{n-1,j}(p, q).$$ -/
theorem areaSperRefinedPoly_sub_mul_eq (R : Type*) [CommRing R] {n i : ℕ}
    (hi₁ : 2 ≤ i) (hi₂ : i ≤ n) (p q : R) :
    areaSperRefinedPoly R n i p q - p * areaSperRefinedPoly R n (i - 1) p q =
      p ^ i * q * (q - 1) *
        ∑ j ∈ Finset.Icc 1 (i - 1), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
  have hn : 2 ≤ n := by omega
  rw [areaSperRefinedPoly_succ R hn (by omega) hi₂ p q,
    areaSperRefinedPoly_succ R hn (by omega) (by omega) p q]
  have hsub2 : i - 1 - 1 = i - 2 := by omega
  rw [hsub2]
  have hpi : p * p ^ (i - 1) = p ^ i := by
    have hi : i = (i - 1) + 1 := by omega
    nth_rw 2 [hi]
    rw [pow_succ']
  have hsum1 :
      ∑ j ∈ Finset.Icc (i - 1) (n - 1), areaSperRefinedPoly R (n - 1) j p q =
        areaSperRefinedPoly R (n - 1) (i - 1) p q +
          ∑ j ∈ Finset.Icc i (n - 1), areaSperRefinedPoly R (n - 1) j p q := by
    have hsplit : Finset.Icc (i - 1) (n - 1) = insert (i - 1) (Finset.Icc i (n - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i - 1 ∉ Finset.Icc i (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
  have hsum2 :
      ∑ j ∈ Finset.Icc 1 (i - 1), q ^ (i - j) * areaSperRefinedPoly R (n - 1) j p q =
        q * areaSperRefinedPoly R (n - 1) (i - 1) p q +
          ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j) * areaSperRefinedPoly R (n - 1) j p q := by
    have hsplit : Finset.Icc 1 (i - 1) = insert (i - 1) (Finset.Icc 1 (i - 2)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i - 1 ∉ Finset.Icc 1 (i - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsub : i - (i - 1) = 1 := by omega
    rw [hsub, pow_one]
  have hsum3 :
      ∑ j ∈ Finset.Icc 1 (i - 1), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q =
        areaSperRefinedPoly R (n - 1) (i - 1) p q +
          ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
    have hsplit : Finset.Icc 1 (i - 1) = insert (i - 1) (Finset.Icc 1 (i - 2)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i - 1 ∉ Finset.Icc 1 (i - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsub : i - (i - 1) - 1 = 0 := by omega
    rw [hsub, pow_zero, one_mul]
  have hshift :
      ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j) * areaSperRefinedPoly R (n - 1) j p q =
        q * ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hexp : i - j = (i - j - 1) + 1 := by omega
    nth_rw 1 [hexp]
    rw [pow_succ']
    ring
  rw [hsum1, hsum2, hsum3, hshift]
  have hfactor :
      p * (p ^ (i - 1) * q * (areaSperRefinedPoly R (n - 1) (i - 1) p q +
            ∑ j ∈ Finset.Icc i (n - 1), areaSperRefinedPoly R (n - 1) j p q) +
          p ^ (i - 1) * q *
            ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - 1 - j) * areaSperRefinedPoly R (n - 1) j p q) =
        p ^ i * q * (areaSperRefinedPoly R (n - 1) (i - 1) p q +
          ∑ j ∈ Finset.Icc i (n - 1), areaSperRefinedPoly R (n - 1) j p q) +
        p ^ i * q *
          ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
    have hsubeq : ∀ j, i - 1 - j = i - j - 1 := fun j ↦ by omega
    simp_rw [hsubeq]
    calc
      p * (p ^ (i - 1) * q * (areaSperRefinedPoly R (n - 1) (i - 1) p q +
            ∑ j ∈ Finset.Icc i (n - 1), areaSperRefinedPoly R (n - 1) j p q) +
          p ^ (i - 1) * q *
            ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q)
        = (p * p ^ (i - 1)) * q * (areaSperRefinedPoly R (n - 1) (i - 1) p q +
            ∑ j ∈ Finset.Icc i (n - 1), areaSperRefinedPoly R (n - 1) j p q) +
          (p * p ^ (i - 1)) * q *
            ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
          ring
      _ = _ := by rw [hpi]
  rw [hfactor]
  ring

/-- Boundary formula $a_{n,2}(p, q) = p a_{n,1}(p, q) + p^2 q (q - 1) a_{n-1,1}(p, q)$ for
$n \ge 2$ (Proposition 2.6, `\label{perprop}`). -/
theorem areaSperRefinedPoly_succ_two (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (p q : R) :
    areaSperRefinedPoly R n 2 p q =
      p * areaSperRefinedPoly R n 1 p q +
        p ^ 2 * q * (q - 1) * areaSperRefinedPoly R (n - 1) 1 p q := by
  have h := areaSperRefinedPoly_sub_mul_eq R le_rfl hn p q
  simp only [Nat.reduceSubDiff, Finset.Icc_self, Finset.sum_singleton, pow_zero, one_mul] at h
  linear_combination h

/-- **Proposition 2.6** (`\label{perprop}`, Equation `\eqref{aeq2}`): for $n \ge 3$ and
$3 \le i \le n$,
$$a_{n,i}(p, q) = p (q + 1) a_{n,i-1}(p, q) - p^2 q a_{n,i-2}(p, q) +
  p^i q (q - 1) a_{n-1,i-1}(p, q).$$ -/
theorem areaSperRefinedPoly_three_term (R : Type*) [CommRing R] {n i : ℕ}
    (hi₁ : 3 ≤ i) (hi₂ : i ≤ n) (p q : R) :
    areaSperRefinedPoly R n i p q =
      p * (q + 1) * areaSperRefinedPoly R n (i - 1) p q -
        p ^ 2 * q * areaSperRefinedPoly R n (i - 2) p q +
        p ^ i * q * (q - 1) * areaSperRefinedPoly R (n - 1) (i - 1) p q := by
  have h1 := areaSperRefinedPoly_sub_mul_eq R (by omega : 2 ≤ i) hi₂ p q
  have h2 := areaSperRefinedPoly_sub_mul_eq R (by omega : 2 ≤ i - 1) (by omega : i - 1 ≤ n) p q
  have hsub2 : i - 1 - 1 = i - 2 := by omega
  rw [hsub2] at h2
  have hsum :
      ∑ j ∈ Finset.Icc 1 (i - 1), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q =
        areaSperRefinedPoly R (n - 1) (i - 1) p q +
          ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
    have hsplit : Finset.Icc 1 (i - 1) = insert (i - 1) (Finset.Icc 1 (i - 2)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i - 1 ∉ Finset.Icc 1 (i - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsub : i - (i - 1) - 1 = 0 := by omega
    rw [hsub, pow_zero, one_mul]
  have hshift :
      p * q * (p ^ (i - 1) * q *
          ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - 1 - j - 1) * areaSperRefinedPoly R (n - 1) j p q) =
        p ^ i * q *
          ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q := by
    have hpi : p * p ^ (i - 1) = p ^ i := by
      have hi : i = (i - 1) + 1 := by omega
      nth_rw 2 [hi]
      rw [pow_succ']
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hexp : i - j - 1 = (i - 1 - j - 1) + 1 := by omega
    rw [hexp, pow_succ']
    calc
      p * q * (p ^ (i - 1) * q * (q ^ (i - 1 - j - 1) * areaSperRefinedPoly R (n - 1) j p q))
        = (p * p ^ (i - 1)) * q *
            (q * q ^ (i - 1 - j - 1) * areaSperRefinedPoly R (n - 1) j p q) := by ring
      _ = _ := by rw [hpi]
  have hcomb :
      (areaSperRefinedPoly R n i p q - p * areaSperRefinedPoly R n (i - 1) p q) -
        p * q * (areaSperRefinedPoly R n (i - 1) p q - p * areaSperRefinedPoly R n (i - 2) p q) =
      p ^ i * q * (q - 1) * areaSperRefinedPoly R (n - 1) (i - 1) p q := by
    rw [h1, h2, hsum]
    calc
      p ^ i * q * (q - 1) * (areaSperRefinedPoly R (n - 1) (i - 1) p q +
            ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q) -
          p * q * (p ^ (i - 1) * q * (q - 1) *
            ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - 1 - j - 1) * areaSperRefinedPoly R (n - 1) j p q)
        = p ^ i * q * (q - 1) * areaSperRefinedPoly R (n - 1) (i - 1) p q +
            (q - 1) * (p ^ i * q *
              ∑ j ∈ Finset.Icc 1 (i - 2), q ^ (i - j - 1) * areaSperRefinedPoly R (n - 1) j p q -
              p * q * (p ^ (i - 1) * q *
                ∑ j ∈ Finset.Icc 1 (i - 2),
                  q ^ (i - 1 - j - 1) * areaSperRefinedPoly R (n - 1) j p q)) := by ring
      _ = p ^ i * q * (q - 1) * areaSperRefinedPoly R (n - 1) (i - 1) p q := by
          rw [hshift]
          ring
  linear_combination hcomb

end AreaSperPolynomials

end Papers.arxiv_2203_07532

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v1,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02990.CollocationAndPseudoinverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Aliasing Matrix, Dealiasing Threshold, and Table 1 Entry Formulas (`arxiv-2203.02990`)

Formalizes the rules of aliasing, the dealiasing threshold theorem, the higher-harmonic matrix
$\mathbf{E}_1$, the aliasing matrix $\mathbf{E}_{\mathrm{A}} = \mathbf{E}^+\mathbf{E}_1$, the
repaired entry formulas of Table 1 and items 1--6, vanishing and sharpness of
$\mathbf{E}_{\mathrm{A}}$, and explicit compiling counterexamples for two printed discrepancies in
`ReconstructionHarmoicBalance.tex` (`arXiv:2203.02990`):

1. **Rules of aliasing and dealiasing theorem**: the aliasing limit wavenumber
   $L = \pi / h = M / 2$ (`HarmonicBalance.aliasingLimit`), the aliased wavenumber
   $n_a = n - 2mL = n - mM$ (`HarmonicBalance.aliasedWavenumber`), discrete trigonometric aliasing
   invariance (`HarmonicBalance.cos_aliasedWavenumber_eq`,
   `HarmonicBalance.sin_aliasedWavenumber_eq`), and the exact dealiasing threshold
   $(\phi + 1)N < M$ (`HarmonicBalance.dealiasing_intervals_disjoint`,
   `HarmonicBalance.dealiasing_all_modes_disjoint`, `HarmonicBalance.not_dealiasing_of_le`,
   `HarmonicBalance.dealiasing_iff`).
2. **Higher-harmonic and aliasing matrices**: $\mathbf{E}_1$
   (`HarmonicBalance.higherHarmonicMatrix`) and
   $\mathbf{E}_{\mathrm{A}} = \mathbf{E}^+\mathbf{E}_1$ (`HarmonicBalance.aliasingMatrix`).
3. **Explicit entry formulas and case characterizations**: all six row/column parity cases of
   $\mathbf{E}_{\mathrm{A}}$ with exact trigonometric sums, closed-form divisibility evaluations,
   and $\{-1, 0, 1\}$ characterizations when $2N + 1 \le M$.
4. **Vanishing and sharpness**: $\mathbf{E}_{\mathrm{A}} = 0 \iff (\phi + 1)N < M$ for
   $2N + 1 \le M$ (`HarmonicBalance.aliasingMatrix_eq_zero_of_lt`,
   `HarmonicBalance.aliasingMatrix_ne_zero_of_le`, `HarmonicBalance.aliasingMatrix_eq_zero_iff`).
5. **Discrepancy verification**: compiling counterexamples on $M = 3, N = 1, \phi = 3$ for the
   printed frequency $N + (j + 1)/2$ in Table 1 row 4 (`table1Row4PrintedFormula`,
   `erratum_table1_row4_counterexample`) and for the odd-RHS parity condition
   $1 + j = 2(kM - N) - 1$ in item 1 (`erratum_item1_parity_impossibility`,
   `erratum_item1_counterexample`).

## Main declarations

* `HarmonicBalance.aliasingLimit`, `HarmonicBalance.aliasingLimit_def`,
  `HarmonicBalance.aliasingLimit_apply`, `HarmonicBalance.two_mul_aliasingLimit`.
* `HarmonicBalance.aliasedWavenumber`, `HarmonicBalance.aliasedWavenumber_def`,
  `HarmonicBalance.aliasedWavenumber_apply`, `HarmonicBalance.aliasedWavenumber_cast_real`,
  `HarmonicBalance.cos_aliasedWavenumber_eq`, `HarmonicBalance.sin_aliasedWavenumber_eq`,
  `HarmonicBalance.dealiasing_intervals_disjoint`,
  `HarmonicBalance.dealiasing_all_modes_disjoint`, `HarmonicBalance.not_dealiasing_of_le`,
  `HarmonicBalance.dealiasing_iff`.
* `HarmonicBalance.higherHarmonicMatrix`, `HarmonicBalance.higherHarmonicMatrix_def`,
  `HarmonicBalance.higherHarmonicMatrix_apply`, `HarmonicBalance.higherHarmonicMatrix_even`,
  `HarmonicBalance.higherHarmonicMatrix_odd`,
  `HarmonicBalance.higherHarmonicMatrix_eq_trig_node`.
* `HarmonicBalance.aliasingMatrix`, `HarmonicBalance.aliasingMatrix_def`,
  `HarmonicBalance.aliasingMatrix_apply`.
* `HarmonicBalance.aliasingMatrix_zero_two_mul`,
  `HarmonicBalance.aliasingMatrix_zero_two_mul_eq_ite`,
  `HarmonicBalance.aliasingMatrix_zero_two_mul_eq_one_iff`,
  `HarmonicBalance.le_of_aliasingMatrix_zero_two_mul_eq_one`,
  `HarmonicBalance.aliasingMatrix_zero_two_mul_eq_zero_of_lt`,
  `HarmonicBalance.aliasingMatrix_zero_two_mul_add_one`,
  `HarmonicBalance.aliasingMatrix_zero_two_mul_add_one_eq_zero`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul_eq_zero`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul_add_one`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul_add_one_eq_ite`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul_add_one_eq_neg_one_iff`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul_add_one_eq_one_iff`,
  `HarmonicBalance.aliasingMatrix_two_mul_two_mul_add_one_eq_zero_of_lt`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_eq_ite`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_eq_one_iff`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_iff`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_or_one`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_of_lt`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_add_one`,
  `HarmonicBalance.aliasingMatrix_two_mul_sub_one_two_mul_add_one_eq_zero`.
* `HarmonicBalance.aliasingMatrix_eq_zero_of_lt`, `HarmonicBalance.aliasingMatrix_ne_zero_of_le`,
  `HarmonicBalance.aliasingMatrix_eq_zero_iff`.
* `HarmonicBalance.table1Row4PrintedFormula`, `HarmonicBalance.table1Row4PrintedFormula_def`,
  `HarmonicBalance.table1Row4PrintedFormula_apply`,
  `HarmonicBalance.erratum_table1_row4_counterexample`,
  `HarmonicBalance.erratum_item1_parity_impossibility`,
  `HarmonicBalance.erratum_item1_counterexample`.

## Source correspondence

In `arXiv:2203.02990v1`:
* Section 2.3, Rules of aliasing and Theorem 1 (Dealiasing): `aliasingLimit`, `aliasedWavenumber`,
  `dealiasing_intervals_disjoint`, `dealiasing_iff`.
* Section 2.4, proof of Theorem 2 (Conditional equivalence): higher-harmonic matrix $\mathbf{E}_1$
  (`higherHarmonicMatrix`), aliasing matrix $\mathbf{E}_{\mathrm{A}}$ (`aliasingMatrix`),
  Table 1 (repaired), items 1–6, and $\mathbf{E}_{\mathrm{A}} = 0$ for $M > (\phi + 1)N$
  (`aliasingMatrix_eq_zero_of_lt`, `aliasingMatrix_eq_zero_iff`).

## Formalization notes

1. Section 2.4, Table 1, row 4 (even $1$-based $j$, $i = 1$): the printed entry uses
   $\sin((N + (j + 1)/2)\omega t_n)$ instead of $\sin((N + j/2)\omega t_n)$ (as stated in item 2);
   verified with a counterexample in `erratum_table1_row4_counterexample`.
2. Section 2.4, proof of Theorem 2, item 1 (odd $1$-based $j$, $i = 1$): the printed resonance
   condition $i + j = 2(kM - N) - 1$ has mismatched parity for $i = 1$ and odd $j$ and should be
   $1 + j = 2(kM - N)$; verified in `erratum_item1_parity_impossibility` and
   `erratum_item1_counterexample`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_02990.HarmonicBalance

/-! ### 1. Rules of Aliasing and Dealiasing Theorem -/

section AliasingRules

/-- The aliasing limit wavenumber $L = \pi / h = M / 2$ for $M$ uniform collocation nodes on
$[0, 2\pi]$. -/
noncomputable def aliasingLimit (M : ℕ) : ℝ :=
  (M : ℝ) / 2

/-- Defining formula for `HarmonicBalance.aliasingLimit`. -/
theorem aliasingLimit_def : aliasingLimit = fun M : ℕ ↦ (M : ℝ) / 2 := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.aliasingLimit`. -/
@[simp, grind =]
theorem aliasingLimit_apply (M : ℕ) : aliasingLimit M = (M : ℝ) / 2 := rfl

/-- Doubling the aliasing limit recovers the collocation count $2L = M$. -/
theorem two_mul_aliasingLimit (M : ℕ) : 2 * aliasingLimit M = (M : ℝ) := by
  rw [aliasingLimit_apply]
  ring

/-- The aliased wavenumber $n_a = n - m M = n - 2 m L$ for wavenumber `n : ℤ`, aliasing order
`m : ℤ`, and `M` uniform collocation nodes. -/
def aliasedWavenumber (n m : ℤ) (M : ℕ) : ℤ :=
  n - m * M

/-- Defining formula for `HarmonicBalance.aliasedWavenumber` as a function of `M`. -/
theorem aliasedWavenumber_def (n m : ℤ) :
    aliasedWavenumber n m = fun M : ℕ ↦ n - m * (M : ℤ) := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.aliasedWavenumber`. -/
@[simp, grind =]
theorem aliasedWavenumber_apply (n m : ℤ) (M : ℕ) :
    aliasedWavenumber n m M = n - m * (M : ℤ) := rfl

/-- Real-cast identity linking `HarmonicBalance.aliasedWavenumber` and
`HarmonicBalance.aliasingLimit`: $n_a = n - 2 m L$. -/
theorem aliasedWavenumber_cast_real (n m : ℤ) (M : ℕ) :
    (aliasedWavenumber n m M : ℝ) = (n : ℝ) - 2 * (m : ℝ) * aliasingLimit M := by
  rw [aliasedWavenumber_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ← two_mul_aliasingLimit M]
  ring

private lemma aliasedWavenumber_mul_collocationAngle (n m : ℤ) (M : ℕ) (k : Fin M) :
    (aliasedWavenumber n m M : ℝ) * collocationAngle M k =
      (n : ℝ) * collocationAngle M k - ((m * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  rw [aliasedWavenumber_apply, collocationAngle_apply]
  push_cast
  field_simp [hM0]

/-- On every uniform collocation angle `collocationAngle M k`, cosine evaluates identically at `n`
and its aliased wavenumber `aliasedWavenumber n m M`. -/
theorem cos_aliasedWavenumber_eq (n m : ℤ) (M : ℕ) (k : Fin M) :
    Real.cos ((aliasedWavenumber n m M : ℝ) * collocationAngle M k) =
      Real.cos ((n : ℝ) * collocationAngle M k) := by
  rw [aliasedWavenumber_mul_collocationAngle, Real.cos_sub_int_mul_two_pi]

/-- On every uniform collocation angle `collocationAngle M k`, sine evaluates identically at `n`
and its aliased wavenumber `aliasedWavenumber n m M`. -/
theorem sin_aliasedWavenumber_eq (n m : ℤ) (M : ℕ) (k : Fin M) :
    Real.sin ((aliasedWavenumber n m M : ℝ) * collocationAngle M k) =
      Real.sin ((n : ℝ) * collocationAngle M k) := by
  rw [aliasedWavenumber_mul_collocationAngle, Real.sin_sub_int_mul_two_pi]

private lemma dealiasing_nonzero_shift {φ N M : ℕ} (hM : (φ + 1) * N < M) {n m : ℤ}
    (hn : n.natAbs ≤ φ * N) (hm : m ≠ 0) :
    N < (aliasedWavenumber n m M).natAbs := by
  have hlt : ((φ : ℤ) + 1) * (N : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hnat_le : (n.natAbs : ℤ) ≤ ((φ * N : ℕ) : ℤ) := by exact_mod_cast hn
  have hn_low : -((φ * N : ℕ) : ℤ) ≤ n := by omega
  have hn_high : n ≤ ((φ * N : ℕ) : ℤ) := by omega
  rw [aliasedWavenumber_apply]
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have hm1 : 1 ≤ -m := by omega
    have hmul : (M : ℤ) ≤ (-m) * (M : ℤ) := by
      simpa [one_mul] using Int.mul_le_mul_of_nonneg_right hm1 (Int.natCast_nonneg M)
    have hpos : (N : ℤ) < n - m * (M : ℤ) := by
      have hrew : n - m * (M : ℤ) = n + (-m) * (M : ℤ) := by ring
      have hprod : ((φ * N : ℕ) : ℤ) + (N : ℤ) = ((φ : ℤ) + 1) * (N : ℤ) := by
        push_cast; ring
      linarith
    omega
  · exact absurd rfl hm
  · have hm1 : 1 ≤ m := by omega
    have hmul : (M : ℤ) ≤ m * (M : ℤ) := by
      simpa [one_mul] using Int.mul_le_mul_of_nonneg_right hm1 (Int.natCast_nonneg M)
    have hneg : (N : ℤ) < -(n - m * (M : ℤ)) := by
      have hrew : -(n - m * (M : ℤ)) = m * (M : ℤ) - n := by ring
      have hprod : ((φ * N : ℕ) : ℤ) + (N : ℤ) = ((φ : ℤ) + 1) * (N : ℤ) := by
        push_cast; ring
      linarith
    omega

/-- **Dealiasing interval disjointness**: when `(φ + 1) * N < M`, every higher-order wavenumber
`n` with `N < n.natAbs ≤ φ * N` (covering $[-\phi N, -N) \cup (N, \phi N]$) aliases outside
$[-N, N]$ for every integer aliasing order `m : ℤ` (`m = 0`, `1 ≤ m`, and `m ≤ -1`). -/
theorem dealiasing_intervals_disjoint {φ N M : ℕ} (hM : (φ + 1) * N < M) {n m : ℤ}
    (hn₁ : N < n.natAbs) (hn₂ : n.natAbs ≤ φ * N) :
    N < (aliasedWavenumber n m M).natAbs := by
  by_cases hm : m = 0
  · subst hm
    simpa [aliasedWavenumber_apply] using hn₁
  · exact dealiasing_nonzero_shift hM hn₂ hm

/-- **All-mode dealiasing**: when `(φ + 1) * N < M`, any wavenumber `n` with `n.natAbs ≤ φ * N`
and nonzero aliasing shift `m ≠ 0` maps strictly outside $[-N, N]$. -/
theorem dealiasing_all_modes_disjoint {φ N M : ℕ} (hM : (φ + 1) * N < M) {n m : ℤ}
    (hn : n.natAbs ≤ φ * N) (hm : m ≠ 0) :
    N < (aliasedWavenumber n m M).natAbs :=
  dealiasing_nonzero_shift hM hn hm

/-- **Sharpness of the dealiasing threshold**: whenever `2 ≤ φ`, `1 ≤ M`, and `M ≤ (φ + 1) * N`,
some higher-order mode `n` in $(N, \phi N]$ aliases into $[-N, N]$ under a nonzero shift `m`. -/
theorem not_dealiasing_of_le {φ N M : ℕ} (hφ : 2 ≤ φ) (hM : 1 ≤ M) (hle : M ≤ (φ + 1) * N) :
    ¬ (∀ n m : ℤ, N < n.natAbs → n.natAbs ≤ φ * N → m ≠ 0 →
      N < (aliasedWavenumber n m M).natAbs) := by
  intro h
  have hN : 1 ≤ N := by nlinarith
  have hsplit : (φ - 1) * N + N = φ * N := by
    zify [show 1 ≤ φ by omega]
    ring
  by_cases hlow : (φ - 1) * N ≤ M
  · have hlt_phi : N < φ * N := by nlinarith
    have h_abs_eq : ((φ * N : ℕ) : ℤ).natAbs = φ * N := Int.natAbs_natCast (φ * N)
    have h_abs : N < (aliasedWavenumber ((φ * N : ℕ) : ℤ) 1 M).natAbs :=
      h ((φ * N : ℕ) : ℤ) 1 (by rw [h_abs_eq]; exact hlt_phi) (by rw [h_abs_eq]) one_ne_zero
    rw [aliasedWavenumber_apply, one_mul] at h_abs
    have hle_z : (M : ℤ) ≤ ((φ * N : ℕ) : ℤ) + (N : ℤ) := by
      have h_cast : (M : ℤ) ≤ (((φ + 1) * N : ℕ) : ℤ) := by exact_mod_cast hle
      push_cast at h_cast ⊢
      linarith
    have hlow_z : ((φ * N : ℕ) : ℤ) - (N : ℤ) ≤ (M : ℤ) := by
      have h_cast : (((φ - 1) * N : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hlow
      have hsp_z : (((φ - 1) * N : ℕ) : ℤ) + (N : ℤ) = ((φ * N : ℕ) : ℤ) := by
        exact_mod_cast hsplit
      linarith
    omega
  · have hM_lt : M < (φ - 1) * N := Nat.lt_of_not_ge hlow
    let k : ℕ := N / M + 1
    have hk_gt : N < k * M := by
      have hdiv := Nat.div_add_mod N M
      have hmod : N % M < M := Nat.mod_lt N hM
      dsimp only [k]
      nlinarith
    have hk_le : k * M ≤ φ * N := by
      have hdiv_le : (N / M) * M ≤ N := by
        simpa [Nat.mul_comm] using Nat.mul_div_le N M
      dsimp only [k]
      nlinarith
    have h_abs_eq : ((k * M : ℕ) : ℤ).natAbs = k * M := Int.natAbs_natCast (k * M)
    have h_abs : N < (aliasedWavenumber ((k * M : ℕ) : ℤ) (k : ℤ) M).natAbs :=
      h ((k * M : ℕ) : ℤ) (k : ℤ) (by rw [h_abs_eq]; exact hk_gt) (by rw [h_abs_eq]; exact hk_le)
        (by positivity)
    rw [aliasedWavenumber_apply] at h_abs
    simp only [Nat.cast_mul, sub_self, Int.natAbs_zero] at h_abs
    omega

/-- **Dealiasing characterization**: for `2 ≤ φ` and `1 ≤ M`, every higher-order mode in
$[-\phi N, -N) \cup (N, \phi N]$ avoids aliasing into $[-N, N]$ under nonzero shifts if and only
if `(φ + 1) * N < M`. -/
theorem dealiasing_iff {φ N M : ℕ} (hφ : 2 ≤ φ) (hM : 1 ≤ M) :
    (∀ n m : ℤ, N < n.natAbs → n.natAbs ≤ φ * N → m ≠ 0 →
      N < (aliasedWavenumber n m M).natAbs) ↔ (φ + 1) * N < M := by
  constructor
  · intro h
    by_contra hle
    exact not_dealiasing_of_le hφ hM (not_lt.mp hle) h
  · intro hlt n m hn₁ hn₂ _
    exact dealiasing_intervals_disjoint hlt hn₁ hn₂

end AliasingRules

/-! ### 2. Higher-Harmonic Matrix $\mathbf{E}_1$ and Aliasing Matrix $\mathbf{E}_{\mathrm{A}}$ -/

section AliasingMatrixDef

/-- The $M \times 2(\phi - 1)N$ higher-harmonic collocation matrix $\mathbf{E}_1$ evaluating
$\cos((N + 1 + r)\theta_m)$ on even $0$-based columns $j = 2r$ and $\sin((N + 1 + r)\theta_m)$
on odd $0$-based columns $j = 2r + 1$, for $N + 1 \le N + 1 + r \le \phi N$. -/
noncomputable def higherHarmonicMatrix (M N φ : ℕ) :
    Matrix (Fin M) (Fin (2 * (φ - 1) * N)) ℝ :=
  Matrix.of fun m j ↦
    if j.val % 2 = 0 then
      Real.cos (((N + 1 + j.val / 2 : ℕ) : ℝ) * collocationAngle M m)
    else
      Real.sin (((N + 1 + j.val / 2 : ℕ) : ℝ) * collocationAngle M m)

/-- Defining formula for `HarmonicBalance.higherHarmonicMatrix`. -/
theorem higherHarmonicMatrix_def (M N φ : ℕ) :
    higherHarmonicMatrix M N φ =
      Matrix.of fun m j ↦
        if j.val % 2 = 0 then
          Real.cos (((N + 1 + j.val / 2 : ℕ) : ℝ) * collocationAngle M m)
        else
          Real.sin (((N + 1 + j.val / 2 : ℕ) : ℝ) * collocationAngle M m) := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.higherHarmonicMatrix`. -/
@[simp, grind =]
theorem higherHarmonicMatrix_apply (M N φ : ℕ) (m : Fin M) (j : Fin (2 * (φ - 1) * N)) :
    higherHarmonicMatrix M N φ m j =
      if j.val % 2 = 0 then
        Real.cos (((N + 1 + j.val / 2 : ℕ) : ℝ) * collocationAngle M m)
      else
        Real.sin (((N + 1 + j.val / 2 : ℕ) : ℝ) * collocationAngle M m) := rfl

/-- Even $0$-based column `2 * r` (odd $1$-based column `2 * r + 1`) of `higherHarmonicMatrix`
evaluates to `Real.cos (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m)`. -/
theorem higherHarmonicMatrix_even (M N φ : ℕ) (m : Fin M) {r : ℕ} (hr : r < (φ - 1) * N) :
    higherHarmonicMatrix M N φ m ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      Real.cos (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : N + 1 + (2 * r) / 2 = N + r + 1 := by omega
  rw [higherHarmonicMatrix_apply]
  simp only [hmod, hdiv, ↓reduceIte]

/-- Odd $0$-based column `2 * r + 1` (even $1$-based column `2 * r + 2`) of `higherHarmonicMatrix`
evaluates to `Real.sin (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m)`. -/
theorem higherHarmonicMatrix_odd (M N φ : ℕ) (m : Fin M) {r : ℕ} (hr : r < (φ - 1) * N) :
    higherHarmonicMatrix M N φ m ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      Real.sin (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
  have hdiv : N + 1 + (2 * r + 1) / 2 = N + r + 1 := by omega
  rw [higherHarmonicMatrix_apply]
  simp only [hmod, hdiv, ↓reduceIte]

/-- For any nonzero angular frequency `ω`, `higherHarmonicMatrix` agrees with evaluation at the
temporal collocation nodes `collocationNode ω M m`. -/
theorem higherHarmonicMatrix_eq_trig_node {ω : ℝ} (hω : ω ≠ 0) (M N φ : ℕ)
    (m : Fin M) (j : Fin (2 * (φ - 1) * N)) :
    higherHarmonicMatrix M N φ m j =
      if j.val % 2 = 0 then
        Real.cos (((N + 1 + j.val / 2 : ℕ) : ℝ) * ω * collocationNode ω M m)
      else
        Real.sin (((N + 1 + j.val / 2 : ℕ) : ℝ) * ω * collocationNode ω M m) := by
  rw [higherHarmonicMatrix_apply]
  simp_rw [nat_mul_omega_mul_collocationNode hω]

/-- The $(2N + 1) \times 2(\phi - 1)N$ aliasing matrix
$\mathbf{E}_{\mathrm{A}} = \mathbf{E}^+ \mathbf{E}_1$. -/
noncomputable def aliasingMatrix (M N φ : ℕ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * (φ - 1) * N)) ℝ :=
  collocationPinv M N * higherHarmonicMatrix M N φ

/-- Defining formula for `HarmonicBalance.aliasingMatrix`. -/
theorem aliasingMatrix_def (M N φ : ℕ) :
    aliasingMatrix M N φ = collocationPinv M N * higherHarmonicMatrix M N φ := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.aliasingMatrix`. -/
@[simp, grind =]
theorem aliasingMatrix_apply (M N φ : ℕ) (i : Fin (2 * N + 1))
    (j : Fin (2 * (φ - 1) * N)) :
    aliasingMatrix M N φ i j =
      ∑ m : Fin M, collocationPinv M N i m * higherHarmonicMatrix M N φ m j := by
  rw [aliasingMatrix_def, Matrix.mul_apply]

end AliasingMatrixDef

/-! ### 3. Exact Entry Formulas (Table 1 Repaired) and Items 1--6 -/

section EntryFormulas

private lemma pos_of_lt_sub_one_mul {φ N r : ℕ} (hr : r < (φ - 1) * N) :
    2 ≤ φ ∧ 1 ≤ N ∧ N + r + 1 ≤ φ * N := by
  have hprod : (φ - 1) * N ≠ 0 := by omega
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod)
  have hφ1 : 1 ≤ φ - 1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
  have hφ : 2 ≤ φ := by omega
  have hmul : N + (φ - 1) * N = φ * N := by
    zify [show 1 ≤ φ by omega]
    ring
  exact ⟨hφ, hN, by omega⟩

private lemma int_dvd_sub_flip (M p N r : ℕ) :
    ((M : ℤ) ∣ ((p : ℤ) - ((N + r + 1 : ℕ) : ℤ))) ↔
      ((M : ℤ) ∣ ((N : ℤ) + r + 1 - p)) := by
  rw [show ((p : ℤ) - ((N + r + 1 : ℕ) : ℤ)) = -((N : ℤ) + r + 1 - p) by push_cast; ring,
    Int.dvd_neg]

private lemma not_dvd_diff_and_add {M N p r : ℕ} (hMN : 2 * N + 1 ≤ M) (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ N) :
    ¬ ((M : ℤ) ∣ ((N : ℤ) + r + 1 - p) ∧ M ∣ (p + N + r + 1)) := by
  rintro ⟨hdvd_sub, hdvd_add⟩
  have hdvd_add_z : (M : ℤ) ∣ ((p + N + r + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_add
  have hdiff_eq : ((p + N + r + 1 : ℕ) : ℤ) - ((N : ℤ) + r + 1 - p) = ((2 * p : ℕ) : ℤ) := by
    push_cast
    ring
  have hdvd_2p : M ∣ (2 * p) := by
    rw [← Int.natCast_dvd_natCast, ← hdiff_eq]
    exact dvd_sub hdvd_add_z hdvd_sub
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_2p

private lemma not_dvd_diff_and_add_of_lt {M N φ p r : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ N)
    (hr : r < (φ - 1) * N) (hM : (φ + 1) * N < M) :
    1 ≤ M ∧ ¬ ((M : ℤ) ∣ ((N : ℤ) + r + 1 - p)) ∧ ¬ (M ∣ (p + N + r + 1)) := by
  have hbounds := pos_of_lt_sub_one_mul hr
  have hM1 : 1 ≤ M := by omega
  have hsub_pos : 0 < N + r + 1 - p := by omega
  have hφ_lt : φ * N < (φ + 1) * N := by nlinarith [hbounds.2.1]
  have hsub_lt : N + r + 1 - p < M := by omega
  have hndvd_sub : ¬ ((M : ℤ) ∣ ((N : ℤ) + r + 1 - p)) := by
    have hp_le : p ≤ N + r + 1 := by omega
    rw [show ((N : ℤ) + r + 1 - p) = ((N + r + 1 - p : ℕ) : ℤ) by zify [hp_le],
      Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt hsub_pos hsub_lt
  have hadd_pos : 0 < p + N + r + 1 := by omega
  have hmul_add : N + φ * N = (φ + 1) * N := by ring
  have hadd_lt : p + N + r + 1 < M := by omega
  have hndvd_add : ¬ (M ∣ (p + N + r + 1)) := Nat.not_dvd_of_pos_of_lt hadd_pos hadd_lt
  exact ⟨hM1, hndvd_sub, hndvd_add⟩

private lemma dvd_add_harm_iff {M N φ p r : ℕ} (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    M ∣ (p + N + r + 1) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k * M ≤ (φ + 1) * N ∧ p + r + 1 = k * M - N := by
  have hbounds := pos_of_lt_sub_one_mul hr
  have hmul_add : N + φ * N = (φ + 1) * N := by ring
  constructor
  · rintro ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_mul : k * M = p + N + r + 1 := by linarith
    have hkM : k * M ≤ (φ + 1) * N := by omega
    exact ⟨k, hk_pos, hkM, by omega⟩
  · rintro ⟨k, _, _, heq⟩
    have hlt : N < k * M := by omega
    refine ⟨k, ?_⟩
    rw [mul_comm]
    omega

private lemma dvd_sub_harm_iff {M N φ p r : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ N)
    (hr : r < (φ - 1) * N) :
    ((M : ℤ) ∣ ((N : ℤ) + r + 1 - p)) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k * M ≤ φ * N - 1 ∧
        ((r : ℤ) - p + 1) = ((k * M : ℕ) : ℤ) - N := by
  have hbounds := pos_of_lt_sub_one_mul hr
  constructor
  · rintro ⟨k, hk⟩
    have hpos : 1 ≤ (M : ℤ) * k := by linarith
    have hk_pos : 1 ≤ k := by
      by_contra hle
      have hk_nonpos : k ≤ 0 := by omega
      have hmul_nonpos : (M : ℤ) * k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg M) hk_nonpos
      omega
    lift k to ℕ using (by omega)
    have hk_nat : 1 ≤ k := by exact_mod_cast hk_pos
    have hkM_le : k * M ≤ φ * N - 1 := by
      have h_z : ((k * M : ℕ) : ℤ) ≤ ((φ * N - 1 : ℕ) : ℤ) := by
        have hφN : 1 ≤ φ * N := by nlinarith
        zify [hφN]
        linarith
      exact_mod_cast h_z
    exact ⟨k, hk_nat, hkM_le, by push_cast; linarith⟩
  · rintro ⟨k, _, _, heq⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast at heq ⊢
    linarith

private lemma ite_sub_ite_eq_neg_one_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (hnot : ¬ (P ∧ Q)) :
    (if P then (1 : ℝ) else 0) - (if Q then (1 : ℝ) else 0) = -1 ↔ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all; norm_num

private lemma ite_sub_ite_eq_one_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (hnot : ¬ (P ∧ Q)) :
    (if P then (1 : ℝ) else 0) - (if Q then (1 : ℝ) else 0) = 1 ↔ P := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all; norm_num

private lemma ite_add_ite_eq_one_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (hnot : ¬ (P ∧ Q)) :
    (if P then (1 : ℝ) else 0) + (if Q then (1 : ℝ) else 0) = 1 ↔ P ∨ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-! #### Case 1: `i = 0`, `j = 2 * r` (1-based `i₁ = 1`, `j₁ = 2r + 1` odd) -/

/-- Entry `(0, 2r)` of `HarmonicBalance.aliasingMatrix` equals
`(1 / M) * ∑ m, cos ((N + r + 1) * collocationAngle M m)`. -/
theorem aliasingMatrix_zero_two_mul (M N φ : ℕ) {r : ℕ} (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ 0 ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (1 / (M : ℝ)) *
        ∑ m : Fin M, Real.cos (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  rw [aliasingMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [collocationPinv_zero, higherHarmonicMatrix_even M N φ m hr]

/-- For `1 ≤ M`, entry `(0, 2r)` of `HarmonicBalance.aliasingMatrix` equals `1` if `M ∣ N + r + 1`
and `0` otherwise. -/
theorem aliasingMatrix_zero_two_mul_eq_ite {M : ℕ} (hM : 1 ≤ M) (N φ : ℕ) {r : ℕ}
    (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ 0 ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      if M ∣ (N + r + 1) then (1 : ℝ) else 0 := by
  rw [aliasingMatrix_zero_two_mul M N φ hr,
    one_div_mul_sum_cos_nat_collocationAngle hM (N + r + 1)]

/-- Repaired resonance characterization for entry `(0, 2r)` when `1 ≤ M`: it equals `1` if and
only if there exists `k ≥ 1` with `k * M ≤ φ * N` and `1 + (2 * r + 1) = 2 * (k * M - N)`. -/
theorem aliasingMatrix_zero_two_mul_eq_one_iff {M : ℕ} (hM : 1 ≤ M) (N φ : ℕ) {r : ℕ}
    (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ 0 ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k * M ≤ φ * N ∧ 1 + (2 * r + 1) = 2 * (k * M - N) := by
  have hle : N + r + 1 ≤ φ * N := (pos_of_lt_sub_one_mul hr).2.2
  rw [aliasingMatrix_zero_two_mul_eq_ite hM N φ hr]
  have hite : (if M ∣ (N + r + 1) then (1 : ℝ) else 0) = 1 ↔ M ∣ (N + r + 1) := by
    by_cases hd : M ∣ (N + r + 1) <;> simp [hd]
  rw [hite]
  constructor
  · rintro ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_mul : k * M = N + r + 1 := by linarith
    exact ⟨k, hk_pos, by omega, by omega⟩
  · rintro ⟨k, _, _, heq⟩
    have hlt : N < k * M := by omega
    refine ⟨k, ?_⟩
    rw [mul_comm]
    omega

/-- Whenever entry `(0, 2r)` of `HarmonicBalance.aliasingMatrix` equals `1` (for `1 ≤ M`), the
collocation count satisfies `M ≤ φ * N`. -/
theorem le_of_aliasingMatrix_zero_two_mul_eq_one {M : ℕ} (hM : 1 ≤ M) (N φ : ℕ) {r : ℕ}
    (hr : r < (φ - 1) * N)
    (heq : aliasingMatrix M N φ 0 ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 1) :
    M ≤ φ * N := by
  obtain ⟨k, hk₁, hk₂, _⟩ := (aliasingMatrix_zero_two_mul_eq_one_iff hM N φ hr).mp heq
  exact le_trans (Nat.le_mul_of_pos_left M hk₁) hk₂

/-- Entry `(0, 2r)` of `HarmonicBalance.aliasingMatrix` vanishes whenever `φ * N < M`. -/
theorem aliasingMatrix_zero_two_mul_eq_zero_of_lt {M N φ : ℕ} {r : ℕ}
    (hr : r < (φ - 1) * N) (hM : φ * N < M) :
    aliasingMatrix M N φ 0 ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 := by
  have hle : N + r + 1 ≤ φ * N := (pos_of_lt_sub_one_mul hr).2.2
  have hM1 : 1 ≤ M := by omega
  have hndvd : ¬ (M ∣ (N + r + 1)) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [aliasingMatrix_zero_two_mul_eq_ite hM1 N φ hr]
  simp [hndvd]

/-! #### Case 2: `i = 0`, `j = 2 * r + 1` (1-based `i₁ = 1`, `j₁ = 2r + 2` even) -/

/-- Repaired entry `(0, 2r + 1)` formula for `HarmonicBalance.aliasingMatrix`:
`(1 / M) * ∑ m, sin ((N + r + 1) * collocationAngle M m)`. -/
theorem aliasingMatrix_zero_two_mul_add_one (M N φ : ℕ) {r : ℕ} (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ 0 ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (1 / (M : ℝ)) *
        ∑ m : Fin M, Real.sin (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  rw [aliasingMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [collocationPinv_zero, higherHarmonicMatrix_odd M N φ m hr]

/-- Entry `(0, 2r + 1)` of `HarmonicBalance.aliasingMatrix` vanishes unconditionally for all
`M`. -/
theorem aliasingMatrix_zero_two_mul_add_one_eq_zero (M N φ : ℕ) {r : ℕ}
    (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ 0 ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 := by
  rw [aliasingMatrix_zero_two_mul_add_one M N φ hr, sum_sin_nat_mul_collocationAngle, mul_zero]

/-! #### Case 3: `i = 2 * p`, `j = 2 * r` (1-based `i₁ = 2p + 1 ≥ 3` odd, `j₁ = 2r + 1` odd) -/

/-- Entry `(2p, 2r)` (`1 ≤ p ≤ N`) of `HarmonicBalance.aliasingMatrix` equals
`(2 / M) * ∑ m, sin (p * θ_m) * cos ((N + r + 1) * θ_m)`. -/
theorem aliasingMatrix_two_mul_two_mul (M : ℕ) {N φ p r : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ N)
    (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (2 / (M : ℝ)) *
        ∑ m : Fin M,
          Real.sin ((p : ℝ) * collocationAngle M m) *
            Real.cos (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  rw [aliasingMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [collocationPinv_two_mul M hp₁ hp₂ m, higherHarmonicMatrix_even M N φ m hr, mul_assoc]

/-- Entry `(2p, 2r)` (`1 ≤ p ≤ N`) of `HarmonicBalance.aliasingMatrix` vanishes unconditionally
for all `M`. -/
theorem aliasingMatrix_two_mul_two_mul_eq_zero (M : ℕ) {N φ p r : ℕ} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 := by
  rw [aliasingMatrix_two_mul_two_mul M hp₁ hp₂ hr, two_div_mul_sum_sin_mul_cos_nat]

/-! #### Case 4: `i = 2 * p`, `j = 2 * r + 1` (1-based `i₁ = 2p + 1 ≥ 3` odd, `j₁ = 2r + 2` even) -/

/-- Entry `(2p, 2r + 1)` (`1 ≤ p ≤ N`) of `HarmonicBalance.aliasingMatrix` equals
`(2 / M) * ∑ m, sin (p * θ_m) * sin ((N + r + 1) * θ_m)`. -/
theorem aliasingMatrix_two_mul_two_mul_add_one (M : ℕ) {N φ p r : ℕ} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (2 / (M : ℝ)) *
        ∑ m : Fin M,
          Real.sin ((p : ℝ) * collocationAngle M m) *
            Real.sin (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  rw [aliasingMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [collocationPinv_two_mul M hp₁ hp₂ m, higherHarmonicMatrix_odd M N φ m hr, mul_assoc]

/-- Closed-form divisibility formula for entry `(2p, 2r + 1)` (`1 ≤ p ≤ N`) when `1 ≤ M`. -/
theorem aliasingMatrix_two_mul_two_mul_add_one_eq_ite {M : ℕ} (hM : 1 ≤ M) {N φ p r : ℕ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (if (M : ℤ) ∣ ((N : ℤ) + r + 1 - p) then (1 : ℝ) else 0) -
        (if M ∣ (p + N + r + 1) then (1 : ℝ) else 0) := by
  rw [aliasingMatrix_two_mul_two_mul_add_one M hp₁ hp₂ hr,
    two_div_mul_sum_sin_mul_sin_nat hM p (N + r + 1)]
  simp only [int_dvd_sub_flip]
  rw [show p + (N + r + 1) = p + N + r + 1 by omega]

/-- Under `2 * N + 1 ≤ M`, entry `(2p, 2r + 1)` (`1 ≤ p ≤ N`) equals `-1` if and only if
there exists `k ≥ 1` with `k * M ≤ (φ + 1) * N` and
`(2 * p + 1) + (2 * r + 2) = 2 * (k * M - N) + 1`. -/
theorem aliasingMatrix_two_mul_two_mul_add_one_eq_neg_one_iff {M N φ p r : ℕ}
    (hMN : 2 * N + 1 ≤ M) (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = -1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k * M ≤ (φ + 1) * N ∧
        (2 * p + 1) + (2 * r + 2) = 2 * (k * M - N) + 1 := by
  have hM1 : 1 ≤ M := by omega
  rw [aliasingMatrix_two_mul_two_mul_add_one_eq_ite hM1 hp₁ hp₂ hr,
    ite_sub_ite_eq_neg_one_iff (not_dvd_diff_and_add hMN hp₁ hp₂), dvd_add_harm_iff hp₂ hr]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  omega

/-- Under `2 * N + 1 ≤ M`, entry `(2p, 2r + 1)` (`1 ≤ p ≤ N`) equals `1` if and only if
there exists `k ≥ 1` with `k * M ≤ φ * N - 1` and
`(2 * r + 2 : ℤ) - (2 * p + 1 : ℤ) = 2 * ((k * M : ℤ) - N) - 1`. -/
theorem aliasingMatrix_two_mul_two_mul_add_one_eq_one_iff {M N φ p r : ℕ}
    (hMN : 2 * N + 1 ≤ M) (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k * M ≤ φ * N - 1 ∧
        ((2 * r + 2 : ℤ) - (2 * p + 1 : ℤ)) = 2 * ((k * M : ℤ) - N) - 1 := by
  have hM1 : 1 ≤ M := by omega
  rw [aliasingMatrix_two_mul_two_mul_add_one_eq_ite hM1 hp₁ hp₂ hr,
    ite_sub_ite_eq_one_iff (not_dvd_diff_and_add hMN hp₁ hp₂), dvd_sub_harm_iff hp₁ hp₂ hr]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push_cast
  omega

/-- Entry `(2p, 2r + 1)` (`1 ≤ p ≤ N`) vanishes whenever `(φ + 1) * N < M`. -/
theorem aliasingMatrix_two_mul_two_mul_add_one_eq_zero_of_lt {M N φ p r : ℕ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) (hM : (φ + 1) * N < M) :
    aliasingMatrix M N φ ⟨2 * p, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 := by
  obtain ⟨hM1, hndvd_sub, hndvd_add⟩ := not_dvd_diff_and_add_of_lt hp₁ hp₂ hr hM
  rw [aliasingMatrix_two_mul_two_mul_add_one_eq_ite hM1 hp₁ hp₂ hr]
  simp [hndvd_sub, hndvd_add]

/-! #### Case 5: `i = 2 * p - 1`, `j = 2 * r` (1-based `i₁ = 2p ≥ 2` even, `j₁ = 2r + 1` odd) -/

/-- Entry `(2p - 1, 2r)` (`1 ≤ p ≤ N`) of `HarmonicBalance.aliasingMatrix` equals
`(2 / M) * ∑ m, cos (p * θ_m) * cos ((N + r + 1) * θ_m)`. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul (M : ℕ) {N φ p r : ℕ} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (2 / (M : ℝ)) *
        ∑ m : Fin M,
          Real.cos ((p : ℝ) * collocationAngle M m) *
            Real.cos (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  rw [aliasingMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [collocationPinv_two_mul_sub_one M hp₁ hp₂ m, higherHarmonicMatrix_even M N φ m hr, mul_assoc]

/-- Closed-form divisibility formula for entry `(2p - 1, 2r)` (`1 ≤ p ≤ N`) when `1 ≤ M`. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_eq_ite {M : ℕ} (hM : 1 ≤ M) {N φ p r : ℕ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (if (M : ℤ) ∣ ((N : ℤ) + r + 1 - p) then (1 : ℝ) else 0) +
        (if M ∣ (p + N + r + 1) then (1 : ℝ) else 0) := by
  rw [aliasingMatrix_two_mul_sub_one_two_mul M hp₁ hp₂ hr,
    two_div_mul_sum_cos_mul_cos_nat hM p (N + r + 1)]
  simp only [int_dvd_sub_flip]
  rw [show p + (N + r + 1) = p + N + r + 1 by omega]

/-- Under `2 * N + 1 ≤ M`, entry `(2p - 1, 2r)` (`1 ≤ p ≤ N`) equals `1` if and only if
either the sum resonance (`i + j = 2(kM - N) - 1`, `kM ≤ (φ + 1)N`) or the difference resonance
(`j - i = 2(kM - N) - 1`, `kM ≤ φN - 1`) holds. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_eq_one_iff {M N φ p r : ℕ}
    (hMN : 2 * N + 1 ≤ M) (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 1 ↔
      (∃ k : ℕ, 1 ≤ k ∧ k * M ≤ (φ + 1) * N ∧
        2 * p + (2 * r + 1) = 2 * (k * M - N) - 1) ∨
      (∃ k : ℕ, 1 ≤ k ∧ k * M ≤ φ * N - 1 ∧
        ((2 * r + 1 : ℤ) - (2 * p : ℤ)) = 2 * ((k * M : ℤ) - N) - 1) := by
  have hM1 : 1 ≤ M := by omega
  rw [aliasingMatrix_two_mul_sub_one_two_mul_eq_ite hM1 hp₁ hp₂ hr,
    ite_add_ite_eq_one_iff (not_dvd_diff_and_add hMN hp₁ hp₂), or_comm,
    dvd_add_harm_iff hp₂ hr, dvd_sub_harm_iff hp₁ hp₂ hr]
  refine or_congr ?_ ?_
  · refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    omega
  · refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    push_cast
    omega

/-- For `1 ≤ M`, entry `(2p - 1, 2r)` (`1 ≤ p ≤ N`) vanishes if and only if neither the sum
resonance (`i + j = 2(kM - N) - 1`, `kM ≤ (φ + 1)N`) nor the difference resonance
(`j - i = 2(kM - N) - 1`, `kM ≤ φN - 1`) holds. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) {N φ p r : ℕ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 ↔
      ¬ (∃ k : ℕ, 1 ≤ k ∧ k * M ≤ (φ + 1) * N ∧
          2 * p + (2 * r + 1) = 2 * (k * M - N) - 1) ∧
      ¬ (∃ k : ℕ, 1 ≤ k ∧ k * M ≤ φ * N - 1 ∧
          ((2 * r + 1 : ℤ) - (2 * p : ℤ)) = 2 * ((k * M : ℤ) - N) - 1) := by
  rw [aliasingMatrix_two_mul_sub_one_two_mul_eq_ite hM hp₁ hp₂ hr]
  have hsum_iff :
      (if (M : ℤ) ∣ ((N : ℤ) + r + 1 - p) then (1 : ℝ) else 0) +
        (if M ∣ (p + N + r + 1) then (1 : ℝ) else 0) = 0 ↔
      ¬ (M ∣ (p + N + r + 1)) ∧ ¬ ((M : ℤ) ∣ ((N : ℤ) + r + 1 - p)) := by
    split_ifs <;> simp_all
  rw [hsum_iff, dvd_add_harm_iff hp₂ hr, dvd_sub_harm_iff hp₁ hp₂ hr]
  refine and_congr (not_congr ?_) (not_congr ?_)
  · refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    omega
  · refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    push_cast
    omega

/-- Under `2 * N + 1 ≤ M`, entry `(2p - 1, 2r)` (`1 ≤ p ≤ N`) takes values only in `{0, 1}`. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_or_one {M N φ p r : ℕ}
    (hMN : 2 * N + 1 ≤ M) (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 ∨
      aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 1 := by
  have hM1 : 1 ≤ M := by omega
  have hnot := not_dvd_diff_and_add (r := r) hMN hp₁ hp₂
  rw [aliasingMatrix_two_mul_sub_one_two_mul_eq_ite hM1 hp₁ hp₂ hr]
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ hnot
  · right; norm_num
  · right; norm_num
  · left; norm_num

/-- Entry `(2p - 1, 2r)` (`1 ≤ p ≤ N`) vanishes whenever `(φ + 1) * N < M`. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_of_lt {M N φ p r : ℕ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) (hM : (φ + 1) * N < M) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 := by
  obtain ⟨hM1, hndvd_sub, hndvd_add⟩ := not_dvd_diff_and_add_of_lt hp₁ hp₂ hr hM
  rw [aliasingMatrix_two_mul_sub_one_two_mul_eq_ite hM1 hp₁ hp₂ hr]
  simp [hndvd_sub, hndvd_add]

/-! #### Case 6: `i = 2 * p - 1`, `j = 2 * r + 1` (1-based `2p`, `2r + 2` even) -/

/-- Entry `(2p - 1, 2r + 1)` (`1 ≤ p ≤ N`) of `HarmonicBalance.aliasingMatrix` equals
`(2 / M) * ∑ m, cos (p * θ_m) * sin ((N + r + 1) * θ_m)`. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_add_one (M : ℕ) {N φ p r : ℕ} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ =
      (2 / (M : ℝ)) *
        ∑ m : Fin M,
          Real.cos ((p : ℝ) * collocationAngle M m) *
            Real.sin (((N + r + 1 : ℕ) : ℝ) * collocationAngle M m) := by
  rw [aliasingMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [collocationPinv_two_mul_sub_one M hp₁ hp₂ m, higherHarmonicMatrix_odd M N φ m hr, mul_assoc]

/-- Entry `(2p - 1, 2r + 1)` (`1 ≤ p ≤ N`) of `HarmonicBalance.aliasingMatrix` vanishes
unconditionally for all `M`. -/
theorem aliasingMatrix_two_mul_sub_one_two_mul_add_one_eq_zero (M : ℕ) {N φ p r : ℕ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ N) (hr : r < (φ - 1) * N) :
    aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩
        ⟨2 * r + 1, by have h := mul_assoc 2 (φ - 1) N; omega⟩ = 0 := by
  rw [aliasingMatrix_two_mul_sub_one_two_mul_add_one M hp₁ hp₂ hr]
  simp_rw [mul_comm (Real.cos _) (Real.sin _)]
  exact two_div_mul_sum_sin_mul_cos_nat M (N + r + 1) p

end EntryFormulas

/-! ### 4. Vanishing and Sharpness of the Aliasing Matrix -/

section VanishingAndSharpness

/-- **Vanishing of the aliasing matrix**: if `(φ + 1) * N < M`, then `aliasingMatrix M N φ = 0`. -/
theorem aliasingMatrix_eq_zero_of_lt {M N φ : ℕ} (hM : (φ + 1) * N < M) :
    aliasingMatrix M N φ = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have hr : j.val / 2 < (φ - 1) * N := by
    have hj : j.val < 2 * ((φ - 1) * N) := by simpa [mul_assoc] using j.isLt
    omega
  have hbounds := pos_of_lt_sub_one_mul hr
  have hM_phi : φ * N < M := by nlinarith
  have hmul_j : 2 * (φ - 1) * N = 2 * ((φ - 1) * N) := mul_assoc 2 (φ - 1) N
  by_cases hj : j.val % 2 = 0
  · have hj_eq : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    by_cases hi0 : i.val = 0
    · rw [show i = 0 from Fin.ext hi0]
      exact aliasingMatrix_zero_two_mul_eq_zero_of_lt hr hM_phi
    · by_cases hi1 : i.val % 2 = 1
      · have hp₁ : 1 ≤ (i.val + 1) / 2 := by omega
        have hp₂ : (i.val + 1) / 2 ≤ N := by have := i.isLt; omega
        have hi_eq : i = ⟨2 * ((i.val + 1) / 2) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq]
        exact aliasingMatrix_two_mul_sub_one_two_mul_eq_zero_of_lt hp₁ hp₂ hr hM
      · have hp₁ : 1 ≤ i.val / 2 := by omega
        have hp₂ : i.val / 2 ≤ N := by have := i.isLt; omega
        have hi_eq : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq]
        exact aliasingMatrix_two_mul_two_mul_eq_zero M hp₁ hp₂ hr
  · have hj_eq : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    by_cases hi0 : i.val = 0
    · rw [show i = 0 from Fin.ext hi0]
      exact aliasingMatrix_zero_two_mul_add_one_eq_zero M N φ hr
    · by_cases hi1 : i.val % 2 = 1
      · have hp₁ : 1 ≤ (i.val + 1) / 2 := by omega
        have hp₂ : (i.val + 1) / 2 ≤ N := by have := i.isLt; omega
        have hi_eq : i = ⟨2 * ((i.val + 1) / 2) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq]
        exact aliasingMatrix_two_mul_sub_one_two_mul_add_one_eq_zero M hp₁ hp₂ hr
      · have hp₁ : 1 ≤ i.val / 2 := by omega
        have hp₂ : i.val / 2 ≤ N := by have := i.isLt; omega
        have hi_eq : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq]
        exact aliasingMatrix_two_mul_two_mul_add_one_eq_zero_of_lt hp₁ hp₂ hr hM

/-- Sharpness of the aliasing matrix vanishing threshold: whenever `2 * N + 1 ≤ M` and
`M ≤ (φ + 1) * N`, `aliasingMatrix M N φ` has a nonzero entry (equal to `1` in an even-row,
odd-column position) and hence `aliasingMatrix M N φ ≠ 0`. -/
theorem aliasingMatrix_ne_zero_of_le {M N φ : ℕ} (hMN : 2 * N + 1 ≤ M) (hM : M ≤ (φ + 1) * N) :
    aliasingMatrix M N φ ≠ 0 := by
  have hN : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, mul_zero] at hMN hM
    omega
  have hφ : 2 ≤ φ := by
    by_contra hlt
    have hφ1 : φ ≤ 1 := by omega
    have hle2 : (φ + 1) * N ≤ 2 * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hmul_sub : (φ - 1) * N + N = φ * N := by
    zify [show 1 ≤ φ by omega]
    ring
  have hsub_pos : 1 ≤ (φ - 1) * N := by nlinarith
  let p : ℕ := if M ≤ φ * N + 1 then 1 else M - φ * N
  let r : ℕ := if M ≤ φ * N + 1 then M - N - 2 else (φ - 1) * N - 1
  have hp₁ : 1 ≤ p := by
    dsimp only [p]
    split_ifs <;> omega
  have hp₂ : p ≤ N := by
    dsimp only [p]
    split_ifs
    · exact hN
    · have hadd : (φ + 1) * N = φ * N + N := by ring
      omega
  have hr : r < (φ - 1) * N := by
    dsimp only [r]
    split_ifs <;> omega
  have hsum : p + N + r + 1 = M := by
    dsimp only [p, r]
    split_ifs <;> omega
  have hM1 : 1 ≤ M := by omega
  have hentry := aliasingMatrix_two_mul_sub_one_two_mul_eq_ite hM1 hp₁ hp₂ hr
  have hdvd : M ∣ (p + N + r + 1) := by
    rw [hsum]
  have hmul_r : 2 * (φ - 1) * N = 2 * ((φ - 1) * N) := mul_assoc 2 (φ - 1) N
  have hpos_entry :
      0 < aliasingMatrix M N φ ⟨2 * p - 1, by omega⟩ ⟨2 * r, by omega⟩ := by
    rw [hentry]
    simp only [hdvd, ↓reduceIte]
    split_ifs <;> norm_num
  intro hzero
  rw [hzero, Matrix.zero_apply] at hpos_entry
  exact lt_irrefl 0 hpos_entry

/-- Exact characterization of aliasing matrix vanishing: for `2 * N + 1 ≤ M`,
`aliasingMatrix M N φ = 0 ↔ (φ + 1) * N < M`. -/
theorem aliasingMatrix_eq_zero_iff {M N φ : ℕ} (hMN : 2 * N + 1 ≤ M) :
    aliasingMatrix M N φ = 0 ↔ (φ + 1) * N < M := by
  constructor
  · intro hzero
    by_contra hle
    exact aliasingMatrix_ne_zero_of_le hMN (not_lt.mp hle) hzero
  · exact aliasingMatrix_eq_zero_of_lt

end VanishingAndSharpness

/-! ### 5. Compiling Errata Counterexamples -/

section Errata

/-- Half-integer-frequency sine average
`(1 / M) * ∑ m, sin ((N + (jOneBased + 1) / 2) * collocationAngle M m)` using the shifted
frequency `N + (jOneBased + 1) / 2` rather than `N + jOneBased / 2`. -/
noncomputable def table1Row4PrintedFormula (M N jOneBased : ℕ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ m : Fin M,
      Real.sin (((N : ℝ) + ((jOneBased : ℝ) + 1) / 2) * collocationAngle M m)

/-- Defining formula for `HarmonicBalance.table1Row4PrintedFormula` as a function of
`jOneBased`. -/
theorem table1Row4PrintedFormula_def (M N : ℕ) :
    table1Row4PrintedFormula M N = fun jOneBased : ℕ ↦
      (1 / (M : ℝ)) *
        ∑ m : Fin M,
          Real.sin (((N : ℝ) + ((jOneBased : ℝ) + 1) / 2) * collocationAngle M m) := rfl

/-- Pointwise evaluation formula for `HarmonicBalance.table1Row4PrintedFormula`. -/
@[simp, grind =]
theorem table1Row4PrintedFormula_apply (M N jOneBased : ℕ) :
    table1Row4PrintedFormula M N jOneBased =
      (1 / (M : ℝ)) *
        ∑ m : Fin M,
          Real.sin (((N : ℝ) + ((jOneBased : ℝ) + 1) / 2) * collocationAngle M m) := rfl

/-- Explicit discrepancy witness on `M = 3`, `N = 1`, `φ = 3` (satisfying `1 ≤ N`, `2 ≤ φ`, and
`2 * N + 1 ≤ M`) and $1$-based even column `jOneBased = 2` ($0$-based `⟨1, _⟩`):
`table1Row4PrintedFormula 3 1 2` evaluates to `-(Real.sqrt 3) / 3`, whereas the true matrix entry
`aliasingMatrix 3 1 3 0 ⟨1, by decide⟩` is `0`. -/
theorem erratum_table1_row4_counterexample :
    table1Row4PrintedFormula 3 1 2 = -(Real.sqrt 3) / 3 ∧
      aliasingMatrix 3 1 3 0 ⟨1, by decide⟩ = 0 ∧
      table1Row4PrintedFormula 3 1 2 ≠ aliasingMatrix 3 1 3 0 ⟨1, by decide⟩ := by
  have hprinted : table1Row4PrintedFormula 3 1 2 = -(Real.sqrt 3) / 3 := by
    rw [table1Row4PrintedFormula_apply, Fin.sum_univ_three]
    have h0 : collocationAngle 3 0 = 0 := collocationAngle_zero 3
    have h1 : collocationAngle 3 1 = 2 * Real.pi / 3 := by
      rw [collocationAngle_apply]
      norm_num
    have h2 : collocationAngle 3 2 = 4 * Real.pi / 3 := by
      rw [collocationAngle_apply]
      norm_num
      ring
    rw [h0, h1, h2]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hs0 : Real.sin (((1 : ℝ) + ((2 : ℝ) + 1) / 2) * 0) = 0 := by simp
    have hs1 : Real.sin (((1 : ℝ) + ((2 : ℝ) + 1) / 2) * (2 * Real.pi / 3)) =
        -(Real.sqrt 3 / 2) := by
      rw [show ((1 : ℝ) + ((2 : ℝ) + 1) / 2) * (2 * Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by
        ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    have hs2 : Real.sin (((1 : ℝ) + ((2 : ℝ) + 1) / 2) * (4 * Real.pi / 3)) =
        -(Real.sqrt 3 / 2) := by
      rw [show ((1 : ℝ) + ((2 : ℝ) + 1) / 2) * (4 * Real.pi / 3) =
          (Real.pi / 3 + Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hs0, hs1, hs2]
    norm_num
    ring
  have hactual : aliasingMatrix 3 1 3 0 ⟨1, by decide⟩ = 0 :=
    aliasingMatrix_zero_two_mul_add_one_eq_zero 3 1 3 (r := 0) (by decide)
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : -(Real.sqrt 3) / 3 ≠ 0 := by linarith
  exact ⟨hprinted, hactual, by rw [hprinted, hactual]; exact hne⟩

/-- Parity obstruction for the `(0, 2r)` cosine-aliasing resonance condition: for $1$-based row
`1` and any odd $1$-based column `j₁`, the equation `(1 : ℤ) + j₁ = 2 * ((k : ℤ) * M - N) - 1`
has even LHS and odd RHS, so it can never hold. -/
theorem erratum_item1_parity_impossibility :
    ∀ M N j₁ k : ℕ, j₁ % 2 = 1 → (1 : ℤ) + j₁ ≠ 2 * ((k : ℤ) * M - N) - 1 := by
  intro M N j₁ k hj₁ heq
  omega

/-- Explicit resonance parity witness on `M = 3`, `N = 1`, `φ = 3` (`2 * N + 1 ≤ M`,
`M ≤ φ * N`), $1$-based odd column `j₁ = 3` ($0$-based `⟨2, _⟩`), and `k = 1`
(`1 ≤ k ∧ k * M ≤ φ * N`): `aliasingMatrix 3 1 3 0 ⟨2, by decide⟩` equals `1`, while
`(1 : ℤ) + 3 = 2 * ((1 : ℤ) * 3 - 1) - 1` fails and `(1 : ℤ) + 3 = 2 * ((1 : ℤ) * 3 - 1)`
holds. -/
theorem erratum_item1_counterexample :
    aliasingMatrix 3 1 3 0 ⟨2, by decide⟩ = 1 ∧
      (1 : ℤ) + 3 ≠ 2 * ((1 : ℤ) * 3 - 1) - 1 ∧
      (1 : ℤ) + 3 = 2 * ((1 : ℤ) * 3 - 1) := by
  have hval : aliasingMatrix 3 1 3 0 ⟨2, by decide⟩ = 1 := by
    have hite := aliasingMatrix_zero_two_mul_eq_ite (M := 3) (by decide) 1 3 (r := 1) (by decide)
    have hfin : (⟨2, by decide⟩ : Fin (2 * (3 - 1) * 1)) =
        ⟨2 * 1, by have h := mul_assoc 2 (3 - 1) 1; omega⟩ := rfl
    rw [hfin, hite]
    simp
  refine ⟨hval, ?_, ?_⟩ <;> norm_num

end Errata

end Papers.arxiv_2203_02990.HarmonicBalance

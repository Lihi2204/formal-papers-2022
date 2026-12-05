module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Dimitrov, "New Classes of Binary
   Sequences with High Merit Factor", arXiv:2206.12070 (v1), https://arxiv.org/abs/2206.12070.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12070.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Pair Flips and Sidelobe Energy Updates for `arXiv:2206.12070v1`

This module formalizes the symmetric coordinate-pair flip theory of Section V of Miroslav
Dimitrov, *"New Classes of Binary Sequences with High Merit
Factor"* (`arXiv:2206.12070v1`), establishing skew-symmetry and restriction-class preservation,
pointwise reversed-autocorrelation differences, and the linear-time sidelobe energy update under
$B^q$. Search-step soundness and termination for Algorithm 1 are proved in `MeritFactorSearch`.

## Main declarations

1. **Symmetry and restriction-class preservation**:
   - `isSkewSymmetricSeq_flipSymmetricPair`: flipping coordinates $(q, n - 1 - q)$ for $q < n / 2$
     preserves skew-symmetry.
   - `flipSymmetricPair_mem_restrictionClass`, `flipSymmetricPair_mem_skewRestrictionClass`,
     `flipSymmetricPair_mem_compositionSkewClass`, `flipSymmetricPair_mem_fixedPartCountSkewClass`:
     flipping free coordinates $k \le q < n / 2$ preserves prefix restriction and composition
     subclasses.
2. **Pointwise reversed-autocorrelation difference**:
   - `revAutocorr_flipSymmetricPair_sub`: unified two-indicator formula for
     $\hat{C}_{r-1}(B^q) - \hat{C}_{r-1}(B)$ at odd 1-indexed shifts $1 \le r < n$.
   - `revAutocorr_flipSymmetricPair_sub_of_le`, `revAutocorr_flipSymmetricPair_sub_mid_of_eq`,
     `revAutocorr_flipSymmetricPair_sub_mid_of_ne`, `revAutocorr_flipSymmetricPair_sub_tail_of_eq`,
     `revAutocorr_flipSymmetricPair_sub_tail_of_ne`: explicit closed forms across the five index
     regimes.
3. **Sidelobe energy update under symmetric pair flips**:
   - `sidelobeEnergy_flipSymmetricPair`: repaired 1-indexed odd-$r$ energy update formula for
     $\mathbb{E}(B^q)$.
   - `sidelobeEnergy_flipSymmetricPair_even`: equivalent 0-indexed even-$u$ energy update formula
     expressed via `sidelobeArray B`.
   - `theorem1_unrestricted_eq4_counterexample`: concrete `barkerFiveSeq` counterexample ($n = 5$,
     $q = 0$) showing that omitting parity filtering in the printed display yields $42 \ne 10$
     (1-indexed) and $82 \ne 10$ or $26 \ne 10$ (0-indexed).

## Source correspondence

- `\label{theorem:meritFactor}` and `\label{theorem1:property3}` (Section V, L405–416):
  `isSkewSymmetricSeq_flipSymmetricPair`, `revAutocorr_flipSymmetricPair_sub`,
  `sidelobeEnergy_flipSymmetricPair`, `sidelobeEnergy_flipSymmetricPair_even`,
  `theorem1_unrestricted_eq4_counterexample`.

## Formalization Notes

In `arXiv:2206.12070v1`, display `\label{theorem1:property3}` omits the odd-index condition on the
1-indexed summation variable $r$ (corresponding to the even 0-indexed sidelobe positions where a
skew-symmetric sequence can have nonzero reversed autocorrelations; for even $r$, both
$\hat{C}_{r-1}(B) = 0$ and $\hat{C}_{r-1}(B^q) = 0$, whereas the printed summands contribute $+16$
or $+32$). On the length-$5$ skew-symmetric Barker sequence $B = (1, 1, 1, -1, 1)$ at $q = 0$,
$\mathbb{E}(B^0) = 10$, while the literal un-parity-restricted sums evaluate to $42$ (1-indexed)
and $82$ or $26$ (0-indexed); see `theorem1_unrestricted_eq4_counterexample`. Also, $\kappa$ in
`\label{theorem1:property3}` writes $L[q]$ for the $q$-th coordinate $B[q]$ ($q < l$).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_12070

open CodingTheory

/-! ### 1. Symmetry and Restriction-Class Preservation Under `flipSymmetricPair` -/

/-- Flipping coordinate $q$ negates the entry at index $q$. -/
theorem flipSymmetricPair_eq_neg_left {n : ℕ} (B : Fin n → ℤ) {q : ℕ} (i : Fin n)
    (hi : i.1 = q) : flipSymmetricPair B q i = -B i := by
  rw [flipSymmetricPair_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hi) h]

/-- Flipping the symmetric pair $(q, n - 1 - q)$ negates the entry at index $n - 1 - q$. -/
theorem flipSymmetricPair_eq_neg_right {n : ℕ} (B : Fin n → ℤ) {q : ℕ} (i : Fin n)
    (hi : i.1 = n - 1 - q) : flipSymmetricPair B q i = -B i := by
  rw [flipSymmetricPair_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hi) h]

/-- Coordinates outside $\{q, n - 1 - q\}$ are unchanged by `flipSymmetricPair B q`. -/
theorem flipSymmetricPair_of_ne {n : ℕ} (B : Fin n → ℤ) {q : ℕ} (i : Fin n)
    (h1 : i.1 ≠ q) (h2 : i.1 ≠ n - 1 - q) : flipSymmetricPair B q i = B i := by
  rw [flipSymmetricPair_apply, ite_eq_right_iff.mpr]
  rintro (hq | hq')
  · exact absurd hq h1
  · exact absurd hq' h2

/-- Flipping a symmetric coordinate pair $(q, n - 1 - q)$ with $q < n / 2$ preserves
skew-symmetry. -/
theorem isSkewSymmetricSeq_flipSymmetricPair {n : ℕ} {B : Fin n → ℤ}
    (hB : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) :
    IsSkewSymmetricSeq (flipSymmetricPair B q) := by
  rw [isSkewSymmetricSeq_iff] at hB ⊢
  rcases hB with ⟨⟨l, hl⟩, hsym⟩
  refine ⟨⟨l, hl⟩, fun i hi ↦ ?_⟩
  have hsym_i := hsym i hi
  by_cases hiq : i = l - q
  · rw [flipSymmetricPair_eq_neg_right B _ (by dsimp; omega),
      flipSymmetricPair_eq_neg_left B _ (by dsimp; omega), hsym_i]
    ring
  · rw [flipSymmetricPair_of_ne B _ (by dsimp; omega) (by dsimp; omega),
      flipSymmetricPair_of_ne B _ (by dsimp; omega) (by dsimp; omega)]
    exact hsym_i

/-- Flipping a symmetric coordinate pair $(q, n - 1 - q)$ with $k \le q < n / 2$ preserves
membership in `restrictionClass n p`. -/
theorem flipSymmetricPair_mem_restrictionClass {n k : ℕ} {p : Fin k → ℤ} {B : Fin n → ℤ}
    (hB : B ∈ restrictionClass n p) {q : ℕ} (hkq : k ≤ q) (hq : q < n / 2) :
    flipSymmetricPair B q ∈ restrictionClass n p := by
  rw [mem_restrictionClass_iff] at hB ⊢
  refine ⟨isBinarySeq_flipSymmetricPair hB.1 q, fun i hi ↦ ?_⟩
  rw [flipSymmetricPair_of_ne B ⟨i.1, hi⟩ (by dsimp; omega) (by dsimp; omega)]
  exact hB.2 i hi

/-- Flipping a symmetric coordinate pair $(q, n - 1 - q)$ with $k \le q < n / 2$ preserves
membership in `skewRestrictionClass n p`. -/
theorem flipSymmetricPair_mem_skewRestrictionClass {n k : ℕ} {p : Fin k → ℤ} {B : Fin n → ℤ}
    (hB : B ∈ skewRestrictionClass n p) {q : ℕ} (hkq : k ≤ q) (hq : q < n / 2) :
    flipSymmetricPair B q ∈ skewRestrictionClass n p := by
  rw [mem_skewRestrictionClass_iff] at hB ⊢
  exact ⟨flipSymmetricPair_mem_restrictionClass hB.1 hkq hq,
    isSkewSymmetricSeq_flipSymmetricPair hB.2 hq⟩

/-- Flipping a symmetric coordinate pair $(q, n - 1 - q)$ with $k \le q < n / 2$ preserves
membership in `compositionSkewClass n c`. -/
theorem flipSymmetricPair_mem_compositionSkewClass {n k : ℕ} {c : Composition k}
    {B : Fin n → ℤ} (hB : B ∈ compositionSkewClass n c) {q : ℕ} (hkq : k ≤ q)
    (hq : q < n / 2) :
    flipSymmetricPair B q ∈ compositionSkewClass n c := by
  rw [mem_compositionSkewClass_iff] at hB ⊢
  rcases hB with ⟨a, ha, hBa⟩
  exact ⟨a, ha, flipSymmetricPair_mem_skewRestrictionClass hBa hkq hq⟩

/-- Flipping a symmetric coordinate pair $(q, n - 1 - q)$ with $k \le q < n / 2$ preserves
membership in `fixedPartCountSkewClass n k m`. -/
theorem flipSymmetricPair_mem_fixedPartCountSkewClass {n k m : ℕ} {B : Fin n → ℤ}
    (hB : B ∈ fixedPartCountSkewClass n k m) {q : ℕ} (hkq : k ≤ q) (hq : q < n / 2) :
    flipSymmetricPair B q ∈ fixedPartCountSkewClass n k m := by
  rw [mem_fixedPartCountSkewClass_iff] at hB ⊢
  rcases hB with ⟨c, hc, hBc⟩
  exact ⟨c, hc, flipSymmetricPair_mem_compositionSkewClass hBc hkq hq⟩

/-! ### 2. Pointwise Reversed-Autocorrelation Difference Under `flipSymmetricPair` -/

private theorem revAutocorr_sub_one_eq_sum {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    revAutocorr B (r - 1) =
      ∑ j : Fin r, B ⟨j.1, by omega⟩ * B ⟨j.1 + (n - r), by omega⟩ := by
  rw [revAutocorr_eq_sum B (by omega)]
  let e : Fin r ≃ Fin (r - 1 + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (⟨(e j).1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ := rfl
  have h2 :
      (⟨(e j).1 + (n - 1 - (r - 1)), by omega⟩ : Fin n) = ⟨j.1 + (n - r), by omega⟩ := by
    apply Fin.ext
    dsimp [e]
    omega
  rw [h1, h2]

private def flipCoordDelta {n : ℕ} (B : Fin n → ℤ) (q : ℕ) (i : Fin n) : ℤ :=
  flipSymmetricPair B q i - B i

private theorem flipSymmetricPair_eq_add_delta {n : ℕ} (B : Fin n → ℤ) (q : ℕ) (i : Fin n) :
    flipSymmetricPair B q i = B i + flipCoordDelta B q i := by
  dsimp [flipCoordDelta]
  ring

private theorem flipCoordDelta_eq_ite_add_ite {n : ℕ} (B : Fin n → ℤ) {q : ℕ}
    (hq : q < n / 2) (i : Fin n) :
    flipCoordDelta B q i =
      (if i.1 = q then -2 * B i else 0) +
        (if i.1 = n - 1 - q then -2 * B i else 0) := by
  dsimp [flipCoordDelta]
  rw [flipSymmetricPair_apply]
  split_ifs <;> omega

private theorem sum_fin_ite_eq {r : ℕ} (k : ℕ) (f : Fin r → ℤ) :
    (∑ j : Fin r, if j.1 = k then f j else 0) =
      if hk : k < r then f ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · refine (Finset.sum_eq_single ⟨k, hk⟩ ?_ ?_).trans ?_
    · intro j _ hj
      have hjne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hjne
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjne : j.1 ≠ k := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hjne

private theorem sum_fin_ite_add_eq {r : ℕ} (s k : ℕ) (f : Fin r → ℤ) :
    (∑ j : Fin r, if j.1 + s = k then f j else 0) =
      if hk : s ≤ k ∧ k - s < r then f ⟨k - s, hk.2⟩ else 0 := by
  split_ifs with hk
  · have hcongr :
        (∑ j : Fin r, if j.1 + s = k then f j else 0) =
          ∑ j : Fin r, if j.1 = k - s then f j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (j.1 + s = k) ↔ (j.1 = k - s) := by omega
      simp [heq]
    rw [hcongr, sum_fin_ite_eq]
    simp [hk.2]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjne : j.1 + s ≠ k := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hjne

private theorem sum_flipCoordDelta_mul_delta {n : ℕ} (B : Fin n → ℤ) {q : ℕ}
    (hq : q < n / 2) {r : ℕ} (hrn : r < n) :
    (∑ j : Fin r,
        flipCoordDelta B q ⟨j.1, by omega⟩ *
          flipCoordDelta B q ⟨j.1 + (n - r), by omega⟩) =
      if r = 2 * q + 1 then
        4 * B ⟨q, by omega⟩ * B ⟨n - 1 - q, by omega⟩
      else 0 := by
  split_ifs with hr
  · subst hr
    have hqr : q < 2 * q + 1 := by omega
    refine (Finset.sum_eq_single ⟨q, hqr⟩ ?_ ?_).trans ?_
    · intro j _ hj
      have hjne : j.1 ≠ q := fun h ↦ hj (Fin.ext h)
      dsimp [flipCoordDelta]
      rw [flipSymmetricPair_apply, flipSymmetricPair_apply]
      split_ifs with h1 h2
      · exfalso
        dsimp only at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> omega
      · ring
      · ring
      · ring
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
    · dsimp [flipCoordDelta]
      rw [flipSymmetricPair_eq_neg_left B ⟨q, by omega⟩ rfl,
        flipSymmetricPair_eq_neg_right B ⟨q + (n - (2 * q + 1)), by omega⟩ (by dsimp; omega)]
      have hidx :
          (⟨q + (n - (2 * q + 1)), by omega⟩ : Fin n) = ⟨n - 1 - q, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx]
      ring
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp [flipCoordDelta]
    rw [flipSymmetricPair_apply, flipSymmetricPair_apply]
    split_ifs with h1 h2
    · exfalso
      dsimp only at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> omega
    · ring
    · ring
    · ring

private theorem revAutocorr_flipSymmetricPair_sub_raw {n : ℕ} (B : Fin n → ℤ) {q : ℕ}
    (hq : q < n / 2) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) =
      (if h : q < r then -2 * B ⟨q, by omega⟩ * B ⟨q + (n - r), by omega⟩ else 0) +
      (if h : n - 1 - q < r then
        -2 * B ⟨n - 1 - q, by omega⟩ * B ⟨(n - 1 - q) + (n - r), by omega⟩ else 0) +
      (if h : n - r ≤ q ∧ q - (n - r) < r then
        B ⟨q - (n - r), by omega⟩ * (-2 * B ⟨q, by omega⟩) else 0) +
      (if h : n - r ≤ n - 1 - q ∧ (n - 1 - q) - (n - r) < r then
        B ⟨(n - 1 - q) - (n - r), by omega⟩ * (-2 * B ⟨n - 1 - q, by omega⟩) else 0) +
      (if r = 2 * q + 1 then 4 * B ⟨q, by omega⟩ * B ⟨n - 1 - q, by omega⟩ else 0) := by
  rw [revAutocorr_sub_one_eq_sum (flipSymmetricPair B q) hr1 (by omega),
    revAutocorr_sub_one_eq_sum B hr1 (by omega), ← Finset.sum_sub_distrib]
  have hexpand :
      (∑ j : Fin r,
          (flipSymmetricPair B q ⟨j.1, by omega⟩ *
              flipSymmetricPair B q ⟨j.1 + (n - r), by omega⟩ -
            B ⟨j.1, by omega⟩ * B ⟨j.1 + (n - r), by omega⟩)) =
        (∑ j : Fin r, if j.1 = q then
            -2 * B ⟨j.1, by omega⟩ * B ⟨j.1 + (n - r), by omega⟩ else 0) +
        (∑ j : Fin r, if j.1 = n - 1 - q then
            -2 * B ⟨j.1, by omega⟩ * B ⟨j.1 + (n - r), by omega⟩ else 0) +
        (∑ j : Fin r, if j.1 + (n - r) = q then
            B ⟨j.1, by omega⟩ * (-2 * B ⟨j.1 + (n - r), by omega⟩) else 0) +
        (∑ j : Fin r, if j.1 + (n - r) = n - 1 - q then
            B ⟨j.1, by omega⟩ * (-2 * B ⟨j.1 + (n - r), by omega⟩) else 0) +
        (∑ j : Fin r,
            flipCoordDelta B q ⟨j.1, by omega⟩ *
              flipCoordDelta B q ⟨j.1 + (n - r), by omega⟩) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [flipSymmetricPair_eq_add_delta B q ⟨j.1, by omega⟩,
      flipSymmetricPair_eq_add_delta B q ⟨j.1 + (n - r), by omega⟩]
    have hsplit :
        (B ⟨j.1, by omega⟩ + flipCoordDelta B q ⟨j.1, by omega⟩) *
            (B ⟨j.1 + (n - r), by omega⟩ + flipCoordDelta B q ⟨j.1 + (n - r), by omega⟩) -
          B ⟨j.1, by omega⟩ * B ⟨j.1 + (n - r), by omega⟩ =
        flipCoordDelta B q ⟨j.1, by omega⟩ * B ⟨j.1 + (n - r), by omega⟩ +
          B ⟨j.1, by omega⟩ * flipCoordDelta B q ⟨j.1 + (n - r), by omega⟩ +
          flipCoordDelta B q ⟨j.1, by omega⟩ * flipCoordDelta B q ⟨j.1 + (n - r), by omega⟩ := by
      ring
    rw [hsplit]
    congr 1
    rw [flipCoordDelta_eq_ite_add_ite B hq ⟨j.1, by omega⟩,
      flipCoordDelta_eq_ite_add_ite B hq ⟨j.1 + (n - r), by omega⟩]
    dsimp only
    split_ifs <;> ring
  rw [hexpand, sum_fin_ite_eq, sum_fin_ite_eq, sum_fin_ite_add_eq, sum_fin_ite_add_eq,
    sum_flipCoordDelta_mul_delta B hq hrn]
  congr 1
  congr 1
  · congr 1
    split_ifs with h3
    · have hidx :
          (⟨q - (n - r) + (n - r), by omega⟩ : Fin n) = ⟨q, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx]
    · rfl
  · split_ifs with h4
    · have hidx :
          (⟨n - 1 - q - (n - r) + (n - r), by omega⟩ : Fin n) = ⟨n - 1 - q, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx]
    · rfl

private theorem skew_apply_sub_one_sub_q {n : ℕ} {B : Fin n → ℤ} (hB : IsSkewSymmetricSeq B)
    {q : ℕ} (hq : q < n / 2) :
    B ⟨n - 1 - q, by omega⟩ = (-1 : ℤ) ^ (n / 2 - q) * B ⟨q, by omega⟩ := by
  rw [hB.apply_sub_one_sub (by omega)]
  have hexp : n / 2 + q = (n / 2 - q) + 2 * q := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private theorem skew_apply_q_add_sub_r {n : ℕ} {B : Fin n → ℤ} (hB : IsSkewSymmetricSeq B)
    {q : ℕ} (hq : q < n / 2) {r : ℕ} (hr1 : q + 1 ≤ r) (hrn : r < n) (hr_odd : Odd r) :
    B ⟨q + (n - r), by omega⟩ = (-1 : ℤ) ^ (n / 2 - q) * B ⟨r - q - 1, by omega⟩ := by
  have hidx : (⟨q + (n - r), by omega⟩ : Fin n) = ⟨n - 1 - (r - q - 1), by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hidx, hB.apply_sub_one_sub (by omega)]
  rcases hr_odd with ⟨m, rfl⟩
  have hexp : n / 2 + (2 * m + 1 - q - 1) = (n / 2 - q) + 2 * m := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private theorem skew_mul_tail_partner {n : ℕ} {B : Fin n → ℤ} (hB : IsSkewSymmetricSeq B)
    {q : ℕ} (hq : q < n / 2) {r : ℕ} (hr_tail : n - q ≤ r) (hrn : r < n) (hr_odd : Odd r) :
    B ⟨n - 1 - q, by omega⟩ * B ⟨(n - 1 - q) + (n - r), by omega⟩ =
      B ⟨q, by omega⟩ * B ⟨q + r - n, by omega⟩ := by
  have hidx :
      (⟨(n - 1 - q) + (n - r), by omega⟩ : Fin n) = ⟨n - 1 - (q + r - n), by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hidx, skew_apply_sub_one_sub_q hB hq, hB.apply_sub_one_sub (by omega)]
  have hassoc :
      (-1 : ℤ) ^ (n / 2 - q) * B ⟨q, by omega⟩ *
          ((-1 : ℤ) ^ (n / 2 + (q + r - n)) * B ⟨q + r - n, by omega⟩) =
        ((-1 : ℤ) ^ (n / 2 - q) * (-1 : ℤ) ^ (n / 2 + (q + r - n))) *
          (B ⟨q, by omega⟩ * B ⟨q + r - n, by omega⟩) := by
    ring
  rw [hassoc, ← pow_add]
  rcases (isSkewSymmetricSeq_iff.mp hB).1 with ⟨l, hl⟩
  rcases hr_odd with ⟨m, rfl⟩
  have hexp : (n / 2 - q) + (n / 2 + (q + (2 * m + 1) - n)) = 2 * m := by omega
  rw [hexp, pow_mul]
  norm_num

/-- Pointwise difference $\hat{C}_{r-1}(B^q) - \hat{C}_{r-1}(B)$ of the reversed autocorrelation
under a symmetric coordinate-pair flip $B^q$ ($q < n / 2$) at any odd 1-indexed shift
$1 \le r < n$. -/
theorem revAutocorr_flipSymmetricPair_sub {n : ℕ} {B : Fin n → ℤ}
    (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n) (hr_odd : Odd r) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) =
      (if hr_mid : q + 1 ≤ r ∧ r ≠ 2 * q + 1 then
        -4 * B ⟨q, by omega⟩ * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r - q - 1, by omega⟩
      else 0) +
      (if hr_tail : n - q ≤ r then
        -4 * B ⟨q, by omega⟩ * B ⟨q + r - n, by omega⟩
      else 0) := by
  rw [revAutocorr_flipSymmetricPair_sub_raw B hq hr1 hrn]
  have hmid_part :
      (if h : q < r then -2 * B ⟨q, by omega⟩ * B ⟨q + (n - r), by omega⟩ else 0) +
      (if h : n - r ≤ n - 1 - q ∧ (n - 1 - q) - (n - r) < r then
        B ⟨(n - 1 - q) - (n - r), by omega⟩ * (-2 * B ⟨n - 1 - q, by omega⟩) else 0) +
      (if r = 2 * q + 1 then 4 * B ⟨q, by omega⟩ * B ⟨n - 1 - q, by omega⟩ else 0) =
      (if hr_mid : q + 1 ≤ r ∧ r ≠ 2 * q + 1 then
        -4 * B ⟨q, by omega⟩ * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r - q - 1, by omega⟩
      else 0) := by
    by_cases hqr : q + 1 ≤ r
    · have h1 : q < r := by omega
      have h4 : n - r ≤ n - 1 - q ∧ (n - 1 - q) - (n - r) < r := ⟨by omega, by omega⟩
      have hidx4 :
          (⟨(n - 1 - q) - (n - r), by omega⟩ : Fin n) = ⟨r - q - 1, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      simp only [h1, h4, and_self, dite_true, hidx4,
        skew_apply_q_add_sub_r hB_skew hq hqr hrn hr_odd,
        skew_apply_sub_one_sub_q hB_skew hq]
      by_cases hreq : r = 2 * q + 1
      · subst hreq
        have hidx_eq :
            (⟨2 * q + 1 - q - 1, by omega⟩ : Fin n) = ⟨q, by omega⟩ := by
          apply Fin.ext
          dsimp
          omega
        simp only [ite_true, ne_eq, not_true_eq_false, and_false, dite_false, hidx_eq]
        ring
      · simp only [hreq, ite_false, hqr, ne_eq, not_false_eq_true, and_self, dite_true]
        ring
    · split_ifs with ha hb hc hd <;> omega
  have htail_part :
      (if h : n - 1 - q < r then
        -2 * B ⟨n - 1 - q, by omega⟩ * B ⟨(n - 1 - q) + (n - r), by omega⟩ else 0) +
      (if h : n - r ≤ q ∧ q - (n - r) < r then
        B ⟨q - (n - r), by omega⟩ * (-2 * B ⟨q, by omega⟩) else 0) =
      (if hr_tail : n - q ≤ r then
        -4 * B ⟨q, by omega⟩ * B ⟨q + r - n, by omega⟩
      else 0) := by
    by_cases htr : n - q ≤ r
    · have h2 : n - 1 - q < r := by omega
      have h3 : n - r ≤ q ∧ q - (n - r) < r := ⟨by omega, by omega⟩
      have hidx3 :
          (⟨q - (n - r), by omega⟩ : Fin n) = ⟨q + r - n, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      simp only [h2, h3, and_self, dite_true, htr, hidx3]
      have hmul := skew_mul_tail_partner hB_skew hq htr hrn hr_odd
      linarith
    · split_ifs with ha hb hc <;> omega
  linarith

/-- For $1 \le r \le q$, flipping $(q, n - 1 - q)$ leaves $\hat{C}_{r-1}$ unchanged. -/
theorem revAutocorr_flipSymmetricPair_sub_of_le {n : ℕ} {B : Fin n → ℤ}
    (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) {r : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (hr_odd : Odd r) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) = 0 := by
  rw [revAutocorr_flipSymmetricPair_sub hB_skew hq hr1 (by omega) hr_odd]
  split_ifs with h1 h2 <;> omega

/-- At the resonant middle shift $r = 2q + 1 \le n - 1 - q$, both flipped indices collide in the
same product term and $\hat{C}_{r-1}(B^q) - \hat{C}_{r-1}(B) = 0$. -/
theorem revAutocorr_flipSymmetricPair_sub_mid_of_eq {n : ℕ} {B : Fin n → ℤ}
    (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) {r : ℕ}
    (hr1 : q + 1 ≤ r) (hr2 : r ≤ n - 1 - q) (hreq : r = 2 * q + 1) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) = 0 := by
  have hr_odd : Odd r := ⟨q, hreq⟩
  rw [revAutocorr_flipSymmetricPair_sub hB_skew hq (le_trans (Nat.le_add_left 1 q) hr1)
    (by omega) hr_odd]
  split_ifs with h1 h2 <;> omega

/-- In the middle regime $q + 1 \le r \le n - 1 - q$ with odd $r \ne 2q + 1$,
$\hat{C}_{r-1}(B^q) - \hat{C}_{r-1}(B) = -4 B_q (-1)^{\lfloor n/2 \rfloor - q} B_{r - q - 1}$. -/
theorem revAutocorr_flipSymmetricPair_sub_mid_of_ne {n : ℕ} {B : Fin n → ℤ}
    (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) {r : ℕ}
    (hr1 : q + 1 ≤ r) (hr2 : r ≤ n - 1 - q) (hr_odd : Odd r) (hrne : r ≠ 2 * q + 1) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) =
      -4 * B ⟨q, by omega⟩ * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r - q - 1, by omega⟩ := by
  rw [revAutocorr_flipSymmetricPair_sub hB_skew hq (by omega) (by omega) hr_odd]
  split_ifs with h1 h2
  · omega
  · ring
  · exfalso
    exact h1 ⟨hr1, hrne⟩
  · exfalso
    exact h1 ⟨hr1, hrne⟩

/-- At the resonant tail shift $r = 2q + 1 \ge n - q$ with $r \le n - 1$,
$\hat{C}_{r-1}(B^q) - \hat{C}_{r-1}(B) = -4 B_q B_{q + r - n}$. -/
theorem revAutocorr_flipSymmetricPair_sub_tail_of_eq {n : ℕ} {B : Fin n → ℤ}
    (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) {r : ℕ}
    (hr1 : n - q ≤ r) (hr2 : r ≤ n - 1) (hreq : r = 2 * q + 1) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) =
      -4 * B ⟨q, by omega⟩ * B ⟨q + r - n, by omega⟩ := by
  have hr_odd : Odd r := ⟨q, hreq⟩
  rw [revAutocorr_flipSymmetricPair_sub hB_skew hq (by omega)
    (Nat.lt_of_le_of_lt hr2 (by omega)) hr_odd]
  split_ifs with h1
  · exact absurd hreq h1.2
  · ring

/-- In the tail regime $n - q \le r \le n - 1$ with odd $r \ne 2q + 1$,
$\hat{C}_{r-1}(B^q) - \hat{C}_{r-1}(B) =
  -4 B_q (B_{q + r - n} + (-1)^{\lfloor n/2 \rfloor - q} B_{r - q - 1})$. -/
theorem revAutocorr_flipSymmetricPair_sub_tail_of_ne {n : ℕ} {B : Fin n → ℤ}
    (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) {r : ℕ}
    (hr1 : n - q ≤ r) (hr2 : r ≤ n - 1) (hr_odd : Odd r) (hrne : r ≠ 2 * q + 1) :
    revAutocorr (flipSymmetricPair B q) (r - 1) - revAutocorr B (r - 1) =
      -4 * B ⟨q, by omega⟩ *
        (B ⟨q + r - n, by omega⟩ + (-1 : ℤ) ^ (n / 2 - q) * B ⟨r - q - 1, by omega⟩) := by
  rw [revAutocorr_flipSymmetricPair_sub hB_skew hq (by omega) (by omega) hr_odd]
  split_ifs with h1
  · ring
  · exact absurd ⟨by omega, hrne⟩ h1

/-! ### 3. Sidelobe Energy Update Formulas (1-Indexed Odd `r` and 0-Indexed Even `u`) -/

private theorem neg_one_pow_sq (m : ℕ) : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem sq_sub_sq_of_sub_eq {x y d : ℤ} (h : x - y = d) :
    x ^ 2 - y ^ 2 = 2 * y * d + d ^ 2 := by
  have hx : x = y + d := by linarith
  rw [hx]
  ring

/-- Sidelobe energy update for a skew-symmetric binary sequence $B$ of length $n = 2l + 1$ upon
flipping the symmetric pair $(q, n - 1 - q)$ for $q < n / 2$, summed over odd 1-indexed shifts
$r$ corresponding to the even-indexed sidelobe positions $u = r - 1$. -/
theorem sidelobeEnergy_flipSymmetricPair {n : ℕ} {B : Fin n → ℤ}
    (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) :
    sidelobeEnergy (flipSymmetricPair B q) =
      sidelobeEnergy B +
        (∑ r ∈ ((Finset.Icc (q + 1) (n - q - 1)).filter
            (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
          (16 + (-1 : ℤ) ^ (n / 2 - q) * (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨r.1 - q - 1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) +
        (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
            (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
          ((-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            (B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩ +
              (-1 : ℤ) ^ (n / 2 - q) *
                B ⟨r.1 - q - 1, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                  omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (n / 2 - q) *
              B ⟨r.1 - q - 1, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩ *
              B ⟨q + r.1 - n, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩)) +
        (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
            (fun r ↦ Odd r ∧ r = 2 * q + 1)).attach,
          (16 + (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) := by
  have hBq_skew : IsSkewSymmetricSeq (flipSymmetricPair B q) :=
    isSkewSymmetricSeq_flipSymmetricPair hB_skew hq
  suffices hdiff :
      sidelobeEnergy (flipSymmetricPair B q) - sidelobeEnergy B =
        (∑ r ∈ ((Finset.Icc (q + 1) (n - q - 1)).filter
            (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
          (16 + (-1 : ℤ) ^ (n / 2 - q) * (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨r.1 - q - 1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) +
        (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
            (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
          ((-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            (B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩ +
              (-1 : ℤ) ^ (n / 2 - q) *
                B ⟨r.1 - q - 1, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                  omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (n / 2 - q) *
              B ⟨r.1 - q - 1, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩ *
              B ⟨q + r.1 - n, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩)) +
        (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
            (fun r ↦ Odd r ∧ r = 2 * q + 1)).attach,
          (16 + (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) by
    linarith
  rw [sidelobeEnergy_eq_sum_even_revAutocorr_sq hBq_skew,
    sidelobeEnergy_eq_sum_even_revAutocorr_sq hB_skew, ← Finset.sum_sub_distrib]
  let g : ℕ → ℤ := fun r ↦
    revAutocorr (flipSymmetricPair B q) (r - 1) ^ 2 - revAutocorr B (r - 1) ^ 2
  have hbij :
      (∑ u ∈ (Finset.range (n - 1)).filter Even,
          (revAutocorr (flipSymmetricPair B q) u ^ 2 - revAutocorr B u ^ 2)) =
        ∑ r ∈ (Finset.Icc 1 (n - 1)).filter Odd, g r := by
    refine Finset.sum_bij (fun u _ ↦ u + 1) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_ev⟩
      rw [Finset.mem_range] at hu_r
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu_ev.add_one⟩
    · intro u₁ _ u₂ _ heq
      omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_icc, m, rfl⟩
      rw [Finset.mem_Icc] at hr_icc
      refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨m, by omega⟩⟩, rfl⟩
    · intro u _
      dsimp [g]
  rw [hbij]
  have hpart :
      Finset.Icc 1 (n - 1) =
        Finset.Icc 1 q ∪ (Finset.Icc (q + 1) (n - q - 1) ∪ Finset.Icc (n - q) (n - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj1 :
      Disjoint ((Finset.Icc 1 q).filter Odd)
        ((Finset.Icc (q + 1) (n - q - 1) ∪ Finset.Icc (n - q) (n - 1)).filter Odd) := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    have hA := Finset.mem_Icc.mp (Finset.mem_filter.mp hrA).1
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hrB).1 with hB1 | hB2
    · have := Finset.mem_Icc.mp hB1
      omega
    · have := Finset.mem_Icc.mp hB2
      omega
  have hdisj2 :
      Disjoint ((Finset.Icc (q + 1) (n - q - 1)).filter Odd)
        ((Finset.Icc (n - q) (n - 1)).filter Odd) := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    have hA := Finset.mem_Icc.mp (Finset.mem_filter.mp hrA).1
    have hB := Finset.mem_Icc.mp (Finset.mem_filter.mp hrB).1
    omega
  rw [hpart, Finset.filter_union, Finset.sum_union hdisj1, Finset.filter_union,
    Finset.sum_union hdisj2]
  have hsum_low : ∑ r ∈ (Finset.Icc 1 q).filter Odd, g r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rcases Finset.mem_filter.mp hr with ⟨hr_icc, hr_odd⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrq⟩
    have hsub := revAutocorr_flipSymmetricPair_sub_of_le hB_skew hq hr1 hrq hr_odd
    exact (sq_sub_sq_of_sub_eq hsub).trans (by ring)
  have hbq_sq : B ⟨q, by omega⟩ ^ 2 = 1 := hB_bin.sq_eq_one _
  have hσ_sq : ((-1 : ℤ) ^ (n / 2 - q)) ^ 2 = 1 := neg_one_pow_sq _
  have hsum_mid :
      ∑ r ∈ (Finset.Icc (q + 1) (n - q - 1)).filter Odd, g r =
        ∑ r ∈ ((Finset.Icc (q + 1) (n - q - 1)).filter
            (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
          (16 + (-1 : ℤ) ^ (n / 2 - q) * (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨r.1 - q - 1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc (q + 1) (n - q - 1)).filter Odd)
      (fun r ↦ r ≠ 2 * q + 1)]
    have hmid_zero :
        ∑ r ∈ ((Finset.Icc (q + 1) (n - q - 1)).filter Odd).filter
            (fun r ↦ ¬ r ≠ 2 * q + 1), g r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rcases Finset.mem_filter.mp hr with ⟨hr_odd_m, hr_not_ne⟩
      rcases Finset.mem_filter.mp hr_odd_m with ⟨hr_icc, _⟩
      rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hr2⟩
      have hreq : r = 2 * q + 1 := not_ne_iff.mp hr_not_ne
      have hsub := revAutocorr_flipSymmetricPair_sub_mid_of_eq hB_skew hq hr1 (by omega) hreq
      exact (sq_sub_sq_of_sub_eq hsub).trans (by ring)
    rw [hmid_zero, add_zero, Finset.filter_filter, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases Finset.mem_filter.mp r.2 with ⟨hr_icc, hr_odd, hr_ne⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hr2⟩
    have hsub :=
      revAutocorr_flipSymmetricPair_sub_mid_of_ne hB_skew hq hr1 (by omega) hr_odd hr_ne
    have hε1_sq : B ⟨r.1 - q - 1, by omega⟩ ^ 2 = 1 := hB_bin.sq_eq_one _
    dsimp [g]
    rw [sq_sub_sq_of_sub_eq hsub]
    calc
      2 * revAutocorr B (r.1 - 1) *
            (-4 * B ⟨q, by omega⟩ * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩) +
          (-4 * B ⟨q, by omega⟩ * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩) ^ 2
        = 16 * B ⟨q, by omega⟩ ^ 2 * ((-1 : ℤ) ^ (n / 2 - q)) ^ 2 *
            B ⟨r.1 - q - 1, by omega⟩ ^ 2 +
          (-1 : ℤ) ^ (n / 2 - q) * (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨r.1 - q - 1, by omega⟩ := by ring
      _ = 16 + (-1 : ℤ) ^ (n / 2 - q) * (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨r.1 - q - 1, by omega⟩ := by rw [hbq_sq, hσ_sq, hε1_sq]; ring
  have hsum_tail :
      ∑ r ∈ (Finset.Icc (n - q) (n - 1)).filter Odd, g r =
        (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
            (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
          ((-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            (B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩ +
              (-1 : ℤ) ^ (n / 2 - q) *
                B ⟨r.1 - q - 1, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                  omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (n / 2 - q) *
              B ⟨r.1 - q - 1, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩ *
              B ⟨q + r.1 - n, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩)) +
        (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
            (fun r ↦ Odd r ∧ r = 2 * q + 1)).attach,
          (16 + (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc (n - q) (n - 1)).filter Odd)
      (fun r ↦ r ≠ 2 * q + 1)]
    congr 1
    · rw [Finset.filter_filter, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases Finset.mem_filter.mp r.2 with ⟨hr_icc, hr_odd, hr_ne⟩
      rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hr2⟩
      have hsub := revAutocorr_flipSymmetricPair_sub_tail_of_ne hB_skew hq hr1 hr2 hr_odd hr_ne
      have hε1_sq : B ⟨r.1 - q - 1, by omega⟩ ^ 2 = 1 := hB_bin.sq_eq_one _
      have hε2_sq : B ⟨q + r.1 - n, by omega⟩ ^ 2 = 1 := hB_bin.sq_eq_one _
      dsimp [g]
      rw [sq_sub_sq_of_sub_eq hsub]
      calc
        2 * revAutocorr B (r.1 - 1) *
              (-4 * B ⟨q, by omega⟩ *
                (B ⟨q + r.1 - n, by omega⟩ +
                  (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩)) +
            (-4 * B ⟨q, by omega⟩ *
              (B ⟨q + r.1 - n, by omega⟩ +
                (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩)) ^ 2
          = (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
              (B ⟨q + r.1 - n, by omega⟩ +
                (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩) +
            16 * B ⟨q, by omega⟩ ^ 2 *
              (B ⟨q + r.1 - n, by omega⟩ ^ 2 +
                ((-1 : ℤ) ^ (n / 2 - q)) ^ 2 * B ⟨r.1 - q - 1, by omega⟩ ^ 2 +
                2 * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩ *
                  B ⟨q + r.1 - n, by omega⟩) := by ring
        _ = (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
              (B ⟨q + r.1 - n, by omega⟩ +
                (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (n / 2 - q) * B ⟨r.1 - q - 1, by omega⟩ *
              B ⟨q + r.1 - n, by omega⟩ := by rw [hbq_sq, hσ_sq, hε1_sq, hε2_sq]; ring
    · have hfilt_eq :
          ((Finset.Icc (n - q) (n - 1)).filter Odd).filter (fun r ↦ ¬ r ≠ 2 * q + 1) =
            (Finset.Icc (n - q) (n - 1)).filter (fun r ↦ Odd r ∧ r = 2 * q + 1) := by
        ext r
        simp only [Finset.mem_filter, not_ne_iff, and_assoc]
      rw [hfilt_eq, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases Finset.mem_filter.mp r.2 with ⟨hr_icc, _, hr_eq⟩
      rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hr2⟩
      have hsub := revAutocorr_flipSymmetricPair_sub_tail_of_eq hB_skew hq hr1 hr2 hr_eq
      have hε2_sq : B ⟨q + r.1 - n, by omega⟩ ^ 2 = 1 := hB_bin.sq_eq_one _
      dsimp [g]
      rw [sq_sub_sq_of_sub_eq hsub]
      calc
        2 * revAutocorr B (r.1 - 1) * (-4 * B ⟨q, by omega⟩ * B ⟨q + r.1 - n, by omega⟩) +
            (-4 * B ⟨q, by omega⟩ * B ⟨q + r.1 - n, by omega⟩) ^ 2
          = 16 * B ⟨q, by omega⟩ ^ 2 * B ⟨q + r.1 - n, by omega⟩ ^ 2 +
            (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) * B ⟨q + r.1 - n, by omega⟩ := by
              ring
        _ = 16 + (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
            B ⟨q + r.1 - n, by omega⟩ := by rw [hbq_sq, hε2_sq]; ring
  rw [hsum_low, hsum_mid, hsum_tail]
  ring

private theorem sum_attach_shift_one {a b a' b' : ℕ} (ha : a + 1 = a') (hb : b + 1 = b')
    {P : ℕ → Prop} {Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ u, P u ↔ Q (u + 1))
    (f : {u // u ∈ (Finset.Icc a b).filter P} → ℤ)
    (g : {r // r ∈ (Finset.Icc a' b').filter Q} → ℤ)
    (hfg : ∀ u : {u // u ∈ (Finset.Icc a b).filter P},
      f u = g ⟨u.1 + 1, by
        rcases Finset.mem_filter.mp u.2 with ⟨hu_icc, hu_P⟩
        rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, hu2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hPQ u.1).mp hu_P⟩⟩) :
    ∑ u ∈ ((Finset.Icc a b).filter P).attach, f u =
      ∑ r ∈ ((Finset.Icc a' b').filter Q).attach, g r := by
  refine Finset.sum_bij
    (fun u _ ↦ ⟨u.1 + 1, by
      rcases Finset.mem_filter.mp u.2 with ⟨hu_icc, hu_P⟩
      rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, hu2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hPQ u.1).mp hu_P⟩⟩)
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_attach _ _
  · intro u₁ _ u₂ _ heq
    apply Subtype.ext
    have := congrArg Subtype.val heq
    dsimp at this
    omega
  · intro r _
    rcases Finset.mem_filter.mp r.2 with ⟨hr_icc, hr_Q⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hr2⟩
    have hu_mem : r.1 - 1 ∈ (Finset.Icc a b).filter P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hPQ]
      have hsub : r.1 - 1 + 1 = r.1 := by omega
      rwa [hsub]
    refine ⟨⟨r.1 - 1, hu_mem⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    dsimp
    omega
  · intro u _
    exact hfg u

/-- Equivalent 0-indexed even-$u$ formulation of the sidelobe energy update in terms of
`sidelobeArray B`. -/
theorem sidelobeEnergy_flipSymmetricPair_even {n : ℕ} {B : Fin n → ℤ}
    (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) {q : ℕ} (hq : q < n / 2) :
    sidelobeEnergy (flipSymmetricPair B q) =
      sidelobeEnergy B +
        (∑ u ∈ ((Finset.Icc q (n - q - 2)).filter
            (fun u ↦ Even u ∧ u ≠ 2 * q)).attach,
          (16 + (-1 : ℤ) ^ (n / 2 - q) *
            (-8 * sidelobeArray B ⟨u.1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩ * B ⟨q, by omega⟩) *
            B ⟨u.1 - q, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩)) +
        (∑ u ∈ ((Finset.Icc (n - q - 1) (n - 2)).filter
            (fun u ↦ Even u ∧ u ≠ 2 * q)).attach,
          ((-8 * sidelobeArray B ⟨u.1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩ * B ⟨q, by omega⟩) *
            (B ⟨q + u.1 + 1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩ +
              (-1 : ℤ) ^ (n / 2 - q) *
                B ⟨u.1 - q, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
                  omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (n / 2 - q) *
              B ⟨u.1 - q, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
                omega⟩ *
              B ⟨q + u.1 + 1 - n, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
                omega⟩)) +
        (∑ u ∈ ((Finset.Icc (n - q - 1) (n - 2)).filter
            (fun u ↦ Even u ∧ u = 2 * q)).attach,
          (16 + (-8 * sidelobeArray B ⟨u.1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩ * B ⟨q, by omega⟩) *
            B ⟨q + u.1 + 1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩)) := by
  rw [sidelobeEnergy_flipSymmetricPair hB_bin hB_skew hq]
  have hparity : ∀ u : ℕ, Even u ↔ Odd (u + 1) := fun u ↦ by
    rw [Nat.odd_add_one, Nat.not_odd_iff_even]
  have h1 :
      (∑ u ∈ ((Finset.Icc q (n - q - 2)).filter
          (fun u ↦ Even u ∧ u ≠ 2 * q)).attach,
        (16 + (-1 : ℤ) ^ (n / 2 - q) *
          (-8 * sidelobeArray B ⟨u.1, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
            omega⟩ * B ⟨q, by omega⟩) *
          B ⟨u.1 - q, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
            omega⟩)) =
      (∑ r ∈ ((Finset.Icc (q + 1) (n - q - 1)).filter
          (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
        (16 + (-1 : ℤ) ^ (n / 2 - q) * (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
          B ⟨r.1 - q - 1, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
            omega⟩)) := by
    refine sum_attach_shift_one rfl (by omega)
      (fun u ↦ by simp [hparity u]) _ _ fun u ↦ ?_
    have hidx :
        (⟨u.1 + 1 - q - 1, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ : Fin n) =
        ⟨u.1 - q, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    simp only [sidelobeArray_apply, Nat.add_sub_cancel, hidx]
  have h2 :
      (∑ u ∈ ((Finset.Icc (n - q - 1) (n - 2)).filter
          (fun u ↦ Even u ∧ u ≠ 2 * q)).attach,
        ((-8 * sidelobeArray B ⟨u.1, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
            omega⟩ * B ⟨q, by omega⟩) *
          (B ⟨q + u.1 + 1 - n, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
            omega⟩ +
            (-1 : ℤ) ^ (n / 2 - q) *
              B ⟨u.1 - q, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
                omega⟩) +
          32 + 32 * (-1 : ℤ) ^ (n / 2 - q) *
            B ⟨u.1 - q, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩ *
            B ⟨q + u.1 + 1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
              omega⟩)) =
      (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
          (fun r ↦ Odd r ∧ r ≠ 2 * q + 1)).attach,
        ((-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
          (B ⟨q + r.1 - n, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
            omega⟩ +
            (-1 : ℤ) ^ (n / 2 - q) *
              B ⟨r.1 - q - 1, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩) +
          32 + 32 * (-1 : ℤ) ^ (n / 2 - q) *
            B ⟨r.1 - q - 1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩ *
            B ⟨q + r.1 - n, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) := by
    refine sum_attach_shift_one (by omega) (by omega)
      (fun u ↦ by simp [hparity u]) _ _ fun u ↦ ?_
    have hidx1 :
        (⟨u.1 + 1 - q - 1, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ : Fin n) =
        ⟨u.1 - q, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    have hidx2 :
        (⟨q + (u.1 + 1) - n, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ : Fin n) =
        ⟨q + u.1 + 1 - n, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    simp only [sidelobeArray_apply, Nat.add_sub_cancel, hidx1, hidx2]
  have h3 :
      (∑ u ∈ ((Finset.Icc (n - q - 1) (n - 2)).filter
          (fun u ↦ Even u ∧ u = 2 * q)).attach,
        (16 + (-8 * sidelobeArray B ⟨u.1, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
            omega⟩ * B ⟨q, by omega⟩) *
          B ⟨q + u.1 + 1 - n, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
            omega⟩)) =
      (∑ r ∈ ((Finset.Icc (n - q) (n - 1)).filter
          (fun r ↦ Odd r ∧ r = 2 * q + 1)).attach,
        (16 + (-8 * revAutocorr B (r.1 - 1) * B ⟨q, by omega⟩) *
          B ⟨q + r.1 - n, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
            omega⟩)) := by
    refine sum_attach_shift_one (by omega) (by omega)
      (fun u ↦ by simp [hparity u]) _ _ fun u ↦ ?_
    have hidx2 :
        (⟨q + (u.1 + 1) - n, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ : Fin n) =
        ⟨q + u.1 + 1 - n, by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp u.2).1).2
          omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    simp only [sidelobeArray_apply, Nat.add_sub_cancel, hidx2]
  rw [h1, h2, h3]

/-! ### 4. Counterexample to Omitting Parity Filtering in the Energy-Update Display -/

private theorem sum_attach_icc_one_four_ne_one
    (f : {r // r ∈ (Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)} → ℤ) :
    ∑ r ∈ ((Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach, f r =
      f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  have hset :
      ((Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach =
        {⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
    decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private theorem sum_attach_icc_one_three_ne_one
    (f : {r // r ∈ (Finset.Icc (0 + 1) (5 - 0 - 2)).filter (fun r ↦ r ≠ 2 * 0 + 1)} → ℤ) :
    ∑ r ∈ ((Finset.Icc (0 + 1) (5 - 0 - 2)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach, f r =
      f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  have hset :
      ((Finset.Icc (0 + 1) (5 - 0 - 2)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach =
        {⟨2, by decide⟩, ⟨3, by decide⟩} := by
    decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem sum_attach_icc_five_four_eq_zero {P : ℕ → Prop} [DecidablePred P]
    (f : {r // r ∈ (Finset.Icc (5 - 0) (5 - 1)).filter P} → ℤ) :
    ∑ r ∈ ((Finset.Icc (5 - 0) (5 - 1)).filter P).attach, f r = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have := Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1
  omega

private theorem barkerFiveSeq_autocorr_facts :
    revAutocorr barkerFiveSeq 0 = 1 ∧
      revAutocorr barkerFiveSeq 1 = 0 ∧
      revAutocorr barkerFiveSeq 2 = 1 ∧
      revAutocorr barkerFiveSeq 3 = 0 ∧
      revAutocorr barkerFiveSeq 4 = 5 ∧
      barkerFiveSeq 0 * barkerFiveSeq 2 = 1 ∧
      barkerFiveSeq 3 = -barkerFiveSeq 1 := by
  have hbin := isBinarySeq_barkerFiveSeq
  have hskew := isSkewSymmetricSeq_barkerFiveSeq
  have h3 : barkerFiveSeq 3 = -barkerFiveSeq 1 := by
    have := hskew.apply_sub_one_sub (k := 1) (by decide)
    simpa using this
  have h4 : barkerFiveSeq 4 = barkerFiveSeq 0 := by
    have := hskew.apply_sub_one_sub (k := 0) (by decide)
    simpa using this
  have hr0 : revAutocorr barkerFiveSeq 0 = 1 := by
    rw [revAutocorr_zero (by decide) barkerFiveSeq]
    change barkerFiveSeq 0 * barkerFiveSeq 4 = 1
    rw [h4]
    exact hbin.mul_self 0
  have hr1 : revAutocorr barkerFiveSeq 1 = 0 :=
    isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd hskew ⟨0, rfl⟩
  have hr3 : revAutocorr barkerFiveSeq 3 = 0 :=
    isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd hskew ⟨1, rfl⟩
  have hr4 : revAutocorr barkerFiveSeq 4 = 5 := by
    rw [revAutocorr_sub_one (by decide) barkerFiveSeq, aperiodicAutocorr_zero_of_isBinarySeq hbin]
    norm_num
  have hr2_expr : revAutocorr barkerFiveSeq 2 = 2 * (barkerFiveSeq 0 * barkerFiveSeq 2) - 1 := by
    rw [revAutocorr_eq_sum barkerFiveSeq (i := 2) (by decide), Fin.sum_univ_three]
    change barkerFiveSeq 0 * barkerFiveSeq 2 + barkerFiveSeq 1 * barkerFiveSeq 3 +
      barkerFiveSeq 2 * barkerFiveSeq 4 = _
    rw [h3, h4]
    have hb1 : barkerFiveSeq 1 ^ 2 = 1 := hbin.sq_eq_one 1
    calc
      barkerFiveSeq 0 * barkerFiveSeq 2 + barkerFiveSeq 1 * -barkerFiveSeq 1 +
          barkerFiveSeq 2 * barkerFiveSeq 0
        = 2 * (barkerFiveSeq 0 * barkerFiveSeq 2) - barkerFiveSeq 1 ^ 2 := by ring
      _ = 2 * (barkerFiveSeq 0 * barkerFiveSeq 2) - 1 := by rw [hb1]
  have hprod : barkerFiveSeq 0 * barkerFiveSeq 2 = 1 := by
    have hE := sidelobeEnergy_barkerFiveSeq
    rw [sidelobeEnergy_eq_sum_revAutocorr_sq] at hE
    have hsum4 :
        (∑ u ∈ Finset.range 4, revAutocorr barkerFiveSeq u ^ 2) =
          revAutocorr barkerFiveSeq 0 ^ 2 + revAutocorr barkerFiveSeq 1 ^ 2 +
            revAutocorr barkerFiveSeq 2 ^ 2 + revAutocorr barkerFiveSeq 3 ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [hsum4, hr0, hr1, hr2_expr, hr3] at hE
    rcases isBinarySeq_iff.mp hbin 0 with hb0 | hb0 <;>
      rcases isBinarySeq_iff.mp hbin 2 with hb2 | hb2 <;>
      simp [hb0, hb2] at hE ⊢
  have hr2 : revAutocorr barkerFiveSeq 2 = 1 := by
    rw [hr2_expr, hprod]
    norm_num
  exact ⟨hr0, hr1, hr2, hr3, hr4, hprod, h3⟩

/-- Flipping coordinate pair $(0, 4)$ of `barkerFiveSeq` yields sidelobe energy $10$. -/
theorem sidelobeEnergy_flipSymmetricPair_barkerFiveSeq_zero :
    sidelobeEnergy (flipSymmetricPair barkerFiveSeq 0) = 10 := by
  rcases barkerFiveSeq_autocorr_facts with ⟨_, _, hr2, _, _, hprod, _⟩
  rw [sidelobeEnergy_flipSymmetricPair isBinarySeq_barkerFiveSeq isSkewSymmetricSeq_barkerFiveSeq
    (q := 0) (by decide), sidelobeEnergy_barkerFiveSeq,
    sum_attach_icc_five_four_eq_zero, sum_attach_icc_five_four_eq_zero, add_zero, add_zero]
  have hS1 :
      ((Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ Odd r ∧ r ≠ 2 * 0 + 1)).attach =
        {⟨3, by decide⟩} := by
    decide
  rw [hS1, Finset.sum_singleton]
  change 2 + (16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 2 * barkerFiveSeq 0) *
    barkerFiveSeq 2) = 10
  rw [hr2]
  calc
    2 + (16 + (-1 : ℤ) ^ 2 * (-8 * 1 * barkerFiveSeq 0) * barkerFiveSeq 2)
      = 18 - 8 * (barkerFiveSeq 0 * barkerFiveSeq 2) := by ring
    _ = 10 := by rw [hprod]; norm_num

/-- Flipping coordinate pair $(0, 4)$ of the length-$5$ skew-symmetric Barker sequence yields
sidelobe energy $10$, whereas evaluating the literal un-parity-restricted three-sum display over
all integer shifts $r$ at $n = 5, q = 0$ yields $42 \ne 10$ with 1-indexed
$S_r = \hat{C}_{r-1}(B)$, strictly differs from $10$ under 0-indexed $S_r = \hat{C}_r(B)$, and
on $(1, 1, 1, -1, 1)$ evaluates to $82 \ne 10$ over $1 \le r \le 4$ and $26 \ne 10$ over
sidelobe indices $1 \le r \le 3$. -/
theorem theorem1_unrestricted_eq4_counterexample :
    IsBinarySeq barkerFiveSeq ∧
      IsSkewSymmetricSeq barkerFiveSeq ∧
      0 < 5 / 2 ∧
      sidelobeEnergy (flipSymmetricPair barkerFiveSeq 0) = 10 ∧
      (sidelobeEnergy barkerFiveSeq +
        (∑ r ∈ ((Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach,
          (16 + (-1 : ℤ) ^ (5 / 2 - 0) *
            (-8 * revAutocorr barkerFiveSeq (r.1 - 1) * barkerFiveSeq 0) *
            barkerFiveSeq ⟨r.1 - 0 - 1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) +
        (∑ r ∈ ((Finset.Icc (5 - 0) (5 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach,
          ((-8 * revAutocorr barkerFiveSeq (r.1 - 1) * barkerFiveSeq 0) *
            (barkerFiveSeq ⟨0 + r.1 - 5, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩ +
              (-1 : ℤ) ^ (5 / 2 - 0) *
                barkerFiveSeq ⟨r.1 - 0 - 1, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                  omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (5 / 2 - 0) *
              barkerFiveSeq ⟨r.1 - 0 - 1, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩ *
              barkerFiveSeq ⟨0 + r.1 - 5, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩)) +
        (∑ r ∈ ((Finset.Icc (5 - 0) (5 - 1)).filter (fun r ↦ r = 2 * 0 + 1)).attach,
          (16 + (-8 * revAutocorr barkerFiveSeq (r.1 - 1) * barkerFiveSeq 0) *
            barkerFiveSeq ⟨0 + r.1 - 5, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩))) = 42 ∧
      (sidelobeEnergy barkerFiveSeq +
        (∑ r ∈ ((Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach,
          (16 + (-1 : ℤ) ^ (5 / 2 - 0) *
            (-8 * revAutocorr barkerFiveSeq r.1 * barkerFiveSeq 0) *
            barkerFiveSeq ⟨r.1 - 0 - 1, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩)) +
        (∑ r ∈ ((Finset.Icc (5 - 0) (5 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach,
          ((-8 * revAutocorr barkerFiveSeq r.1 * barkerFiveSeq 0) *
            (barkerFiveSeq ⟨0 + r.1 - 5, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩ +
              (-1 : ℤ) ^ (5 / 2 - 0) *
                barkerFiveSeq ⟨r.1 - 0 - 1, by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                  omega⟩) +
            32 + 32 * (-1 : ℤ) ^ (5 / 2 - 0) *
              barkerFiveSeq ⟨r.1 - 0 - 1, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩ *
              barkerFiveSeq ⟨0 + r.1 - 5, by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
                omega⟩)) +
        (∑ r ∈ ((Finset.Icc (5 - 0) (5 - 1)).filter (fun r ↦ r = 2 * 0 + 1)).attach,
          (16 + (-8 * revAutocorr barkerFiveSeq r.1 * barkerFiveSeq 0) *
            barkerFiveSeq ⟨0 + r.1 - 5, by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
              omega⟩))) ≠
        sidelobeEnergy (flipSymmetricPair barkerFiveSeq 0) ∧
      (let B : Fin 5 → ℤ := ![1, 1, 1, -1, 1]
       sidelobeEnergy (flipSymmetricPair B 0) = 10 ∧
       sidelobeEnergy B +
         (∑ r ∈ ((Finset.Icc (0 + 1) (5 - 0 - 1)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach,
           (16 + (-1 : ℤ) ^ (5 / 2 - 0) * (-8 * revAutocorr B r.1 * B 0) *
             B ⟨r.1 - 0 - 1, by
               have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
               omega⟩)) = 82 ∧
       sidelobeEnergy B +
         (∑ r ∈ ((Finset.Icc (0 + 1) (5 - 0 - 2)).filter (fun r ↦ r ≠ 2 * 0 + 1)).attach,
           (16 + (-1 : ℤ) ^ (5 / 2 - 0) * (-8 * revAutocorr B r.1 * B 0) *
             B ⟨r.1 - 0 - 1, by
               have := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).2
               omega⟩)) = 26) := by
  rcases barkerFiveSeq_autocorr_facts with ⟨_, hr1, hr2, hr3, hr4, hprod, h3⟩
  refine ⟨isBinarySeq_barkerFiveSeq, isSkewSymmetricSeq_barkerFiveSeq, by decide,
    sidelobeEnergy_flipSymmetricPair_barkerFiveSeq_zero, ?_, ?_, ?_⟩
  · rw [sidelobeEnergy_barkerFiveSeq, sum_attach_icc_one_four_ne_one,
      sum_attach_icc_five_four_eq_zero, sum_attach_icc_five_four_eq_zero, add_zero, add_zero]
    change 2 + ((16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 1 * barkerFiveSeq 0) *
        barkerFiveSeq 1) +
      (16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 2 * barkerFiveSeq 0) *
        barkerFiveSeq 2) +
      (16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 3 * barkerFiveSeq 0) *
        barkerFiveSeq 3)) = 42
    rw [hr1, hr2, hr3]
    calc
      2 + ((16 + (-1 : ℤ) ^ 2 * (-8 * 0 * barkerFiveSeq 0) * barkerFiveSeq 1) +
          (16 + (-1 : ℤ) ^ 2 * (-8 * 1 * barkerFiveSeq 0) * barkerFiveSeq 2) +
          (16 + (-1 : ℤ) ^ 2 * (-8 * 0 * barkerFiveSeq 0) * barkerFiveSeq 3))
        = 50 - 8 * (barkerFiveSeq 0 * barkerFiveSeq 2) := by ring
      _ = 42 := by rw [hprod]; norm_num
  · rw [sidelobeEnergy_flipSymmetricPair_barkerFiveSeq_zero, sidelobeEnergy_barkerFiveSeq,
      sum_attach_icc_one_four_ne_one, sum_attach_icc_five_four_eq_zero,
      sum_attach_icc_five_four_eq_zero, add_zero, add_zero]
    change 2 + ((16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 2 * barkerFiveSeq 0) *
        barkerFiveSeq 1) +
      (16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 3 * barkerFiveSeq 0) *
        barkerFiveSeq 2) +
      (16 + (-1 : ℤ) ^ 2 * (-8 * revAutocorr barkerFiveSeq 4 * barkerFiveSeq 0) *
        barkerFiveSeq 3)) ≠ 10
    rw [hr2, hr3, hr4, h3]
    rcases isBinarySeq_iff.mp isBinarySeq_barkerFiveSeq 0 with hb0 | hb0 <;>
      rcases isBinarySeq_iff.mp isBinarySeq_barkerFiveSeq 1 with hb1 | hb1 <;>
      rw [hb0, hb1] <;> norm_num
  · dsimp only
    simp only [sidelobeEnergy_def, revAutocorr_apply, aperiodicAutocorr_apply,
      flipSymmetricPair_apply, sum_attach_icc_one_four_ne_one, sum_attach_icc_one_three_ne_one]
    refine ⟨by decide, by decide, by decide⟩

end Papers.arxiv_2206_12070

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
# Pseudo-Skew-Symmetric Binary Sequences (`arXiv:2206.12070v1`, Sections III & VI)

This module establishes the structural and energetic properties of pseudo-skew-symmetric binary
sequences and sequence boundary operators from Miroslav Dimitrov, *"New Classes of Binary
Sequences with High Merit Factor"* (`arXiv:2206.12070v1`), Sections III and VI:

1. **Concatenation and reversal API**: characterization of `IsPseudoSkewSymmetric` via
   `prependBit` and `appendBit`, plus closure under `seqRev`.
2. **Alternating unit sidelobes**: reversed autocorrelation shift formula for `appendBit` and the
   proof that every even-index sidelobe $\hat{C}_x(P)$ of a pseudo-skew-symmetric sequence equals
   $\pm 1$.
3. **Sidelobe energy decomposition and linear-time energy shifts**: even/odd decomposition of
   $\mathbb{E}(P)$, linear-time energy-update formulas for `appendBit` and `dropLast` on binary
   skew-symmetric sequences, and closure of endpoint stripping/dropping.
4. **Sequence operators and merit-factor soundness**: symmetry properties of
   $\eta_0, \dots, \eta_6$, merit-factor bridge identities for adjacent lengths $n + 1$ and
   $n - 1$, and concrete evaluations on `barkerFiveSeq`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_iff_exists_concat`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_seqRev`.
* `Papers.arxiv_2206_12070.revAutocorr_appendBit_succ`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_revAutocorr_even`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_abs_revAutocorr_even_eq_one`.
* `Papers.arxiv_2206_12070.sidelobeEnergy_of_isPseudoSkewSymmetric`,
  `Papers.arxiv_2206_12070.pss_energy_line200_counterexample`.
* `Papers.arxiv_2206_12070.sidelobeEnergy_appendBit_of_isSkewSymmetricSeq`.
* `Papers.arxiv_2206_12070.isSkewSymmetricSeq_stripEnds`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_dropLast_of_isSkewSymmetricSeq`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_dropFirst_of_isSkewSymmetricSeq`.
* `Papers.arxiv_2206_12070.revAutocorr_dropLast`,
  `Papers.arxiv_2206_12070.sidelobeEnergy_dropLast_succ_of_isSkewSymmetricSeq`,
  `Papers.arxiv_2206_12070.sidelobeEnergy_dropLast_of_isSkewSymmetricSeq`.
* `Papers.arxiv_2206_12070.isSkewSymmetricSeq_eta0`,
  `Papers.arxiv_2206_12070.isPseudoSkewSymmetric_eta1`–`isPseudoSkewSymmetric_eta6`,
  `Papers.arxiv_2206_12070.golayMeritFactor_appendBit_of_isSkewSymmetricSeq`,
  `Papers.arxiv_2206_12070.golayMeritFactor_dropLast_of_isSkewSymmetricSeq`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2206.12070v1`):
  * Section III, `\label{def:PSS}` (L151–154 & L190): `isPseudoSkewSymmetric_iff_exists_concat`,
    `isPseudoSkewSymmetric_prependBit`, `isPseudoSkewSymmetric_appendBit`,
    `seqRev_prependBit`, `seqRev_appendBit`, `isPseudoSkewSymmetric_seqRev`.
  * Section III, first proposition (L156–196): `revAutocorr_appendBit_succ`,
    `isPseudoSkewSymmetric_revAutocorr_even`, `isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one`,
    `isPseudoSkewSymmetric_abs_revAutocorr_even_eq_one`.
  * Section III, energy display (L198–201): `sidelobeEnergy_of_isPseudoSkewSymmetric`,
    `pss_energy_line200_counterexample`.
  * Section III, second proposition (L204–228): `sidelobeEnergy_appendBit_of_isSkewSymmetricSeq`.
  * Section III, third proposition (L234–240): `isSkewSymmetricSeq_stripEnds`,
    `isPseudoSkewSymmetric_dropLast_of_isSkewSymmetricSeq`,
    `isPseudoSkewSymmetric_dropFirst_of_isSkewSymmetricSeq`.
  * Section III, fourth proposition (L242–279): `revAutocorr_dropLast`,
    `sidelobeEnergy_dropLast_succ_of_isSkewSymmetricSeq`,
    `sidelobeEnergy_dropLast_of_isSkewSymmetricSeq`.
  * Section V (`\label{algor:AlgoMF}`, L448–453) & Section VI (`\label{tab:operators}`, L493–518):
    `isSkewSymmetricSeq_eta0`, `isBinarySeq_eta0`,
    `isPseudoSkewSymmetric_eta1`–`isPseudoSkewSymmetric_eta6`,
    `golayMeritFactor_appendBit_of_isSkewSymmetricSeq`,
    `golayMeritFactor_dropLast_of_isSkewSymmetricSeq`.

## Formalization Notes

* In Section III, L200 (`arXiv:2206.12070v1`), for $P = B \Vert b_n$ of even length $n + 1$
  (with $B$ skew-symmetric of odd length $n$), the final equality writes
  $\lfloor n / 2 \rfloor + \sum_{u=1,\,u\text{ odd}}^n \hat{C}_u(P)^2$. Because $n$ is odd,
  $\{0, \dots, n - 1\}$ has $(n + 1) / 2$ even indices rather than $\lfloor n / 2 \rfloor$, and
  extending the odd index upper bound to $n$ includes the mainlobe square
  $\hat{C}_n(P)^2 = C_0(P)^2$. On $P = \eta_1(\mathrm{barkerFiveSeq})$ ($n = 5$),
  $\mathbb{E}(P) = 7$ whereas the printed right-hand side evaluates to $42$
  (`pss_energy_line200_counterexample`). The sharp formula is proved in
  `sidelobeEnergy_of_isPseudoSkewSymmetric`.
-/

public section

namespace Papers.arxiv_2206_12070

open CodingTheory

/-! ### 1. Concatenation and Reversal API for Pseudo-Skew-Symmetric Sequences -/

@[simp]
theorem prependBit_dropFirst {n : ℕ} {R : Type*} (P : Fin (n + 1) → R) :
    prependBit (P 0) (dropFirst P) = P := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

@[simp]
theorem appendBit_dropLast {n : ℕ} {R : Type*} (P : Fin (n + 1) → R) :
    appendBit (dropLast P) (P (Fin.last n)) = P := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Prepending a binary element $a \in \{1, -1\}$ to a binary skew-symmetric sequence yields a
pseudo-skew-symmetric sequence. -/
theorem isPseudoSkewSymmetric_prependBit {n : ℕ} {R : Type*} [Ring R] {a : R}
    (ha : a = 1 ∨ a = -1) {X : Fin n → R} (hX : IsBinarySeq X)
    (hX_skew : IsSkewSymmetricSeq X) : IsPseudoSkewSymmetric (prependBit a X) := by
  rw [isPseudoSkewSymmetric_succ_iff, dropFirst_prependBit]
  exact ⟨isBinarySeq_prependBit ha hX, Or.inl hX_skew⟩

/-- Appending a binary element $b \in \{1, -1\}$ to a binary skew-symmetric sequence yields a
pseudo-skew-symmetric sequence. -/
theorem isPseudoSkewSymmetric_appendBit {n : ℕ} {R : Type*} [Ring R] {Y : Fin n → R}
    (hY : IsBinarySeq Y) (hY_skew : IsSkewSymmetricSeq Y) {b : R} (hb : b = 1 ∨ b = -1) :
    IsPseudoSkewSymmetric (appendBit Y b) := by
  rw [isPseudoSkewSymmetric_succ_iff, dropLast_appendBit]
  exact ⟨isBinarySeq_appendBit hY hb, Or.inr hY_skew⟩

/-- Characterization of pseudo-skew-symmetric sequences of length $n + 1$ as concatenations
$a \Vert X$ or $Y \Vert b$ with $a, b \in \{1, -1\}$ and $X, Y$ binary skew-symmetric. -/
theorem isPseudoSkewSymmetric_iff_exists_concat {n : ℕ} {R : Type*} [Ring R]
    {P : Fin (n + 1) → R} :
    IsPseudoSkewSymmetric P ↔
      (∃ a X, (a = 1 ∨ a = -1) ∧ IsBinarySeq X ∧ IsSkewSymmetricSeq X ∧
        P = prependBit a X) ∨
      (∃ Y b, IsBinarySeq Y ∧ IsSkewSymmetricSeq Y ∧ (b = 1 ∨ b = -1) ∧
        P = appendBit Y b) := by
  constructor
  · intro hP
    rcases isPseudoSkewSymmetric_succ_iff.mp hP with ⟨hbin, hskew | hskew⟩
    · exact Or.inl ⟨P 0, dropFirst P, isBinarySeq_iff.mp hbin 0,
        isBinarySeq_dropFirst hbin, hskew, (prependBit_dropFirst P).symm⟩
    · exact Or.inr ⟨dropLast P, P (Fin.last n), isBinarySeq_dropLast hbin, hskew,
        isBinarySeq_iff.mp hbin (Fin.last n), (appendBit_dropLast P).symm⟩
  · rintro (⟨a, X, ha, hX, hX_skew, rfl⟩ | ⟨Y, b, hY, hY_skew, hb, rfl⟩)
    · exact isPseudoSkewSymmetric_prependBit ha hX hX_skew
    · exact isPseudoSkewSymmetric_appendBit hY hY_skew hb

/-- Reversing $a \Vert X$ produces $X^{\mathrm{rev}} \Vert a$. -/
theorem seqRev_prependBit {n : ℕ} {R : Type*} (a : R) (X : Fin n → R) :
    seqRev (prependBit a X) = appendBit (seqRev X) a := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [seqRev_apply]
  · intro j
    simp [seqRev_apply, Fin.rev_castSucc]

/-- Reversing $Y \Vert b$ produces $b \Vert Y^{\mathrm{rev}}$. -/
theorem seqRev_appendBit {n : ℕ} {R : Type*} (Y : Fin n → R) (b : R) :
    seqRev (appendBit Y b) = prependBit b (seqRev Y) := by
  have h := congrArg seqRev (seqRev_prependBit b (seqRev Y))
  simpa [seqRev_seqRev] using h.symm

/-- Sequence reversal preserves pseudo-skew-symmetry. -/
theorem isPseudoSkewSymmetric_seqRev {m : ℕ} {R : Type*} [Ring R] {P : Fin m → R}
    (hP : IsPseudoSkewSymmetric P) : IsPseudoSkewSymmetric (seqRev P) := by
  cases m with
  | zero =>
    exfalso
    have hm := (isPseudoSkewSymmetric_def P ▸ hP).2.1
    omega
  | succ n =>
    rcases isPseudoSkewSymmetric_iff_exists_concat.mp hP with
      ⟨a, X, ha, hX, hX_skew, rfl⟩ | ⟨Y, b, hY, hY_skew, hb, rfl⟩
    · rw [seqRev_prependBit]
      exact isPseudoSkewSymmetric_appendBit hX.seqRev hX_skew.seqRev ha
    · rw [seqRev_appendBit]
      exact isPseudoSkewSymmetric_prependBit hb hY.seqRev hY_skew.seqRev

/-! ### 2. Alternating Unit Sidelobes of Pseudo-Skew-Symmetric Sequences -/

private lemma appendBit_apply_of_lt {n : ℕ} {R : Type*} (B : Fin n → R) (bn : R)
    {k : ℕ} (hk : k < n) :
    appendBit B bn ⟨k, by omega⟩ = B ⟨k, hk⟩ := by
  change appendBit B bn (⟨k, hk⟩ : Fin n).castSucc = B ⟨k, hk⟩
  exact appendBit_castSucc B bn ⟨k, hk⟩

/-- General reversed autocorrelation recurrence $\hat{C}_{i+1}(B \Vert b_n) =
\hat{C}_i(B) + (B \Vert b_n)_{i+1} b_n$ for all $i < n$. -/
theorem revAutocorr_appendBit_succ_of_lt_len {n : ℕ} {R : Type*} [Semiring R]
    (B : Fin n → R) (bn : R) {i : ℕ} (hi : i < n) :
    revAutocorr (appendBit B bn) (i + 1) =
      revAutocorr B i + appendBit B bn ⟨i + 1, by omega⟩ * bn := by
  rw [revAutocorr_eq_sum (appendBit B bn) (by omega), revAutocorr_eq_sum B hi,
    Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : j.1 < n := by omega
    have hj2 : j.1 + (n - 1 - i) < n := by omega
    have hshift : j.1 + (n + 1 - 1 - (i + 1)) = j.1 + (n - 1 - i) := by omega
    have hfin :
        (⟨(j.castSucc : Fin (i + 2)).1 + (n + 1 - 1 - (i + 1)), by omega⟩ : Fin (n + 1)) =
          ⟨j.1 + (n - 1 - i), by omega⟩ := by
      ext
      exact hshift
    rw [hfin]
    change appendBit B bn ⟨j.1, by omega⟩ * appendBit B bn ⟨j.1 + (n - 1 - i), by omega⟩ = _
    rw [appendBit_apply_of_lt B bn hj1, appendBit_apply_of_lt B bn hj2]
  · have hlast :
        (⟨(Fin.last (i + 1)).1 + (n + 1 - 1 - (i + 1)), by omega⟩ : Fin (n + 1)) =
          Fin.last n := by
      ext
      simp
      omega
    rw [hlast, appendBit_last]
    rfl

/-- Sidelobe recurrence $\hat{C}_{i+1}(B \Vert b_n) = \hat{C}_i(B) + b_{i+1} b_n$ for
$i + 1 < n$. -/
theorem revAutocorr_appendBit_succ {n : ℕ} {R : Type*} [Semiring R]
    (B : Fin n → R) (bn : R) {i : ℕ} (hi : i + 1 < n) :
    revAutocorr (appendBit B bn) (i + 1) = revAutocorr B i + B ⟨i + 1, hi⟩ * bn := by
  rw [revAutocorr_appendBit_succ_of_lt_len B bn (by omega), appendBit_apply_of_lt B bn hi]

private lemma mul_binary_eq_one_or_neg_one {R : Type*} [Ring R] {x y : R}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma revAutocorr_appendBit_even_of_isSkewSymmetricSeq {n : ℕ} {R : Type*}
    [CommRing R] [NoZeroDivisors R] [CharZero R] {B : Fin n → R} (hB_bin : IsBinarySeq B)
    (hB_skew : IsSkewSymmetricSeq B) {bn : R} (hbn : bn = 1 ∨ bn = -1)
    {x : ℕ} (hx : x < n) (heven : Even x) :
    revAutocorr (appendBit B bn) x = 1 ∨ revAutocorr (appendBit B bn) x = -1 := by
  rcases heven with ⟨k, rfl⟩
  cases k with
  | zero =>
    change revAutocorr (appendBit B bn) 0 = 1 ∨ revAutocorr (appendBit B bn) 0 = -1
    rw [revAutocorr_zero (by omega)]
    have h0 : appendBit B bn ⟨0, by omega⟩ = B ⟨0, hx⟩ := appendBit_apply_of_lt B bn hx
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext
      simp
    rw [h0, hlast, appendBit_last]
    exact mul_binary_eq_one_or_neg_one (isBinarySeq_iff.mp hB_bin ⟨0, hx⟩) hbn
  | succ m =>
    have hidx : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
    have hlt : (2 * m + 1) + 1 < n := by omega
    rw [hidx, revAutocorr_appendBit_succ B bn hlt,
      isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd hB_skew ⟨m, rfl⟩, zero_add]
    exact mul_binary_eq_one_or_neg_one (isBinarySeq_iff.mp hB_bin ⟨(2 * m + 1) + 1, hlt⟩) hbn

/-- Every even-index sidelobe $\hat{C}_x(P)$ ($x < n$ even) of a pseudo-skew-symmetric sequence
$P$ of length $n + 1$ over a torsion-free commutative ring equals $1$ or $-1$. -/
theorem isPseudoSkewSymmetric_revAutocorr_even {n : ℕ} {R : Type*} [CommRing R]
    [NoZeroDivisors R] [CharZero R] {P : Fin (n + 1) → R} (hP : IsPseudoSkewSymmetric P)
    {x : ℕ} (hx : x < n) (heven : Even x) :
    revAutocorr P x = 1 ∨ revAutocorr P x = -1 := by
  rcases isPseudoSkewSymmetric_iff_exists_concat.mp hP with
    ⟨a, A, ha, hA_bin, hA_skew, rfl⟩ | ⟨B, b, hB_bin, hB_skew, hb, rfl⟩
  · rw [← revAutocorr_seqRev, seqRev_prependBit]
    exact revAutocorr_appendBit_even_of_isSkewSymmetricSeq hA_bin.seqRev hA_skew.seqRev ha hx heven
  · exact revAutocorr_appendBit_even_of_isSkewSymmetricSeq hB_bin hB_skew hb hx heven

/-- Every even-index sidelobe $\hat{C}_x(P)$ ($x < n$ even) of a pseudo-skew-symmetric sequence
$P$ of length $n + 1$ over a torsion-free commutative ring squares to $1$. -/
theorem isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one {n : ℕ} {R : Type*} [CommRing R]
    [NoZeroDivisors R] [CharZero R] {P : Fin (n + 1) → R} (hP : IsPseudoSkewSymmetric P)
    {x : ℕ} (hx : x < n) (heven : Even x) :
    revAutocorr P x ^ 2 = 1 := by
  rcases isPseudoSkewSymmetric_revAutocorr_even hP hx heven with h | h <;> simp [h]

/-- Every even-index sidelobe $\hat{C}_x(P)$ ($x < n$ even) of an integer pseudo-skew-symmetric
sequence $P$ of length $n + 1$ has absolute value $1$. -/
theorem isPseudoSkewSymmetric_abs_revAutocorr_even_eq_one {n : ℕ} {P : Fin (n + 1) → ℤ}
    (hP : IsPseudoSkewSymmetric P) {x : ℕ} (hx : x < n) (heven : Even x) :
    |revAutocorr P x| = 1 := by
  rcases isPseudoSkewSymmetric_revAutocorr_even hP hx heven with h | h <;> simp [h]

/-! ### 3. Sidelobe Energy Decomposition of Pseudo-Skew-Symmetric Sequences -/

private lemma card_range_filter_even (n : ℕ) :
    ((Finset.range n).filter Even).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have he : Even (m + m) := ⟨m, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h,
        Finset.card_insert_of_notMem (by simp), ih]
      omega
    · have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ih]
      omega

/-- Sharp sidelobe energy decomposition for a pseudo-skew-symmetric sequence $P$ of length $n + 1$:
$\mathbb{E}(P) = \lfloor (n + 1) / 2 \rfloor + \sum_{u < n,\,u\text{ odd}} \hat{C}_u(P)^2$. -/
theorem sidelobeEnergy_of_isPseudoSkewSymmetric {n : ℕ} {P : Fin (n + 1) → ℤ}
    (hP : IsPseudoSkewSymmetric P) :
    sidelobeEnergy P =
      (((n + 1) / 2 : ℕ) : ℤ) + ∑ u ∈ (Finset.range n).filter Odd, revAutocorr P u ^ 2 := by
  rw [sidelobeEnergy_eq_sum_revAutocorr_sq]
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.range n) Even]
  congr 1
  · have hones :
        ∑ u ∈ (Finset.range n).filter Even, revAutocorr P u ^ 2 =
          ∑ _u ∈ (Finset.range n).filter Even, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hu
      exact isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one hP hu.1 hu.2
    rw [hones]
    simp [card_range_filter_even]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp [Nat.not_even_iff_odd]

/-! ### 4. Linear-Time Sidelobe Energy Shift for Appending a Bit -/

/-- For a binary skew-symmetric sequence $B$ of length $n$ and $b_n \in \{1, -1\}$, the sidelobe
energy of $B \Vert b_n$ satisfies
$\mathbb{E}(B \Vert b_n) = \mathbb{E}(B) + n + 2 b_n \delta_+$. -/
theorem sidelobeEnergy_appendBit_of_isSkewSymmetricSeq {n : ℕ} {B : Fin n → ℤ}
    (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) {bn : ℤ}
    (hbn : bn = 1 ∨ bn = -1) :
    sidelobeEnergy (appendBit B bn) =
      sidelobeEnergy B + (n : ℤ) + 2 * bn * appendDelta B := by
  rcases (isSkewSymmetricSeq_iff.mp hB_skew).1 with ⟨l, hn_odd⟩
  have hn1 : 1 ≤ n := by omega
  have hP_pss : IsPseudoSkewSymmetric (appendBit B bn) :=
    isPseudoSkewSymmetric_appendBit hB_bin hB_skew hbn
  have hbn_sq : bn ^ 2 = 1 := by rcases hbn with rfl | rfl <;> norm_num
  have hE_P :
      sidelobeEnergy (appendBit B bn) =
        1 + ∑ u ∈ Finset.range (n - 1), revAutocorr (appendBit B bn) (u + 1) ^ 2 := by
    rw [sidelobeEnergy_eq_sum_revAutocorr_sq]
    have hlen : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ']
    have h0 : revAutocorr (appendBit B bn) 0 ^ 2 = 1 :=
      isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one hP_pss (by omega) Even.zero
    linarith
  have hdiff :
      sidelobeEnergy (appendBit B bn) - sidelobeEnergy B =
        1 + ∑ u ∈ Finset.range (n - 1),
          (revAutocorr (appendBit B bn) (u + 1) ^ 2 - revAutocorr B u ^ 2) := by
    rw [hE_P, sidelobeEnergy_eq_sum_revAutocorr_sq, add_sub_assoc, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n - 1)) Even] at hdiff
  have heven_sum :
      ∑ u ∈ (Finset.range (n - 1)).filter Even,
          (revAutocorr (appendBit B bn) (u + 1) ^ 2 - revAutocorr B u ^ 2) =
        2 * bn * appendDelta B + (((Finset.range (n - 1)).filter Even).card : ℤ) := by
    have hterm :
        ∑ u ∈ (Finset.range (n - 1)).filter Even,
            (revAutocorr (appendBit B bn) (u + 1) ^ 2 - revAutocorr B u ^ 2) =
          ∑ u ∈ (Finset.range (n - 1)).filter Even,
            (2 * bn * (if hu : u + 1 < n then revAutocorr B u * B ⟨u + 1, hu⟩ else 0) + 1) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hu
      have hlt : u + 1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      rw [revAutocorr_appendBit_succ B bn hlt]
      have hB_sq : B ⟨u + 1, hlt⟩ ^ 2 = 1 := hB_bin.sq_eq_one ⟨u + 1, hlt⟩
      calc
        (revAutocorr B u + B ⟨u + 1, hlt⟩ * bn) ^ 2 - revAutocorr B u ^ 2
            = 2 * bn * (revAutocorr B u * B ⟨u + 1, hlt⟩) + B ⟨u + 1, hlt⟩ ^ 2 * bn ^ 2 := by ring
        _ = 2 * bn * (revAutocorr B u * B ⟨u + 1, hlt⟩) + 1 := by rw [hB_sq, hbn_sq, mul_one]
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← appendDelta_def]
    simp
  have hodd_sum :
      ∑ u ∈ (Finset.range (n - 1)).filter (fun u ↦ ¬ Even u),
          (revAutocorr (appendBit B bn) (u + 1) ^ 2 - revAutocorr B u ^ 2) =
        (((Finset.range (n - 1)).filter (fun u ↦ ¬ Even u)).card : ℤ) := by
    have hones :
        ∑ u ∈ (Finset.range (n - 1)).filter (fun u ↦ ¬ Even u),
            (revAutocorr (appendBit B bn) (u + 1) ^ 2 - revAutocorr B u ^ 2) =
          ∑ _u ∈ (Finset.range (n - 1)).filter (fun u ↦ ¬ Even u), (1 : ℤ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hu
      have hodd : Odd u := Nat.not_even_iff_odd.mp hu.2
      rcases hodd with ⟨m, rfl⟩
      have heven_succ : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      have hlt : 2 * m + 1 + 1 < n := by omega
      rw [isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one hP_pss hlt heven_succ,
        isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd hB_skew ⟨m, rfl⟩]
      norm_num
    rw [hones]
    simp
  have hcards :
      (((Finset.range (n - 1)).filter Even).card : ℤ) +
          (((Finset.range (n - 1)).filter (fun u ↦ ¬ Even u)).card : ℤ) =
        (n : ℤ) - 1 := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (n - 1)) (p := Even)
    have hrc : (Finset.range (n - 1)).card = n - 1 := Finset.card_range (n - 1)
    omega
  linarith

/-! ### 5. Endpoint Stripping and Dropping on Skew-Symmetric Sequences -/

@[simp]
theorem dropFirst_dropLast {n : ℕ} {R : Type*} (B : Fin (n + 2) → R) :
    dropFirst (dropLast B) = stripEnds B := by
  ext i
  simp only [dropFirst_apply, dropLast_apply, stripEnds_apply]
  rfl

@[simp]
theorem dropLast_dropFirst {n : ℕ} {R : Type*} (B : Fin (n + 2) → R) :
    dropLast (dropFirst B) = stripEnds B := by
  ext i
  simp only [dropLast_apply, dropFirst_apply, stripEnds_apply]
  rfl

/-- Stripping both endpoints of a skew-symmetric sequence $B = b_0 \Vert B' \Vert b_{n+1}$ yields
a skew-symmetric sequence $B'$. -/
theorem isSkewSymmetricSeq_stripEnds {n : ℕ} {R : Type*} [Ring R] {B : Fin (n + 2) → R}
    (hB : IsSkewSymmetricSeq B) : IsSkewSymmetricSeq (stripEnds B) := by
  rcases isSkewSymmetricSeq_iff.mp hB with ⟨⟨l, hl⟩, hsym⟩
  rw [isSkewSymmetricSeq_iff]
  refine ⟨⟨l - 1, by omega⟩, fun i hi ↦ ?_⟩
  have hhi : (n + 2) / 2 + i < n + 2 := by omega
  have hstep := hsym i hhi
  have hidx1 : (⟨n / 2 + i + 1, by omega⟩ : Fin (n + 2)) = ⟨(n + 2) / 2 + i, hhi⟩ := by
    ext
    dsimp
    omega
  have hidx2 : (⟨n / 2 - i + 1, by omega⟩ : Fin (n + 2)) = ⟨(n + 2) / 2 - i, by omega⟩ := by
    ext
    dsimp
    omega
  simp only [stripEnds_apply]
  rw [hidx1, hidx2]
  exact hstep

/-- Dropping the final coordinate of a binary skew-symmetric sequence $B$ of length $n + 2$ yields
a pseudo-skew-symmetric sequence $b_0 \Vert B'$. -/
theorem isPseudoSkewSymmetric_dropLast_of_isSkewSymmetricSeq {n : ℕ} {R : Type*} [Ring R]
    {B : Fin (n + 2) → R} (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) :
    IsPseudoSkewSymmetric (dropLast B) := by
  rw [isPseudoSkewSymmetric_succ_iff, dropFirst_dropLast]
  exact ⟨isBinarySeq_dropLast hB_bin, Or.inl (isSkewSymmetricSeq_stripEnds hB_skew)⟩

/-- Dropping the initial coordinate of a binary skew-symmetric sequence $B$ of length $n + 2$
yields a pseudo-skew-symmetric sequence $B' \Vert b_{n+1}$. -/
theorem isPseudoSkewSymmetric_dropFirst_of_isSkewSymmetricSeq {n : ℕ} {R : Type*} [Ring R]
    {B : Fin (n + 2) → R} (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) :
    IsPseudoSkewSymmetric (dropFirst B) := by
  rw [isPseudoSkewSymmetric_succ_iff, dropLast_dropFirst]
  exact ⟨isBinarySeq_dropFirst hB_bin, Or.inr (isSkewSymmetricSeq_stripEnds hB_skew)⟩

/-! ### 6. Linear-Time Sidelobe Energy Shift for Dropping the Last Bit -/

/-- Reversed autocorrelation identity $\hat{C}_{i-1}(b_0 \Vert B') = \hat{C}_i(B) - b_i b_m$ for
$B \in R^{m+1}$ and $1 \le i \le m$. -/
theorem revAutocorr_dropLast {m : ℕ} {R : Type*} [Ring R] (B : Fin (m + 1) → R)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ m) :
    revAutocorr (dropLast B) (i - 1) =
      revAutocorr B i - B ⟨i, by omega⟩ * B (Fin.last m) := by
  rw [revAutocorr_eq_sum (dropLast B) (by omega), revAutocorr_eq_sum B (by omega)]
  have hlen : i - 1 + 1 = i := by omega
  let e : Fin i ≃ Fin (i - 1 + 1) := finCongr hlen.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hsum_eq :
      (∑ x : Fin i,
          dropLast B ⟨(e x).1, by omega⟩ *
            dropLast B ⟨(e x).1 + (m - 1 - (i - 1)), by omega⟩) =
        ∑ x : Fin i,
          B ⟨(x.castSucc : Fin (i + 1)).1, by omega⟩ *
            B ⟨(x.castSucc : Fin (i + 1)).1 + (m + 1 - 1 - i), by omega⟩ := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [e, finCongr_apply, Fin.val_cast, dropLast_apply]
    have hidx : x.1 + (m - 1 - (i - 1)) = x.1 + (m + 1 - 1 - i) := by omega
    congr 1
    congr 1
    ext
    simp [hidx]
  have hlast_eq :
      B ⟨(Fin.last i).1, by omega⟩ * B ⟨(Fin.last i).1 + (m + 1 - 1 - i), by omega⟩ =
        B ⟨i, by omega⟩ * B (Fin.last m) := by
    congr 1
    congr 1
    ext
    simp
    omega
  rw [hsum_eq, hlast_eq, add_sub_cancel_right]

private lemma sum_range_eq_sum_Ico_succ {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range m, f k = ∑ u ∈ Finset.Ico 1 (m + 1), f (u - 1) := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h
    omega
  · intro u hu
    rw [Finset.mem_Ico] at hu
    exact ⟨u - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    simp

/-- For a binary skew-symmetric sequence $B$ of length $m + 2$, the sidelobe energy of
`dropLast B` satisfies
$\mathbb{E}(b_0 \Vert B') = \mathbb{E}(B) + (m + 2) - 3 + 2 b_{m+1} \delta_-$. -/
theorem sidelobeEnergy_dropLast_succ_of_isSkewSymmetricSeq {m : ℕ} {B : Fin (m + 2) → ℤ}
    (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) :
    sidelobeEnergy (dropLast B) =
      sidelobeEnergy B + ((m + 2 : ℕ) : ℤ) - 3 +
        2 * B (Fin.last (m + 1)) * dropLastDelta B := by
  rcases (isSkewSymmetricSeq_iff.mp hB_skew).1 with ⟨l, hm_odd⟩
  have hm1 : 1 ≤ m := by omega
  have hP_pss : IsPseudoSkewSymmetric (dropLast B) :=
    isPseudoSkewSymmetric_dropLast_of_isSkewSymmetricSeq hB_bin hB_skew
  have hlast_sq : B (Fin.last (m + 1)) ^ 2 = 1 := hB_bin.sq_eq_one (Fin.last (m + 1))
  have hE_B :
      sidelobeEnergy B =
        1 + ∑ u ∈ Finset.Ico 1 (m + 1), revAutocorr B u ^ 2 := by
    rw [sidelobeEnergy_eq_sum_revAutocorr_sq]
    have hsub : m + 2 - 1 = m + 1 := rfl
    rw [hsub, Finset.sum_range_succ']
    have h0 : revAutocorr B 0 ^ 2 = 1 := by
      rw [revAutocorr_of_lt B (by omega), Nat.sub_zero]
      exact aperiodicAutocorr_sub_one_sq_of_isBinarySeq (by omega) hB_bin
    have hreindex :
        ∑ k ∈ Finset.range m, revAutocorr B (k + 1) ^ 2 =
          ∑ u ∈ Finset.Ico 1 (m + 1), revAutocorr B u ^ 2 := by
      rw [sum_range_eq_sum_Ico_succ m (fun k ↦ revAutocorr B (k + 1) ^ 2)]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_Ico] at hu
      have hu1 : u - 1 + 1 = u := by omega
      rw [hu1]
    linarith
  have hE_P :
      sidelobeEnergy (dropLast B) =
        ∑ u ∈ Finset.Ico 1 (m + 1), revAutocorr (dropLast B) (u - 1) ^ 2 := by
    rw [sidelobeEnergy_eq_sum_revAutocorr_sq]
    have hsub : m + 1 - 1 = m := rfl
    rw [hsub]
    exact sum_range_eq_sum_Ico_succ m (fun k ↦ revAutocorr (dropLast B) k ^ 2)
  have hdiff :
      sidelobeEnergy (dropLast B) - sidelobeEnergy B =
        -1 + ∑ u ∈ Finset.Ico 1 (m + 1),
          (revAutocorr (dropLast B) (u - 1) ^ 2 - revAutocorr B u ^ 2) := by
    rw [hE_P, hE_B]
    have hsub_sum :
        (∑ u ∈ Finset.Ico 1 (m + 1), revAutocorr (dropLast B) (u - 1) ^ 2) -
            (∑ u ∈ Finset.Ico 1 (m + 1), revAutocorr B u ^ 2) =
          ∑ u ∈ Finset.Ico 1 (m + 1),
            (revAutocorr (dropLast B) (u - 1) ^ 2 - revAutocorr B u ^ 2) :=
      (Finset.sum_sub_distrib _ _).symm
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (m + 1)) Even] at hdiff
  have heven_sum :
      ∑ u ∈ (Finset.Ico 1 (m + 1)).filter Even,
          (revAutocorr (dropLast B) (u - 1) ^ 2 - revAutocorr B u ^ 2) =
        2 * B (Fin.last (m + 1)) * dropLastDelta B +
          (((Finset.Ico 1 (m + 1)).filter Even).card : ℤ) := by
    have hterm :
        ∑ u ∈ (Finset.Ico 1 (m + 1)).filter Even,
            (revAutocorr (dropLast B) (u - 1) ^ 2 - revAutocorr B u ^ 2) =
          ∑ u ∈ (Finset.Ico 1 (m + 1)).filter Even,
            (2 * B (Fin.last (m + 1)) *
              (if hu : u < m + 2 then -revAutocorr B u * B ⟨u, hu⟩ else 0) + 1) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at hu
      have hlt : u < m + 2 := by omega
      simp only [hlt, ↓reduceDIte]
      rw [revAutocorr_dropLast B hu.1.1 (by omega)]
      have hB_sq : B ⟨u, hlt⟩ ^ 2 = 1 := hB_bin.sq_eq_one ⟨u, hlt⟩
      calc
        (revAutocorr B u - B ⟨u, hlt⟩ * B (Fin.last (m + 1))) ^ 2 - revAutocorr B u ^ 2
            = 2 * B (Fin.last (m + 1)) * (-revAutocorr B u * B ⟨u, hlt⟩) +
                B ⟨u, hlt⟩ ^ 2 * B (Fin.last (m + 1)) ^ 2 := by ring
        _ = 2 * B (Fin.last (m + 1)) * (-revAutocorr B u * B ⟨u, hlt⟩) + 1 := by
            rw [hB_sq, hlast_sq, mul_one]
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, dropLastDelta_def]
    simp
  have hodd_sum :
      ∑ u ∈ (Finset.Ico 1 (m + 1)).filter (fun u ↦ ¬ Even u),
          (revAutocorr (dropLast B) (u - 1) ^ 2 - revAutocorr B u ^ 2) =
        (((Finset.Ico 1 (m + 1)).filter (fun u ↦ ¬ Even u)).card : ℤ) := by
    have hones :
        ∑ u ∈ (Finset.Ico 1 (m + 1)).filter (fun u ↦ ¬ Even u),
            (revAutocorr (dropLast B) (u - 1) ^ 2 - revAutocorr B u ^ 2) =
          ∑ _u ∈ (Finset.Ico 1 (m + 1)).filter (fun u ↦ ¬ Even u), (1 : ℤ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at hu
      have hodd : Odd u := Nat.not_even_iff_odd.mp hu.2
      rcases hodd with ⟨k, rfl⟩
      have heven_pred : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
      have hlt : 2 * k + 1 - 1 < m := by omega
      rw [isPseudoSkewSymmetric_revAutocorr_even_sq_eq_one hP_pss hlt heven_pred,
        isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd hB_skew ⟨k, rfl⟩]
      norm_num
    rw [hones]
    simp
  have hcards :
      (((Finset.Ico 1 (m + 1)).filter Even).card : ℤ) +
          (((Finset.Ico 1 (m + 1)).filter (fun u ↦ ¬ Even u)).card : ℤ) =
        (m : ℤ) := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 (m + 1)) (p := Even)
    have hic : (Finset.Ico 1 (m + 1)).card = m := by simp
    omega
  push_cast
  linarith

/-- For a binary skew-symmetric sequence $B$ of length $n \ge 3$, the sidelobe energy of the
$(n - 1)$-prefix $P_i = B_i$ satisfies
$\mathbb{E}(P) = \mathbb{E}(B) + n - 3 + 2 b_{n-1} \delta_-$. -/
theorem sidelobeEnergy_dropLast_of_isSkewSymmetricSeq {n : ℕ} {B : Fin n → ℤ}
    (hB_bin : IsBinarySeq B) (hB_skew : IsSkewSymmetricSeq B) (hn : 3 ≤ n) :
    sidelobeEnergy (fun i : Fin (n - 1) ↦ B ⟨i.1, by omega⟩) =
      sidelobeEnergy B + (n : ℤ) - 3 + 2 * B ⟨n - 1, by omega⟩ * dropLastDelta B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hdl : (fun i : Fin (m + 2 - 1) ↦ B ⟨i.1, by omega⟩) = dropLast B := by
    ext i
    simp only [dropLast_apply]
    rfl
  have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
    ext
    simp
  rw [hdl, hlast]
  exact sidelobeEnergy_dropLast_succ_of_isSkewSymmetricSeq hB_bin hB_skew

/-! ### 7. Sequence Operators, Candidate Merit-Factor Bridges, and Barker Witnesses -/

/-- Operator $\eta_0$ preserves skew-symmetry on sequences of length $n + 2$. -/
theorem isSkewSymmetricSeq_eta0 {n : ℕ} {B : Fin (n + 2) → ℤ} (hB : IsSkewSymmetricSeq B) :
    IsSkewSymmetricSeq (eta0 B) := by
  rw [eta0_def]
  exact isSkewSymmetricSeq_stripEnds hB

/-- Operator $\eta_0$ preserves the binary property on sequences of length $n + 2$. -/
theorem isBinarySeq_eta0 {n : ℕ} {B : Fin (n + 2) → ℤ} (hB : IsBinarySeq B) :
    IsBinarySeq (eta0 B) := by
  rw [eta0_def]
  exact isBinarySeq_stripEnds hB

/-- Operator $\eta_1$ maps every binary skew-symmetric sequence to a pseudo-skew-symmetric
sequence. -/
theorem isPseudoSkewSymmetric_eta1 {n : ℕ} {L : Fin n → ℤ} (hL_bin : IsBinarySeq L)
    (hL_skew : IsSkewSymmetricSeq L) : IsPseudoSkewSymmetric (eta1 L) := by
  rw [eta1_def]
  exact isPseudoSkewSymmetric_appendBit hL_bin hL_skew (Or.inl rfl)

/-- Operator $\eta_2$ maps every binary skew-symmetric sequence to a pseudo-skew-symmetric
sequence. -/
theorem isPseudoSkewSymmetric_eta2 {n : ℕ} {L : Fin n → ℤ} (hL_bin : IsBinarySeq L)
    (hL_skew : IsSkewSymmetricSeq L) : IsPseudoSkewSymmetric (eta2 L) := by
  rw [eta2_def]
  exact isPseudoSkewSymmetric_appendBit hL_bin hL_skew (Or.inr rfl)

/-- Operator $\eta_3$ maps every binary skew-symmetric sequence of length $n + 2$ to a
pseudo-skew-symmetric sequence. -/
theorem isPseudoSkewSymmetric_eta3 {n : ℕ} {B : Fin (n + 2) → ℤ} (hB_bin : IsBinarySeq B)
    (hB_skew : IsSkewSymmetricSeq B) : IsPseudoSkewSymmetric (eta3 B) := by
  rw [eta3_def]
  exact isPseudoSkewSymmetric_dropFirst_of_isSkewSymmetricSeq hB_bin hB_skew

/-- Operator $\eta_4$ maps every binary skew-symmetric sequence of length $n + 2$ to a
pseudo-skew-symmetric sequence. -/
theorem isPseudoSkewSymmetric_eta4 {n : ℕ} {B : Fin (n + 2) → ℤ} (hB_bin : IsBinarySeq B)
    (hB_skew : IsSkewSymmetricSeq B) : IsPseudoSkewSymmetric (eta4 B) := by
  rw [eta4_def]
  exact isPseudoSkewSymmetric_dropLast_of_isSkewSymmetricSeq hB_bin hB_skew

/-- Operator $\eta_5$ maps every binary skew-symmetric sequence to a pseudo-skew-symmetric
sequence. -/
theorem isPseudoSkewSymmetric_eta5 {n : ℕ} {L : Fin n → ℤ} (hL_bin : IsBinarySeq L)
    (hL_skew : IsSkewSymmetricSeq L) : IsPseudoSkewSymmetric (eta5 L) := by
  rw [eta5_def]
  exact isPseudoSkewSymmetric_prependBit (Or.inl rfl) hL_bin hL_skew

/-- Operator $\eta_6$ maps every binary skew-symmetric sequence to a pseudo-skew-symmetric
sequence. -/
theorem isPseudoSkewSymmetric_eta6 {n : ℕ} {L : Fin n → ℤ} (hL_bin : IsBinarySeq L)
    (hL_skew : IsSkewSymmetricSeq L) : IsPseudoSkewSymmetric (eta6 L) := by
  rw [eta6_def]
  exact isPseudoSkewSymmetric_prependBit (Or.inr rfl) hL_bin hL_skew

/-- Soundness of the $O(n)$ next-length merit-factor probe formula: for a binary skew-symmetric
sequence $B'$ of length $n$ and $b_n \in \{1, -1\}$, the linear-time ratio equals
`golayMeritFactor (appendBit B' bn)`. -/
theorem golayMeritFactor_appendBit_of_isSkewSymmetricSeq {n : ℕ} {B' : Fin n → ℤ}
    (hB_bin : IsBinarySeq B') (hB_skew : IsSkewSymmetricSeq B') {bn : ℤ}
    (hbn : bn = 1 ∨ bn = -1) :
    ((n + 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((sidelobeEnergy B' + (n : ℤ) + 2 * bn * appendDelta B' : ℤ) : ℝ)) =
      golayMeritFactor (appendBit B' bn) := by
  rw [golayMeritFactor_def, sidelobeEnergy_appendBit_of_isSkewSymmetricSeq hB_bin hB_skew hbn]

/-- Soundness of the $O(n)$ previous-length merit-factor probe formula on `dropLast B'` for
binary skew-symmetric $B'$ of length $m + 2$. -/
theorem golayMeritFactor_dropLast_succ_of_isSkewSymmetricSeq {m : ℕ} {B' : Fin (m + 2) → ℤ}
    (hB_bin : IsBinarySeq B') (hB_skew : IsSkewSymmetricSeq B') :
    ((m + 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((sidelobeEnergy B' + ((m + 2 : ℕ) : ℤ) - 3 +
          2 * B' (Fin.last (m + 1)) * dropLastDelta B' : ℤ) : ℝ)) =
      golayMeritFactor (dropLast B') := by
  rw [golayMeritFactor_def, sidelobeEnergy_dropLast_succ_of_isSkewSymmetricSeq hB_bin hB_skew]

/-- Soundness of the $O(n)$ previous-length merit-factor probe formula: for a binary
skew-symmetric sequence $B'$ of length $n \ge 3$, the linear-time ratio equals the Golay merit
factor of its $(n - 1)$-prefix. -/
theorem golayMeritFactor_dropLast_of_isSkewSymmetricSeq {n : ℕ} {B' : Fin n → ℤ}
    (hB_bin : IsBinarySeq B') (hB_skew : IsSkewSymmetricSeq B') (hn : 3 ≤ n) :
    ((n - 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((sidelobeEnergy B' + (n : ℤ) - 3 +
          2 * B' ⟨n - 1, by omega⟩ * dropLastDelta B' : ℤ) : ℝ)) =
      golayMeritFactor (fun i : Fin (n - 1) ↦ B' ⟨i.1, by omega⟩) := by
  rw [golayMeritFactor_def, sidelobeEnergy_dropLast_of_isSkewSymmetricSeq hB_bin hB_skew hn]

/-! ### 8. Concrete Non-Vacuity Witnesses and Energy Discrepancy Counterexample -/

private lemma barkerFiveSeq_sym_entries :
    barkerFiveSeq 3 = -barkerFiveSeq 1 ∧ barkerFiveSeq 4 = barkerFiveSeq 0 := by
  have hsym := (isSkewSymmetricSeq_iff.mp isSkewSymmetricSeq_barkerFiveSeq).2
  have h1 := hsym 1 (by decide)
  have h2 := hsym 2 (by decide)
  refine ⟨?_, ?_⟩
  · simpa using h1
  · simpa using h2

private lemma barkerFiveSeq_revAutocorr_zero_and_two :
    revAutocorr barkerFiveSeq 0 = 1 ∧
      revAutocorr barkerFiveSeq 2 = 1 ∧
      barkerFiveSeq 0 * barkerFiveSeq 2 = 1 := by
  obtain ⟨h3, h4⟩ := barkerFiveSeq_sym_entries
  have hc0 : revAutocorr barkerFiveSeq 0 = 1 := by
    rw [revAutocorr_zero (by decide)]
    change barkerFiveSeq 0 * barkerFiveSeq 4 = 1
    rw [h4]
    exact isBinarySeq_barkerFiveSeq.mul_self 0
  have hc2_expr : revAutocorr barkerFiveSeq 2 = 2 * (barkerFiveSeq 0 * barkerFiveSeq 2) - 1 := by
    rw [revAutocorr_eq_sum barkerFiveSeq (by decide), Fin.sum_univ_three]
    change barkerFiveSeq 0 * barkerFiveSeq 2 + barkerFiveSeq 1 * barkerFiveSeq 3 +
        barkerFiveSeq 2 * barkerFiveSeq 4 = _
    have h11 : barkerFiveSeq 1 * barkerFiveSeq 1 = 1 := isBinarySeq_barkerFiveSeq.mul_self 1
    rw [h3, h4]
    linarith
  have henergy :
      sidelobeEnergy barkerFiveSeq =
        revAutocorr barkerFiveSeq 0 ^ 2 + revAutocorr barkerFiveSeq 2 ^ 2 := by
    rw [sidelobeEnergy_eq_sum_even_revAutocorr_sq isSkewSymmetricSeq_barkerFiveSeq]
    have hset : (Finset.range (5 - 1)).filter Even = ({0, 2} : Finset ℕ) := by decide
    rw [hset]
    simp
  have hprod : barkerFiveSeq 0 * barkerFiveSeq 2 = 1 := by
    rcases isBinarySeq_iff.mp isBinarySeq_barkerFiveSeq 0 with h0 | h0 <;>
      rcases isBinarySeq_iff.mp isBinarySeq_barkerFiveSeq 2 with h2 | h2
    · simp [h0, h2]
    · exfalso
      rw [sidelobeEnergy_barkerFiveSeq, hc0, hc2_expr, h0, h2] at henergy
      norm_num at henergy
    · exfalso
      rw [sidelobeEnergy_barkerFiveSeq, hc0, hc2_expr, h0, h2] at henergy
      norm_num at henergy
    · simp [h0, h2]
  exact ⟨hc0, by linarith, hprod⟩

/-- Applying $\eta_0$ to `barkerFiveSeq` produces a binary sequence of length $3$. -/
theorem isBinarySeq_eta0_barkerFiveSeq : IsBinarySeq (eta0 barkerFiveSeq) :=
  isBinarySeq_eta0 isBinarySeq_barkerFiveSeq

/-- Applying $\eta_0$ to `barkerFiveSeq` produces a skew-symmetric sequence of length $3$. -/
theorem isSkewSymmetricSeq_eta0_barkerFiveSeq : IsSkewSymmetricSeq (eta0 barkerFiveSeq) :=
  isSkewSymmetricSeq_eta0 isSkewSymmetricSeq_barkerFiveSeq

/-- The stripped sequence $\eta_0(\mathrm{barkerFiveSeq})$ has sidelobe energy $1$. -/
theorem sidelobeEnergy_eta0_barkerFiveSeq : sidelobeEnergy (eta0 barkerFiveSeq) = 1 := by
  rw [sidelobeEnergy_eq_sum_even_revAutocorr_sq isSkewSymmetricSeq_eta0_barkerFiveSeq]
  have hset : (Finset.range (3 - 1)).filter Even = ({0} : Finset ℕ) := by decide
  rw [hset, Finset.sum_singleton, revAutocorr_of_lt _ (by decide)]
  exact aperiodicAutocorr_sub_one_sq_of_isBinarySeq (by decide) isBinarySeq_eta0_barkerFiveSeq

/-- The stripped sequence $\eta_0(\mathrm{barkerFiveSeq})$ has Golay merit factor $9 / 2$. -/
theorem golayMeritFactor_eta0_barkerFiveSeq :
    golayMeritFactor (eta0 barkerFiveSeq) = 9 / 2 := by
  rw [golayMeritFactor_def, sidelobeEnergy_eta0_barkerFiveSeq]
  norm_num

/-- Appending $1$ to `barkerFiveSeq` via $\eta_1$ yields a pseudo-skew-symmetric sequence of
length $6$. -/
theorem isPseudoSkewSymmetric_eta1_barkerFiveSeq :
    IsPseudoSkewSymmetric (eta1 barkerFiveSeq) :=
  isPseudoSkewSymmetric_eta1 isBinarySeq_barkerFiveSeq isSkewSymmetricSeq_barkerFiveSeq

/-- The pseudo-skew-symmetric sequence $\eta_1(\mathrm{barkerFiveSeq})$ has sidelobe energy $7$. -/
theorem sidelobeEnergy_eta1_barkerFiveSeq : sidelobeEnergy (eta1 barkerFiveSeq) = 7 := by
  rw [eta1_def,
    sidelobeEnergy_appendBit_of_isSkewSymmetricSeq isBinarySeq_barkerFiveSeq
      isSkewSymmetricSeq_barkerFiveSeq (Or.inl rfl),
    sidelobeEnergy_barkerFiveSeq]
  obtain ⟨h3, _⟩ := barkerFiveSeq_sym_entries
  obtain ⟨hc0, hc2, _⟩ := barkerFiveSeq_revAutocorr_zero_and_two
  have hdelta : appendDelta barkerFiveSeq = 0 := by
    rw [appendDelta_def]
    have hset : (Finset.range (5 - 1)).filter Even = ({0, 2} : Finset ℕ) := by decide
    rw [hset, Finset.sum_pair (by decide)]
    have hp0 :
        (if hu : 0 + 1 < 5 then revAutocorr barkerFiveSeq 0 * barkerFiveSeq ⟨0 + 1, hu⟩ else 0) =
          revAutocorr barkerFiveSeq 0 * barkerFiveSeq 1 := rfl
    have hp2 :
        (if hu : 2 + 1 < 5 then revAutocorr barkerFiveSeq 2 * barkerFiveSeq ⟨2 + 1, hu⟩ else 0) =
          revAutocorr barkerFiveSeq 2 * barkerFiveSeq 3 := rfl
    rw [hp0, hp2, hc0, hc2, h3]
    ring
  rw [hdelta]
  norm_num

/-- The pseudo-skew-symmetric sequence $\eta_1(\mathrm{barkerFiveSeq})$ has Golay merit factor
$18 / 7$. -/
theorem golayMeritFactor_eta1_barkerFiveSeq :
    golayMeritFactor (eta1 barkerFiveSeq) = 18 / 7 := by
  rw [golayMeritFactor_def, sidelobeEnergy_eta1_barkerFiveSeq]
  norm_num

/-- On $P = \eta_1(\mathrm{barkerFiveSeq})$ ($n = 5$), the literal printed expression
$\lfloor 5 / 2 \rfloor + \sum_{u=1,\,u\text{ odd}}^5 \hat{C}_u(P)^2$ evaluates to $42$. -/
theorem pss_energy_line200_lhs_eta1_barkerFiveSeq :
    ((5 / 2 : ℕ) : ℤ) +
        ∑ u ∈ (Finset.Icc 1 5).filter Odd, revAutocorr (eta1 barkerFiveSeq) u ^ 2 = 42 := by
  have hsharp := sidelobeEnergy_of_isPseudoSkewSymmetric isPseudoSkewSymmetric_eta1_barkerFiveSeq
  rw [sidelobeEnergy_eta1_barkerFiveSeq] at hsharp
  have hrange : (Finset.range 5).filter Odd = ({1, 3} : Finset ℕ) := by decide
  rw [hrange, Finset.sum_pair (by decide)] at hsharp
  have hicc : (Finset.Icc 1 5).filter Odd = ({1, 3, 5} : Finset ℕ) := by decide
  have hc5 : revAutocorr (eta1 barkerFiveSeq) 5 = 6 := by
    rw [revAutocorr_sub_one (by decide),
      aperiodicAutocorr_zero_of_isBinarySeq isPseudoSkewSymmetric_eta1_barkerFiveSeq.isBinarySeq]
    norm_num
  rw [hicc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hc5]
  norm_num at hsharp ⊢
  linarith

/-- Counterexample showing that for $P = \eta_1(\mathrm{barkerFiveSeq})$ ($n = 5$), the printed
formula $\lfloor n / 2 \rfloor + \sum_{u=1,\,u\text{ odd}}^n \hat{C}_u(P)^2$ does not equal
`sidelobeEnergy P`. -/
theorem pss_energy_line200_counterexample :
    ((5 / 2 : ℕ) : ℤ) +
        ∑ u ∈ (Finset.Icc 1 5).filter Odd, revAutocorr (eta1 barkerFiveSeq) u ^ 2 ≠
      sidelobeEnergy (eta1 barkerFiveSeq) := by
  rw [pss_energy_line200_lhs_eta1_barkerFiveSeq, sidelobeEnergy_eta1_barkerFiveSeq]
  decide

/-- Dropping the final bit of `barkerFiveSeq` via $\eta_4$ yields a pseudo-skew-symmetric sequence
of length $4$. -/
theorem isPseudoSkewSymmetric_eta4_barkerFiveSeq :
    IsPseudoSkewSymmetric (eta4 barkerFiveSeq) :=
  isPseudoSkewSymmetric_eta4 isBinarySeq_barkerFiveSeq isSkewSymmetricSeq_barkerFiveSeq

/-- The pseudo-skew-symmetric sequence $\eta_4(\mathrm{barkerFiveSeq})$ has sidelobe energy $2$. -/
theorem sidelobeEnergy_eta4_barkerFiveSeq : sidelobeEnergy (eta4 barkerFiveSeq) = 2 := by
  rw [eta4_def,
    sidelobeEnergy_dropLast_succ_of_isSkewSymmetricSeq isBinarySeq_barkerFiveSeq
      isSkewSymmetricSeq_barkerFiveSeq,
    sidelobeEnergy_barkerFiveSeq]
  obtain ⟨_, h4⟩ := barkerFiveSeq_sym_entries
  obtain ⟨_, hc2, hprod⟩ := barkerFiveSeq_revAutocorr_zero_and_two
  have hdelta : dropLastDelta barkerFiveSeq = -barkerFiveSeq 2 := by
    rw [dropLastDelta_def]
    have hset : (Finset.Ico 1 (5 - 1)).filter Even = ({2} : Finset ℕ) := by decide
    rw [hset, Finset.sum_singleton]
    have hp2 :
        (if hu : 2 < 5 then -revAutocorr barkerFiveSeq 2 * barkerFiveSeq ⟨2, hu⟩ else 0) =
          -revAutocorr barkerFiveSeq 2 * barkerFiveSeq 2 := rfl
    rw [hp2, hc2]
    ring
  change 2 + ((3 + 2 : ℕ) : ℤ) - 3 + 2 * barkerFiveSeq 4 * dropLastDelta barkerFiveSeq = 2
  rw [h4, hdelta]
  calc
    2 + ((3 + 2 : ℕ) : ℤ) - 3 + 2 * barkerFiveSeq 0 * -barkerFiveSeq 2
        = 4 - 2 * (barkerFiveSeq 0 * barkerFiveSeq 2) := by push_cast; ring
    _ = 2 := by rw [hprod]; norm_num

/-- The pseudo-skew-symmetric sequence $\eta_4(\mathrm{barkerFiveSeq})$ has Golay merit factor
$4$. -/
theorem golayMeritFactor_eta4_barkerFiveSeq :
    golayMeritFactor (eta4 barkerFiveSeq) = 4 := by
  rw [golayMeritFactor_def, sidelobeEnergy_eta4_barkerFiveSeq]
  norm_num

end Papers.arxiv_2206_12070

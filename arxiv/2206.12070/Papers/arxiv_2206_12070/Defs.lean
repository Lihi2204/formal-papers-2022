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

public import PaperLib.InformationTheory.Coding.AperiodicAutocorrelation
public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `arXiv:2206.12070v1`

This module formalizes the core sequence, restriction-class, potential, flip, and search-iterate
carriers of Miroslav Dimitrov, *"New Classes of Binary Sequences with High Merit Factor"*
(`arXiv:2206.12070v1`), building on canonical Golay autocorrelation and symmetry foundations in
`PaperLib.InformationTheory.Coding.AperiodicAutocorrelation` and Mathlib's `Composition`:

1. **Reversed autocorrelation and sidelobe array**:
   `revAutocorr` ($\hat{C}_i(B) = C_{n - 1 - i}(B)$), `sidelobeArray` ($S_B$), energy reindexing
   $\mathbb{E}(B) = \sum_{u=0}^{n-2} \hat{C}_u(B)^2$, vanishing odd-index entries of $S_B$ for
   skew-symmetric sequences, and even-index energy collapse.
2. **Sequence boundary operators and pseudo-skew-symmetry**:
   `prependBit`, `appendBit`, `dropFirst`, `dropLast`, `stripEnds`, operators `eta0`–`eta6`, and
   `IsPseudoSkewSymmetric`.
3. **Restriction classes, composition projections, ternary sequences, and potentials**:
   `restrictionClass` ($R_n^k$), `skewRestrictionClass` ($\mathscr{R}_n^k$), `compositionPrefix`,
   `compositionSkewClass` ($\mathbb{B}_n^c$), `fixedPartCountSkewClass`
   ($\mathscr{R}_n^{k \mid m}$), `zeroedTernarySeq` ($R^z$), `potential` ($\mathscr{U}$), and
   `normalizedPotential` ($\mathscr{U}^\star$).
4. **Symmetric pair flips and merit-factor search iterates**:
   `flipSymmetricPair` ($B^q$), linear-time energy-shift sums `appendDelta` and `dropLastDelta`,
   `IsImprovingFlip`, `MeritSearchIterate`, and `meritSearchStep`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12070.revAutocorr`, `Papers.arxiv_2206_12070.sidelobeArray`,
  `Papers.arxiv_2206_12070.sidelobeEnergy_eq_sum_revAutocorr_sq`,
  `Papers.arxiv_2206_12070.isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd`,
  `Papers.arxiv_2206_12070.sidelobeEnergy_eq_sum_even_revAutocorr_sq`.
* `Papers.arxiv_2206_12070.prependBit`, `Papers.arxiv_2206_12070.appendBit`,
  `Papers.arxiv_2206_12070.dropFirst`, `Papers.arxiv_2206_12070.dropLast`,
  `Papers.arxiv_2206_12070.stripEnds`, `Papers.arxiv_2206_12070.eta0`–`eta6`,
  `Papers.arxiv_2206_12070.IsPseudoSkewSymmetric`.
* `Papers.arxiv_2206_12070.restrictionClass`, `Papers.arxiv_2206_12070.skewRestrictionClass`,
  `Papers.arxiv_2206_12070.compositionPrefix`, `Papers.arxiv_2206_12070.compositionSkewClass`,
  `Papers.arxiv_2206_12070.fixedPartCountSkewClass`,
  `Papers.arxiv_2206_12070.zeroedTernarySeq`, `Papers.arxiv_2206_12070.potential`,
  `Papers.arxiv_2206_12070.normalizedPotential`.
* `Papers.arxiv_2206_12070.flipSymmetricPair`, `Papers.arxiv_2206_12070.appendDelta`,
  `Papers.arxiv_2206_12070.dropLastDelta`, `Papers.arxiv_2206_12070.IsImprovingFlip`,
  `Papers.arxiv_2206_12070.MeritSearchIterate`, `Papers.arxiv_2206_12070.meritSearchStep`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2206.12070v1`):
  * Sections II–III (L119, L128–147):
    `revAutocorr`, `revAutocorr_eq_sum`, `revAutocorr_zero`, `sidelobeArray`,
    `sidelobeEnergy_eq_sum_revAutocorr_sq`, `isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd`,
    `sidelobeEnergy_eq_sum_even_revAutocorr_sq`.
  * Section III (Definition 1, L151–154) & Section VI (Table III, L505–511):
    `IsPseudoSkewSymmetric`, `isPseudoSkewSymmetric_succ_iff`, `IsPseudoSkewSymmetric.even_len`,
    `prependBit`, `appendBit`, `dropFirst`, `dropLast`, `stripEnds`, `eta0`–`eta6`.
  * Section IV (L288–292, L306–315, L332, L361, L371):
    `restrictionClass`, `skewRestrictionClass`, `compositionPrefix`, `compositionSkewClass`,
    `fixedPartCountSkewClass`, `zeroedTernarySeq`, `isSkewSymmetricSeq_zeroedTernarySeq`,
    `potential`, `compositionPotential`, `normalizedPotential`, `compositionNormalizedPotential`.
  * Section V (Theorem 1, Algorithm 1, L407, L423–484) &
    Section III (L208, L246): `flipSymmetricPair`, `appendDelta`, `dropLastDelta`,
    `IsImprovingFlip`, `MeritSearchIterate`, `meritSearchStep`.
-/

public section

namespace Papers.arxiv_2206_12070

open CodingTheory

/-! ### 1. Reversed Autocorrelation and Sidelobe Array -/

/-- The reversed autocorrelation $\hat{C}_i(B) = C_{n - 1 - i}(B)$ of a sequence $B \in R^n$ for
$0 \le i < n$ (guarded to $0$ when $i \ge n$). -/
def revAutocorr {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) (i : ℕ) : R :=
  if i < n then aperiodicAutocorr B (n - 1 - i) else 0

theorem revAutocorr_def {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) :
    revAutocorr B = fun i ↦ if i < n then aperiodicAutocorr B (n - 1 - i) else 0 := by
  rfl

theorem revAutocorr_apply {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) (i : ℕ) :
    revAutocorr B i = if i < n then aperiodicAutocorr B (n - 1 - i) else 0 := by
  rfl

/-- For indices $i < n$, `revAutocorr B i` equals the aperiodic autocorrelation at lag
$n - 1 - i$. -/
theorem revAutocorr_of_lt {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) {i : ℕ}
    (hi : i < n) : revAutocorr B i = aperiodicAutocorr B (n - 1 - i) := by
  rw [revAutocorr_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

@[simp]
theorem revAutocorr_of_le {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) {i : ℕ}
    (hi : n ≤ i) : revAutocorr B i = 0 := by
  rw [revAutocorr_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)]

/-- Explicit sum representation $\hat{C}_i(B) = \sum_{j=0}^i b_j b_{j + n - 1 - i}$ for
$0 \le i < n$. -/
theorem revAutocorr_eq_sum {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) {i : ℕ}
    (hi : i < n) :
    revAutocorr B i =
      ∑ j : Fin (i + 1), B ⟨j.1, by omega⟩ * B ⟨j.1 + (n - 1 - i), by omega⟩ := by
  rw [revAutocorr_of_lt B hi, aperiodicAutocorr_apply]
  have hlen : n - (n - 1 - i) = i + 1 := by omega
  let e : Fin (i + 1) ≃ Fin (n - (n - 1 - i)) := finCongr hlen.symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e]

/-- At index $0$, $\hat{C}_0(B) = C_{n-1}(B) = b_0 b_{n-1}$ for $n \ge 1$. -/
theorem revAutocorr_zero {n : ℕ} {R : Type*} [Semiring R] (hn : 1 ≤ n) (B : Fin n → R) :
    revAutocorr B 0 = B ⟨0, by omega⟩ * B ⟨n - 1, by omega⟩ := by
  rw [revAutocorr_of_lt B (by omega), Nat.sub_zero, aperiodicAutocorr_sub_one hn]

/-- At index $n - 1$, $\hat{C}_{n-1}(B) = C_0(B)$ is the mainlobe for $n \ge 1$. -/
theorem revAutocorr_sub_one {n : ℕ} {R : Type*} [Semiring R] (hn : 1 ≤ n) (B : Fin n → R) :
    revAutocorr B (n - 1) = aperiodicAutocorr B 0 := by
  rw [revAutocorr_of_lt B (by omega), Nat.sub_self]

/-- Reversing a sequence over a commutative semiring preserves $\hat{C}_i$. -/
@[simp]
theorem revAutocorr_seqRev {n : ℕ} {R : Type*} [CommSemiring R] (B : Fin n → R) (i : ℕ) :
    revAutocorr (seqRev B) i = revAutocorr B i := by
  simp [revAutocorr_apply]

/-- Negating a sequence over a commutative ring preserves $\hat{C}_i$. -/
@[simp]
theorem revAutocorr_seqNeg {n : ℕ} {R : Type*} [CommRing R] (B : Fin n → R) (i : ℕ) :
    revAutocorr (seqNeg B) i = revAutocorr B i := by
  simp [revAutocorr_apply]

/-- The 0-indexed sidelobe array $S_B = [\hat{C}_0(B), \dots, \hat{C}_{n-1}(B)]$. -/
def sidelobeArray {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) (i : Fin n) : R :=
  revAutocorr B i.1

theorem sidelobeArray_def {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) :
    sidelobeArray B = fun i : Fin n ↦ revAutocorr B i.1 := by
  rfl

@[simp]
theorem sidelobeArray_apply {n : ℕ} {R : Type*} [Semiring R] (B : Fin n → R) (i : Fin n) :
    sidelobeArray B i = revAutocorr B i.1 := by
  rfl

@[simp]
theorem sidelobeArray_seqRev {n : ℕ} {R : Type*} [CommSemiring R] (B : Fin n → R) :
    sidelobeArray (seqRev B) = sidelobeArray B := by
  ext i
  simp

/-- Reindexing the sidelobe energy in terms of $\hat{C}_u(B)$:
$\mathbb{E}(B) = \sum_{u=0}^{n-2} \hat{C}_u(B)^2$. -/
theorem sidelobeEnergy_eq_sum_revAutocorr_sq {n : ℕ} {R : Type*} [CommRing R] (B : Fin n → R) :
    sidelobeEnergy B = ∑ u ∈ Finset.range (n - 1), revAutocorr B u ^ 2 := by
  rw [sidelobeEnergy_def]
  refine Finset.sum_bij (fun u _ ↦ n - 1 - u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_range]
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_Ico] at hu₁ hu₂
    omega
  · intro v hv
    rw [Finset.mem_range] at hv
    refine ⟨n - 1 - v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    rw [Finset.mem_Ico] at hu
    have hlt : n - 1 - u < n := by omega
    have hsub : n - 1 - (n - 1 - u) = u := by omega
    rw [revAutocorr_of_lt B hlt, hsub]

/-- For a skew-symmetric sequence $B$ over a characteristic-zero integral domain, $\hat{C}_i(B) = 0$
for every odd index $i$. -/
theorem isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd {n : ℕ} {R : Type*} [CommRing R]
    [NoZeroDivisors R] [CharZero R] {B : Fin n → R} (hB : IsSkewSymmetricSeq B) {i : ℕ}
    (hi : Odd i) : revAutocorr B i = 0 := by
  by_cases hlt : i < n
  · rw [revAutocorr_of_lt B hlt]
    rcases (isSkewSymmetricSeq_iff.mp hB).1 with ⟨l, hn⟩
    rcases hi with ⟨m, rfl⟩
    have hodd_lag : Odd (n - 1 - (2 * m + 1)) := ⟨l - m - 1, by omega⟩
    exact hB.aperiodicAutocorr_eq_zero_of_odd hodd_lag
  · exact revAutocorr_of_le B (not_lt.mp hlt)

/-- Even-index sidelobe energy collapse for skew-symmetric sequences over a characteristic-zero
integral domain: $\mathbb{E}(B) = \sum_{u=0,\,u\text{ even}}^{n-2} \hat{C}_u(B)^2$. -/
theorem sidelobeEnergy_eq_sum_even_revAutocorr_sq {n : ℕ} {R : Type*} [CommRing R]
    [NoZeroDivisors R] [CharZero R] {B : Fin n → R} (hB : IsSkewSymmetricSeq B) :
    sidelobeEnergy B = ∑ u ∈ (Finset.range (n - 1)).filter Even, revAutocorr B u ^ 2 := by
  rw [sidelobeEnergy_eq_sum_revAutocorr_sq]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
  have hodd : Odd u := Nat.not_even_iff_odd.mp fun he ↦ hnot (Finset.mem_filter.mpr ⟨hu, he⟩)
  rw [isSkewSymmetricSeq_revAutocorr_eq_zero_of_odd hB hodd, zero_pow (by decide)]

/-! ### 2. Boundary Operators, Sequence Operators, and Pseudo-Skew-Symmetry -/

/-- Prepending a single element $a$ to $X \in R^n$, forming $a \Vert X \in R^{n+1}$. -/
def prependBit {n : ℕ} {R : Type*} (a : R) (X : Fin n → R) : Fin (n + 1) → R :=
  Fin.cons a X

theorem prependBit_def {n : ℕ} {R : Type*} (a : R) (X : Fin n → R) :
    prependBit a X = Fin.cons a X := by
  rfl

@[simp]
theorem prependBit_zero {n : ℕ} {R : Type*} (a : R) (X : Fin n → R) :
    prependBit a X 0 = a := by
  simp [prependBit_def]

@[simp]
theorem prependBit_succ {n : ℕ} {R : Type*} (a : R) (X : Fin n → R) (i : Fin n) :
    prependBit a X i.succ = X i := by
  simp [prependBit_def]

/-- Appending a single element $b$ to $Y \in R^n$, forming $Y \Vert b \in R^{n+1}$. -/
def appendBit {n : ℕ} {R : Type*} (Y : Fin n → R) (b : R) : Fin (n + 1) → R :=
  Fin.snoc Y b

theorem appendBit_def {n : ℕ} {R : Type*} (Y : Fin n → R) (b : R) :
    appendBit Y b = Fin.snoc Y b := by
  rfl

@[simp]
theorem appendBit_castSucc {n : ℕ} {R : Type*} (Y : Fin n → R) (b : R) (i : Fin n) :
    appendBit Y b i.castSucc = Y i := by
  simp [appendBit_def]

@[simp]
theorem appendBit_last {n : ℕ} {R : Type*} (Y : Fin n → R) (b : R) :
    appendBit Y b (Fin.last n) = b := by
  simp [appendBit_def]

/-- Dropping the initial coordinate $b_0$ of $B \in R^{n+1}$, yielding $(b_1, \dots, b_n)$. -/
def dropFirst {n : ℕ} {R : Type*} (B : Fin (n + 1) → R) : Fin n → R :=
  fun i ↦ B i.succ

theorem dropFirst_def {n : ℕ} {R : Type*} (B : Fin (n + 1) → R) :
    dropFirst B = fun i ↦ B i.succ := by
  rfl

@[simp]
theorem dropFirst_apply {n : ℕ} {R : Type*} (B : Fin (n + 1) → R) (i : Fin n) :
    dropFirst B i = B i.succ := by
  rfl

@[simp]
theorem dropFirst_prependBit {n : ℕ} {R : Type*} (a : R) (X : Fin n → R) :
    dropFirst (prependBit a X) = X := by
  ext i
  simp

/-- Dropping the final coordinate $b_n$ of $B \in R^{n+1}$, yielding $(b_0, \dots, b_{n-1})$. -/
def dropLast {n : ℕ} {R : Type*} (B : Fin (n + 1) → R) : Fin n → R :=
  fun i ↦ B i.castSucc

theorem dropLast_def {n : ℕ} {R : Type*} (B : Fin (n + 1) → R) :
    dropLast B = fun i ↦ B i.castSucc := by
  rfl

@[simp]
theorem dropLast_apply {n : ℕ} {R : Type*} (B : Fin (n + 1) → R) (i : Fin n) :
    dropLast B i = B i.castSucc := by
  rfl

@[simp]
theorem dropLast_appendBit {n : ℕ} {R : Type*} (Y : Fin n → R) (b : R) :
    dropLast (appendBit Y b) = Y := by
  ext i
  simp

/-- Stripping both endpoints $b_0$ and $b_{n+1}$ of $B \in R^{n+2}$, yielding $B' \in R^n$. -/
def stripEnds {n : ℕ} {R : Type*} (B : Fin (n + 2) → R) : Fin n → R :=
  fun i ↦ B ⟨i.1 + 1, by omega⟩

theorem stripEnds_def {n : ℕ} {R : Type*} (B : Fin (n + 2) → R) :
    stripEnds B = fun i ↦ B ⟨i.1 + 1, by omega⟩ := by
  rfl

@[simp]
theorem stripEnds_apply {n : ℕ} {R : Type*} (B : Fin (n + 2) → R) (i : Fin n) :
    stripEnds B i = B ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Prepending a binary element $a \in \{1, -1\}$ to a binary sequence preserves `IsBinarySeq`. -/
theorem isBinarySeq_prependBit {n : ℕ} {R : Type*} [One R] [Neg R] {a : R}
    (ha : a = 1 ∨ a = -1) {X : Fin n → R} (hX : IsBinarySeq X) :
    IsBinarySeq (prependBit a X) := by
  rw [isBinarySeq_iff] at hX ⊢
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa using ha
  · intro j
    simpa using hX j

/-- Appending a binary element $b \in \{1, -1\}$ to a binary sequence preserves `IsBinarySeq`. -/
theorem isBinarySeq_appendBit {n : ℕ} {R : Type*} [One R] [Neg R] {Y : Fin n → R}
    (hY : IsBinarySeq Y) {b : R} (hb : b = 1 ∨ b = -1) :
    IsBinarySeq (appendBit Y b) := by
  rw [isBinarySeq_iff] at hY ⊢
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa using hb
  · intro j
    simpa using hY j

/-- Dropping the initial coordinate preserves `IsBinarySeq`. -/
theorem isBinarySeq_dropFirst {n : ℕ} {R : Type*} [One R] [Neg R] {B : Fin (n + 1) → R}
    (hB : IsBinarySeq B) : IsBinarySeq (dropFirst B) :=
  isBinarySeq_iff.mpr fun i ↦ isBinarySeq_iff.mp hB i.succ

/-- Dropping the final coordinate preserves `IsBinarySeq`. -/
theorem isBinarySeq_dropLast {n : ℕ} {R : Type*} [One R] [Neg R] {B : Fin (n + 1) → R}
    (hB : IsBinarySeq B) : IsBinarySeq (dropLast B) :=
  isBinarySeq_iff.mpr fun i ↦ isBinarySeq_iff.mp hB i.castSucc

/-- Stripping both initial and final coordinates preserves `IsBinarySeq`. -/
theorem isBinarySeq_stripEnds {n : ℕ} {R : Type*} [One R] [Neg R] {B : Fin (n + 2) → R}
    (hB : IsBinarySeq B) : IsBinarySeq (stripEnds B) :=
  isBinarySeq_iff.mpr fun i ↦ isBinarySeq_iff.mp hB ⟨i.1 + 1, by omega⟩

/-- Endpoint-stripping operator $\eta_0 : a \Vert L \Vert b \mapsto L$. -/
def eta0 {n : ℕ} (B : Fin (n + 2) → ℤ) : Fin n → ℤ :=
  stripEnds B

/-- Right-append $+1$ operator $\eta_1 : L \mapsto L \Vert 1$. -/
def eta1 {n : ℕ} (L : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  appendBit L 1

/-- Right-append $-1$ operator $\eta_2 : L \mapsto L \Vert (-1)$. -/
def eta2 {n : ℕ} (L : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  appendBit L (-1)

/-- Left-drop operator $\eta_3 : a \Vert L \mapsto L$. -/
def eta3 {n : ℕ} (B : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  dropFirst B

/-- Right-drop operator $\eta_4 : L \Vert b \mapsto L$. -/
def eta4 {n : ℕ} (B : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  dropLast B

/-- Left-prepend $+1$ operator $\eta_5 : L \mapsto 1 \Vert L$. -/
def eta5 {n : ℕ} (L : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  prependBit 1 L

/-- Left-prepend $-1$ operator $\eta_6 : L \mapsto (-1) \Vert L$. -/
def eta6 {n : ℕ} (L : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  prependBit (-1) L

theorem eta0_def {n : ℕ} (B : Fin (n + 2) → ℤ) : eta0 B = stripEnds B := by rfl
theorem eta1_def {n : ℕ} (L : Fin n → ℤ) : eta1 L = appendBit L 1 := by rfl
theorem eta2_def {n : ℕ} (L : Fin n → ℤ) : eta2 L = appendBit L (-1) := by rfl
theorem eta3_def {n : ℕ} (B : Fin (n + 1) → ℤ) : eta3 B = dropFirst B := by rfl
theorem eta4_def {n : ℕ} (B : Fin (n + 1) → ℤ) : eta4 B = dropLast B := by rfl
theorem eta5_def {n : ℕ} (L : Fin n → ℤ) : eta5 L = prependBit 1 L := by rfl
theorem eta6_def {n : ℕ} (L : Fin n → ℤ) : eta6 L = prependBit (-1) L := by rfl

/-- A binary sequence $P \in R^m$ of positive length $m$ is *pseudo-skew-symmetric* if either
dropping its first element or dropping its last element yields a skew-symmetric sequence. -/
def IsPseudoSkewSymmetric {m : ℕ} {R : Type*} [Ring R] (P : Fin m → R) : Prop :=
  IsBinarySeq P ∧ 1 ≤ m ∧
    (IsSkewSymmetricSeq (fun i : Fin (m - 1) ↦ P ⟨i.1 + 1, by omega⟩) ∨
      IsSkewSymmetricSeq (fun i : Fin (m - 1) ↦ P ⟨i.1, by omega⟩))

theorem isPseudoSkewSymmetric_def {m : ℕ} {R : Type*} [Ring R] (P : Fin m → R) :
    IsPseudoSkewSymmetric P =
      (IsBinarySeq P ∧ 1 ≤ m ∧
        (IsSkewSymmetricSeq (fun i : Fin (m - 1) ↦ P ⟨i.1 + 1, by omega⟩) ∨
          IsSkewSymmetricSeq (fun i : Fin (m - 1) ↦ P ⟨i.1, by omega⟩))) := by
  rfl

/-- Characterization of `IsPseudoSkewSymmetric` on length $n + 1$ in terms of `dropFirst` and
`dropLast`. -/
@[simp]
theorem isPseudoSkewSymmetric_succ_iff {n : ℕ} {R : Type*} [Ring R] {P : Fin (n + 1) → R} :
    IsPseudoSkewSymmetric P ↔
      IsBinarySeq P ∧ (IsSkewSymmetricSeq (dropFirst P) ∨ IsSkewSymmetricSeq (dropLast P)) := by
  simp only [isPseudoSkewSymmetric_def, Nat.le_add_left, true_and]
  rfl

/-- Every pseudo-skew-symmetric sequence is binary. -/
theorem IsPseudoSkewSymmetric.isBinarySeq {m : ℕ} {R : Type*} [Ring R] {P : Fin m → R}
    (hP : IsPseudoSkewSymmetric P) : IsBinarySeq P :=
  hP.1

/-- Every pseudo-skew-symmetric sequence has even length $m = 2l + 2$. -/
theorem IsPseudoSkewSymmetric.even_len {m : ℕ} {R : Type*} [Ring R] {P : Fin m → R}
    (hP : IsPseudoSkewSymmetric P) : Even m := by
  rcases hP with ⟨_, hm1, hX | hY⟩
  · rcases (isSkewSymmetricSeq_iff.mp hX).1 with ⟨l, hl⟩
    exact ⟨l + 1, by omega⟩
  · rcases (isSkewSymmetricSeq_iff.mp hY).1 with ⟨l, hl⟩
    exact ⟨l + 1, by omega⟩

/-! ### 3. Restriction Classes, Compositions, Ternary Sequences, and Potentials -/

/-- The restriction class $R_n^k(p)$ of binary sequences of length $n$ whose initial $k$
coordinates match $p \in \mathbb{Z}^k$. -/
def restrictionClass (n : ℕ) {k : ℕ} (p : Fin k → ℤ) : Set (Fin n → ℤ) :=
  {B | IsBinarySeq B ∧ ∀ i : Fin k, (hi : i.1 < n) → B ⟨i.1, hi⟩ = p i}

theorem restrictionClass_def (n : ℕ) {k : ℕ} (p : Fin k → ℤ) :
    restrictionClass n p =
      {B | IsBinarySeq B ∧ ∀ i : Fin k, (hi : i.1 < n) → B ⟨i.1, hi⟩ = p i} := by
  rfl

@[simp]
theorem mem_restrictionClass_iff {n k : ℕ} {p : Fin k → ℤ} {B : Fin n → ℤ} :
    B ∈ restrictionClass n p ↔
      IsBinarySeq B ∧ ∀ i : Fin k, (hi : i.1 < n) → B ⟨i.1, hi⟩ = p i := by
  rfl

/-- The skew-symmetric restriction class $\mathscr{R}_n^k(p) \subseteq R_n^k(p)$. -/
def skewRestrictionClass (n : ℕ) {k : ℕ} (p : Fin k → ℤ) : Set (Fin n → ℤ) :=
  {B ∈ restrictionClass n p | IsSkewSymmetricSeq B}

theorem skewRestrictionClass_def (n : ℕ) {k : ℕ} (p : Fin k → ℤ) :
    skewRestrictionClass n p = {B ∈ restrictionClass n p | IsSkewSymmetricSeq B} := by
  rfl

@[simp]
theorem mem_skewRestrictionClass_iff {n k : ℕ} {p : Fin k → ℤ} {B : Fin n → ℤ} :
    B ∈ skewRestrictionClass n p ↔ B ∈ restrictionClass n p ∧ IsSkewSymmetricSeq B := by
  rfl

/-- Alternating-sign block prefix of length $k$ generated by an ordered partition
`c : Composition k` ($t_0 + \dots + t_g = k$) and initial sign $a \in R$, taking constant value
$(-1)^m a$ on block $m$. -/
def compositionPrefix {k : ℕ} {R : Type*} [Ring R] (c : Composition k) (a : R) (j : Fin k) : R :=
  (-1 : R) ^ (c.index j : ℕ) * a

theorem compositionPrefix_def {k : ℕ} {R : Type*} [Ring R] (c : Composition k) (a : R) :
    compositionPrefix c a = fun j : Fin k ↦ (-1 : R) ^ (c.index j : ℕ) * a := by
  rfl

theorem compositionPrefix_apply {k : ℕ} {R : Type*} [Ring R] (c : Composition k) (a : R)
    (j : Fin k) : compositionPrefix c a j = (-1 : R) ^ (c.index j : ℕ) * a := by
  rfl

/-- On block `m : Fin c.length`, `compositionPrefix c a` takes constant value `(-1)^m * a`. -/
@[simp]
theorem compositionPrefix_embedding {k : ℕ} {R : Type*} [Ring R] (c : Composition k) (a : R)
    (m : Fin c.length) (r : Fin (c.blocksFun m)) :
    compositionPrefix c a (c.embedding m r) = (-1 : R) ^ (m : ℕ) * a := by
  rw [compositionPrefix_apply, c.index_embedding]

@[simp]
theorem compositionPrefix_neg {k : ℕ} {R : Type*} [Ring R] (c : Composition k) (a : R)
    (j : Fin k) : compositionPrefix c (-a) j = -compositionPrefix c a j := by
  rw [compositionPrefix_apply, compositionPrefix_apply, mul_neg]

/-- For an initial sign $a \in \{1, -1\}$, `compositionPrefix c a` is a binary sequence. -/
theorem isBinarySeq_compositionPrefix {k : ℕ} (c : Composition k) {a : ℤ}
    (ha : a = 1 ∨ a = -1) : IsBinarySeq (compositionPrefix c a) := by
  rw [isBinarySeq_iff]
  intro j
  rw [compositionPrefix_apply]
  rcases Nat.even_or_odd (c.index j : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
    rcases ha with rfl | rfl <;>
    simp [hm, ← two_mul, pow_add, pow_mul]

/-- The subclass $\mathbb{B}_n^{t_0, \dots, t_g}$ of skew-symmetric binary sequences of length $n$
associated with `c : Composition k` for initial sign $a \in \{1, -1\}$. -/
def compositionSkewClass (n : ℕ) {k : ℕ} (c : Composition k) : Set (Fin n → ℤ) :=
  {B | ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ B ∈ skewRestrictionClass n (compositionPrefix c a)}

theorem compositionSkewClass_def (n : ℕ) {k : ℕ} (c : Composition k) :
    compositionSkewClass n c =
      {B | ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ B ∈ skewRestrictionClass n (compositionPrefix c a)} := by
  rfl

@[simp]
theorem mem_compositionSkewClass_iff {n k : ℕ} {c : Composition k} {B : Fin n → ℤ} :
    B ∈ compositionSkewClass n c ↔
      ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ B ∈ skewRestrictionClass n (compositionPrefix c a) := by
  rfl

/-- The union $\mathscr{R}_n^{k \mid m}$ of skew-symmetric partition classes of order $k$ having
exactly $m$ parts. -/
def fixedPartCountSkewClass (n k m : ℕ) : Set (Fin n → ℤ) :=
  {B | ∃ c : Composition k, c.length = m ∧ B ∈ compositionSkewClass n c}

theorem fixedPartCountSkewClass_def (n k m : ℕ) :
    fixedPartCountSkewClass n k m =
      {B | ∃ c : Composition k, c.length = m ∧ B ∈ compositionSkewClass n c} := by
  rfl

@[simp]
theorem mem_fixedPartCountSkewClass_iff {n k m : ℕ} {B : Fin n → ℤ} :
    B ∈ fixedPartCountSkewClass n k m ↔
      ∃ c : Composition k, c.length = m ∧ B ∈ compositionSkewClass n c := by
  rfl

/-- The helper ternary sequence $R^z \in \{-1, 0, 1\}^n$ associated with an ordered partition
`c : Composition k` and sign $a \in \mathbb{Z}$, with first $k$ elements fixed by
`compositionPrefix c a`, middle $n - 2k$ elements zeroed, and last $k$ elements fixed by
skew-symmetry (for $2k \le n$; guarded to $0$ if $n < 2k$). -/
def zeroedTernarySeq (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) (j : Fin n) : ℤ :=
  if hnk : 2 * k ≤ n then
    if hj1 : j.1 < k then
      compositionPrefix c a ⟨j.1, hj1⟩
    else if hj2 : j.1 < n - k then
      0
    else
      (-1 : ℤ) ^ (j.1 - n / 2) * compositionPrefix c a ⟨n - 1 - j.1, by omega⟩
  else 0

theorem zeroedTernarySeq_def (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) :
    zeroedTernarySeq n c a = fun j : Fin n ↦
      if hnk : 2 * k ≤ n then
        if hj1 : j.1 < k then
          compositionPrefix c a ⟨j.1, hj1⟩
        else if hj2 : j.1 < n - k then
          0
        else
          (-1 : ℤ) ^ (j.1 - n / 2) * compositionPrefix c a ⟨n - 1 - j.1, by omega⟩
      else 0 := by
  rfl

/-- On the initial $k$ coordinates ($j < k$ with $2k \le n$), `zeroedTernarySeq n c a` coincides
with `compositionPrefix c a`. -/
theorem zeroedTernarySeq_of_lt_prefix {n k : ℕ} (hnk : 2 * k ≤ n) (c : Composition k) (a : ℤ)
    {j : Fin n} (hj : j.1 < k) :
    zeroedTernarySeq n c a j = compositionPrefix c a ⟨j.1, hj⟩ := by
  simp [zeroedTernarySeq_def, hnk, hj]

/-- On the middle $n - 2k$ coordinates ($k \le j < n - k$ with $2k \le n$),
`zeroedTernarySeq n c a` vanishes. -/
theorem zeroedTernarySeq_of_middle {n k : ℕ} (hnk : 2 * k ≤ n) (c : Composition k) (a : ℤ)
    {j : Fin n} (hj1 : k ≤ j.1) (hj2 : j.1 < n - k) :
    zeroedTernarySeq n c a j = 0 := by
  have hnot : ¬ j.1 < k := not_lt.mpr hj1
  simp [zeroedTernarySeq_def, hnk, hnot, hj2]

/-- On the final $k$ coordinates ($n - k \le j$ with $2k \le n$), `zeroedTernarySeq n c a` is
determined by skew-symmetric reflection of `compositionPrefix c a`. -/
theorem zeroedTernarySeq_of_suffix {n k : ℕ} (hnk : 2 * k ≤ n) (c : Composition k) (a : ℤ)
    {j : Fin n} (hj : n - k ≤ j.1) :
    zeroedTernarySeq n c a j =
      (-1 : ℤ) ^ (j.1 - n / 2) * compositionPrefix c a ⟨n - 1 - j.1, by omega⟩ := by
  have hnot1 : ¬ j.1 < k := by omega
  have hnot2 : ¬ j.1 < n - k := not_lt.mpr hj
  simp [zeroedTernarySeq_def, hnk, hnot1, hnot2]

@[simp]
theorem zeroedTernarySeq_neg (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) :
    zeroedTernarySeq n c (-a) = seqNeg (zeroedTernarySeq n c a) := by
  ext j
  by_cases hnk : 2 * k ≤ n
  · by_cases hj1 : j.1 < k
    · simp [zeroedTernarySeq_of_lt_prefix hnk c, hj1, seqNeg_apply]
    · by_cases hj2 : j.1 < n - k
      · simp [zeroedTernarySeq_of_middle hnk c _ (not_lt.mp hj1) hj2, seqNeg_apply]
      · simp [zeroedTernarySeq_of_suffix hnk c _ (not_lt.mp hj2), seqNeg_apply]
  · simp [zeroedTernarySeq_def, hnk, seqNeg_apply]

/-- For odd length $n \ge 2k$, the helper ternary sequence $R^z$ is skew-symmetric. -/
theorem isSkewSymmetricSeq_zeroedTernarySeq {n k : ℕ} (hn : Odd n) (hnk : 2 * k ≤ n)
    (c : Composition k) (a : ℤ) : IsSkewSymmetricSeq (zeroedTernarySeq n c a) := by
  rw [isSkewSymmetricSeq_iff]
  refine ⟨hn, fun i hi ↦ ?_⟩
  rcases hn with ⟨l, hl⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hm1 : k ≤ (⟨n / 2 + 0, hi⟩ : Fin n).1 := by dsimp; omega
    have hm2 : (⟨n / 2 + 0, hi⟩ : Fin n).1 < n - k := by dsimp; omega
    have hm3 : k ≤ (⟨n / 2 - 0, by omega⟩ : Fin n).1 := by dsimp; omega
    have hm4 : (⟨n / 2 - 0, by omega⟩ : Fin n).1 < n - k := by dsimp; omega
    rw [zeroedTernarySeq_of_middle hnk c a hm1 hm2, zeroedTernarySeq_of_middle hnk c a hm3 hm4,
      mul_zero]
  · by_cases hik : l - i < k
    · have hsuf : n - k ≤ (⟨n / 2 + i, hi⟩ : Fin n).1 := by dsimp; omega
      have hpre : (⟨n / 2 - i, by omega⟩ : Fin n).1 < k := by dsimp; omega
      rw [zeroedTernarySeq_of_suffix hnk c a hsuf, zeroedTernarySeq_of_lt_prefix hnk c a hpre]
      have hidx1 : n / 2 + i - n / 2 = i := by omega
      have hidx2 :
          (⟨n - 1 - (n / 2 + i), by omega⟩ : Fin k) = ⟨n / 2 - i, hpre⟩ := by
        apply Fin.ext
        dsimp
        omega
      dsimp only
      rw [hidx1, hidx2]
    · have hm1 : k ≤ (⟨n / 2 + i, hi⟩ : Fin n).1 := by dsimp; omega
      have hm2 : (⟨n / 2 + i, hi⟩ : Fin n).1 < n - k := by dsimp; omega
      have hm3 : k ≤ (⟨n / 2 - i, by omega⟩ : Fin n).1 := by dsimp; omega
      have hm4 : (⟨n / 2 - i, by omega⟩ : Fin n).1 < n - k := by dsimp; omega
      rw [zeroedTernarySeq_of_middle hnk c a hm1 hm2, zeroedTernarySeq_of_middle hnk c a hm3 hm4,
        mul_zero]

/-- The potential $\mathscr{U} = \mathbb{E}(R^z)$ of an ordered partition `c : Composition k` at
length $n$ and initial sign $a$. -/
def potential (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) : ℤ :=
  sidelobeEnergy (zeroedTernarySeq n c a)

theorem potential_def (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) :
    potential n c a = sidelobeEnergy (zeroedTernarySeq n c a) := by
  rfl

/-- Canonical sign-normalized potential $\mathscr{U}(\mathbb{B}_n^c) = \mathbb{E}(R^z|_{a=1})$. -/
def compositionPotential (n : ℕ) {k : ℕ} (c : Composition k) : ℤ :=
  potential n c 1

theorem compositionPotential_def (n : ℕ) {k : ℕ} (c : Composition k) :
    compositionPotential n c = potential n c 1 := by
  rfl

/-- Normalized potential $\mathscr{U}^\star$ dividing the tail sidelobes ($n - k \le u \le n - 2$)
by $2$ before squaring. -/
def normalizedPotential (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) : ℤ :=
  (∑ u ∈ Finset.range (n - k), revAutocorr (zeroedTernarySeq n c a) u ^ 2) +
    ∑ u ∈ Finset.Ico (n - k) (n - 1), (revAutocorr (zeroedTernarySeq n c a) u / 2) ^ 2

theorem normalizedPotential_def (n : ℕ) {k : ℕ} (c : Composition k) (a : ℤ) :
    normalizedPotential n c a =
      (∑ u ∈ Finset.range (n - k), revAutocorr (zeroedTernarySeq n c a) u ^ 2) +
        ∑ u ∈ Finset.Ico (n - k) (n - 1), (revAutocorr (zeroedTernarySeq n c a) u / 2) ^ 2 := by
  rfl

/-- Canonical sign-normalized $\mathscr{U}^\star(\mathbb{B}_n^c)$ at $a = 1$. -/
def compositionNormalizedPotential (n : ℕ) {k : ℕ} (c : Composition k) : ℤ :=
  normalizedPotential n c 1

theorem compositionNormalizedPotential_def (n : ℕ) {k : ℕ} (c : Composition k) :
    compositionNormalizedPotential n c = normalizedPotential n c 1 := by
  rfl

/-! ### 4. Symmetric Pair Flips and Merit-Factor Search Iterates -/

/-- Symmetric flip $B^q$ negating the $q$-th and $(n - 1 - q)$-th coordinates of
$B \in \mathbb{Z}^n$. -/
def flipSymmetricPair {n : ℕ} (B : Fin n → ℤ) (q : ℕ) (i : Fin n) : ℤ :=
  if i.1 = q ∨ i.1 = n - 1 - q then -B i else B i

theorem flipSymmetricPair_def {n : ℕ} (B : Fin n → ℤ) (q : ℕ) :
    flipSymmetricPair B q =
      fun i : Fin n ↦ if i.1 = q ∨ i.1 = n - 1 - q then -B i else B i := by
  rfl

theorem flipSymmetricPair_apply {n : ℕ} (B : Fin n → ℤ) (q : ℕ) (i : Fin n) :
    flipSymmetricPair B q i = if i.1 = q ∨ i.1 = n - 1 - q then -B i else B i := by
  rfl

/-- Symmetric pair flips preserve binary membership `IsBinarySeq`. -/
theorem isBinarySeq_flipSymmetricPair {n : ℕ} {B : Fin n → ℤ} (hB : IsBinarySeq B) (q : ℕ) :
    IsBinarySeq (flipSymmetricPair B q) := by
  rw [isBinarySeq_iff] at hB ⊢
  intro i
  rw [flipSymmetricPair_apply]
  split_ifs
  · rcases hB i with h | h <;> simp [h]
  · exact hB i

@[simp]
theorem flipSymmetricPair_flipSymmetricPair {n : ℕ} (B : Fin n → ℤ) (q : ℕ) :
    flipSymmetricPair (flipSymmetricPair B q) q = B := by
  ext i
  simp only [flipSymmetricPair_apply]
  split_ifs <;> simp

/-- Linear-time energy-shift sum $\delta_+ = \sum_{u=0,\,u\text{ even}}^{n-2} \hat{C}_u(B) b_{u+1}$
governing the sidelobe energy of $B \Vert b_n$. -/
def appendDelta {n : ℕ} (B : Fin n → ℤ) : ℤ :=
  ∑ u ∈ (Finset.range (n - 1)).filter Even,
    if hu : u + 1 < n then revAutocorr B u * B ⟨u + 1, hu⟩ else 0

theorem appendDelta_def {n : ℕ} (B : Fin n → ℤ) :
    appendDelta B =
      ∑ u ∈ (Finset.range (n - 1)).filter Even,
        if hu : u + 1 < n then revAutocorr B u * B ⟨u + 1, hu⟩ else 0 := by
  rfl

/-- Linear-time energy-shift sum $\delta_- = \sum_{u=1,\,u\text{ even}}^{n-2} (-\hat{C}_u(B) b_u)$
governing the sidelobe energy of $b_0 \Vert B'$. -/
def dropLastDelta {n : ℕ} (B : Fin n → ℤ) : ℤ :=
  ∑ u ∈ (Finset.Ico 1 (n - 1)).filter Even,
    if hu : u < n then -revAutocorr B u * B ⟨u, hu⟩ else 0

theorem dropLastDelta_def {n : ℕ} (B : Fin n → ℤ) :
    dropLastDelta B =
      ∑ u ∈ (Finset.Ico 1 (n - 1)).filter Even,
        if hu : u < n then -revAutocorr B u * B ⟨u, hu⟩ else 0 := by
  rfl

/-- Predicate stating that index $q$ flips a free symmetric coordinate pair ($k \le q < n / 2$) of
$B$, producing an unvisited sequence $B^q \notin \mathbb{H}$ with strictly smaller sidelobe
energy. -/
def IsImprovingFlip {n : ℕ} (k : ℕ) (visited : Finset (Fin n → ℤ)) (B : Fin n → ℤ)
    (q : ℕ) : Prop :=
  k ≤ q ∧ q < n / 2 ∧ flipSymmetricPair B q ∉ visited ∧
    sidelobeEnergy (flipSymmetricPair B q) < sidelobeEnergy B

theorem isImprovingFlip_def {n : ℕ} (k : ℕ) (visited : Finset (Fin n → ℤ)) (B : Fin n → ℤ)
    (q : ℕ) :
    IsImprovingFlip k visited B q =
      (k ≤ q ∧ q < n / 2 ∧ flipSymmetricPair B q ∉ visited ∧
        sidelobeEnergy (flipSymmetricPair B q) < sidelobeEnergy B) := by
  rfl

@[simp]
theorem isImprovingFlip_iff {n : ℕ} {k : ℕ} {visited : Finset (Fin n → ℤ)} {B : Fin n → ℤ}
    {q : ℕ} :
    IsImprovingFlip k visited B q ↔
      k ≤ q ∧ q < n / 2 ∧ flipSymmetricPair B q ∉ visited ∧
        sidelobeEnergy (flipSymmetricPair B q) < sidelobeEnergy B := by
  rfl

/-- Search iterate $(\bot_{n-1}, \bot_n, \bot_{n+1}, w_i, w_o, \mathbb{H}, B, V)$ tracking the
current candidate sequence, sidelobe energy, visited finite set, loop counters, and best merit
factors across lengths $n - 1$, $n$, and $n + 1$. -/
@[ext]
structure MeritSearchIterate (n : ℕ) where
  /-- Best merit factor $\bot_{n-1}$ recorded for length $n - 1$. -/
  bestPrev : ℝ
  /-- Best merit factor $\bot_n$ recorded for length $n$. -/
  bestCurr : ℝ
  /-- Best merit factor $\bot_{n+1}$ recorded for length $n + 1$. -/
  bestNext : ℝ
  /-- Inner-loop step counter $w_i$. -/
  innerCount : ℕ
  /-- Outer-loop restart counter $w_o$. -/
  outerCount : ℕ
  /-- Set $\mathbb{H}$ of visited sequences in the current trajectory. -/
  visited : Finset (Fin n → ℤ)
  /-- Current skew-symmetric binary sequence $B$. -/
  currentSeq : Fin n → ℤ
  /-- Current sidelobe energy $V = \mathbb{E}(B)$. -/
  currentEnergy : ℤ

/-- Single inner-loop improvement transition updating the current sequence to $B^q$, incrementing
$w_i$, recording $B^q$ in $\mathbb{H}$, updating $\bot_n$, and — whenever the merit factor meets
the activator threshold $\mathbb{T}_a$ — updating $\bot_{n+1}$ and $\bot_{n-1}$ via linear-time
energy shifts `appendDelta` and `dropLastDelta`. -/
noncomputable def meritSearchStep {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) : MeritSearchIterate n :=
  let B' := flipSymmetricPair s.currentSeq q
  let V := sidelobeEnergy B'
  let mfCurr : ℝ := (n : ℝ) ^ 2 / (2 * (V : ℝ))
  let bestCurr' := max s.bestCurr mfCurr
  let mfNext : ℝ :=
    ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * ((V + (n : ℤ) + 2 * bn * appendDelta B' : ℤ) : ℝ))
  let mfPrev : ℝ :=
    if h1 : 1 ≤ n then
      ((n - 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((V + (n : ℤ) - 3 + 2 * B' ⟨n - 1, by omega⟩ * dropLastDelta B' : ℤ) : ℝ))
    else s.bestPrev
  let bestNext' := if activatorThreshold ≤ mfCurr then max s.bestNext mfNext else s.bestNext
  let bestPrev' := if activatorThreshold ≤ mfCurr then max s.bestPrev mfPrev else s.bestPrev
  { bestPrev := bestPrev'
    bestCurr := bestCurr'
    bestNext := bestNext'
    innerCount := s.innerCount + 1
    outerCount := s.outerCount
    visited := insert B' s.visited
    currentSeq := B'
    currentEnergy := V }

theorem meritSearchStep_def {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    meritSearchStep activatorThreshold s q bn =
      let B' := flipSymmetricPair s.currentSeq q
      let V := sidelobeEnergy B'
      let mfCurr : ℝ := (n : ℝ) ^ 2 / (2 * (V : ℝ))
      let bestCurr' := max s.bestCurr mfCurr
      let mfNext : ℝ :=
        ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * ((V + (n : ℤ) + 2 * bn * appendDelta B' : ℤ) : ℝ))
      let mfPrev : ℝ :=
        if h1 : 1 ≤ n then
          ((n - 1 : ℕ) : ℝ) ^ 2 /
            (2 * ((V + (n : ℤ) - 3 + 2 * B' ⟨n - 1, by omega⟩ * dropLastDelta B' : ℤ) : ℝ))
        else s.bestPrev
      let bestNext' := if activatorThreshold ≤ mfCurr then max s.bestNext mfNext else s.bestNext
      let bestPrev' := if activatorThreshold ≤ mfCurr then max s.bestPrev mfPrev else s.bestPrev
      { bestPrev := bestPrev'
        bestCurr := bestCurr'
        bestNext := bestNext'
        innerCount := s.innerCount + 1
        outerCount := s.outerCount
        visited := insert B' s.visited
        currentSeq := B'
        currentEnergy := V } := by
  rfl

@[simp]
theorem meritSearchStep_currentSeq {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).currentSeq =
      flipSymmetricPair s.currentSeq q := by
  rfl

@[simp]
theorem meritSearchStep_currentEnergy {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).currentEnergy =
      sidelobeEnergy (flipSymmetricPair s.currentSeq q) := by
  rfl

@[simp]
theorem meritSearchStep_visited {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).visited =
      insert (flipSymmetricPair s.currentSeq q) s.visited := by
  rfl

@[simp]
theorem meritSearchStep_innerCount {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).innerCount = s.innerCount + 1 := by
  rfl

@[simp]
theorem meritSearchStep_outerCount {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).outerCount = s.outerCount := by
  rfl

@[simp]
theorem meritSearchStep_bestCurr {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).bestCurr =
      max s.bestCurr (golayMeritFactor (flipSymmetricPair s.currentSeq q)) := by
  rw [golayMeritFactor_def]
  rfl

@[simp]
theorem meritSearchStep_bestNext {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).bestNext =
      let B' := flipSymmetricPair s.currentSeq q
      let V := sidelobeEnergy B'
      if activatorThreshold ≤ golayMeritFactor B' then
        max s.bestNext
          (((n + 1 : ℕ) : ℝ) ^ 2 / (2 * ((V + (n : ℤ) + 2 * bn * appendDelta B' : ℤ) : ℝ)))
      else s.bestNext := by
  dsimp only
  rw [golayMeritFactor_def]
  rfl

@[simp]
theorem meritSearchStep_bestPrev {n : ℕ} (activatorThreshold : ℝ) (s : MeritSearchIterate n)
    (q : ℕ) (bn : ℤ) :
    (meritSearchStep activatorThreshold s q bn).bestPrev =
      let B' := flipSymmetricPair s.currentSeq q
      let V := sidelobeEnergy B'
      if activatorThreshold ≤ golayMeritFactor B' then
        max s.bestPrev
          (if h1 : 1 ≤ n then
            ((n - 1 : ℕ) : ℝ) ^ 2 /
              (2 * ((V + (n : ℤ) - 3 + 2 * B' ⟨n - 1, by omega⟩ * dropLastDelta B' : ℤ) : ℝ))
          else s.bestPrev)
      else s.bestPrev := by
  dsimp only
  rw [golayMeritFactor_def]
  rfl

end Papers.arxiv_2206_12070

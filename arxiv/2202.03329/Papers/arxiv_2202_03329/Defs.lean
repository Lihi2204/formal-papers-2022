module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Partition.PartMultiplicity
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Preliminaries on Partitions and Mock Theta Generating Series

This module formalizes in Lean under standard Lean axioms the partition statistics, $2$-modular and
odd Ferrers diagrams, and combinatorial partition families used in the study of Beck-type companion
identities for Ramanujan's third-order mock theta functions $\omega(q)$, $\nu(q)$, and $\phi(q)$.
Analytic $q$-hypergeometric generating series and formal power series partial-positivity helpers are
collected in `Papers.arxiv-2202.03329.SeriesDefs`.

## Main declarations

- **Basic partition statistics**: `oddPartCount`, `evenPartCount`,
  `oddPartCount_add_evenPartCount`, `odd_oddPartCount_iff`, `dysonRank`, `twoModRowLen`, `m2Rank`,
  `twoModDiagram`, `twoModEntry`, `sum_twoModEntry_eq`, `durfeeExcess`, `distinctOddPartitions`,
  `qOddCount`, `IsRectangularPartition`, `IsOddAtLeastThreeRectangular`.
- **Odd Ferrers diagrams and conjugation**: `OddFerrersDiagram`, `OddFerrersDiagram.numCols`,
  `OddFerrersDiagram.numRows`, `OddFerrersDiagram.rank`, `OddFerrersDiagram.numRowsWithTwo`,
  `OddFerrersDiagram.toYoungDiagram`, `OddFerrersDiagram.boxEntry`,
  `OddFerrersDiagram.sum_boxEntry_eq`, `OddFerrersDiagram.conjugate`,
  `OddFerrersDiagram.conjugateEquiv`, `example_odd_ferrers_forty_four`.
- **Combinatorial partition families for $\omega$, $\nu$, and $\phi$**:
  - `consecPairParts`, `IsConsecPairedRest`, `aOmegaSet`, `bOmegaSet`, `aOmegaTwoSet`,
    `aOmegaCount`, `bOmegaCount`, `aOmegaTwoCount`, `aOmegaBivar`, `bOmegaBivar`,
    `aOmegaTwoBivar`, `aOmegaTwoColBivar`.
  - `aNuSet`, `aNuTwoSet`, `ZeroAllowedDistinctPartition`, `bNuSet`, `aNuCount`, `aNuTwoCount`,
    `bNuCount`, `aNuBivar`, `aNuTwoBivar`, `bNuBivar`, `nuExcess`.
  - `scEvenSet`, `scOddSet`, `scEvenCount`, `scOddCount`, `doEvenSet`, `doOddSet`, `doEvenCount`,
    `doOddCount`, `bPhiBivar`, `aPhiPosPartSet`, `aPhiPosPartBivar`, `aPhiSet`, `aPhiBivar`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.03329v1`):

- Section 1 (, lines 118--160): `durfeeExcess`.
- Section 2 (, lines 181--223, Figures 1--2): `oddPartCount`,
  `evenPartCount`, `dysonRank`, `twoModRowLen`, `m2Rank`, `twoModDiagram`, `twoModEntry`,
  `distinctOddPartitions`, `qOddCount`, `IsRectangularPartition`, `OddFerrersDiagram`,
  `OddFerrersDiagram.conjugate`, `example_odd_ferrers_forty_four`.
- Section 3 (, lines 224--376): `IsConsecPairedRest`, `aOmegaSet`,
  `bOmegaSet`, `aOmegaTwoSet`, `IsOddAtLeastThreeRectangular`, `aOmegaCount`, `bOmegaCount`,
  `aOmegaTwoCount`, `aOmegaBivar`, `bOmegaBivar`, `aOmegaTwoBivar`, `aOmegaTwoColBivar`.
- Section 4 (, lines 378--549): `aNuSet`, `aNuTwoSet`,
  `ZeroAllowedDistinctPartition`, `bNuSet`, `nuExcess`, `aNuCount`, `aNuTwoCount`, `bNuCount`,
  `aNuBivar`, `aNuTwoBivar`, `bNuBivar`.
- Section 5 (, lines 552--640): `scEvenSet`, `scOddSet`, `doEvenSet`, `doOddSet`,
  `bPhiBivar`, `aPhiPosPartSet`, `aPhiSet`, `aPhiBivar`, `aPhiPosPartBivar`.

## Formalization Notes

In Section 5 (`main.tex`, lines 567--568), the bivariate series
$A_\phi(z; q) := q \sum_{n=0}^\infty z q^n (-z q^{n+1}; q)_n (-z q^{2n+1}; q^2)_\infty =
\sum_{n=0}^\infty \sum_{m=0}^\infty a_\phi(m, n) z^m q^{n+1}$ is accompanied by prose describing
$a_\phi(m, n)$ as the number of partitions of $n$ into $m$ distinct parts such that each even part
is at most twice the smallest part, without repeating the explicit Section 4 convention (lines 393
and 461 for $B_\nu(z; q)$) that $0$ may occur as a part and is counted in the number of parts. The
$n = 0$ summand $q z (-z q; q^2)_\infty$ of $A_\phi(z; q)$ corresponds to partitions containing $0$
as their smallest part (for example, $[z^1 q^1] A_\phi(z; q) = 1$, enumerated by $\{0\}$). Both the
literal positive-part family (`aPhiPosPartSet`, `aPhiPosPartBivar`) and the zero-allowed family
(`aPhiSet`, `aPhiBivar`) matching $A_\phi(z; q)$ are defined below
(`aPhiBivar_one_zero_and_posPart`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2202_03329

private theorem eq_of_forall_lt_iff {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b :=
  le_antisymm (Nat.le_of_not_lt fun hba ↦ (lt_irrefl b) ((h b).mp hba))
    (Nat.le_of_not_lt fun hab ↦ (lt_irrefl a) ((h a).mpr hab))

/-! ### Basic Partition Statistics and 2-Modular Ferrers Diagrams -/

/-- Number $\ell_o(\lambda)$ of odd parts (with multiplicity) in `p : n.Partition`. -/
def oddPartCount {n : ℕ} (p : n.Partition) : ℕ := (p.parts.filter Odd).card

/-- Definitional unfolding of `oddPartCount`. -/
theorem oddPartCount_def {n : ℕ} (p : n.Partition) :
    oddPartCount p = (p.parts.filter Odd).card := by rfl

/-- Number $\ell_e(\lambda)$ of even parts (with multiplicity) in `p : n.Partition`. -/
def evenPartCount {n : ℕ} (p : n.Partition) : ℕ := (p.parts.filter Even).card

/-- Definitional unfolding of `evenPartCount`. -/
theorem evenPartCount_def {n : ℕ} (p : n.Partition) :
    evenPartCount p = (p.parts.filter Even).card := by rfl

@[simp]
theorem oddPartCount_zero (p : Nat.Partition 0) : oddPartCount p = 0 := by simp [oddPartCount_def]

@[simp] theorem evenPartCount_zero (p : Nat.Partition 0) : evenPartCount p = 0 := by
  simp [evenPartCount_def]

/-- The counts of odd parts and even parts of `p` sum to `p.parts.card`. -/
theorem oddPartCount_add_evenPartCount {n : ℕ} (p : n.Partition) :
    oddPartCount p + evenPartCount p = p.parts.card := by
  rw [oddPartCount_def, evenPartCount_def]
  have hnot : (fun a : ℕ ↦ ¬ Odd a) = Even := funext fun _ ↦ propext Nat.not_odd_iff_even
  simpa [hnot] using congrArg Multiset.card (Multiset.filter_add_not Odd p.parts)

private theorem card_filter_odd_mod_two (m : Multiset ℕ) :
    (m.filter Odd).card % 2 = m.sum % 2 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : Odd a
    · have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
      rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, Multiset.sum_cons]
      omega
    · have ha0 : a % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ha)
      rw [Multiset.filter_cons_of_neg _ ha, Multiset.sum_cons]
      omega

/-- The number of odd parts of `p : n.Partition` is odd if and only if `n` is odd. -/
theorem odd_oddPartCount_iff {n : ℕ} (p : n.Partition) : Odd (oddPartCount p) ↔ Odd n := by
  rw [oddPartCount_def, Nat.odd_iff, Nat.odd_iff, card_filter_odd_mod_two, p.parts_sum]

/-- The number of odd parts of `p : n.Partition` is even if and only if `n` is even. -/
theorem even_oddPartCount_iff {n : ℕ} (p : n.Partition) : Even (oddPartCount p) ↔ Even n := by
  rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, odd_oddPartCount_iff]

/-- Dyson's rank $r(\lambda) = \lambda_1 - \ell(\lambda)$ of an integer partition `p`. -/
def dysonRank {n : ℕ} (p : n.Partition) : ℤ := (p.largestPart : ℤ) - (p.parts.card : ℤ)

/-- Definitional unfolding of `dysonRank`. -/
theorem dysonRank_def {n : ℕ} (p : n.Partition) :
    dysonRank p = (p.largestPart : ℤ) - (p.parts.card : ℤ) := by rfl

@[simp] theorem dysonRank_zero (p : Nat.Partition 0) : dysonRank p = 0 := by simp [dysonRank_def]

/-- Conjugating a partition negates its Dyson rank. -/
@[simp] theorem dysonRank_conjugate {n : ℕ} (p : n.Partition) :
    dysonRank p.conjugate = -dysonRank p := by
  rw [dysonRank_def, dysonRank_def, p.largestPart_conjugate, p.card_conjugate_parts]
  ring

/-- Row length $\lceil a / 2 \rceil = (a + 1) / 2$ of weight `a` in a $2$-modular Ferrers
diagram. -/
def twoModRowLen (a : ℕ) : ℕ := (a + 1) / 2

/-- Definitional unfolding of `twoModRowLen`. -/
theorem twoModRowLen_def (a : ℕ) : twoModRowLen a = (a + 1) / 2 := by rfl

@[simp, grind =] theorem twoModRowLen_zero : twoModRowLen 0 = 0 := by rfl
@[simp, grind =] theorem twoModRowLen_one : twoModRowLen 1 = 1 := by rfl

@[simp, grind =] theorem twoModRowLen_two_mul (k : ℕ) : twoModRowLen (2 * k) = k := by
  rw [twoModRowLen_def]; omega

@[simp, grind =]
theorem twoModRowLen_two_mul_add_one (k : ℕ) : twoModRowLen (2 * k + 1) = k + 1 := by
  rw [twoModRowLen_def]; omega

/-- `j < twoModRowLen a` holds if and only if `2 * j < a`. -/
theorem lt_twoModRowLen_iff {j a : ℕ} : j < twoModRowLen a ↔ 2 * j < a := by
  rw [twoModRowLen_def]; omega

/-- `twoModRowLen a ≤ k` holds if and only if `a ≤ 2 * k`. -/
theorem twoModRowLen_le_iff {a k : ℕ} : twoModRowLen a ≤ k ↔ a ≤ 2 * k := by
  rw [twoModRowLen_def]; omega

@[simp] theorem twoModRowLen_pos_iff {a : ℕ} : 0 < twoModRowLen a ↔ 0 < a := lt_twoModRowLen_iff

@[simp] theorem twoModRowLen_eq_zero_iff {a : ℕ} : twoModRowLen a = 0 ↔ a = 0 := by
  rw [twoModRowLen_def]; omega

/-- `twoModRowLen` is monotone. -/
theorem twoModRowLen_mono : Monotone twoModRowLen := fun _ _ _ ↦ by
  rw [twoModRowLen_def, twoModRowLen_def]; omega

/-- Berkovich--Garvan $M_2$-rank $\lceil \lambda_1 / 2 \rceil - \ell(\lambda)$ of `p`. -/
def m2Rank {n : ℕ} (p : n.Partition) : ℤ := (twoModRowLen p.largestPart : ℤ) - (p.parts.card : ℤ)

/-- Definitional unfolding of `m2Rank`. -/
theorem m2Rank_def {n : ℕ} (p : n.Partition) :
    m2Rank p = (twoModRowLen p.largestPart : ℤ) - (p.parts.card : ℤ) := by rfl

@[simp] theorem m2Rank_zero (p : Nat.Partition 0) : m2Rank p = 0 := by simp [m2Rank_def]

/-- The $2$-modular Ferrers diagram of `p : n.Partition`, whose `i`-th row has length
`twoModRowLen ((YoungDiagram.ofPartition p).rowLen i)`. -/
def twoModDiagram {n : ℕ} (p : n.Partition) : YoungDiagram where
  cells := (YoungDiagram.ofPartition p).cells.filter fun c ↦
    (c.1, 2 * c.2) ∈ YoungDiagram.ofPartition p
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
    exact ⟨(YoungDiagram.ofPartition p).up_left_mem hi hj hc.1,
      (YoungDiagram.ofPartition p).up_left_mem hi (by omega) hc.2⟩

/-- Definitional description of `(twoModDiagram p).cells`. -/
theorem twoModDiagram_def {n : ℕ} (p : n.Partition) :
    (twoModDiagram p).cells = (YoungDiagram.ofPartition p).cells.filter
      fun c ↦ (c.1, 2 * c.2) ∈ YoungDiagram.ofPartition p := by rfl

@[simp, grind =] theorem mem_twoModDiagram {n : ℕ} {p : n.Partition} {c : ℕ × ℕ} :
    c ∈ twoModDiagram p ↔ (c.1, 2 * c.2) ∈ YoungDiagram.ofPartition p := by
  rw [← YoungDiagram.mem_cells, twoModDiagram_def, Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨And.right, fun h ↦ ⟨(YoungDiagram.ofPartition p).up_left_mem le_rfl (by omega) h, h⟩⟩

@[simp] theorem rowLen_twoModDiagram {n : ℕ} (p : n.Partition) (i : ℕ) :
    (twoModDiagram p).rowLen i = twoModRowLen ((YoungDiagram.ofPartition p).rowLen i) :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_twoModDiagram, YoungDiagram.mem_iff_lt_rowLen,
      lt_twoModRowLen_iff]

/-- The number of non-empty columns (`rowLen 0`) of `twoModDiagram p` is
`twoModRowLen p.largestPart`. -/
theorem rowLen_zero_twoModDiagram {n : ℕ} (p : n.Partition) :
    (twoModDiagram p).rowLen 0 = twoModRowLen p.largestPart := by
  rw [rowLen_twoModDiagram, ← p.largestPart_eq_rowLen_zero]

/-- The number of non-empty rows (`colLen 0`) of `twoModDiagram p` is `p.parts.card`. -/
theorem colLen_zero_twoModDiagram {n : ℕ} (p : n.Partition) :
    (twoModDiagram p).colLen 0 = p.parts.card := by
  rw [← YoungDiagram.colLen_zero_ofPartition p]
  exact eq_of_forall_lt_iff fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_twoModDiagram, mul_zero,
      YoungDiagram.mem_iff_lt_colLen]

/-- Column count minus row count of `twoModDiagram p` equals `m2Rank p`. -/
theorem rowLen_zero_sub_colLen_zero_twoModDiagram {n : ℕ} (p : n.Partition) :
    ((twoModDiagram p).rowLen 0 : ℤ) - ((twoModDiagram p).colLen 0 : ℤ) = m2Rank p := by
  rw [rowLen_zero_twoModDiagram, colLen_zero_twoModDiagram, m2Rank_def]

/-- Cell entry (`1` or `2` inside `twoModDiagram p`, `0` outside) of the $2$-modular Ferrers
diagram of `p`. -/
def twoModEntry {n : ℕ} (p : n.Partition) (c : ℕ × ℕ) : ℕ :=
  if c ∈ twoModDiagram p then
    if c.2 = 0 ∧ Odd ((YoungDiagram.ofPartition p).rowLen c.1) then 1 else 2
  else 0

/-- Definitional unfolding of `twoModEntry`. -/
theorem twoModEntry_def {n : ℕ} (p : n.Partition) (c : ℕ × ℕ) :
    twoModEntry p c = if c ∈ twoModDiagram p then
      if c.2 = 0 ∧ Odd ((YoungDiagram.ofPartition p).rowLen c.1) then 1 else 2 else 0 := by rfl

@[simp, grind =] theorem twoModEntry_apply {n : ℕ} (p : n.Partition) (c : ℕ × ℕ) :
    twoModEntry p c = if c ∈ twoModDiagram p then
      if c.2 = 0 ∧ Odd ((YoungDiagram.ofPartition p).rowLen c.1) then 1 else 2 else 0 := by rfl

private theorem sum_row_twoModEntry {n : ℕ} (p : n.Partition) (i : ℕ) :
    ∑ c ∈ (twoModDiagram p).row i, twoModEntry p c = (YoungDiagram.ofPartition p).rowLen i := by
  rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
  set r := (YoungDiagram.ofPartition p).rowLen i
  have hrow : (twoModDiagram p).rowLen i = twoModRowLen r := rowLen_twoModDiagram p i
  rw [hrow]
  rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
  · have heven : Even ((YoungDiagram.ofPartition p).rowLen i) := ⟨m, hm⟩
    have hnotodd : ¬ Odd ((YoungDiagram.ofPartition p).rowLen i) := Nat.not_odd_iff_even.mpr heven
    have hlen : twoModRowLen r = m := by rw [show r = 2 * m by omega, twoModRowLen_two_mul]
    rw [hlen]
    have hterm : ∀ j ∈ Finset.range m, twoModEntry p (i, j) = 2 := fun j hj ↦ by
      have hmem : (i, j) ∈ twoModDiagram p := by
        rw [YoungDiagram.mem_iff_lt_rowLen, hrow, hlen]; exact Finset.mem_range.mp hj
      rw [twoModEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnotodd)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · have hodd : Odd ((YoungDiagram.ofPartition p).rowLen i) := ⟨m, hm⟩
    have hlen : twoModRowLen r = m + 1 := by rw [show r = 2 * m + 1 by omega,
      twoModRowLen_two_mul_add_one]
    rw [hlen, Finset.sum_range_succ']
    have h0 : twoModEntry p (i, 0) = 1 := by
      have hmem0 : (i, 0) ∈ twoModDiagram p := by
        rw [YoungDiagram.mem_iff_lt_rowLen, hrow, hlen]; omega
      rw [twoModEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmem0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hodd⟩ h)]
    have hsucc : ∀ j ∈ Finset.range m, twoModEntry p (i, j + 1) = 2 := fun j hj ↦ by
      have hmem : (i, j + 1) ∈ twoModDiagram p := by
        rw [YoungDiagram.mem_iff_lt_rowLen, hrow, hlen]
        exact Nat.succ_lt_succ (Finset.mem_range.mp hj)
      rw [twoModEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Nat.succ_ne_zero j))]
    rw [h0, Finset.sum_congr rfl hsucc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

/-- Summing `twoModEntry p` over all boxes of `twoModDiagram p` equals `n`. -/
theorem sum_twoModEntry_eq {n : ℕ} (p : n.Partition) :
    ∑ c ∈ (twoModDiagram p).cells, twoModEntry p c = n := by
  have hmaps : ∀ c ∈ (twoModDiagram p).cells, c.1 ∈ Finset.range ((twoModDiagram p).colLen 0) :=
    fun c hc ↦ Finset.mem_range.mpr <| YoungDiagram.mem_iff_lt_colLen.mp <|
      (twoModDiagram p).up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_cells _ |>.mp hc)
  have hrows : ∀ i ∈ Finset.range ((twoModDiagram p).colLen 0),
      (∑ c ∈ (twoModDiagram p).cells with c.1 = i, twoModEntry p c) =
        (YoungDiagram.ofPartition p).rowLen i := fun i _ ↦ sum_row_twoModEntry p i
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl hrows,
    colLen_zero_twoModDiagram p, ← YoungDiagram.colLen_zero_ofPartition p]
  have hsum : ∑ i ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
      (YoungDiagram.ofPartition p).rowLen i = (YoungDiagram.ofPartition p).rowLens.sum := by
    rw [YoungDiagram.rowLens, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
      Multiset.map_coe, Multiset.sum_coe]
  rw [hsum, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]

/-- Durfee excess $L(\lambda) = \ell(\lambda) - \mathrm{durfee}(\lambda)$ of `p : n.Partition`. -/
def durfeeExcess {n : ℕ} (p : n.Partition) : ℕ := p.parts.card - p.durfee

/-- Definitional unfolding of `durfeeExcess`. -/
theorem durfeeExcess_def {n : ℕ} (p : n.Partition) : durfeeExcess p = p.parts.card - p.durfee :=
  by rfl

@[simp] theorem durfeeExcess_zero (p : Nat.Partition 0) : durfeeExcess p = 0 := by
  simp [durfeeExcess_def]

/-- The Durfee square side length is bounded above by `p.parts.card`. -/
theorem durfee_le_card_parts {n : ℕ} (p : n.Partition) : p.durfee ≤ p.parts.card :=
  (Nat.Partition.le_durfee_iff.mp le_rfl).trans (Multiset.card_le_card (Multiset.filter_le _ _))

/-- `durfeeExcess p + p.durfee = p.parts.card`. -/
theorem durfeeExcess_add_durfee {n : ℕ} (p : n.Partition) :
    durfeeExcess p + p.durfee = p.parts.card :=
  Nat.sub_add_cancel (durfee_le_card_parts p)

/-- The finite set $\mathcal{Q}_o(n)$ of partitions of `n` into distinct odd parts. -/
def distinctOddPartitions (n : ℕ) : Finset n.Partition :=
  Nat.Partition.distincts n ∩ Nat.Partition.odds n

/-- Definitional unfolding of `distinctOddPartitions`. -/
theorem distinctOddPartitions_def (n : ℕ) :
    distinctOddPartitions n = Nat.Partition.distincts n ∩ Nat.Partition.odds n := by rfl

@[simp, grind =] theorem mem_distinctOddPartitions {n : ℕ} {p : n.Partition} :
    p ∈ distinctOddPartitions n ↔ p ∈ Nat.Partition.distincts n ∧ p ∈ Nat.Partition.odds n :=
  Finset.mem_inter

/-- Part-level characterization of `distinctOddPartitions n`. -/
theorem mem_distinctOddPartitions_iff {n : ℕ} {p : n.Partition} :
    p ∈ distinctOddPartitions n ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, Odd a := by
  simp [distinctOddPartitions_def, Nat.Partition.distincts, Nat.Partition.odds,
    Nat.Partition.restricted, Nat.not_even_iff_odd]

/-- Count $q_o(n) = |\mathcal{Q}_o(n)|$ of partitions of `n` into distinct odd parts. -/
def qOddCount (n : ℕ) : ℕ := (distinctOddPartitions n).card

/-- Definitional unfolding of `qOddCount`. -/
theorem qOddCount_def (n : ℕ) : qOddCount n = (distinctOddPartitions n).card := by rfl

@[simp] theorem qOddCount_zero : qOddCount 0 = 1 := by
  have huniv : distinctOddPartitions 0 = Finset.univ :=
    Finset.ext fun p ↦ by rw [mem_distinctOddPartitions_iff, Subsingleton.elim p default]; simp
  rw [qOddCount_def, huniv, Finset.card_univ, Fintype.card_unique]

/-- Predicate for a nonempty rectangular partition $(a^b)$ (`a ≥ 1`, `b ≥ 1`). -/
def IsRectangularPartition {n : ℕ} (p : n.Partition) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p.parts = Multiset.replicate b a

/-- Definitional unfolding of `IsRectangularPartition`. -/
theorem isRectangularPartition_def {n : ℕ} (p : n.Partition) :
    IsRectangularPartition p ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p.parts = Multiset.replicate b a :=
  Iff.rfl

@[simp, grind =] theorem isRectangularPartition_iff {n : ℕ} {p : n.Partition} :
    IsRectangularPartition p ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p.parts = Multiset.replicate b a :=
  Iff.rfl

/-- `IsRectangularPartition p` holds iff `p.numDistinctParts = 1`. -/
theorem isRectangularPartition_iff_numDistinctParts_eq_one {n : ℕ} {p : n.Partition} :
    IsRectangularPartition p ↔ p.numDistinctParts = 1 := by
  rw [← Nat.Partition.mem_distinctPartSizes, Nat.Partition.mem_distinctPartSizes_one_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hparts⟩
    have hsum : b * a = n := by simpa [p.parts_sum] using (congrArg Multiset.sum hparts).symm
    have hn : n ≠ 0 := by have := Nat.mul_pos hb ha; omega
    have hdiv : n / a = b := by rw [← hsum, Nat.mul_div_cancel _ ha]
    exact ⟨a, Nat.mem_divisors.mpr ⟨⟨b, by rw [mul_comm, hsum]⟩, hn⟩, hdiv ▸ hparts⟩
  · rintro ⟨d, hd, hparts⟩
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
    exact ⟨d, n / d, hd_pos, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd_pos,
      hparts⟩

/-- Constructive decidability of `IsRectangularPartition`. -/
instance instDecidableIsRectangularPartition {n : ℕ} (p : n.Partition) :
    Decidable (IsRectangularPartition p) :=
  decidable_of_iff (p.numDistinctParts = 1) isRectangularPartition_iff_numDistinctParts_eq_one.symm

/-- Predicate for a rectangular partition $((2j+1)^b)$ (`j ≥ 1`, `b ≥ 1`) into odd parts `≥ 3`. -/
def IsOddAtLeastThreeRectangular {n : ℕ} (p : n.Partition) : Prop :=
  ∃ j b : ℕ, 1 ≤ j ∧ 1 ≤ b ∧ p.parts = Multiset.replicate b (2 * j + 1)

/-- Definitional unfolding of `IsOddAtLeastThreeRectangular`. -/
theorem isOddAtLeastThreeRectangular_def {n : ℕ} (p : n.Partition) :
    IsOddAtLeastThreeRectangular p ↔
      ∃ j b : ℕ, 1 ≤ j ∧ 1 ≤ b ∧ p.parts = Multiset.replicate b (2 * j + 1) := by rfl

@[simp, grind =] theorem isOddAtLeastThreeRectangular_iff {n : ℕ} {p : n.Partition} :
    IsOddAtLeastThreeRectangular p ↔
      ∃ j b : ℕ, 1 ≤ j ∧ 1 ≤ b ∧ p.parts = Multiset.replicate b (2 * j + 1) := by rfl

/-- Characterization of `IsOddAtLeastThreeRectangular` via `largestPart` and `parts.card`. -/
theorem isOddAtLeastThreeRectangular_iff_largestPart {n : ℕ} {p : n.Partition} :
    IsOddAtLeastThreeRectangular p ↔
      1 ≤ p.parts.card ∧ Odd p.largestPart ∧ 3 ≤ p.largestPart ∧
        p.parts = Multiset.replicate p.parts.card p.largestPart := by
  constructor
  · rintro ⟨j, b, hj, hb, hparts⟩
    have hb_card : p.parts.card = b := by simp [hparts]
    have hlp : p.largestPart = 2 * j + 1 := by
      rw [Nat.Partition.largestPart_eq_iff (by omega), hparts]
      exact ⟨Multiset.mem_replicate.mpr ⟨by omega, rfl⟩,
        fun a ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ le_rfl⟩
    exact ⟨by omega, hlp ▸ ⟨j, rfl⟩, by omega, by rw [hb_card, hlp, hparts]⟩
  · rintro ⟨hb, ⟨j, hj⟩, h3, hparts⟩
    exact ⟨j, p.parts.card, by omega, hb, hj ▸ hparts⟩

/-- Constructive decidability of `IsOddAtLeastThreeRectangular`. -/
instance instDecidableIsOddAtLeastThreeRectangular {n : ℕ} (p : n.Partition) :
    Decidable (IsOddAtLeastThreeRectangular p) :=
  decidable_of_iff
    (1 ≤ p.parts.card ∧ Odd p.largestPart ∧ 3 ≤ p.largestPart ∧
      p.parts = Multiset.replicate p.parts.card p.largestPart)
    isOddAtLeastThreeRectangular_iff_largestPart.symm

/-! ### Odd Ferrers Diagrams and Conjugation -/

/-- An odd Ferrers diagram $F = (k, \lambda)$ of size `n`, with a top row of `firstRow = k` ones
and remaining rows forming the $2$-modular Ferrers diagram of a partition `rest` of `n - k` into
odd parts `< 2 * k`. -/
structure OddFerrersDiagram (n : ℕ) where
  /-- Length `k` of the top row of `1`s. -/
  firstRow : ℕ
  /-- Partition $\lambda$ of `n - firstRow` into odd parts `< 2 * firstRow`. -/
  rest : (n - firstRow).Partition
  /-- The top row length does not exceed `n`. -/
  firstRow_le : firstRow ≤ n
  /-- Every part of `rest` is odd. -/
  rest_odd : ∀ a ∈ rest.parts, Odd a
  /-- Every part `a` of `rest` satisfies `a < 2 * firstRow`. -/
  rest_bound : ∀ a ∈ rest.parts, a < 2 * firstRow

/-- Extensionality for `OddFerrersDiagram n` via `firstRow` and `rest.parts`. -/
@[ext]
theorem OddFerrersDiagram.ext {n : ℕ} {F₁ F₂ : OddFerrersDiagram n}
    (hk : F₁.firstRow = F₂.firstRow) (hr : F₁.rest.parts = F₂.rest.parts) : F₁ = F₂ := by
  rcases F₁ with ⟨k₁, r₁, _, _, _⟩; rcases F₂ with ⟨k₂, r₂, _, _, _⟩
  dsimp at hk hr; subst hk
  have hr_eq : r₁ = r₂ := Nat.Partition.ext hr
  subst hr_eq; rfl

/-- `F.firstRow + F.rest.parts.sum = n`. -/
theorem OddFerrersDiagram.firstRow_add_sum_rest {n : ℕ} (F : OddFerrersDiagram n) :
    F.firstRow + F.rest.parts.sum = n := by
  rw [F.rest.parts_sum]; exact Nat.add_sub_of_le F.firstRow_le

/-- Two odd Ferrers diagrams of size `n` with equal `rest.parts` are equal. -/
theorem OddFerrersDiagram.eq_of_rest_parts_eq {n : ℕ} {F₁ F₂ : OddFerrersDiagram n}
    (hr : F₁.rest.parts = F₂.rest.parts) : F₁ = F₂ := by
  refine OddFerrersDiagram.ext ?_ hr
  have h₁ := F₁.firstRow_add_sum_rest; have h₂ := F₂.firstRow_add_sum_rest
  rw [hr] at h₁; omega

/-- Equivalence of `OddFerrersDiagram n` with a finite dependent pair over `Fin (n + 1)`. -/
def OddFerrersDiagram.sigmaEquiv (n : ℕ) :
    OddFerrersDiagram n ≃
      Σ k : Fin (n + 1),
        {p : (n - k.1).Partition // (∀ a ∈ p.parts, Odd a) ∧ (∀ a ∈ p.parts, a < 2 * k.1)} where
  toFun F := ⟨⟨F.firstRow, Nat.lt_succ_of_le F.firstRow_le⟩, ⟨F.rest, F.rest_odd, F.rest_bound⟩⟩
  invFun x := ⟨x.1.1, x.2.1, Nat.le_of_lt_succ x.1.2, x.2.2.1, x.2.2.2⟩
  left_inv F := by cases F; rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; rfl

/-- Constructive decidable equality on `OddFerrersDiagram n`. -/
instance instDecidableEqOddFerrersDiagram (n : ℕ) : DecidableEq (OddFerrersDiagram n) :=
  Equiv.decidableEq (OddFerrersDiagram.sigmaEquiv n)

/-- Constructive `Fintype` instance on `OddFerrersDiagram n`. -/
instance instFintypeOddFerrersDiagram (n : ℕ) : Fintype (OddFerrersDiagram n) :=
  Fintype.ofEquiv _ (OddFerrersDiagram.sigmaEquiv n).symm

/-- At `n = 0`, `(0, ∅)` is the unique odd Ferrers diagram. -/
instance instUniqueOddFerrersDiagramZero : Unique (OddFerrersDiagram 0) where
  default := ⟨0, default, by omega, by simp, by simp⟩
  uniq F := by
    refine OddFerrersDiagram.ext (Nat.eq_zero_of_le_zero F.firstRow_le) ?_
    have hp : F.rest.parts.sum = 0 := by have := F.firstRow_add_sum_rest; omega
    exact Multiset.eq_zero_of_forall_notMem fun x hx ↦
      (F.rest.parts_pos hx).ne' (Multiset.sum_eq_zero_iff.mp hp x hx)

@[simp] theorem OddFerrersDiagram.firstRow_eq_zero_iff {n : ℕ} {F : OddFerrersDiagram n} :
    F.firstRow = 0 ↔ n = 0 := by
  constructor
  · intro hk0
    have hemp : F.rest.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      have := F.rest_bound a ha; omega
    have hsum := F.firstRow_add_sum_rest
    have h0 : F.rest.parts.sum = 0 := by rw [hemp, Multiset.sum_zero]
    omega
  · rintro rfl; exact Nat.eq_zero_of_le_zero F.firstRow_le

/-- For `0 < n`, every `F : OddFerrersDiagram n` satisfies `1 ≤ F.firstRow`. -/
theorem OddFerrersDiagram.one_le_firstRow_of_pos {n : ℕ} (hn : 0 < n)
    (F : OddFerrersDiagram n) : 1 ≤ F.firstRow := by
  by_contra h
  exact hn.ne' (OddFerrersDiagram.firstRow_eq_zero_iff.mp (by omega : F.firstRow = 0))

/-- Number of columns $k$ of `F = (k, λ)`. -/
def OddFerrersDiagram.numCols {n : ℕ} (F : OddFerrersDiagram n) : ℕ := F.firstRow

/-- Definitional unfolding of `OddFerrersDiagram.numCols`. -/
theorem OddFerrersDiagram.numCols_def {n : ℕ} (F : OddFerrersDiagram n) :
    F.numCols = F.firstRow := by rfl

/-- Number of rows $\ell(\lambda) + 1$ of `F = (k, λ)`. -/
def OddFerrersDiagram.numRows {n : ℕ} (F : OddFerrersDiagram n) : ℕ := F.rest.parts.card + 1

/-- Definitional unfolding of `OddFerrersDiagram.numRows`. -/
theorem OddFerrersDiagram.numRows_def {n : ℕ} (F : OddFerrersDiagram n) :
    F.numRows = F.rest.parts.card + 1 := by rfl

/-- Rank $\mathrm{rank}(F) = k - \ell(\lambda) - 1$ of `F = (k, λ)`. -/
def OddFerrersDiagram.rank {n : ℕ} (F : OddFerrersDiagram n) : ℤ :=
  (F.firstRow : ℤ) - (F.rest.parts.card : ℤ) - 1

/-- Definitional unfolding of `OddFerrersDiagram.rank`. -/
theorem OddFerrersDiagram.rank_def {n : ℕ} (F : OddFerrersDiagram n) :
    F.rank = (F.firstRow : ℤ) - (F.rest.parts.card : ℤ) - 1 := by rfl

/-- `F.rank` equals `(F.numCols : ℤ) - (F.numRows : ℤ)`. -/
theorem OddFerrersDiagram.rank_eq_numCols_sub_numRows {n : ℕ} (F : OddFerrersDiagram n) :
    F.rank = (F.numCols : ℤ) - (F.numRows : ℤ) := by
  rw [rank_def, numCols_def, numRows_def]; push_cast; ring

/-- Number of rows of `F = (k, λ)` containing at least a `2`, equal to `#(λ > 1)`. -/
def OddFerrersDiagram.numRowsWithTwo {n : ℕ} (F : OddFerrersDiagram n) : ℕ :=
  (F.rest.parts.filter (1 < ·)).card

/-- Definitional unfolding of `OddFerrersDiagram.numRowsWithTwo`. -/
theorem OddFerrersDiagram.numRowsWithTwo_def {n : ℕ} (F : OddFerrersDiagram n) :
    F.numRowsWithTwo = (F.rest.parts.filter (1 < ·)).card := by rfl

/-- `F.numRowsWithTwo + (F.rest.parts.count 1 + 1) = F.numRows`. -/
theorem OddFerrersDiagram.numRowsWithTwo_add_count_one {n : ℕ} (F : OddFerrersDiagram n) :
    F.numRowsWithTwo + (F.rest.parts.count 1 + 1) = F.numRows := by
  rw [numRowsWithTwo_def, numRows_def]
  have hsplit := congrArg Multiset.card (Multiset.filter_add_not (1 < ·) F.rest.parts)
  have hone : F.rest.parts.filter (fun a ↦ ¬ 1 < a) =
      Multiset.replicate (F.rest.parts.count 1) 1 := by
    rw [Multiset.count_eq_card_filter_eq]
    have hflt : F.rest.parts.filter (fun a ↦ ¬ 1 < a) = F.rest.parts.filter (1 = ·) :=
      Multiset.filter_congr fun a ha ↦ by have := F.rest.parts_pos ha; omega
    rw [hflt]
    exact Multiset.eq_replicate_card.mpr fun a ha ↦ ((Multiset.mem_filter.mp ha).2).symm
  rw [hone, Multiset.card_add, Multiset.card_replicate] at hsplit; omega

private def shiftRowEmb : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun c ↦ (c.1 + 1, c.2), fun _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩

@[simp] private theorem shiftRowEmb_apply (c : ℕ × ℕ) : shiftRowEmb c = (c.1 + 1, c.2) := by rfl

/-- Underlying `YoungDiagram` of `F = (k, λ)`: row `0` has length `F.firstRow` and row `i + 1` is
row `i` of `twoModDiagram F.rest`. -/
def OddFerrersDiagram.toYoungDiagram {n : ℕ} (F : OddFerrersDiagram n) : YoungDiagram where
  cells := ({0} : Finset ℕ) ×ˢ Finset.range F.firstRow ∪
    (twoModDiagram F.rest).cells.map shiftRowEmb
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr : r₂ ≤ r₁, hc : c₂ ≤ c₁⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range, Finset.mem_map, YoungDiagram.mem_cells, shiftRowEmb_apply] at hmem ⊢
    rcases hmem with ⟨rfl, hc₁⟩ | ⟨⟨i₁, j₁⟩, hij₁, hrc⟩
    · exact Or.inl ⟨Nat.eq_zero_of_le_zero hr, by omega⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
      rcases r₂ with _ | i₂
      · refine Or.inl ⟨rfl, ?_⟩
        have h0 : (0, c₂) ∈ twoModDiagram F.rest :=
          (twoModDiagram F.rest).up_left_mem (Nat.zero_le _) hc hij₁
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_zero_twoModDiagram] at h0
        refine h0.trans_le (twoModRowLen_le_iff.mpr ?_)
        rcases Nat.eq_zero_or_pos (n - F.firstRow) with h0rest | hpos
        · rw [Nat.Partition.largestPart_eq_zero_iff.mpr h0rest]; omega
        · exact (F.rest_bound _ (Nat.Partition.largestPart_mem_parts hpos F.rest)).le
      · exact Or.inr ⟨(i₂, c₂),
          (twoModDiagram F.rest).up_left_mem (Nat.le_of_succ_le_succ hr) hc hij₁, rfl⟩

private theorem OddFerrersDiagram.toYoungDiagram_def {n : ℕ} (F : OddFerrersDiagram n) :
    F.toYoungDiagram.cells = ({0} : Finset ℕ) ×ˢ Finset.range F.firstRow ∪
      (twoModDiagram F.rest).cells.map shiftRowEmb := by rfl

@[simp, grind =]
theorem OddFerrersDiagram.mem_toYoungDiagram {n : ℕ} {F : OddFerrersDiagram n} {c : ℕ × ℕ} :
    c ∈ F.toYoungDiagram ↔
      (c.1 = 0 ∧ c.2 < F.firstRow) ∨ (1 ≤ c.1 ∧ (c.1 - 1, c.2) ∈ twoModDiagram F.rest) := by
  rw [← YoungDiagram.mem_cells, toYoungDiagram_def]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
    Finset.mem_map, YoungDiagram.mem_cells, shiftRowEmb_apply]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨⟨i, j⟩, hij, hrc⟩)
    · exact Or.inl h
    · obtain ⟨hi, hj⟩ := Prod.mk.inj hrc
      dsimp at hi hj
      exact Or.inr ⟨by omega, by rwa [← hi, ← hj, Nat.add_sub_cancel]⟩
  · rintro (h | ⟨hc₁, hmem⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(c.1 - 1, c.2), hmem, Prod.ext (by omega) rfl⟩

@[simp] theorem OddFerrersDiagram.rowLen_zero_toYoungDiagram {n : ℕ} (F : OddFerrersDiagram n) :
    F.toYoungDiagram.rowLen 0 = F.firstRow :=
  eq_of_forall_lt_iff fun j ↦ by rw [← YoungDiagram.mem_iff_lt_rowLen, mem_toYoungDiagram]; simp

@[simp]
theorem OddFerrersDiagram.rowLen_succ_toYoungDiagram {n : ℕ} (F : OddFerrersDiagram n) (i : ℕ) :
    F.toYoungDiagram.rowLen (i + 1) =
      twoModRowLen ((YoungDiagram.ofPartition F.rest).rowLen i) :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_toYoungDiagram, ← rowLen_twoModDiagram,
      ← YoungDiagram.mem_iff_lt_rowLen]
    simp

/-- When `1 ≤ F.firstRow`, `F.toYoungDiagram.colLen 0 = F.numRows`. -/
theorem OddFerrersDiagram.colLen_zero_toYoungDiagram {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : F.toYoungDiagram.colLen 0 = F.numRows := by
  rw [numRows_def]
  refine eq_of_forall_lt_iff fun r ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_toYoungDiagram]
  rcases r with _ | i
  · simp only [pos_iff_ne_zero, true_and, nonpos_iff_eq_zero, one_ne_zero, false_and, or_false]
    omega
  · simp only [Nat.succ_ne_zero, false_and, Nat.le_add_left, Nat.add_sub_cancel, true_and,
      false_or, YoungDiagram.mem_iff_lt_colLen, colLen_zero_twoModDiagram]
    omega

/-- For `j + 1 < F.firstRow`, column `j + 1` of `F.toYoungDiagram` has length
`1 + (F.rest.parts.filter (2 * (j + 1) < ·)).card`. -/
theorem OddFerrersDiagram.colLen_succ_toYoungDiagram {n : ℕ} (F : OddFerrersDiagram n)
    {j : ℕ} (hj : j + 1 < F.firstRow) :
    F.toYoungDiagram.colLen (j + 1) =
      1 + (F.rest.parts.filter (2 * (j + 1) < ·)).card :=
  eq_of_forall_lt_iff fun r ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_toYoungDiagram]
    rcases r with _ | i
    · simp only [pos_iff_ne_zero, true_and, nonpos_iff_eq_zero, one_ne_zero, false_and, or_false]
      omega
    · simp only [Nat.succ_ne_zero, false_and, Nat.le_add_left, Nat.add_sub_cancel, true_and,
        false_or]
      rw [mem_twoModDiagram, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_ofPartition]
      dsimp only
      omega

private theorem rowLen_ofPartition_mem_parts {m : ℕ} (p : m.Partition) {i : ℕ}
    (hpos : 0 < (YoungDiagram.ofPartition p).rowLen i) :
    (YoungDiagram.ofPartition p).rowLen i ∈ p.parts := by
  have hi : i < (YoungDiagram.ofPartition p).rowLens.length := by
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen]
    exact hpos
  have hmem : (YoungDiagram.ofPartition p).rowLen i ∈ (YoungDiagram.ofPartition p).rowLens := by
    rw [← YoungDiagram.get_rowLens (h := hi)]; exact List.getElem_mem hi
  rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hmem

/-- `OddFerrersDiagram.toYoungDiagram` is injective. -/
theorem OddFerrersDiagram.toYoungDiagram_injective {n : ℕ} :
    Function.Injective (OddFerrersDiagram.toYoungDiagram (n := n)) := by
  intro F₁ F₂ heq
  have hk : F₁.firstRow = F₂.firstRow := by
    rw [← rowLen_zero_toYoungDiagram, ← rowLen_zero_toYoungDiagram, heq]
  have hrow_odd : ∀ (F : OddFerrersDiagram n) (i : ℕ),
      (YoungDiagram.ofPartition F.rest).rowLen i = 0 ∨
        Odd ((YoungDiagram.ofPartition F.rest).rowLen i) := fun F i ↦
    (Nat.eq_zero_or_pos _).imp id fun hp ↦ F.rest_odd _ (rowLen_ofPartition_mem_parts F.rest hp)
  have hrows : ∀ i : ℕ, (YoungDiagram.ofPartition F₁.rest).rowLen i =
      (YoungDiagram.ofPartition F₂.rest).rowLen i := fun i ↦ by
    have htm : twoModRowLen ((YoungDiagram.ofPartition F₁.rest).rowLen i) =
        twoModRowLen ((YoungDiagram.ofPartition F₂.rest).rowLen i) := by
      rw [← rowLen_succ_toYoungDiagram, ← rowLen_succ_toYoungDiagram, heq]
    rcases hrow_odd F₁ i with h1 | ⟨a, ha⟩ <;> rcases hrow_odd F₂ i with h2 | ⟨b, hb⟩
    · omega
    · rw [h1, hb, twoModRowLen_zero, twoModRowLen_two_mul_add_one] at htm; omega
    · rw [ha, h2, twoModRowLen_two_mul_add_one, twoModRowLen_zero] at htm; omega
    · rw [ha, hb, twoModRowLen_two_mul_add_one, twoModRowLen_two_mul_add_one] at htm; omega
  have hyd : YoungDiagram.ofPartition F₁.rest = YoungDiagram.ofPartition F₂.rest := by
    ext ⟨i, j⟩; simp [YoungDiagram.mem_iff_lt_rowLen, hrows i]
  have hsort : F₁.rest.parts.sort (· ≥ ·) = F₂.rest.parts.sort (· ≥ ·) := by
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, hyd]
  exact OddFerrersDiagram.ext hk <| by
    rw [← Multiset.sort_eq F₁.rest.parts (· ≥ ·), ← Multiset.sort_eq F₂.rest.parts (· ≥ ·), hsort]

/-- Box entry (`1` on row `0` or column `0` inside `F.toYoungDiagram`, `2` strictly inside, `0`
outside) of an odd Ferrers diagram `F`. -/
def OddFerrersDiagram.boxEntry {n : ℕ} (F : OddFerrersDiagram n) (c : ℕ × ℕ) : ℕ :=
  if c ∈ F.toYoungDiagram then if c.1 = 0 ∨ c.2 = 0 then 1 else 2 else 0

/-- Definitional unfolding of `OddFerrersDiagram.boxEntry`. -/
theorem OddFerrersDiagram.boxEntry_def {n : ℕ} (F : OddFerrersDiagram n) (c : ℕ × ℕ) :
    F.boxEntry c =
      if c ∈ F.toYoungDiagram then if c.1 = 0 ∨ c.2 = 0 then 1 else 2 else 0 := by rfl

@[simp, grind =]
theorem OddFerrersDiagram.boxEntry_apply {n : ℕ} (F : OddFerrersDiagram n) (c : ℕ × ℕ) :
    F.boxEntry c =
      if c ∈ F.toYoungDiagram then if c.1 = 0 ∨ c.2 = 0 then 1 else 2 else 0 := by rfl

/-- Summing `F.boxEntry` over `F.toYoungDiagram.cells` equals `n`. -/
theorem OddFerrersDiagram.sum_boxEntry_eq {n : ℕ} (F : OddFerrersDiagram n) :
    ∑ c ∈ F.toYoungDiagram.cells, F.boxEntry c = n := by
  have hdisj : Disjoint (({0} : Finset ℕ) ×ˢ Finset.range F.firstRow)
      ((twoModDiagram F.rest).cells.map shiftRowEmb) := by
    rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1
    obtain ⟨⟨i, j⟩, _, hrc⟩ := Finset.mem_map.mp h2
    simp only [shiftRowEmb_apply] at hrc; obtain ⟨rfl, _⟩ := Prod.mk.inj hrc; omega
  rw [toYoungDiagram_def, Finset.sum_union hdisj, Finset.sum_product, Finset.sum_singleton,
    Finset.sum_map]
  have htop : ∀ j ∈ Finset.range F.firstRow, F.boxEntry (0, j) = 1 := fun j hj ↦ by
    have hmem : (0, j) ∈ F.toYoungDiagram :=
      mem_toYoungDiagram.mpr (Or.inl ⟨rfl, Finset.mem_range.mp hj⟩)
    rw [boxEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
  have hbot : ∀ c ∈ (twoModDiagram F.rest).cells,
      F.boxEntry (shiftRowEmb c) = twoModEntry F.rest c := fun ⟨i, j⟩ hc ↦ by
    have hc' : (i, j) ∈ twoModDiagram F.rest := YoungDiagram.mem_cells _ |>.mp hc
    have hmem : (i + 1, j) ∈ F.toYoungDiagram := mem_toYoungDiagram.mpr (Or.inr ⟨by omega, hc'⟩)
    have hpos : 0 < (YoungDiagram.ofPartition F.rest).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp <| by
        simpa using mem_twoModDiagram.mp ((twoModDiagram F.rest).up_left_mem le_rfl j.zero_le hc')
    have hodd : Odd ((YoungDiagram.ofPartition F.rest).rowLen i) :=
      F.rest_odd _ (rowLen_ofPartition_mem_parts F.rest hpos)
    rw [shiftRowEmb_apply, boxEntry_def, twoModEntry_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hc' h)]
    by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hj0) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj0, hodd⟩ h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hj0])),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hj0)]
  rw [Finset.sum_congr rfl htop, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.sum_congr rfl hbot, sum_twoModEntry_eq]
  exact Nat.add_sub_of_le F.firstRow_le

/-- Total weight of a `YoungDiagram` filled with `1` on row `0` and column `0` and `2` inside. -/
def oddFerrersWeight (μ : YoungDiagram) : ℕ :=
  ∑ c ∈ μ.cells, if c.1 = 0 ∨ c.2 = 0 then 1 else 2

private theorem oddFerrersWeight_transpose (μ : YoungDiagram) :
    oddFerrersWeight μ.transpose = oddFerrersWeight μ := by
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun c ↦ by simp) fun c _ ↦ ?_
  dsimp [Equiv.prodComm]
  by_cases h1 : c.1 = 0 <;> by_cases h2 : c.2 = 0 <;> simp [h1, h2]

private theorem oddFerrersWeight_toYoungDiagram {n : ℕ} (F : OddFerrersDiagram n) :
    oddFerrersWeight F.toYoungDiagram = n := by
  calc
    oddFerrersWeight F.toYoungDiagram
      = ∑ c ∈ F.toYoungDiagram.cells, F.boxEntry c := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc' : c ∈ F.toYoungDiagram := YoungDiagram.mem_cells _ |>.mp hc
        rw [OddFerrersDiagram.boxEntry_def, ite_eq_left_iff.mpr fun h ↦ absurd hc' h]
    _ = n := F.sum_boxEntry_eq

private theorem rowLen_succ_pos_of_mem_range {μ : YoungDiagram} (h0 : (0, 0) ∈ μ) {i : ℕ}
    (hi : i < μ.colLen 0 - 1) : 1 ≤ μ.rowLen (i + 1) := by
  have hcol : 1 ≤ μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h0
  exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))

private theorem sum_list_odd_rows (μ : YoungDiagram) (h0 : (0, 0) ∈ μ) :
    μ.rowLen 0 + ((List.range (μ.colLen 0 - 1)).map (fun i ↦ 2 * μ.rowLen (i + 1) - 1)).sum =
      oddFerrersWeight μ := by
  have hcol_pos : 1 ≤ μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h0
  have hmaps : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := fun c hc ↦
    Finset.mem_range.mpr <| YoungDiagram.mem_iff_lt_colLen.mp <|
      μ.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_cells _ |>.mp hc)
  rw [oddFerrersWeight, ← Finset.sum_fiberwise_of_maps_to hmaps,
    show μ.colLen 0 = (μ.colLen 0 - 1) + 1 by omega, Finset.sum_range_succ']
  have hrow0 : (∑ c ∈ μ.cells with c.1 = 0, if c.1 = 0 ∨ c.2 = 0 then 1 else 2) = μ.rowLen 0 := by
    change (∑ c ∈ μ.row 0, if c.1 = 0 ∨ c.2 = 0 then 1 else 2) = μ.rowLen 0
    rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]; simp
  have hrow_succ : ∀ i ∈ Finset.range (μ.colLen 0 - 1),
      (∑ c ∈ μ.cells with c.1 = i + 1, if c.1 = 0 ∨ c.2 = 0 then 1 else 2) =
        2 * μ.rowLen (i + 1) - 1 := fun i hi ↦ by
    change (∑ c ∈ μ.row (i + 1), if c.1 = 0 ∨ c.2 = 0 then 1 else 2) = 2 * μ.rowLen (i + 1) - 1
    have hpos := rowLen_succ_pos_of_mem_range h0 (Finset.mem_range.mp hi)
    rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton,
      show μ.rowLen (i + 1) = (μ.rowLen (i + 1) - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, or_true, ↓reduceIte, or_false, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  rw [hrow0, Finset.sum_congr rfl hrow_succ, add_comm (∑ x ∈ _, _)]
  congr 1

/-- Reconstructs an `OddFerrersDiagram n` from a nonempty `YoungDiagram` of weight `n`. -/
def OddFerrersDiagram.ofWeightedDiagram {n : ℕ} (μ : YoungDiagram) (h0 : (0, 0) ∈ μ)
    (hw : oddFerrersWeight μ = n) : OddFerrersDiagram n :=
  let w : List ℕ := (List.range (μ.colLen 0 - 1)).map (fun i ↦ 2 * μ.rowLen (i + 1) - 1)
  have hsum_all : μ.rowLen 0 + w.sum = n := (sum_list_odd_rows μ h0).trans hw
  { firstRow := μ.rowLen 0
    rest :=
      { parts := (w : Multiset ℕ)
        parts_pos := by
          intro a ha
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
          have := rowLen_succ_pos_of_mem_range h0 (List.mem_range.mp hi); omega
        parts_sum := by rw [Multiset.sum_coe]; omega }
    firstRow_le := by omega
    rest_odd := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
      have := rowLen_succ_pos_of_mem_range h0 (List.mem_range.mp hi)
      exact ⟨μ.rowLen (i + 1) - 1, by omega⟩
    rest_bound := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
      have := rowLen_succ_pos_of_mem_range h0 (List.mem_range.mp hi)
      have := μ.rowLen_anti 0 (i + 1) (Nat.zero_le _); omega }

private theorem toYoungDiagram_ofWeightedDiagram {n : ℕ} (μ : YoungDiagram)
    (h0 : (0, 0) ∈ μ) (hw : oddFerrersWeight μ = n) :
    (OddFerrersDiagram.ofWeightedDiagram μ h0 hw).toYoungDiagram = μ := by
  set F := OddFerrersDiagram.ofWeightedDiagram μ h0 hw
  let w : List ℕ := (List.range (μ.colLen 0 - 1)).map (fun i ↦ 2 * μ.rowLen (i + 1) - 1)
  have hw_sorted : w.SortedGE := (List.pairwise_le_range.map _ fun i j hij ↦ by
    have := μ.rowLen_anti (i + 1) (j + 1) (Nat.add_le_add_right hij 1); omega).sortedGE
  have hsort : F.rest.parts.sort (· ≥ ·) = w :=
    List.mergeSort_eq_self (· ≥ ·) hw_sorted.pairwise
  ext ⟨r, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  rcases r with _ | i
  · rw [F.rowLen_zero_toYoungDiagram]; rfl
  · rw [F.rowLen_succ_toYoungDiagram, YoungDiagram.rowLen_ofPartition, hsort]
    have hcol : 1 ≤ μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h0
    rcases lt_or_ge i (μ.colLen 0 - 1) with hi | hi
    · have hlen : i < w.length := by simpa [w] using hi
      rw [List.getD_eq_getElem _ _ hlen]
      simp only [w, List.getElem_map, List.getElem_range]
      have hpos := rowLen_succ_pos_of_mem_range h0 hi
      rw [show twoModRowLen (2 * μ.rowLen (i + 1) - 1) = μ.rowLen (i + 1) by
        rw [twoModRowLen_def]; omega]
    · rw [List.getD_eq_default _ _ (by simpa [w] using hi), twoModRowLen_zero]
      have hzero : μ.rowLen (i + 1) = 0 := by
        by_contra hne
        have := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega
      rw [hzero]

/-- Conjugate (transpose) of `F : OddFerrersDiagram n`, transposing `F.toYoungDiagram` whenever
`1 ≤ F.firstRow` (and fixing `(0, ∅)` at `n = 0`). -/
def OddFerrersDiagram.conjugate {n : ℕ} (F : OddFerrersDiagram n) : OddFerrersDiagram n :=
  if hF : 1 ≤ F.firstRow then
    OddFerrersDiagram.ofWeightedDiagram F.toYoungDiagram.transpose
      (by
        rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
          F.rowLen_zero_toYoungDiagram]
        exact hF)
      (by rw [oddFerrersWeight_transpose, oddFerrersWeight_toYoungDiagram])
  else F

private theorem OddFerrersDiagram.conjugate_eq_of_pos {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) :
    F.conjugate = OddFerrersDiagram.ofWeightedDiagram F.toYoungDiagram.transpose
      (by
        rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, YoungDiagram.mem_iff_lt_rowLen,
          F.rowLen_zero_toYoungDiagram]
        exact hF)
      (by rw [oddFerrersWeight_transpose, oddFerrersWeight_toYoungDiagram]) :=
  dite_eq_left_of_eq_true (eq_true hF)

/-- For `1 ≤ F.firstRow`, `F.conjugate.toYoungDiagram = F.toYoungDiagram.transpose`. -/
theorem OddFerrersDiagram.toYoungDiagram_conjugate {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : F.conjugate.toYoungDiagram = F.toYoungDiagram.transpose := by
  rw [conjugate_eq_of_pos hF]
  exact toYoungDiagram_ofWeightedDiagram _ _ _

/-- For `1 ≤ F.firstRow`, `F.conjugate.firstRow = F.numRows`. -/
theorem OddFerrersDiagram.firstRow_conjugate {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : F.conjugate.firstRow = F.numRows := by
  rw [← rowLen_zero_toYoungDiagram, toYoungDiagram_conjugate hF, YoungDiagram.rowLen_transpose,
    colLen_zero_toYoungDiagram hF]

/-- When `1 ≤ F.firstRow`, `1 ≤ F.conjugate.firstRow`. -/
theorem OddFerrersDiagram.one_le_firstRow_conjugate {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : 1 ≤ F.conjugate.firstRow := by
  rw [firstRow_conjugate hF, numRows_def]; omega

/-- Conjugation on `OddFerrersDiagram n` is an involution. -/
@[simp] theorem OddFerrersDiagram.conjugate_conjugate {n : ℕ} (F : OddFerrersDiagram n) :
    F.conjugate.conjugate = F := by
  by_cases hF : 1 ≤ F.firstRow
  · apply toYoungDiagram_injective
    rw [toYoungDiagram_conjugate (one_le_firstRow_conjugate hF), toYoungDiagram_conjugate hF,
      YoungDiagram.transpose_transpose]
  · have h1 : F.conjugate = F := dite_eq_right_of_eq_false (eq_false hF)
    rw [h1, h1]

/-- For `1 ≤ F.firstRow`, `F.conjugate.numCols = F.numRows`. -/
theorem OddFerrersDiagram.numCols_conjugate {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : F.conjugate.numCols = F.numRows :=
  firstRow_conjugate hF

/-- For `1 ≤ F.firstRow`, `F.conjugate.numRows = F.numCols`. -/
theorem OddFerrersDiagram.numRows_conjugate {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : F.conjugate.numRows = F.numCols := by
  have h := firstRow_conjugate (one_le_firstRow_conjugate hF)
  rwa [conjugate_conjugate, eq_comm] at h

/-- For `1 ≤ F.firstRow`, conjugation negates `F.rank`. -/
theorem OddFerrersDiagram.rank_conjugate {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) : F.conjugate.rank = -F.rank := by
  rw [rank_eq_numCols_sub_numRows, rank_eq_numCols_sub_numRows, numCols_conjugate hF,
    numRows_conjugate hF]; ring

/-- Explicit parts of `F.conjugate.rest` for `1 ≤ F.firstRow`. -/
theorem OddFerrersDiagram.conjugate_rest_parts {n : ℕ} {F : OddFerrersDiagram n}
    (hF : 1 ≤ F.firstRow) :
    F.conjugate.rest.parts =
      ((List.range (F.firstRow - 1)).map
        fun j ↦ 2 * (F.rest.parts.filter (2 * (j + 1) < ·)).card + 1 : Multiset ℕ) := by
  rw [conjugate_eq_of_pos hF]
  change (((List.range (F.toYoungDiagram.transpose.colLen 0 - 1)).map
      fun j ↦ 2 * F.toYoungDiagram.transpose.rowLen (j + 1) - 1 : List ℕ) : Multiset ℕ) = _
  rw [YoungDiagram.colLen_transpose, F.rowLen_zero_toYoungDiagram]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j + 1 < F.firstRow := by have := List.mem_range.mp hj; omega
  rw [YoungDiagram.rowLen_transpose, F.colLen_succ_toYoungDiagram hj']; omega

/-- Permutation equivalence induced by `OddFerrersDiagram.conjugate` on `{F // 1 ≤ F.firstRow}`. -/
def OddFerrersDiagram.conjugateEquiv (n : ℕ) :
    {F : OddFerrersDiagram n // 1 ≤ F.firstRow} ≃ {F : OddFerrersDiagram n // 1 ≤ F.firstRow} where
  toFun F := ⟨F.1.conjugate, F.1.one_le_firstRow_conjugate F.2⟩
  invFun F := ⟨F.1.conjugate, F.1.one_le_firstRow_conjugate F.2⟩
  left_inv F := Subtype.ext F.1.conjugate_conjugate
  right_inv F := Subtype.ext F.1.conjugate_conjugate

/-- Concrete benchmark on the odd Ferrers diagram `(8, (11, 7, 7, 5, 5, 1))` of size `44`. -/
theorem example_odd_ferrers_forty_four :
    ∃ F : OddFerrersDiagram 44,
      F.firstRow = 8 ∧ F.rest.parts = ({11, 7, 7, 5, 5, 1} : Multiset ℕ) ∧
        F.numRows = 7 ∧ F.rank = 1 ∧ F.numRowsWithTwo = 5 := by
  let F : OddFerrersDiagram 44 :=
    { firstRow := 8
      rest :=
        { parts := {11, 7, 7, 5, 5, 1}
          parts_pos := by decide
          parts_sum := by decide }
      firstRow_le := by omega
      rest_odd := by decide
      rest_bound := by decide }
  refine ⟨F, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-! ### Combinatorial Partition Families for $\omega$ -/

/-- Non-zero parts contributed by the consecutive non-negative integer pair `(a, a + 1)`. -/
def consecPairParts (a : ℕ) : Multiset ℕ := if a = 0 then {1} else {a, a + 1}

/-- Definitional unfolding of `consecPairParts`. -/
theorem consecPairParts_def (a : ℕ) : consecPairParts a = if a = 0 then {1} else {a, a + 1} :=
  by rfl

@[simp] theorem consecPairParts_zero : consecPairParts 0 = {1} := by rfl

/-- For `0 < a`, `consecPairParts a = {a, a + 1}`. -/
theorem consecPairParts_of_pos {a : ℕ} (ha : 0 < a) : consecPairParts a = {a, a + 1} := by
  simp [consecPairParts_def, ha.ne']

@[simp] theorem sum_consecPairParts (a : ℕ) : (consecPairParts a).sum = 2 * a + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rfl
  · rw [consecPairParts_of_pos ha]
    change (a ::ₘ {a + 1}).sum = 2 * a + 1
    rw [Multiset.sum_cons, Multiset.sum_singleton]
    omega

/-- Every element of `consecPairParts a` is positive. -/
theorem pos_of_mem_consecPairParts {a x : ℕ} (hx : x ∈ consecPairParts a) : 0 < x := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [consecPairParts_zero, Multiset.mem_singleton] at hx; omega
  · rw [consecPairParts_of_pos ha] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact ha
    · rw [Multiset.mem_singleton.mp hx']; omega

/-- A multiset `m` decomposes into pairs of consecutive non-negative integers `(a, a + 1)` (with
`0` omitted from `(0, 1)`). -/
def IsConsecPairedRest (m : Multiset ℕ) : Prop :=
  ∃ pairs : Multiset ℕ, m = pairs.bind consecPairParts

/-- Definitional unfolding of `IsConsecPairedRest`. -/
theorem isConsecPairedRest_def (m : Multiset ℕ) :
    IsConsecPairedRest m ↔ ∃ pairs : Multiset ℕ, m = pairs.bind consecPairParts := by rfl

@[simp, grind =] theorem isConsecPairedRest_iff {m : Multiset ℕ} :
    IsConsecPairedRest m ↔ ∃ pairs : Multiset ℕ, m = pairs.bind consecPairParts := by rfl

/-- Finite characterization of `IsConsecPairedRest m` via `Nat.Partition.odds m.sum`. -/
theorem isConsecPairedRest_iff_odds {m : Multiset ℕ} :
    IsConsecPairedRest m ↔
      ∃ q ∈ Nat.Partition.odds m.sum, m = q.parts.bind fun x ↦ consecPairParts (x / 2) := by
  constructor
  · rintro ⟨pairs, rfl⟩
    let q : (pairs.bind consecPairParts).sum.Partition :=
      { parts := pairs.map fun a ↦ 2 * a + 1
        parts_pos := fun hx ↦ by obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; omega
        parts_sum := by rw [Multiset.sum_bind]; simp only [sum_consecPairParts] }
    have hq_odd : q ∈ Nat.Partition.odds (pairs.bind consecPairParts).sum := by
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.not_even_iff_odd, q]
      intro x hx; obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨a, rfl⟩
    refine ⟨q, hq_odd, ?_⟩
    simp only [q, Multiset.bind_map]
    congr 1; funext a; rw [show (2 * a + 1) / 2 = a by omega]
  · rintro ⟨q, _, hq⟩
    exact ⟨q.parts.map (· / 2), by simpa [Multiset.bind_map] using hq⟩

/-- Constructive decidability of `IsConsecPairedRest`. -/
instance instDecidableIsConsecPairedRest (m : Multiset ℕ) : Decidable (IsConsecPairedRest m) :=
  decidable_of_iff
    (∃ q ∈ Nat.Partition.odds m.sum, m = q.parts.bind fun x ↦ consecPairParts (x / 2))
    isConsecPairedRest_iff_odds.symm

/-- The finite set $\mathcal{A}_\omega(n)$ of partitions of `n` (`n ≥ 1`) whose parts, except for
one instance of the largest part, form pairs of consecutive non-negative integers. -/
def aOmegaSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 0 < n ∧ IsConsecPairedRest (p.parts.erase p.largestPart)

/-- Definitional unfolding of `aOmegaSet`. -/
theorem aOmegaSet_def (n : ℕ) :
    aOmegaSet n =
      Finset.univ.filter fun p ↦ 0 < n ∧ IsConsecPairedRest (p.parts.erase p.largestPart) := by rfl

@[simp, grind =] theorem mem_aOmegaSet {n : ℕ} {p : n.Partition} :
    p ∈ aOmegaSet n ↔ 0 < n ∧ IsConsecPairedRest (p.parts.erase p.largestPart) := by
  simp [aOmegaSet_def]

/-- Decomposition characterization of `p ∈ aOmegaSet n`. -/
theorem mem_aOmegaSet_iff_exists_pairs {n : ℕ} {p : n.Partition} :
    p ∈ aOmegaSet n ↔
      0 < n ∧ ∃ pairs : Multiset ℕ, p.parts = p.largestPart ::ₘ pairs.bind consecPairParts := by
  rw [mem_aOmegaSet, isConsecPairedRest_iff]
  refine and_congr_right fun hn ↦ ⟨?_, ?_⟩
  · rintro ⟨pairs, hpairs⟩
    exact ⟨pairs, by rw [← Multiset.cons_erase (p.largestPart_mem_parts hn), hpairs]⟩
  · rintro ⟨pairs, hpairs⟩
    exact ⟨pairs, by rw [hpairs, Multiset.erase_cons_head]⟩

@[simp] theorem aOmegaSet_zero : aOmegaSet 0 = ∅ := by ext p; simp

/-- The finite set $\mathcal{B}_\omega(n)$ of partitions of `n` (`n ≥ 1`) in which every odd part
is strictly less than twice the smallest part. -/
def bOmegaSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 0 < n ∧ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart

/-- Definitional unfolding of `bOmegaSet`. -/
theorem bOmegaSet_def (n : ℕ) :
    bOmegaSet n =
      Finset.univ.filter fun p ↦ 0 < n ∧ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart := by rfl

@[simp, grind =] theorem mem_bOmegaSet {n : ℕ} {p : n.Partition} :
    p ∈ bOmegaSet n ↔ 0 < n ∧ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart := by
  simp [bOmegaSet_def]

@[simp] theorem bOmegaSet_zero : bOmegaSet 0 = ∅ := by ext p; simp

/-- The finite set $\mathcal{A}_{\omega,2}(n)$ of odd Ferrers diagrams of size `n` with
`1 ≤ F.firstRow`. -/
def aOmegaTwoSet (n : ℕ) : Finset (OddFerrersDiagram n) :=
  Finset.univ.filter fun F ↦ 1 ≤ F.firstRow

/-- Definitional unfolding of `aOmegaTwoSet`. -/
theorem aOmegaTwoSet_def (n : ℕ) :
    aOmegaTwoSet n = Finset.univ.filter fun F ↦ 1 ≤ F.firstRow := by rfl

@[simp, grind =] theorem mem_aOmegaTwoSet {n : ℕ} {F : OddFerrersDiagram n} :
    F ∈ aOmegaTwoSet n ↔ 1 ≤ F.firstRow := by simp [aOmegaTwoSet_def]

@[simp] theorem aOmegaTwoSet_zero : aOmegaTwoSet 0 = ∅ := by
  ext F; simp [Nat.eq_zero_of_le_zero F.firstRow_le]

/-- For `0 < n`, `aOmegaTwoSet n = Finset.univ`. -/
theorem aOmegaTwoSet_eq_univ {n : ℕ} (hn : 0 < n) : aOmegaTwoSet n = Finset.univ := by
  ext F; simp [F.one_le_firstRow_of_pos hn]

@[simp] theorem OddFerrersDiagram.one_le_firstRow_conjugate_iff {n : ℕ}
    {F : OddFerrersDiagram n} : 1 ≤ F.conjugate.firstRow ↔ 1 ≤ F.firstRow :=
  ⟨fun h ↦ by
    have hc := F.conjugate.one_le_firstRow_conjugate h
    rwa [F.conjugate_conjugate] at hc,
    fun h ↦ F.one_le_firstRow_conjugate h⟩

/-- Conjugation preserves membership in `aOmegaTwoSet n`. -/
theorem mem_aOmegaTwoSet_conjugate {n : ℕ} {F : OddFerrersDiagram n} :
    F.conjugate ∈ aOmegaTwoSet n ↔ F ∈ aOmegaTwoSet n := by simp

/-- Count $a_\omega(n) = |\mathcal{A}_\omega(n)|$. -/
def aOmegaCount (n : ℕ) : ℕ := (aOmegaSet n).card

/-- Definitional unfolding of `aOmegaCount`. -/
theorem aOmegaCount_def (n : ℕ) : aOmegaCount n = (aOmegaSet n).card := by rfl

/-- Count $b_\omega(n) = |\mathcal{B}_\omega(n)|$. -/
def bOmegaCount (n : ℕ) : ℕ := (bOmegaSet n).card

/-- Definitional unfolding of `bOmegaCount`. -/
theorem bOmegaCount_def (n : ℕ) : bOmegaCount n = (bOmegaSet n).card := by rfl

/-- Count $a_{\omega,2}(n) = |\mathcal{A}_{\omega,2}(n)|$. -/
def aOmegaTwoCount (n : ℕ) : ℕ := (aOmegaTwoSet n).card

/-- Definitional unfolding of `aOmegaTwoCount`. -/
theorem aOmegaTwoCount_def (n : ℕ) : aOmegaTwoCount n = (aOmegaTwoSet n).card := by rfl

/-- Bivariate count $a_\omega(m, n)$ of partitions in $\mathcal{A}_\omega(n)$ with `m` parts. -/
def aOmegaBivar (m n : ℕ) : ℕ := ((aOmegaSet n).filter fun p ↦ p.parts.card = m).card

/-- Definitional unfolding of `aOmegaBivar`. -/
theorem aOmegaBivar_def (m n : ℕ) :
    aOmegaBivar m n = ((aOmegaSet n).filter fun p ↦ p.parts.card = m).card := by rfl

/-- Bivariate count $b_\omega(m, n)$ of partitions in $\mathcal{B}_\omega(n)$ with `m` parts. -/
def bOmegaBivar (m n : ℕ) : ℕ := ((bOmegaSet n).filter fun p ↦ p.parts.card = m).card

/-- Definitional unfolding of `bOmegaBivar`. -/
theorem bOmegaBivar_def (m n : ℕ) :
    bOmegaBivar m n = ((bOmegaSet n).filter fun p ↦ p.parts.card = m).card := by rfl

/-- Bivariate count $a_{\omega,2}(m, n)$ of diagrams in $\mathcal{A}_{\omega,2}(n)$ with `m` rows.
-/
def aOmegaTwoBivar (m n : ℕ) : ℕ := ((aOmegaTwoSet n).filter fun F ↦ F.numRows = m).card

/-- Definitional unfolding of `aOmegaTwoBivar`. -/
theorem aOmegaTwoBivar_def (m n : ℕ) :
    aOmegaTwoBivar m n = ((aOmegaTwoSet n).filter fun F ↦ F.numRows = m).card := by rfl

/-- Bivariate count $\widetilde{a}_{\omega,2}(m, n)$ of diagrams in $\mathcal{A}_{\omega,2}(n)$
with `m` columns. -/
def aOmegaTwoColBivar (m n : ℕ) : ℕ := ((aOmegaTwoSet n).filter fun F ↦ F.numCols = m).card

/-- Definitional unfolding of `aOmegaTwoColBivar`. -/
theorem aOmegaTwoColBivar_def (m n : ℕ) :
    aOmegaTwoColBivar m n = ((aOmegaTwoSet n).filter fun F ↦ F.numCols = m).card := by rfl

/-! ### Combinatorial Partition Families for $\nu$ -/

/-- The finite set $\mathcal{A}_\nu(n)$ of partitions of `n` whose even parts are distinct and such
that whenever `a` occurs as a part, every positive even integer `< a` also occurs as a part. -/
def aNuSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    (∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1) ∧
      (∀ a ∈ p.parts, ∀ e < a, Even e → 0 < e → e ∈ p.parts)

/-- Definitional unfolding of `aNuSet`. -/
theorem aNuSet_def (n : ℕ) :
    aNuSet n = Finset.univ.filter fun p ↦
      (∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1) ∧
        (∀ a ∈ p.parts, ∀ e < a, Even e → 0 < e → e ∈ p.parts) := by rfl

@[simp, grind =] theorem mem_aNuSet {n : ℕ} {p : n.Partition} :
    p ∈ aNuSet n ↔
      (∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1) ∧
        (∀ a ∈ p.parts, ∀ e < a, Even e → 0 < e → e ∈ p.parts) := by simp [aNuSet_def]

/-- Count $a_\nu(n) = |\mathcal{A}_\nu(n)|$. -/
def aNuCount (n : ℕ) : ℕ := (aNuSet n).card

/-- Definitional unfolding of `aNuCount`. -/
theorem aNuCount_def (n : ℕ) : aNuCount n = (aNuSet n).card := by rfl

/-- Bivariate count $a_\nu(m, n)$ of partitions in $\mathcal{A}_\nu(n)$ with `m` parts. -/
def aNuBivar (m n : ℕ) : ℕ := ((aNuSet n).filter fun p ↦ p.parts.card = m).card

/-- Definitional unfolding of `aNuBivar`. -/
theorem aNuBivar_def (m n : ℕ) :
    aNuBivar m n = ((aNuSet n).filter fun p ↦ p.parts.card = m).card := by rfl

/-- The finite set $\mathcal{A}_{\nu,2}(n)$ of odd Ferrers diagrams `F = (k, λ)` of size `n`
(`k ≥ 0`) in which `λ` has distinct parts. -/
def aNuTwoSet (n : ℕ) : Finset (OddFerrersDiagram n) :=
  Finset.univ.filter fun F ↦ F.rest.parts.Nodup

/-- Definitional unfolding of `aNuTwoSet`. -/
theorem aNuTwoSet_def (n : ℕ) : aNuTwoSet n = Finset.univ.filter fun F ↦ F.rest.parts.Nodup :=
  by rfl

@[simp, grind =] theorem mem_aNuTwoSet {n : ℕ} {F : OddFerrersDiagram n} :
    F ∈ aNuTwoSet n ↔ F.rest.parts.Nodup := by simp [aNuTwoSet_def]

/-- Count $a_{\nu,2}(n) = |\mathcal{A}_{\nu,2}(n)|$. -/
def aNuTwoCount (n : ℕ) : ℕ := (aNuTwoSet n).card

/-- Definitional unfolding of `aNuTwoCount`. -/
theorem aNuTwoCount_def (n : ℕ) : aNuTwoCount n = (aNuTwoSet n).card := by rfl

/-- Bivariate count $a_{\nu,2}(m, n)$ of diagrams in $\mathcal{A}_{\nu,2}(n)$ with `m` rows. -/
def aNuTwoBivar (m n : ℕ) : ℕ := ((aNuTwoSet n).filter fun F ↦ F.numRows = m).card

/-- Definitional unfolding of `aNuTwoBivar`. -/
theorem aNuTwoBivar_def (m n : ℕ) :
    aNuTwoBivar m n = ((aNuTwoSet n).filter fun F ↦ F.numRows = m).card := by rfl

/-- A partition of `n` into distinct non-negative integers in which `0` is allowed as a part and
counted in the number of parts, modeled by its nonempty finite set of parts summing to `n`. -/
@[ext]
structure ZeroAllowedDistinctPartition (n : ℕ) where
  /-- Nonempty finite set of distinct non-negative integer parts. -/
  parts : Finset ℕ
  /-- Every zero-allowed distinct partition has at least one part. -/
  nonempty : parts.Nonempty
  /-- The parts sum to `n`. -/
  sum_eq : ∑ x ∈ parts, x = n
  deriving DecidableEq

/-- Every part of `p : ZeroAllowedDistinctPartition n` is at most `n`. -/
theorem ZeroAllowedDistinctPartition.le_of_mem {n : ℕ} (p : ZeroAllowedDistinctPartition n)
    {x : ℕ} (hx : x ∈ p.parts) : x ≤ n :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans_eq p.sum_eq

/-- Equivalence of `ZeroAllowedDistinctPartition n` with a finite subtype of `Finset ℕ`. -/
def ZeroAllowedDistinctPartition.subtypeEquiv (n : ℕ) :
    ZeroAllowedDistinctPartition n ≃
      {s : Finset ℕ // s ∈ (Finset.range (n + 1)).powerset.filter
        fun s ↦ s.Nonempty ∧ ∑ x ∈ s, x = n} where
  toFun p := ⟨p.parts, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (p.le_of_mem hx)),
      p.nonempty, p.sum_eq⟩⟩
  invFun s := ⟨s.1, (Finset.mem_filter.mp s.2).2.1, (Finset.mem_filter.mp s.2).2.2⟩
  left_inv p := by cases p; rfl
  right_inv s := by rcases s with ⟨_, _⟩; rfl

/-- Constructive `Fintype` instance on `ZeroAllowedDistinctPartition n`. -/
instance instFintypeZeroAllowedDistinctPartition (n : ℕ) :
    Fintype (ZeroAllowedDistinctPartition n) :=
  Fintype.ofEquiv _ (ZeroAllowedDistinctPartition.subtypeEquiv n).symm

/-- At `n = 0`, `{0}` is the unique zero-allowed distinct partition. -/
instance instUniqueZeroAllowedDistinctPartitionZero : Unique (ZeroAllowedDistinctPartition 0) where
  default := ⟨{0}, by simp, by simp⟩
  uniq p := by
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ Nat.eq_zero_of_le_zero (p.le_of_mem hx), ?_⟩
    rintro rfl
    obtain ⟨y, hy⟩ := p.nonempty
    exact (Nat.eq_zero_of_le_zero (p.le_of_mem hy)) ▸ hy

@[simp] theorem ZeroAllowedDistinctPartition.parts_zero (p : ZeroAllowedDistinctPartition 0) :
    p.parts = {0} := by
  rw [Subsingleton.elim p default]; rfl

/-- Smallest part (minimum element of `p.parts`) of `p : ZeroAllowedDistinctPartition n`. -/
def ZeroAllowedDistinctPartition.smallestPart {n : ℕ} (p : ZeroAllowedDistinctPartition n) : ℕ :=
  p.parts.min' p.nonempty

/-- Definitional unfolding of `ZeroAllowedDistinctPartition.smallestPart`. -/
theorem ZeroAllowedDistinctPartition.smallestPart_def {n : ℕ}
    (p : ZeroAllowedDistinctPartition n) : p.smallestPart = p.parts.min' p.nonempty := by rfl

/-- `p.smallestPart` belongs to `p.parts`. -/
theorem ZeroAllowedDistinctPartition.smallestPart_mem {n : ℕ}
    (p : ZeroAllowedDistinctPartition n) : p.smallestPart ∈ p.parts :=
  Finset.min'_mem p.parts p.nonempty

/-- `p.smallestPart` bounds below every member of `p.parts`. -/
theorem ZeroAllowedDistinctPartition.smallestPart_le_of_mem {n : ℕ}
    (p : ZeroAllowedDistinctPartition n) {x : ℕ} (hx : x ∈ p.parts) : p.smallestPart ≤ x :=
  Finset.min'_le p.parts x hx

@[simp] theorem ZeroAllowedDistinctPartition.smallestPart_eq_zero_iff {n : ℕ}
    {p : ZeroAllowedDistinctPartition n} : p.smallestPart = 0 ↔ 0 ∈ p.parts :=
  ⟨fun h ↦ h ▸ p.smallestPart_mem, fun h ↦ Nat.eq_zero_of_le_zero (p.smallestPart_le_of_mem h)⟩

/-- Number of parts (counting `0` when present) of `p : ZeroAllowedDistinctPartition n`. -/
def ZeroAllowedDistinctPartition.numParts {n : ℕ} (p : ZeroAllowedDistinctPartition n) : ℕ :=
  p.parts.card

/-- Definitional unfolding of `ZeroAllowedDistinctPartition.numParts`. -/
theorem ZeroAllowedDistinctPartition.numParts_def {n : ℕ} (p : ZeroAllowedDistinctPartition n) :
    p.numParts = p.parts.card := by rfl

/-- Every `ZeroAllowedDistinctPartition n` has `1 ≤ p.numParts`. -/
theorem ZeroAllowedDistinctPartition.one_le_numParts {n : ℕ}
    (p : ZeroAllowedDistinctPartition n) : 1 ≤ p.numParts :=
  Finset.card_pos.mpr p.nonempty

/-- The finite set $\mathcal{B}_\nu(n)$ of zero-allowed distinct partitions of `n` in which every
odd part is strictly less than twice the smallest part. -/
def bNuSet (n : ℕ) : Finset (ZeroAllowedDistinctPartition n) :=
  Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart

/-- Definitional unfolding of `bNuSet`. -/
theorem bNuSet_def (n : ℕ) :
    bNuSet n = Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart := by rfl

@[simp, grind =] theorem mem_bNuSet {n : ℕ} {p : ZeroAllowedDistinctPartition n} :
    p ∈ bNuSet n ↔ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart := by simp [bNuSet_def]

/-- Count $b_\nu(n) = |\mathcal{B}_\nu(n)|$. -/
def bNuCount (n : ℕ) : ℕ := (bNuSet n).card

/-- Definitional unfolding of `bNuCount`. -/
theorem bNuCount_def (n : ℕ) : bNuCount n = (bNuSet n).card := by rfl

/-- Bivariate count $b_\nu(m, n)$ of partitions in $\mathcal{B}_\nu(n)$ with `m` parts. -/
def bNuBivar (m n : ℕ) : ℕ := ((bNuSet n).filter fun p ↦ p.numParts = m).card

/-- Definitional unfolding of `bNuBivar`. -/
theorem bNuBivar_def (m n : ℕ) : bNuBivar m n = ((bNuSet n).filter fun p ↦ p.numParts = m).card :=
  by rfl

/-- Excess $c(n)$ of total parts in $\mathcal{A}_\nu(n)$ over total parts in
$\mathcal{B}_\nu(n)$. -/
def nuExcess (n : ℕ) : ℤ :=
  (∑ p ∈ aNuSet n, (p.parts.card : ℤ)) - (∑ p ∈ bNuSet n, (p.numParts : ℤ))

/-- Definitional unfolding of `nuExcess`. -/
theorem nuExcess_def (n : ℕ) :
    nuExcess n = (∑ p ∈ aNuSet n, (p.parts.card : ℤ)) - (∑ p ∈ bNuSet n, (p.numParts : ℤ)) := by rfl

/-! ### Combinatorial Partition Families for $\phi$ -/

/-- Self-conjugate partitions of `n` with `Even (durfeeExcess p)`. -/
def scEvenSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.IsSelfConjugate ∧ Even (durfeeExcess p)

/-- Definitional unfolding of `scEvenSet`. -/
theorem scEvenSet_def (n : ℕ) :
    scEvenSet n = Finset.univ.filter fun p ↦ p.IsSelfConjugate ∧ Even (durfeeExcess p) := by rfl

@[simp, grind =] theorem mem_scEvenSet {n : ℕ} {p : n.Partition} :
    p ∈ scEvenSet n ↔ p.IsSelfConjugate ∧ Even (durfeeExcess p) := by simp [scEvenSet_def]

/-- Self-conjugate partitions of `n` with `Odd (durfeeExcess p)`. -/
def scOddSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.IsSelfConjugate ∧ Odd (durfeeExcess p)

/-- Definitional unfolding of `scOddSet`. -/
theorem scOddSet_def (n : ℕ) :
    scOddSet n = Finset.univ.filter fun p ↦ p.IsSelfConjugate ∧ Odd (durfeeExcess p) := by rfl

@[simp, grind =] theorem mem_scOddSet {n : ℕ} {p : n.Partition} :
    p ∈ scOddSet n ↔ p.IsSelfConjugate ∧ Odd (durfeeExcess p) := by simp [scOddSet_def]

/-- Count $sc_e(n)$ of self-conjugate partitions of `n` with even Durfee excess. -/
def scEvenCount (n : ℕ) : ℕ := (scEvenSet n).card

/-- Definitional unfolding of `scEvenCount`. -/
theorem scEvenCount_def (n : ℕ) : scEvenCount n = (scEvenSet n).card := by rfl

/-- Count $sc_o(n)$ of self-conjugate partitions of `n` with odd Durfee excess. -/
def scOddCount (n : ℕ) : ℕ := (scOddSet n).card

/-- Definitional unfolding of `scOddCount`. -/
theorem scOddCount_def (n : ℕ) : scOddCount n = (scOddSet n).card := by rfl

/-- Partitions of `n` into distinct odd parts with `Even (m2Rank p)`. -/
def doEvenSet (n : ℕ) : Finset n.Partition :=
  (distinctOddPartitions n).filter fun p ↦ Even (m2Rank p)

/-- Definitional unfolding of `doEvenSet`. -/
theorem doEvenSet_def (n : ℕ) :
    doEvenSet n = (distinctOddPartitions n).filter fun p ↦ Even (m2Rank p) := by rfl

@[simp, grind =] theorem mem_doEvenSet {n : ℕ} {p : n.Partition} :
    p ∈ doEvenSet n ↔ p ∈ distinctOddPartitions n ∧ Even (m2Rank p) := by simp [doEvenSet_def]

/-- Partitions of `n` into distinct odd parts with `Odd (m2Rank p)`. -/
def doOddSet (n : ℕ) : Finset n.Partition :=
  (distinctOddPartitions n).filter fun p ↦ Odd (m2Rank p)

/-- Definitional unfolding of `doOddSet`. -/
theorem doOddSet_def (n : ℕ) :
    doOddSet n = (distinctOddPartitions n).filter fun p ↦ Odd (m2Rank p) := by rfl

@[simp, grind =] theorem mem_doOddSet {n : ℕ} {p : n.Partition} :
    p ∈ doOddSet n ↔ p ∈ distinctOddPartitions n ∧ Odd (m2Rank p) := by simp [doOddSet_def]

/-- Count $do_e(n)$ of partitions in $\mathcal{Q}_o(n)$ with even $M_2$-rank. -/
def doEvenCount (n : ℕ) : ℕ := (doEvenSet n).card

/-- Definitional unfolding of `doEvenCount`. -/
theorem doEvenCount_def (n : ℕ) : doEvenCount n = (doEvenSet n).card := by rfl

/-- Count $do_o(n)$ of partitions in $\mathcal{Q}_o(n)$ with odd $M_2$-rank. -/
def doOddCount (n : ℕ) : ℕ := (doOddSet n).card

/-- Definitional unfolding of `doOddCount`. -/
theorem doOddCount_def (n : ℕ) : doOddCount n = (doOddSet n).card := by rfl

/-- Signed bivariate coefficient $b_\phi(m, n)$ of $B_\phi(z; q)$: `1` at `(0, 0)`, and otherwise
the difference between odd-length and even-length partitions in $\mathcal{Q}_o(n)$ with largest
part `2 * m + 1`. -/
def bPhiBivar (m n : ℕ) : ℤ :=
  if m = 0 ∧ n = 0 then 1
  else
    (((distinctOddPartitions n).filter
        fun p ↦ p.largestPart = 2 * m + 1 ∧ Odd p.parts.card).card : ℤ) -
      (((distinctOddPartitions n).filter
        fun p ↦ p.largestPart = 2 * m + 1 ∧ Even p.parts.card).card : ℤ)

/-- Definitional unfolding of `bPhiBivar`. -/
theorem bPhiBivar_def (m n : ℕ) :
    bPhiBivar m n = if m = 0 ∧ n = 0 then 1 else
      (((distinctOddPartitions n).filter
          fun p ↦ p.largestPart = 2 * m + 1 ∧ Odd p.parts.card).card : ℤ) -
        (((distinctOddPartitions n).filter
          fun p ↦ p.largestPart = 2 * m + 1 ∧ Even p.parts.card).card : ℤ) := by rfl

@[simp] theorem bPhiBivar_zero_zero : bPhiBivar 0 0 = 1 := by rfl

/-- Positive-part distinct partitions of `n` with every even part `≤ 2 * p.smallestPart`. -/
def aPhiPosPartSet (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p ↦ ∀ a ∈ p.parts, Even a → a ≤ 2 * p.smallestPart

/-- Definitional unfolding of `aPhiPosPartSet`. -/
theorem aPhiPosPartSet_def (n : ℕ) :
    aPhiPosPartSet n =
      (Nat.Partition.distincts n).filter fun p ↦ ∀ a ∈ p.parts, Even a → a ≤ 2 * p.smallestPart :=
  by rfl

@[simp, grind =] theorem mem_aPhiPosPartSet {n : ℕ} {p : n.Partition} :
    p ∈ aPhiPosPartSet n ↔
      p ∈ Nat.Partition.distincts n ∧ ∀ a ∈ p.parts, Even a → a ≤ 2 * p.smallestPart := by
  simp [aPhiPosPartSet_def]

/-- Bivariate count of partitions in `aPhiPosPartSet n` with `m` positive parts. -/
def aPhiPosPartBivar (m n : ℕ) : ℕ := ((aPhiPosPartSet n).filter fun p ↦ p.parts.card = m).card

/-- Definitional unfolding of `aPhiPosPartBivar`. -/
theorem aPhiPosPartBivar_def (m n : ℕ) :
    aPhiPosPartBivar m n = ((aPhiPosPartSet n).filter fun p ↦ p.parts.card = m).card := by rfl

/-- Zero-allowed distinct partitions $\mathcal{A}_\phi(n)$ of `n` in which every even part is
`≤ 2 * p.smallestPart`, matching $A_\phi(z; q)$. -/
def aPhiSet (n : ℕ) : Finset (ZeroAllowedDistinctPartition n) :=
  Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, Even a → a ≤ 2 * p.smallestPart

/-- Definitional unfolding of `aPhiSet`. -/
theorem aPhiSet_def (n : ℕ) :
    aPhiSet n = Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, Even a → a ≤ 2 * p.smallestPart := by rfl

@[simp, grind =] theorem mem_aPhiSet {n : ℕ} {p : ZeroAllowedDistinctPartition n} :
    p ∈ aPhiSet n ↔ ∀ a ∈ p.parts, Even a → a ≤ 2 * p.smallestPart := by simp [aPhiSet_def]

/-- Bivariate count $a_\phi(m, n)$ of partitions in $\mathcal{A}_\phi(n)$ with `m` parts. -/
def aPhiBivar (m n : ℕ) : ℕ := ((aPhiSet n).filter fun p ↦ p.numParts = m).card

/-- Definitional unfolding of `aPhiBivar`. -/
theorem aPhiBivar_def (m n : ℕ) :
    aPhiBivar m n = ((aPhiSet n).filter fun p ↦ p.numParts = m).card := by rfl

/-- At `(m, n) = (1, 0)`, `aPhiBivar 1 0 = 1` (from `{0}`) while `aPhiPosPartBivar 1 0 = 0`. -/
theorem aPhiBivar_one_zero_and_posPart :
    aPhiBivar 1 0 = 1 ∧ aPhiPosPartBivar 1 0 = 0 := by
  refine ⟨?_, ?_⟩
  · have huniv : (aPhiSet 0).filter (fun p ↦ p.numParts = 1) = Finset.univ := by
      ext p
      simp [aPhiSet_def, ZeroAllowedDistinctPartition.numParts_def,
        ZeroAllowedDistinctPartition.smallestPart_def]
    rw [aPhiBivar_def, huniv, Finset.card_univ, Fintype.card_unique]
  · have hemp : (aPhiPosPartSet 0).filter (fun p ↦ p.parts.card = 1) = ∅ := by ext p; simp
    rw [aPhiPosPartBivar_def, hemp, Finset.card_empty]

end Papers.arxiv_2202_03329

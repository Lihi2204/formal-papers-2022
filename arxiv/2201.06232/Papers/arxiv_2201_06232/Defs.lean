module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Hammonds, Seoyoung Kim, Steven J.
   Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma, "$k$-Diophantine
   $m$-tuples in Finite Fields", arXiv:2201.06232v1, https://arxiv.org/abs/2201.06232. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RationalQuintuple
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $k$-Diophantine $m$-Tuples and Finite-Field Counting Foundations

This module formalizes under standard Lean axioms the core definitions, structural extension
characterizations, counting functions, ordered-to-unordered tuple identities, modified quadratic
character formulas, and benchmark witnesses for $k$-Diophantine $m$-tuples over the positive
integers, commutative rings, and finite fields.

We connect the classical integer and rational Diophantine $m$-tuple predicates
(`Finset.IsDiophantineSet`, `Finset.IsDiophantineTuple`, `Finset.IsRatDiophantineTuple`) and the
motivating examples of Diophantus, Fermat, and Euler to positive-integer $k$-Diophantine
$m$-tuples, establish the $k = 2$ equivalence with classical $D(1)$-$m$-tuples and the equivalence
between $\{1, \dots, k\}$ being a $k$-Diophantine $k$-tuple and Brocard's equation $k! + 1 = r^2$
(verified at $k \in \{4, 5, 7\}$), develop $k$-Diophantine sets and $m$-tuples over arbitrary
commutative rings together with single-element inductive extension lemmas, relate the unordered
tuple count $N_k$ over a finite ring to ordered tuples of distinct nonzero elements, and prove the
modified-quadratic-character counting identity over finite fields along with concrete positive and
negative witnesses in $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2201_06232.isRatDiophantineTuple_diophantus`,
  `Papers.arxiv_2201_06232.isDiophantineTuple_fermat`,
  `Papers.arxiv_2201_06232.isRatDiophantineTuple_euler`:
  classical Diophantus, Fermat, and Euler Diophantine tuples.
- `Papers.arxiv_2201_06232.IsNatKDiophantineSet`,
  `Papers.arxiv_2201_06232.IsNatKDiophantineTuple`,
  `Papers.arxiv_2201_06232.isNatKDiophantineSet_two_iff`,
  `Papers.arxiv_2201_06232.isNatKDiophantineTuple_two_iff`,
  `Papers.arxiv_2201_06232.isNatKDiophantineTuple_Icc_iff_brocard`:
  positive-integer $k$-Diophantine sets and $m$-tuples, $k = 2$ classical equivalence, and
  Brocard's factorial-square bridge with witnesses at $k = 4, 5, 7$.
- `Papers.arxiv_2201_06232.IsKDiophantineSet`,
  `Papers.arxiv_2201_06232.IsKDiophantineTuple`,
  `Papers.arxiv_2201_06232.isKDiophantineSet_insert_iff`,
  `Papers.arxiv_2201_06232.isKDiophantineTuple_insert_iff`:
  commutative-ring $k$-Diophantine sets and $m$-tuples, subset heredity, and inductive extension
  characterizations.
- `Papers.arxiv_2201_06232.diophantineTupleCount`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples`,
  `Papers.arxiv_2201_06232.distinctNonzeroTuples`,
  `Papers.arxiv_2201_06232.card_distinctNonzeroTuples`,
  `Papers.arxiv_2201_06232.factorial_mul_diophantineTupleCount`:
  finite-ring counting functions, ordered distinct nonzero $k$-tuples of cardinality
  $(|R| - 1)^{\underline{k}}$, and the $k!$-to-$1$ fiber identity.
- `Papers.arxiv_2201_06232.modifiedQuadChar`,
  `Papers.arxiv_2201_06232.one_add_modifiedQuadChar_eq`,
  `Papers.arxiv_2201_06232.two_mul_factorial_mul_diophantineTupleCount`,
  `Papers.arxiv_2201_06232.two_mul_factorial_mul_diophantineTupleCount_eq_add`:
  the modified quadratic character $(a / p)'$ and fundamental character-sum counting formulas.
- `Papers.arxiv_2201_06232.isKDiophantineTuple_one_three`,
  `Papers.arxiv_2201_06232.isKDiophantineTuple_two_three_four`,
  `Papers.arxiv_2201_06232.numKDiophantineKTuples_three_five`,
  `Papers.arxiv_2201_06232.isKDiophantineTuple_zmod23_first`,
  `Papers.arxiv_2201_06232.isKDiophantineTuple_zmod23_last`:
  concrete finite-field witnesses in $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 5$, $p = 5$, and $p = 23$).

## Source correspondence

- `Diophantine_m_tuples_in_finite_fields10.tex.tex`
  (`arXiv:2201.06232v1`):
  - Section 1, lines 125--135 (Definition 1.1 and motivating examples of Diophantus, Fermat, and
    Euler): `isRatDiophantineTuple_diophantus`, `isDiophantineTuple_fermat`,
    `isRatDiophantineTuple_euler`.
  - Section 1, lines 151--156 (Definition 1.2 and Brocard's problem $(4, 5), (5, 11), (7, 71)$):
    `IsNatKDiophantineSet`, `IsNatKDiophantineTuple`, `isNatKDiophantineSet_two_iff`,
    `isNatKDiophantineTuple_two_iff`, `isNatKDiophantineTuple_Icc_iff_brocard`,
    `isNatKDiophantineTuple_brocard_four`, `isNatKDiophantineTuple_brocard_five`,
    `isNatKDiophantineTuple_brocard_seven`.
  - Sections 1 & 3, lines 146--171 and 379--457 ($k$-Diophantine $m$-tuples in commutative rings
    and finite fields, single-element extensions, and base tuples $\{1, 3\}$ and $\{2, 3, 4\}$):
    `IsKDiophantineSet`, `IsKDiophantineTuple`, `isKDiophantineSet_insert_iff`,
    `isKDiophantineTuple_insert_iff`, `isKDiophantineTuple_one_three`,
    `isKDiophantineTuple_two_three_four`.
  - Section 1 (lines 176, 203) and Section 3 (lines 568--572, 618--620):
    `diophantineTupleCount`, `numKDiophantineKTuples`, `distinctNonzeroTuples`,
    `card_distinctNonzeroTuples`, `factorial_mul_diophantineTupleCount`, `modifiedQuadChar`,
    `one_add_modifiedQuadChar_eq`, `two_mul_factorial_mul_diophantineTupleCount`,
    `two_mul_factorial_mul_diophantineTupleCount_eq_add`.
  - Appendix B, lines 824--846 (Table 1 at $p = 5$) and lines 1012--1021 (Table 2 at $p = 23$):
    `isKDiophantineTuple_zmod5_one_two_four`, `isKDiophantineTuple_zmod5_two_three_four`,
    `not_isKDiophantineTuple_zmod5_one_two_three`, `numKDiophantineKTuples_three_five`,
    `isKDiophantineTuple_zmod23_first`, `isKDiophantineTuple_zmod23_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06232

/-! ### Classical integer and rational Diophantine $m$-tuple examples -/

/-- Diophantus's rational Diophantine quadruple $\{1/16, 33/16, 17/4, 105/16\}$. -/
theorem isRatDiophantineTuple_diophantus :
    PaperLib.Finset.IsRatDiophantineTuple ({1 / 16, 33 / 16, 17 / 4, 105 / 16} : Finset ℚ) 1 4 :=
  PaperLib.Finset.isRatDiophantineTuple_diophantus

/-- Fermat's classical integer Diophantine quadruple $\{1, 3, 8, 120\}$. -/
theorem isDiophantineTuple_fermat :
    PaperLib.Finset.IsDiophantineTuple ({1, 3, 8, 120} : Finset ℕ) 1 4 :=
  PaperLib.Finset.isDiophantineTuple_fermat

/-- Euler's classical rational Diophantine quintuple
$\{1, 3, 8, 120, 777480 / 8288641\}$ extending Fermat's quadruple ($2879^2 = 8288641$). -/
theorem isRatDiophantineTuple_euler :
    PaperLib.Finset.IsRatDiophantineTuple ({1, 3, 8, 120, 777480 / 8288641} : Finset ℚ) 1 5 := by
  have hsq : (8288641 : ℚ) = 2879 ^ 2 := by norm_num
  rw [hsq]
  exact PaperLib.Finset.isRatDiophantineTuple_fermat_euler

/-! ### Positive-integer $k$-Diophantine sets, $m$-tuples, and Brocard's problem -/

/-- A finite set $S \subseteq \mathbb{N}$ of positive integers is a $k$-Diophantine set if
$\prod_{a \in T} a + 1$ is a perfect square for every $k$-element subset $T \subseteq S$. -/
@[expose]
def IsNatKDiophantineSet (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧ ∀ T ∈ S.powersetCard k, IsSquare (∏ a ∈ T, a + 1)

/-- Defining formula for `IsNatKDiophantineSet`. -/
theorem isNatKDiophantineSet_def (k : ℕ) (S : Finset ℕ) :
    IsNatKDiophantineSet k S =
      ((∀ a ∈ S, 0 < a) ∧ ∀ T ∈ S.powersetCard k, IsSquare (∏ a ∈ T, a + 1)) :=
  rfl

/-- Unfolding characterization of `IsNatKDiophantineSet`. -/
@[simp, grind =]
theorem isNatKDiophantineSet_iff {k : ℕ} {S : Finset ℕ} :
    IsNatKDiophantineSet k S ↔
      (∀ a ∈ S, 0 < a) ∧ ∀ T ∈ S.powersetCard k, IsSquare (∏ a ∈ T, a + 1) :=
  Iff.rfl

/-- Every element of a positive-integer $k$-Diophantine set is strictly positive. -/
theorem IsNatKDiophantineSet.pos {k : ℕ} {S : Finset ℕ} (h : IsNatKDiophantineSet k S) {a : ℕ}
    (ha : a ∈ S) : 0 < a :=
  h.1 a ha

/-- Zero never belongs to a positive-integer $k$-Diophantine set. -/
theorem IsNatKDiophantineSet.zero_notMem {k : ℕ} {S : Finset ℕ} (h : IsNatKDiophantineSet k S) :
    0 ∉ S :=
  fun h0 ↦ Nat.lt_irrefl 0 (h.pos h0)

/-- Every $k$-element subset $T$ of a positive-integer $k$-Diophantine set has $\prod_{a \in T} a +
1$ a square in $\mathbb{N}$. -/
theorem IsNatKDiophantineSet.isSquare_prod_add_one {k : ℕ} {S T : Finset ℕ}
    (h : IsNatKDiophantineSet k S) (hT : T ∈ S.powersetCard k) :
    IsSquare (∏ a ∈ T, a + 1) :=
  h.2 T hT

/-- Downward closure of `IsNatKDiophantineSet` under subset inclusion. -/
theorem IsNatKDiophantineSet.mono {k : ℕ} {S S' : Finset ℕ} (hSS' : S ⊆ S')
    (h : IsNatKDiophantineSet k S') : IsNatKDiophantineSet k S :=
  ⟨fun a ha ↦ h.1 a (hSS' ha), fun T hT ↦ h.2 T (Finset.powersetCard_mono hSS' hT)⟩

/-- A finite set $S \subseteq \mathbb{N}$ of positive integers is a $k$-Diophantine $m$-tuple if it
is a $k$-Diophantine set of cardinality $m$. -/
@[expose]
def IsNatKDiophantineTuple (k m : ℕ) (S : Finset ℕ) : Prop :=
  IsNatKDiophantineSet k S ∧ S.card = m

/-- Defining formula for `IsNatKDiophantineTuple`. -/
theorem isNatKDiophantineTuple_def (k m : ℕ) (S : Finset ℕ) :
    IsNatKDiophantineTuple k m S = (IsNatKDiophantineSet k S ∧ S.card = m) :=
  rfl

/-- Unfolding characterization of `IsNatKDiophantineTuple`. -/
@[simp, grind =]
theorem isNatKDiophantineTuple_iff {k m : ℕ} {S : Finset ℕ} :
    IsNatKDiophantineTuple k m S ↔ IsNatKDiophantineSet k S ∧ S.card = m :=
  Iff.rfl

/-- Underlying `IsNatKDiophantineSet` of a positive-integer $k$-Diophantine $m$-tuple. -/
theorem IsNatKDiophantineTuple.isNatKDiophantineSet {k m : ℕ} {S : Finset ℕ}
    (h : IsNatKDiophantineTuple k m S) : IsNatKDiophantineSet k S :=
  h.1

/-- Cardinality equality `S.card = m` of a positive-integer $k$-Diophantine $m$-tuple. -/
theorem IsNatKDiophantineTuple.card_eq {k m : ℕ} {S : Finset ℕ}
    (h : IsNatKDiophantineTuple k m S) : S.card = m :=
  h.2

private lemma isSquare_nat_iff_intCast {n : ℕ} : IsSquare n ↔ IsSquare (n : ℤ) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨(r : ℤ), by rw [hr]; push_cast; rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  cases z with
  | ofNat r =>
    refine ⟨r, ?_⟩
    have hz' : (n : ℤ) = ((r : ℕ) : ℤ) * ((r : ℕ) : ℤ) := hz
    exact_mod_cast hz'
  | negSucc r =>
    refine ⟨r + 1, ?_⟩
    have hz' : (n : ℤ) = ((r + 1 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) := by
      rw [hz, Int.negSucc_eq]
      push_cast
      ring
    exact_mod_cast hz'

/-- Equivalence of `IsNatKDiophantineSet` with squareness of $(\prod_{a \in T} (a : \mathbb{Z})) +
1$ in $\mathbb{Z}$. -/
theorem isNatKDiophantineSet_iff_int {k : ℕ} {S : Finset ℕ} :
    IsNatKDiophantineSet k S ↔
      (∀ a ∈ S, 0 < a) ∧ ∀ T ∈ S.powersetCard k, IsSquare ((∏ a ∈ T, (a : ℤ)) + 1) := by
  rw [isNatKDiophantineSet_def]
  refine and_congr_right' (forall₂_congr fun T _ ↦ ?_)
  rw [isSquare_nat_iff_intCast]
  push_cast
  rfl

/-- At $k = 2$, positive-integer $2$-Diophantine sets coincide with classical $D(1)$-sets
`PaperLib.Finset.IsDiophantineSet S 1`. -/
theorem isNatKDiophantineSet_two_iff {S : Finset ℕ} :
    IsNatKDiophantineSet 2 S ↔ PaperLib.Finset.IsDiophantineSet S 1 := by
  rw [isNatKDiophantineSet_iff_int, PaperLib.Finset.isDiophantineSet_def]
  refine and_congr_right' ⟨fun h a ha b hb hab ↦ ?_, fun h T hT ↦ ?_⟩
  · have hmem : ({a, b} : Finset ℕ) ∈ S.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), Finset.card_pair hab⟩
    simpa [Finset.prod_pair hab] using h {a, b} hmem
  · obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.prod_pair hab]
    exact h (hTS (Finset.mem_insert_self a {b}))
      (hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab

/-- At $k = 2$, positive-integer $2$-Diophantine $m$-tuples coincide with classical
$D(1)$-$m$-tuples `PaperLib.Finset.IsDiophantineTuple S 1 m`. -/
theorem isNatKDiophantineTuple_two_iff {m : ℕ} {S : Finset ℕ} :
    IsNatKDiophantineTuple 2 m S ↔ PaperLib.Finset.IsDiophantineTuple S 1 m := by
  rw [isNatKDiophantineTuple_def, PaperLib.Finset.isDiophantineTuple_def,
    isNatKDiophantineSet_two_iff]

private lemma card_and_prod_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).card = k ∧ ∏ a ∈ Finset.Icc 1 k, a = k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hnotMem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.card_insert_of_notMem hnotMem, Finset.prod_insert hnotMem, ih.1, ih.2,
      Nat.factorial_succ]
    exact ⟨rfl, rfl⟩

/-- For $1 \le k$, $\{1, \dots, k\}$ is a positive-integer $k$-Diophantine $k$-tuple if and only if
$k$ gives a solution $k! + 1 = r^2$ to Brocard's problem. -/
theorem isNatKDiophantineTuple_Icc_iff_brocard {k : ℕ} (hk : 1 ≤ k) :
    IsNatKDiophantineTuple k k (Finset.Icc 1 k) ↔ ∃ r : ℕ, k.factorial + 1 = r ^ 2 := by
  obtain ⟨hcard, hprod⟩ := card_and_prod_Icc_one hk
  have hpow : (Finset.Icc 1 k).powersetCard k = {Finset.Icc 1 k} := by
    have hself := Finset.powersetCard_self (Finset.Icc 1 k)
    rwa [hcard] at hself
  have hpos : ∀ a ∈ Finset.Icc 1 k, 0 < a := fun a ha ↦
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp ha).1
  rw [isNatKDiophantineTuple_def, isNatKDiophantineSet_def, hpow, hcard]
  simp only [Finset.mem_singleton, forall_eq, hprod, and_true, isSquare_iff_exists_mul_self, sq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpos, h⟩⟩

/-- Brocard pair $(4, 5)$: $\{1, 2, 3, 4\}$ is a positive-integer $4$-Diophantine $4$-tuple
($4! + 1 = 25 = 5^2$). -/
theorem isNatKDiophantineTuple_brocard_four :
    IsNatKDiophantineTuple 4 4 (Finset.Icc 1 4) :=
  (isNatKDiophantineTuple_Icc_iff_brocard (by decide)).mpr ⟨5, by decide⟩

/-- Brocard pair $(5, 11)$: $\{1, 2, 3, 4, 5\}$ is a positive-integer $5$-Diophantine $5$-tuple
($5! + 1 = 121 = 11^2$). -/
theorem isNatKDiophantineTuple_brocard_five :
    IsNatKDiophantineTuple 5 5 (Finset.Icc 1 5) :=
  (isNatKDiophantineTuple_Icc_iff_brocard (by decide)).mpr ⟨11, by decide⟩

/-- Brocard pair $(7, 71)$: $\{1, 2, 3, 4, 5, 6, 7\}$ is a positive-integer $7$-Diophantine
$7$-tuple ($7! + 1 = 5041 = 71^2$). -/
theorem isNatKDiophantineTuple_brocard_seven :
    IsNatKDiophantineTuple 7 7 (Finset.Icc 1 7) :=
  (isNatKDiophantineTuple_Icc_iff_brocard (by decide)).mpr ⟨71, by decide⟩

/-! ### $k$-Diophantine sets and $m$-tuples over commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- A finite subset $S$ of a commutative ring $R$ is a $k$-Diophantine set if $0 \notin S$ and
$\prod_{a \in T} a + 1$ is a square in $R$ for every $k$-element subset $T \subseteq S$. -/
@[expose]
def IsKDiophantineSet (k : ℕ) (S : Finset R) : Prop :=
  0 ∉ S ∧ ∀ T ∈ S.powersetCard k, IsSquare (∏ a ∈ T, a + 1)

/-- Defining formula for `IsKDiophantineSet`. -/
theorem isKDiophantineSet_def (k : ℕ) (S : Finset R) :
    IsKDiophantineSet k S = (0 ∉ S ∧ ∀ T ∈ S.powersetCard k, IsSquare (∏ a ∈ T, a + 1)) :=
  rfl

/-- Unfolding characterization of `IsKDiophantineSet`. -/
@[simp, grind =]
theorem isKDiophantineSet_iff {k : ℕ} {S : Finset R} :
    IsKDiophantineSet k S ↔ 0 ∉ S ∧ ∀ T ∈ S.powersetCard k, IsSquare (∏ a ∈ T, a + 1) :=
  Iff.rfl

/-- Zero never belongs to a $k$-Diophantine set. -/
theorem IsKDiophantineSet.zero_notMem {k : ℕ} {S : Finset R} (h : IsKDiophantineSet k S) :
    0 ∉ S :=
  h.1

/-- Every element of a $k$-Diophantine set is nonzero. -/
theorem IsKDiophantineSet.ne_zero_of_mem {k : ℕ} {S : Finset R} (h : IsKDiophantineSet k S)
    {a : R} (ha : a ∈ S) : a ≠ 0 :=
  fun h0 ↦ h.1 (h0 ▸ ha)

/-- Every $k$-element subset $T \in S.\mathrm{powersetCard}\ k$ satisfies
`IsSquare (∏ a ∈ T, a + 1)`. -/
theorem IsKDiophantineSet.isSquare_prod_add_one {k : ℕ} {S T : Finset R}
    (h : IsKDiophantineSet k S) (hT : T ∈ S.powersetCard k) :
    IsSquare (∏ a ∈ T, a + 1) :=
  h.2 T hT

/-- Downward closure of `IsKDiophantineSet` under subset inclusion. -/
theorem IsKDiophantineSet.mono {k : ℕ} {S S' : Finset R} (hSS' : S ⊆ S')
    (h : IsKDiophantineSet k S') : IsKDiophantineSet k S :=
  ⟨fun h0 ↦ h.1 (hSS' h0), fun T hT ↦ h.2 T (Finset.powersetCard_mono hSS' hT)⟩

/-- Whenever $|S| < k$, $S$ is a $k$-Diophantine set if and only if $0 \notin S$. -/
theorem isKDiophantineSet_of_card_lt {k : ℕ} {S : Finset R} (hlt : S.card < k) :
    IsKDiophantineSet k S ↔ 0 ∉ S := by
  rw [isKDiophantineSet_def, Finset.powersetCard_eq_empty.mpr hlt]
  simp

/-- For $1 \le k$, the empty set is a $k$-Diophantine set. -/
theorem isKDiophantineSet_empty {k : ℕ} (hk : 1 ≤ k) :
    IsKDiophantineSet k (∅ : Finset R) := by
  rw [isKDiophantineSet_of_card_lt (by simp; omega)]
  exact Finset.notMem_empty 0

/-- For $2 \le k$, a singleton $\{a\}$ is a $k$-Diophantine set if and only if $a \ne 0$. -/
theorem isKDiophantineSet_singleton_of_two_le {k : ℕ} (hk : 2 ≤ k) {a : R} :
    IsKDiophantineSet k ({a} : Finset R) ↔ a ≠ 0 := by
  rw [isKDiophantineSet_of_card_lt (by simp; omega), Finset.mem_singleton, ne_comm]

/-- A singleton $\{a\}$ is a $1$-Diophantine set if and only if $a \ne 0$ and $a + 1$ is a
square. -/
theorem isKDiophantineSet_singleton_one {a : R} :
    IsKDiophantineSet 1 ({a} : Finset R) ↔ a ≠ 0 ∧ IsSquare (a + 1) := by
  have hpow : ({a} : Finset R).powersetCard 1 = {{a}} := Finset.powersetCard_self {a}
  rw [isKDiophantineSet_def, hpow]
  simp [ne_comm]

/-- A finite subset $S$ of a commutative ring $R$ is a $k$-Diophantine $m$-tuple if it is a
$k$-Diophantine set of cardinality $m$. -/
@[expose]
def IsKDiophantineTuple (k m : ℕ) (S : Finset R) : Prop :=
  IsKDiophantineSet k S ∧ S.card = m

/-- Defining formula for `IsKDiophantineTuple`. -/
theorem isKDiophantineTuple_def (k m : ℕ) (S : Finset R) :
    IsKDiophantineTuple k m S = (IsKDiophantineSet k S ∧ S.card = m) :=
  rfl

/-- Unfolding characterization of `IsKDiophantineTuple`. -/
@[simp, grind =]
theorem isKDiophantineTuple_iff {k m : ℕ} {S : Finset R} :
    IsKDiophantineTuple k m S ↔ IsKDiophantineSet k S ∧ S.card = m :=
  Iff.rfl

/-- Underlying `IsKDiophantineSet` of a $k$-Diophantine $m$-tuple. -/
theorem IsKDiophantineTuple.isKDiophantineSet {k m : ℕ} {S : Finset R}
    (h : IsKDiophantineTuple k m S) : IsKDiophantineSet k S :=
  h.1

/-- Cardinality equality `S.card = m` of a $k$-Diophantine $m$-tuple. -/
theorem IsKDiophantineTuple.card_eq {k m : ℕ} {S : Finset R}
    (h : IsKDiophantineTuple k m S) : S.card = m :=
  h.2

/-- Zero never belongs to a $k$-Diophantine $m$-tuple. -/
theorem IsKDiophantineTuple.zero_notMem {k m : ℕ} {S : Finset R}
    (h : IsKDiophantineTuple k m S) : 0 ∉ S :=
  h.1.zero_notMem

/-- Every element of a $k$-Diophantine $m$-tuple is nonzero. -/
theorem IsKDiophantineTuple.ne_zero_of_mem {k m : ℕ} {S : Finset R}
    (h : IsKDiophantineTuple k m S) {a : R} (ha : a ∈ S) : a ≠ 0 :=
  h.1.ne_zero_of_mem ha

/-- Characterization of $k$-Diophantine $k$-tuples: $S$ is a $k$-Diophantine $k$-tuple if and only
if $0 \notin S$, $|S| = k$, and $\prod_{a \in S} a + 1$ is a square. -/
theorem isKDiophantineTuple_self_iff {k : ℕ} {S : Finset R} :
    IsKDiophantineTuple k k S ↔ 0 ∉ S ∧ S.card = k ∧ IsSquare (∏ a ∈ S, a + 1) := by
  rw [isKDiophantineTuple_def, isKDiophantineSet_def]
  refine ⟨fun ⟨⟨h0, hpow⟩, hcard⟩ ↦ ⟨h0, hcard, ?_⟩, fun ⟨h0, hcard, hsq⟩ ↦ ⟨⟨h0, ?_⟩, hcard⟩⟩
  · exact hpow S (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, hcard⟩)
  · have hpow : S.powersetCard k = {S} := hcard ▸ Finset.powersetCard_self S
    rw [hpow]
    simpa using hsq

/-- Single-element inductive extension characterization for `IsKDiophantineSet` ($1 \le k$):
for $x \notin S$, $S \cup \{x\}$ is $k$-Diophantine if and only if $S$ is $k$-Diophantine,
$x \ne 0$, and $(\prod_{a \in I} a) x + 1$ is a square for every $(k - 1)$-element subset
$I \subseteq S$. -/
theorem isKDiophantineSet_insert_iff [DecidableEq R] {k : ℕ} (hk : 1 ≤ k) {S : Finset R} {x : R}
    (hxS : x ∉ S) :
    IsKDiophantineSet k (insert x S) ↔
      IsKDiophantineSet k S ∧ x ≠ 0 ∧
        ∀ I ∈ S.powersetCard (k - 1), IsSquare ((∏ a ∈ I, a) * x + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, isKDiophantineSet_def, isKDiophantineSet_def,
    Finset.powersetCard_succ_insert hxS n, Finset.mem_insert, not_or]
  have hprod : ∀ I ∈ S.powersetCard n, ∏ a ∈ insert x I, a = (∏ a ∈ I, a) * x := by
    intro I hI
    have hxI : x ∉ I := fun hxI ↦ hxS ((Finset.mem_powersetCard.mp hI).1 hxI)
    rw [Finset.prod_insert hxI, mul_comm]
  constructor
  · rintro ⟨⟨h0x, h0S⟩, hT⟩
    refine ⟨⟨h0S, fun T hTS ↦ hT T (Finset.mem_union_left _ hTS)⟩, Ne.symm h0x, fun I hI ↦ ?_⟩
    rw [← hprod I hI]
    exact hT (insert x I) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hI))
  · rintro ⟨⟨h0S, hTS⟩, hx0, hI⟩
    refine ⟨⟨hx0.symm, h0S⟩, fun T hT ↦ ?_⟩
    rcases Finset.mem_union.mp hT with hT | hT
    · exact hTS T hT
    · rcases Finset.mem_image.mp hT with ⟨I, hImem, rfl⟩
      rw [hprod I hImem]
      exact hI I hImem

/-- Single-element inductive extension characterization for `IsKDiophantineTuple` ($1 \le k$):
for $x \notin S$, $S \cup \{x\}$ is a $k$-Diophantine $(m + 1)$-tuple if and only if $S$ is a
$k$-Diophantine $m$-tuple, $x \ne 0$, and $(\prod_{a \in I} a) x + 1$ is a square for every
$(k - 1)$-element subset $I \subseteq S$. -/
theorem isKDiophantineTuple_insert_iff [DecidableEq R] {k m : ℕ} (hk : 1 ≤ k) {S : Finset R}
    {x : R} (hxS : x ∉ S) :
    IsKDiophantineTuple k (m + 1) (insert x S) ↔
      IsKDiophantineTuple k m S ∧ x ≠ 0 ∧
        ∀ I ∈ S.powersetCard (k - 1), IsSquare ((∏ a ∈ I, a) * x + 1) := by
  rw [isKDiophantineTuple_def, isKDiophantineTuple_def, isKDiophantineSet_insert_iff hk hxS,
    Finset.card_insert_of_notMem hxS, Nat.add_right_cancel_iff]
  tauto

/-- Extending a $k$-element nonzero set $S$ by a fresh nonzero element $x \notin S$ satisfying
`IsSquare ((∏ a ∈ S, a) * x + 1)` yields a $(k + 1)$-Diophantine $(k + 1)$-tuple. -/
theorem isKDiophantineTuple_succ_insert_of_card_eq [DecidableEq R] {k : ℕ} {S : Finset R} {x : R}
    (h0S : 0 ∉ S) (hcard : S.card = k) (hxS : x ∉ S) (hx0 : x ≠ 0)
    (hsq : IsSquare ((∏ a ∈ S, a) * x + 1)) :
    IsKDiophantineTuple (k + 1) (k + 1) (insert x S) := by
  rw [isKDiophantineTuple_self_iff, Finset.mem_insert, not_or, Finset.card_insert_of_notMem hxS,
    Finset.prod_insert hxS, mul_comm x]
  exact ⟨⟨hx0.symm, h0S⟩, congrArg (· + 1) hcard, hsq⟩

end CommRing

/-! ### Finite-ring counting functions, ordered distinct nonzero tuples, and character sums -/

/-- Number of $k$-Diophantine $m$-tuples in a finite commutative ring $R$. -/
noncomputable def diophantineTupleCount (R : Type*) [CommRing R] [Fintype R] (k m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset R ↦ IsKDiophantineTuple k m S).card

/-- Defining filter-cardinality formula for `diophantineTupleCount`. -/
theorem diophantineTupleCount_def (R : Type*) [CommRing R] [Fintype R] (k m : ℕ)
    [DecidablePred fun S : Finset R ↦ IsKDiophantineTuple k m S] :
    diophantineTupleCount R k m =
      (Finset.univ.filter fun S : Finset R ↦ IsKDiophantineTuple k m S).card := by
  rw [diophantineTupleCount]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Number $N_k(p)$ of $k$-Diophantine $k$-tuples in $\mathbb{Z}/p\mathbb{Z}$ (returning $0$ at the
degenerate modulus $p = 0$ where $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$ is infinite). -/
noncomputable def numKDiophantineKTuples (k p : ℕ) : ℕ :=
  if hp : p = 0 then 0 else
    let _ : NeZero p := ⟨hp⟩
    diophantineTupleCount (ZMod p) k k

/-- Defining formula for `numKDiophantineKTuples` for any nonzero modulus $p$. -/
@[simp]
theorem numKDiophantineKTuples_def (k p : ℕ) [NeZero p] :
    numKDiophantineKTuples k p = diophantineTupleCount (ZMod p) k k := by
  have hp : p ≠ 0 := NeZero.ne p
  simp [numKDiophantineKTuples, hp]

/-- Finite set of ordered $k$-tuples of pairwise distinct nonzero elements of $R$. -/
noncomputable def distinctNonzeroTuples (R : Type*) [Zero R] [Fintype R] (k : ℕ) :
    Finset (Fin k → R) := by
  classical
  exact Finset.univ.filter fun a : Fin k → R ↦ (∀ i, a i ≠ 0) ∧ Function.Injective a

/-- Defining filter formula for `distinctNonzeroTuples`. -/
theorem distinctNonzeroTuples_def (R : Type*) [Zero R] [Fintype R] (k : ℕ)
    [DecidablePred fun a : Fin k → R ↦ (∀ i, a i ≠ 0) ∧ Function.Injective a] :
    distinctNonzeroTuples R k =
      Finset.univ.filter fun a : Fin k → R ↦ (∀ i, a i ≠ 0) ∧ Function.Injective a := by
  rw [distinctNonzeroTuples]
  exact Finset.filter_congr_decidable _ _ _

/-- Membership characterization for `distinctNonzeroTuples`. -/
@[simp, grind =]
theorem mem_distinctNonzeroTuples {R : Type*} [Zero R] [Fintype R] {k : ℕ} {a : Fin k → R} :
    a ∈ distinctNonzeroTuples R k ↔ (∀ i, a i ≠ 0) ∧ Function.Injective a := by
  classical
  simp [distinctNonzeroTuples]

private lemma injective_snoc_iff {α : Type*} {k : ℕ} {b : Fin k → α} {x : α} :
    Function.Injective (Fin.snoc b x) ↔ Function.Injective b ∧ ∀ i, b i ≠ x := by
  constructor
  · intro hinj
    refine ⟨fun i j hij ↦ Fin.castSucc_inj.mp ?_, fun i hbx ↦ Fin.castSucc_ne_last i ?_⟩
    · apply hinj
      simpa [Fin.snoc_castSucc] using hij
    · apply hinj
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hbx
  · rintro ⟨hbinj, hbx⟩ u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at huv
        exact (hbx j huv.symm).elim
    | cast i =>
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at huv
        exact (hbx i huv).elim
      | cast j =>
        simp only [Fin.snoc_castSucc] at huv
        exact congrArg Fin.castSucc (hbinj huv)

/-- Exact cardinality of `distinctNonzeroTuples R k`: there are $(|R| - 1)^{\underline{k}}$ ordered
$k$-tuples of pairwise distinct nonzero elements in $R$. -/
theorem card_distinctNonzeroTuples (R : Type*) [Zero R] [Fintype R] (k : ℕ) :
    (distinctNonzeroTuples R k).card = (Fintype.card R - 1).descFactorial k := by
  classical
  induction k with
  | zero =>
    have huniv : distinctNonzeroTuples R 0 = Finset.univ := by
      ext a
      simp only [mem_distinctNonzeroTuples, Finset.mem_univ, iff_true]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [huniv, Nat.descFactorial_zero, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_zero]
  | succ k ih =>
    let F : (Fin k → R) → Finset R := fun b ↦ (Finset.univ.erase 0) \ Finset.univ.image b
    have hbij : (distinctNonzeroTuples R (k + 1)).card =
        ((distinctNonzeroTuples R k).sigma F).card := by
      refine Finset.card_bij (fun a _ ↦ ⟨Fin.init a, a (Fin.last k)⟩) ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha0, hainj⟩ := mem_distinctNonzeroTuples.mp ha
        have hsnoc : Fin.snoc (Fin.init a) (a (Fin.last k)) = a := Fin.snoc_init_self a
        rw [← hsnoc] at hainj
        obtain ⟨hinit_inj, hne_last⟩ := injective_snoc_iff.mp hainj
        rw [Finset.mem_sigma, mem_distinctNonzeroTuples]
        refine ⟨⟨fun i ↦ ha0 i.castSucc, hinit_inj⟩, ?_⟩
        simp only [F, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_image, true_and, not_exists]
        exact ⟨ha0 (Fin.last k), fun i hi ↦ hne_last i hi⟩
      · intro a₁ _ a₂ _ hEq
        have h1 : Fin.init a₁ = Fin.init a₂ := congrArg Sigma.fst hEq
        have h2 : a₁ (Fin.last k) = a₂ (Fin.last k) := eq_of_heq (Sigma.ext_iff.mp hEq).2
        rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, h1, h2]
      · rintro ⟨b, x⟩ hbx
        rw [Finset.mem_sigma, mem_distinctNonzeroTuples] at hbx
        obtain ⟨⟨hb0, hbinj⟩, hxF⟩ := hbx
        simp only [F, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_image, true_and, not_exists] at hxF
        refine ⟨Fin.snoc b x, mem_distinctNonzeroTuples.mpr ⟨?_, ?_⟩, ?_⟩
        · intro j
          induction j using Fin.lastCases with
          | last => simpa using hxF.1
          | cast i => simpa using hb0 i
        · exact injective_snoc_iff.mpr ⟨hbinj, hxF.2⟩
        · simp [Fin.init_snoc, Fin.snoc_last]
    have hfiber : ∀ b ∈ distinctNonzeroTuples R k, (F b).card = Fintype.card R - 1 - k := by
      intro b hb
      obtain ⟨hb0, hbinj⟩ := mem_distinctNonzeroTuples.mp hb
      have hsub : Finset.univ.image b ⊆ Finset.univ.erase (0 : R) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hb0 i, Finset.mem_univ _⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Finset.card_image_of_injective _ hbinj, Finset.card_fin]
    rw [hbij, Finset.card_sigma, Finset.sum_const_nat hfiber, ih, Nat.descFactorial_succ,
      Nat.mul_comm]

private lemma card_tuples_with_image_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {S : Finset α} (hcard : S.card = k) :
    (Finset.univ.filter fun a : Fin k → α ↦ Finset.univ.image a = S).card = k.factorial := by
  have hS_card : Fintype.card S = k := by rw [Fintype.card_coe, hcard]
  have hequiv_card : Fintype.card (Fin k ≃ S) = k.factorial := by
    obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq (Fintype.card_fin k |>.trans hS_card.symm)
    simpa [Fintype.card_fin] using Fintype.card_equiv e₀
  rw [← hequiv_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (e : Fin k ≃ S) _ i ↦ (e i : α)) ?_ ?_ ?_
  · intro e _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  · intro e₁ _ e₂ _ hEq
    ext i
    exact congrFun hEq i
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    let f : Fin k → S := fun i ↦ ⟨a i, ha ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_image.mp (ha.symm ▸ hx) with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨hsurj, (Fintype.card_fin k).trans hS_card.symm⟩
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩

/-- Ordered-to-unordered fiber identity: multiplying the number of $k$-Diophantine $k$-tuples in a
finite commutative ring $R$ by $k!$ counts the ordered tuples $a \in \mathrm{distinctNonzeroTuples}\
R\ k$ whose product plus $1$ is a square. -/
theorem factorial_mul_diophantineTupleCount (R : Type*) [CommRing R] [Fintype R] (k : ℕ)
    [DecidablePred fun a : Fin k → R ↦ IsSquare (∏ i, a i + 1)] :
    k.factorial * diophantineTupleCount R k k =
      ((distinctNonzeroTuples R k).filter fun a ↦ IsSquare (∏ i, a i + 1)).card := by
  classical
  have hfilter_eq :
      @Finset.filter (Fin k → R) (fun a ↦ IsSquare (∏ i, a i + 1)) ‹_›
        (distinctNonzeroTuples R k) =
      (distinctNonzeroTuples R k).filter fun a ↦ IsSquare (∏ i, a i + 1) :=
    Finset.filter_congr_decidable _ _ _
  rw [hfilter_eq, diophantineTupleCount_def]
  set Tset := Finset.univ.filter fun S : Finset R ↦ IsKDiophantineTuple k k S
  set Aset := (distinctNonzeroTuples R k).filter fun a ↦ IsSquare (∏ i, a i + 1)
  have hmaps : (Aset : Set (Fin k → R)).MapsTo (fun a ↦ Finset.univ.image a) Tset := by
    intro a ha
    simp only [Aset, Finset.mem_coe, Finset.mem_filter, mem_distinctNonzeroTuples] at ha
    obtain ⟨⟨ha0, hainj⟩, hsq⟩ := ha
    simp only [Tset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      isKDiophantineTuple_self_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ ha0 i hi
    · rw [Finset.card_image_of_injective _ hainj, Finset.card_fin]
    · rwa [Finset.prod_image (fun i _ j _ hij ↦ hainj hij)]
  have hfib : ∀ S ∈ Tset,
      (Aset.filter fun a ↦ Finset.univ.image a = S).card = k.factorial := by
    intro S hS
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and,
      isKDiophantineTuple_self_iff] at hS
    obtain ⟨h0S, hcard, hsq⟩ := hS
    have hsame : (Aset.filter fun a ↦ Finset.univ.image a = S) =
        Finset.univ.filter fun a : Fin k → R ↦ Finset.univ.image a = S := by
      ext a
      simp only [Aset, Finset.mem_filter, mem_distinctNonzeroTuples, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun himg ↦ ?_⟩
      have hainj : Function.Injective a := by
        let f : Fin k → S := fun i ↦ ⟨a i, himg ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
        have hsurj : Function.Surjective f := by
          rintro ⟨x, hx⟩
          rcases Finset.mem_image.mp (himg.symm ▸ hx) with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
        have hbij : Function.Bijective f :=
          (Fintype.bijective_iff_surjective_and_card f).mpr
            ⟨hsurj, (Fintype.card_fin k).trans (by rw [Fintype.card_coe, hcard])⟩
        exact fun i j hij ↦ hbij.1 (Subtype.ext hij)
      refine ⟨⟨⟨?_, hainj⟩, ?_⟩, himg⟩
      · exact fun i hi0 ↦ h0S (himg ▸ hi0 ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
      · rwa [← himg, Finset.prod_image (fun i _ j _ hij ↦ hainj hij)] at hsq
    rw [hsame, card_tuples_with_image_eq hcard]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_const_nat hfib, Nat.mul_comm]

/-! ### Modified quadratic character and fundamental character-sum counting formulas -/

/-- Modified quadratic character $(a / p)'$ of a finite field $F$, taking value $1$ at $0$ and
`quadraticChar F a` at $a \ne 0$. -/
noncomputable def modifiedQuadChar (F : Type*) [Field F] [Fintype F] (a : F) : ℤ := by
  classical
  exact if a = 0 then 1 else quadraticChar F a

/-- Defining formula for `modifiedQuadChar` under any `DecidableEq F` instance. -/
theorem modifiedQuadChar_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    modifiedQuadChar F a = if a = 0 then 1 else quadraticChar F a := by
  by_cases ha : a = 0
  · subst ha
    simp [modifiedQuadChar]
  · simp only [modifiedQuadChar, ha, ite_false]
    by_cases hsq : IsSquare a
    · rw [(@quadraticChar_one_iff_isSquare F _ _ (Classical.decEq F) a ha).mpr hsq,
        (quadraticChar_one_iff_isSquare ha).mpr hsq]
    · rw [@quadraticChar_neg_one_iff_not_isSquare F _ _ (Classical.decEq F) a |>.mpr hsq,
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

/-- At $0$, the modified quadratic character takes value $1$. -/
@[simp]
theorem modifiedQuadChar_zero (F : Type*) [Field F] [Fintype F] :
    modifiedQuadChar F 0 = 1 := by
  simp [modifiedQuadChar]

/-- On nonzero elements, `modifiedQuadChar F a` agrees with `quadraticChar F a`. -/
theorem modifiedQuadChar_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a : F}
    (ha : a ≠ 0) : modifiedQuadChar F a = quadraticChar F a := by
  rw [modifiedQuadChar_def, ite_eq_right_iff]
  exact fun h ↦ (ha h).elim

/-- Decomposition `modifiedQuadChar F a = quadraticChar F a + (if a = 0 then 1 else 0)`. -/
theorem modifiedQuadChar_eq_quadraticChar_add {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) : modifiedQuadChar F a = quadraticChar F a + if a = 0 then 1 else 0 := by
  rw [modifiedQuadChar_def]
  split_ifs with ha
  · subst ha
    simp
  · simp

/-- Indicator identity for $1 + (a / p)'$ in odd characteristic: when $\mathrm{ringChar}\ F \ne 2$,
$1 + \mathrm{modifiedQuadChar}\ F\ a$ equals $2$ if $a$ is a square in $F$ and $0$ otherwise. -/
theorem one_add_modifiedQuadChar_eq {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    (a : F) [Decidable (IsSquare a)] :
    1 + modifiedQuadChar F a = if IsSquare a then 2 else 0 := by
  classical
  rw [modifiedQuadChar_def]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim, quadraticChar_eq_pow_of_char_ne_two hchar ha]
    simp_rw [FiniteField.isSquare_iff hchar ha]
    split_ifs <;> norm_num

/-- Fundamental character-sum counting formula over a finite field $F$ of characteristic
$\ne 2$: $2 \cdot k! \cdot N_k(F) = \sum_{a} (1 + (\prod_i a_i + 1 / F)')$ summed over ordered
$k$-tuples of distinct nonzero elements of $F$. -/
theorem two_mul_factorial_mul_diophantineTupleCount {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (k : ℕ) :
    (2 * k.factorial * diophantineTupleCount F k k : ℤ) =
      ∑ a ∈ distinctNonzeroTuples F k, (1 + modifiedQuadChar F (∏ i, a i + 1)) := by
  classical
  have hsum : (∑ a ∈ distinctNonzeroTuples F k, (1 + modifiedQuadChar F (∏ i, a i + 1))) =
      ∑ a ∈ distinctNonzeroTuples F k, if IsSquare (∏ i, a i + 1) then (2 : ℤ) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ one_add_modifiedQuadChar_eq hchar (∏ i, a i + 1)
  rw [hsum, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcnt := factorial_mul_diophantineTupleCount F k
  calc (2 * k.factorial * diophantineTupleCount F k k : ℤ)
    _ = ((k.factorial * diophantineTupleCount F k k : ℕ) : ℤ) * 2 := by push_cast; ring
    _ = (((distinctNonzeroTuples F k).filter fun a ↦ IsSquare (∏ i, a i + 1)).card : ℤ) * 2 := by
        rw [hcnt]

/-- Decomposition of the sum of `modifiedQuadChar` into the `quadraticChar` sum and the count of
distinct nonzero $k$-tuples satisfying $\prod_i a_i + 1 = 0$. -/
theorem sum_modifiedQuadChar_eq_add (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (∑ a ∈ distinctNonzeroTuples F k, modifiedQuadChar F (∏ i, a i + 1)) =
      (∑ a ∈ distinctNonzeroTuples F k, quadraticChar F (∏ i, a i + 1)) +
        (((distinctNonzeroTuples F k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ) := by
  simp_rw [modifiedQuadChar_eq_quadraticChar_add, Finset.sum_add_distrib, Finset.sum_boole]

/-- Expanded character-sum counting formula over a finite field $F$ of characteristic $\ne 2$,
splitting into the main term $|{\mathrm{distinctNonzeroTuples}\ F\ k}|$, the `quadraticChar` sum,
and the zero-locus count
$\#\{a \in \mathrm{distinctNonzeroTuples}\ F\ k \mid \prod_i a_i + 1 = 0\}$. -/
theorem two_mul_factorial_mul_diophantineTupleCount_eq_add {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) (k : ℕ) :
    (2 * k.factorial * diophantineTupleCount F k k : ℤ) =
      ((distinctNonzeroTuples F k).card : ℤ) +
        (∑ a ∈ distinctNonzeroTuples F k, quadraticChar F (∏ i, a i + 1)) +
        (((distinctNonzeroTuples F k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ) := by
  rw [two_mul_factorial_mul_diophantineTupleCount hchar, Finset.sum_add_distrib,
    sum_modifiedQuadChar_eq_add]
  simp [add_assoc]

/-- Specialization of `two_mul_factorial_mul_diophantineTupleCount` to $N_k(p)$ over
$\mathbb{Z}/p\mathbb{Z}$ for any odd prime $p \ne 2$. -/
theorem two_mul_factorial_mul_numKDiophantineKTuples (k p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 * k.factorial * numKDiophantineKTuples k p : ℤ) =
      ∑ a ∈ distinctNonzeroTuples (ZMod p) k,
        (1 + modifiedQuadChar (ZMod p) (∏ i, a i + 1)) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [numKDiophantineKTuples_def]
  exact two_mul_factorial_mul_diophantineTupleCount hchar k

/-- Specialization of `two_mul_factorial_mul_diophantineTupleCount_eq_add` to $N_k(p)$ over
$\mathbb{Z}/p\mathbb{Z}$ for any odd prime $p \ne 2$, with explicit main term
$(p - 1)^{\underline{k}}$. -/
theorem two_mul_factorial_mul_numKDiophantineKTuples_eq_add (k p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) :
    (2 * k.factorial * numKDiophantineKTuples k p : ℤ) =
      ((p - 1).descFactorial k : ℤ) +
        (∑ a ∈ distinctNonzeroTuples (ZMod p) k, quadraticChar (ZMod p) (∏ i, a i + 1)) +
        (((distinctNonzeroTuples (ZMod p) k).filter fun a ↦ ∏ i, a i + 1 = 0).card : ℤ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [numKDiophantineKTuples_def, two_mul_factorial_mul_diophantineTupleCount_eq_add hchar,
    card_distinctNonzeroTuples, ZMod.card]

/-! ### Concrete finite-field positive and negative witnesses -/

private lemma zmod_natCast_ne_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab hval

/-- For every integer $p \ge 5$, $\{1, 3\}$ is a $2$-Diophantine $2$-tuple in
$\mathbb{Z}/p\mathbb{Z}$ ($1 \cdot 3 + 1 = 2^2$). -/
theorem isKDiophantineTuple_one_three {p : ℕ} (hp : 5 ≤ p) :
    IsKDiophantineTuple 2 2 ({1, 3} : Finset (ZMod p)) := by
  have h01 : (0 : ZMod p) ≠ 1 := by
    simpa using zmod_natCast_ne_of_lt (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne_of_lt (a := 0) (b := 3) (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne_of_lt (a := 1) (b := 3) (by omega) (by omega) (by decide)
  rw [isKDiophantineTuple_self_iff, Finset.card_pair h13, Finset.prod_pair h13]
  refine ⟨?_, rfl, ⟨2, by ring⟩⟩
  simp [h01, h03]

/-- For every integer $p \ge 5$, $\{2, 3, 4\}$ is a $3$-Diophantine $3$-tuple in
$\mathbb{Z}/p\mathbb{Z}$ ($2 \cdot 3 \cdot 4 + 1 = 5^2$). -/
theorem isKDiophantineTuple_two_three_four {p : ℕ} (hp : 5 ≤ p) :
    IsKDiophantineTuple 3 3 ({2, 3, 4} : Finset (ZMod p)) := by
  have h02 : (0 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne_of_lt (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne_of_lt (a := 0) (b := 3) (by omega) (by omega) (by decide)
  have h04 : (0 : ZMod p) ≠ 4 := by
    simpa using zmod_natCast_ne_of_lt (a := 0) (b := 4) (by omega) (by omega) (by decide)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne_of_lt (a := 2) (b := 3) (by omega) (by omega) (by decide)
  have h24 : (2 : ZMod p) ≠ 4 := by
    simpa using zmod_natCast_ne_of_lt (a := 2) (b := 4) (by omega) (by omega) (by decide)
  have h34 : (3 : ZMod p) ≠ 4 := by
    simpa using zmod_natCast_ne_of_lt (a := 3) (b := 4) (by omega) (by omega) (by decide)
  have h2not : (2 : ZMod p) ∉ ({3, 4} : Finset (ZMod p)) := by simp [h23, h24]
  rw [isKDiophantineTuple_self_iff, Finset.card_insert_of_notMem h2not, Finset.card_pair h34,
    Finset.prod_insert h2not, Finset.prod_pair h34]
  refine ⟨?_, rfl, ⟨5, by ring⟩⟩
  simp [h02, h03, h04]

/-- In $\mathbb{Z}/5\mathbb{Z}$, $\{1, 2, 4\}$ is a $3$-Diophantine $3$-tuple
($1 \cdot 2 \cdot 4 + 1 = 9 \equiv 2^2 \pmod 5$). -/
theorem isKDiophantineTuple_zmod5_one_two_four :
    IsKDiophantineTuple 3 3 ({1, 2, 4} : Finset (ZMod 5)) := by
  rw [isKDiophantineTuple_self_iff]
  exact ⟨by decide, by decide, ⟨2, by decide⟩⟩

/-- In $\mathbb{Z}/5\mathbb{Z}$, $\{2, 3, 4\}$ is a $3$-Diophantine $3$-tuple. -/
theorem isKDiophantineTuple_zmod5_two_three_four :
    IsKDiophantineTuple 3 3 ({2, 3, 4} : Finset (ZMod 5)) :=
  isKDiophantineTuple_two_three_four le_rfl

/-- In $\mathbb{Z}/5\mathbb{Z}$, $\{1, 2, 3\}$ is not a $3$-Diophantine $3$-tuple since
$1 \cdot 2 \cdot 3 + 1 \equiv 2 \pmod 5$ is not a quadratic residue modulo $5$. -/
theorem not_isKDiophantineTuple_zmod5_one_two_three :
    ¬ IsKDiophantineTuple 3 3 ({1, 2, 3} : Finset (ZMod 5)) := by
  rw [isKDiophantineTuple_self_iff]
  rintro ⟨_, _, r, hr⟩
  revert r hr
  decide

/-- There are exactly $2$ unordered $3$-Diophantine $3$-tuples in $\mathbb{Z}/5\mathbb{Z}$
($N_3(5) = 2$, namely $\{1, 2, 4\}$ and $\{2, 3, 4\}$). -/
theorem numKDiophantineKTuples_three_five :
    numKDiophantineKTuples 3 5 = 2 := by
  classical
  rw [numKDiophantineKTuples_def, diophantineTupleCount_def]
  have hEq : (Finset.univ.filter fun S : Finset (ZMod 5) ↦ IsKDiophantineTuple 3 3 S) =
      Finset.univ.filter fun S : Finset (ZMod 5) ↦
        0 ∉ S ∧ S.card = 3 ∧ ∃ r : ZMod 5, ∏ a ∈ S, a + 1 = r * r := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isKDiophantineTuple_self_iff,
      isSquare_iff_exists_mul_self]
  rw [hEq]
  decide

private lemma isKDiophantineTuple_three_four_of_roots {R : Type*} [CommRing R] [DecidableEq R]
    {a b c d r₁ r₂ r₃ r₄ : R}
    (h0 : 0 ∉ ({a, b, c, d} : Finset R)) (hcard : ({a, b, c, d} : Finset R).card = 4)
    (h1 : b * c * d + 1 = r₁ * r₁) (h2 : (b * c) * a + 1 = r₂ * r₂)
    (h3 : (b * d) * a + 1 = r₃ * r₃) (h4 : (c * d) * a + 1 = r₄ * r₄) :
    IsKDiophantineTuple 3 4 ({a, b, c, d} : Finset R) := by
  have ha : a ∉ ({b, c, d} : Finset R) := fun hmem ↦ by
    have hle : ({a, b, c, d} : Finset R).card ≤ 3 := by
      rw [Finset.insert_eq_of_mem hmem]
      exact (Finset.card_insert_le b {c, d}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le c {d}).trans (by simp)) 1)
    omega
  have hcard3 : ({b, c, d} : Finset R).card = 3 := by
    have h4 := Finset.card_insert_of_notMem ha
    omega
  have hb : b ∉ ({c, d} : Finset R) := fun hmem ↦ by
    have hle : ({b, c, d} : Finset R).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem hmem]
      exact (Finset.card_insert_le c {d}).trans (by simp)
    omega
  obtain ⟨hbc, hbd⟩ : b ≠ c ∧ b ≠ d := by simpa using hb
  have hcd : c ≠ d := fun hEq ↦ by
    have hle : ({b, c, d} : Finset R).card ≤ 2 := by
      rw [hEq, Finset.pair_eq_singleton]
      exact (Finset.card_insert_le b {d}).trans (by simp)
    omega
  rw [isKDiophantineTuple_insert_iff (by decide : 1 ≤ 3) ha]
  refine ⟨isKDiophantineTuple_self_iff.mpr ⟨fun h0' ↦ h0 (Finset.mem_insert_of_mem h0'),
    hcard3, ⟨r₁, ?_⟩⟩, fun ha0 ↦ h0 (ha0 ▸ Finset.mem_insert_self a _), ?_⟩
  · rw [Finset.prod_insert hb, Finset.prod_pair hcd, ← mul_assoc, h1]
  · rw [show 3 - 1 = 2 from rfl, Finset.powersetCard_succ_insert hb 1, Finset.powersetCard_one]
    intro I hI
    rcases Finset.mem_union.mp hI with hI | hI
    · have hpow : ({c, d} : Finset R).powersetCard 2 = {{c, d}} :=
        Finset.card_pair hcd ▸ Finset.powersetCard_self {c, d}
      have hIeq : I = {c, d} := Finset.mem_singleton.mp (hpow ▸ hI)
      rw [hIeq, Finset.prod_pair hcd]
      exact ⟨r₄, h4⟩
    · rcases Finset.mem_image.mp hI with ⟨J, hJ, rfl⟩
      rcases Finset.mem_map.mp hJ with ⟨u, hu, rfl⟩
      change IsSquare ((∏ x ∈ ({b, u} : Finset R), x) * a + 1)
      rcases Finset.mem_insert.mp hu with huc | hud
      · rw [huc, Finset.prod_pair hbc]
        exact ⟨r₂, h2⟩
      · rw [Finset.mem_singleton.mp hud, Finset.prod_pair hbd]
        exact ⟨r₃, h3⟩

/-- In $\mathbb{Z}/23\mathbb{Z}$, $\{1, 2, 4, 6\}$ is a $3$-Diophantine $4$-tuple. -/
theorem isKDiophantineTuple_zmod23_first :
    IsKDiophantineTuple 3 4 ({1, 2, 4, 6} : Finset (ZMod 23)) :=
  isKDiophantineTuple_three_four_of_roots (r₁ := 7) (r₂ := 3) (r₃ := 6) (r₄ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- In $\mathbb{Z}/23\mathbb{Z}$, $\{19, 20, 21, 22\}$ is a $3$-Diophantine $4$-tuple. -/
theorem isKDiophantineTuple_zmod23_last :
    IsKDiophantineTuple 3 4 ({19, 20, 21, 22} : Finset (ZMod 23)) :=
  isKDiophantineTuple_three_four_of_roots (r₁ := 8) (r₂ := 0) (r₃ := 9) (r₄ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2201_06232

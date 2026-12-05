module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.Order.Monotone.UnimodalSequence
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Topology.Instances.Int

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Definitions for Dyson's Crank and Unimodal Compositions

This module formalizes the core combinatorial definitions and generating series from
Cristina Ballantine and Mircea Merca, *Dyson's crank and unimodal compositions*
(`arXiv:2203.02061v1`), stated on canonical shared carriers (`Composition`, `IsUnimodalFin`,
`Nat.Partition`, `PowerSeries`, `QAnalogue.qPochhammer`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.compMaxPart`, `compMaxPartCount`: maximal part of an integer
  composition and its multiplicity.
* `Papers.arxiv_2203_02061.unimodalCompositionsZero`, `unimodalCompositionsMult`,
  `unimodalCount`, `unimodalSeries`: unimodal composition sets $\mathcal{U}_0(n)$,
  $\mathcal{U}_m(n)$, counts $u_m(n)$, and generating series.
* `Papers.arxiv_2203_02061.onesCount`, `partsGtOnesCount`, `partitionCrank`: Andrews–Garvan
  crank $c(\lambda)$ of an integer partition.
* `Papers.arxiv_2203_02061.crankCount`, `crankSeries`: crank partition counts $C_0(n)$,
  $C_1(n)$, $C_2(n)$ and their generating series.
* `Papers.arxiv_2203_02061.IsAndrewsMercaPartition`, `andrewsMercaSet`, `andrewsMercaCount`,
  `andrewsMercaSeries`: Andrews–Merca truncated-pentagonal partition set and count $M_k(n)$.
* `Papers.arxiv_2203_02061.IsXiaZhaoPartition`, `xiaZhaoSet`, `xiaZhaoCount`,
  `xiaZhaoSeries`: Xia–Zhao partition set $\widetilde{\mathcal{P}}_k(n)$ and count
  $\widetilde{P}_k(n)$.
* `Papers.arxiv_2203_02061.VectorPartition`, `vectorCrank`, `weightedVectorCount`: Garvan
  vector partitions $\pi = (\pi_1, \pi_2, \pi_3)$, crank $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$,
  and weighted count $N_V(k, n)$.
* `Papers.arxiv_2203_02061.finiteQPoch`, `isUnit_finiteQPoch`, `ringInverse_finiteQPoch_eq_mk`,
  `coeff_ringInverse_finiteQPoch`, `card_restricted_le_eq_card_parts_le`: finite $q$-Pochhammer
  power series $(X; X)_k \in \mathbb{Z}\llbracket X \rrbracket$ and restricted-partition inverse
  expansion.

## Source correspondence

* `main.tex` lines 118–151 (Definition 1 & examples): `unimodalCompositionsZero`,
  `unimodalCompositionsMult`, `unimodalCount`.
* `main.tex` lines 184–215 (Andrews–Garvan crank, Definition 2 & examples): `partitionCrank`,
  `crankCount`, `crankCount_two_eq_sub`.
* `main.tex` lines 216–218: `IsAndrewsMercaPartition`, `andrewsMercaCount`.
* `main.tex` lines 249–258, 520: `IsXiaZhaoPartition`, `xiaZhaoSet`, `xiaZhaoCount`.
* `main.tex` lines 325–332: `finiteQPoch`, `ringInverse_finiteQPoch_eq_mk`,
  `coeff_ringInverse_finiteQPoch`.
* `main.tex` lines 373–380 (Definition 3): `VectorPartition`, `vectorCrank`,
  `weightedVectorCount`.

## Formalization Notes

* In `main.tex` line 374 (Definition 3, `arXiv:2203.02061v1`), the vector partition crank is
  printed with a typographical slip as $r(\pi) = \ell(\pi_2) - \ell(\pi_2)$ (and line 377 prints
  $(\pi_1, \pi_2, \pi_2)$); as used in line 499 and in Garvan (1988), `vectorCrank` formalizes
  $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Maximal part and unimodal compositions -/

/-- The maximal part of a composition `c` of `n`, equal to `0` on the empty composition of `0`. -/
def compMaxPart {n : ℕ} (c : Composition n) : ℕ :=
  Finset.univ.sup c.blocksFun

theorem compMaxPart_def {n : ℕ} (c : Composition n) :
    compMaxPart c = Finset.univ.sup c.blocksFun := by rfl

@[simp]
theorem compMaxPart_zero (c : Composition 0) : compMaxPart c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl
  rw [compMaxPart_def]
  convert Finset.sup_empty
  ext ⟨i, hi⟩
  omega

theorem blocksFun_le_compMaxPart {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.blocksFun i ≤ compMaxPart c :=
  Finset.le_sup (f := c.blocksFun) (Finset.mem_univ i)

theorem mem_blocks_le_compMaxPart {n : ℕ} {c : Composition n} {x : ℕ} (hx : x ∈ c.blocks) :
    x ≤ compMaxPart c := by
  rw [← c.ofFn_blocksFun, List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact blocksFun_le_compMaxPart c i

theorem exists_blocksFun_eq_compMaxPart {n : ℕ} (hn : 0 < n) (c : Composition n) :
    ∃ i : Fin c.length, c.blocksFun i = compMaxPart c := by
  have hpos : 0 < c.length := c.length_pos_iff.mpr hn
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty :=
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne c.blocksFun
  exact ⟨i, hi.symm⟩

theorem compMaxPart_mem_blocks {n : ℕ} (hn : 0 < n) (c : Composition n) :
    compMaxPart c ∈ c.blocks := by
  obtain ⟨i, hi⟩ := exists_blocksFun_eq_compMaxPart hn c
  rw [← hi]
  exact c.blocksFun_mem_blocks i

theorem compMaxPart_pos {n : ℕ} (hn : 0 < n) (c : Composition n) :
    0 < compMaxPart c :=
  c.blocks_pos (compMaxPart_mem_blocks hn c)

theorem compMaxPart_le {n : ℕ} (c : Composition n) : compMaxPart c ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact c.blocks_le (compMaxPart_mem_blocks hn c)

theorem compMaxPart_eq_iff {n m : ℕ} (hm : 0 < m) {c : Composition n} :
    compMaxPart c = m ↔ m ∈ c.blocks ∧ ∀ x ∈ c.blocks, x ≤ m := by
  constructor
  · rintro rfl
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hm
    exact ⟨compMaxPart_mem_blocks hn c, fun _ hx ↦ mem_blocks_le_compMaxPart hx⟩
  · rintro ⟨hmem, hle⟩
    apply le_antisymm
    · rw [compMaxPart_def]
      exact Finset.sup_le fun i _ ↦ hle _ (c.blocksFun_mem_blocks i)
    · exact mem_blocks_le_compMaxPart hmem

theorem compMaxPart_eq_of_isModeOfFin {n : ℕ} {c : Composition n} {t : Fin c.length}
    (ht : IsModeOfFin c.blocksFun t) :
    compMaxPart c = c.blocksFun t := by
  apply le_antisymm
  · rw [compMaxPart_def]
    exact Finset.sup_le fun i _ ↦ ht.le_mode i
  · exact blocksFun_le_compMaxPart c t

@[simp]
theorem compMaxPart_ones {n : ℕ} (hn : 0 < n) :
    compMaxPart (Composition.ones n) = 1 := by
  rw [compMaxPart_eq_iff Nat.one_pos]
  simp [Composition.ones_blocks, hn.ne']

@[simp]
theorem compMaxPart_single {n : ℕ} (hn : 0 < n) :
    compMaxPart (Composition.single n hn) = n := by
  rw [compMaxPart_eq_iff hn]
  simp [Composition.single_blocks]

@[simp]
theorem compMaxPart_reverse {n : ℕ} (c : Composition n) :
    compMaxPart c.reverse = compMaxPart c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [compMaxPart_eq_iff (compMaxPart_pos hn c)]
    refine ⟨?_, ?_⟩
    · have hmem := compMaxPart_mem_blocks hn c
      simpa [Composition.reverse] using hmem
    · intro x hx
      have hx' : x ∈ c.blocks := by simpa [Composition.reverse] using hx
      exact mem_blocks_le_compMaxPart hx'

/-- The multiplicity with which the maximal part occurs in a composition `c`. -/
def compMaxPartCount {n : ℕ} (c : Composition n) : ℕ :=
  c.blocks.count (compMaxPart c)

theorem compMaxPartCount_def {n : ℕ} (c : Composition n) :
    compMaxPartCount c = c.blocks.count (compMaxPart c) := by rfl

private theorem list_count_ofFn {k : ℕ} (f : Fin k → ℕ) (x : ℕ) :
    (List.ofFn f).count x = #{i : Fin k | f i = x} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ']
    by_cases h0 : f 0 = x <;> simp [h0, Nat.add_comm]

theorem compMaxPartCount_eq_card_filter {n : ℕ} (c : Composition n) :
    compMaxPartCount c = #{i : Fin c.length | c.blocksFun i = compMaxPart c} := by
  rw [compMaxPartCount_def, ← c.ofFn_blocksFun, list_count_ofFn]

theorem compMaxPartCount_pos {n : ℕ} (hn : 0 < n) (c : Composition n) :
    0 < compMaxPartCount c :=
  List.count_pos_iff.mpr (compMaxPart_mem_blocks hn c)

theorem compMaxPartCount_mul_le {n : ℕ} (c : Composition n) :
    compMaxPartCount c * compMaxPart c ≤ n := by
  calc compMaxPartCount c * compMaxPart c
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin c.length ↦ c.blocksFun i = compMaxPart c),
          compMaxPart c := by
          rw [compMaxPartCount_eq_card_filter, Finset.sum_const, smul_eq_mul]
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin c.length ↦ c.blocksFun i = compMaxPart c),
          c.blocksFun i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi.symm
    _ ≤ ∑ i : Fin c.length, c.blocksFun i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ Finset.univ)
    _ = n := c.sum_blocksFun

@[simp]
theorem compMaxPartCount_ones {n : ℕ} (hn : 0 < n) :
    compMaxPartCount (Composition.ones n) = n := by
  rw [compMaxPartCount_def, compMaxPart_ones hn, Composition.ones_blocks, List.count_replicate_self]

@[simp]
theorem compMaxPartCount_reverse {n : ℕ} (c : Composition n) :
    compMaxPartCount c.reverse = compMaxPartCount c := by
  rw [compMaxPartCount_def, compMaxPart_reverse, compMaxPartCount_def]
  simp [Composition.reverse]

/-- Computable decidability of `IsModeOfFin` over a decidable preorder. -/
scoped instance instDecidableIsModeOfFin {k : ℕ} {α : Type*} [Preorder α]
    [DecidableRel (α := α) (· ≤ ·)] (a : Fin k → α) (t : Fin k) :
    Decidable (IsModeOfFin a t) :=
  decidable_of_iff _ isModeOfFin_iff.symm

/-- Computable decidability of `IsUnimodalFin` over a decidable preorder. -/
scoped instance instDecidableIsUnimodalFin {k : ℕ} {α : Type*} [Preorder α]
    [DecidableRel (α := α) (· ≤ ·)] (a : Fin k → α) :
    Decidable (IsUnimodalFin a) :=
  decidable_of_iff _ isUnimodalFin_iff.symm

/-- The finite set $\mathcal{U}_0(n)$ of unimodal compositions of $n$. -/
def unimodalCompositionsZero (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun

theorem unimodalCompositionsZero_def (n : ℕ) :
    unimodalCompositionsZero n = Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun := by rfl

@[simp, grind =]
theorem mem_unimodalCompositionsZero_iff {n : ℕ} {c : Composition n} :
    c ∈ unimodalCompositionsZero n ↔ IsUnimodalFin c.blocksFun := by
  simp [unimodalCompositionsZero_def]

@[simp]
theorem unimodalCompositionsZero_zero : unimodalCompositionsZero 0 = ∅ := by
  ext c
  simp only [mem_unimodalCompositionsZero_iff, Finset.notMem_empty, iff_false, isUnimodalFin_iff]
  rintro ⟨⟨i, hi⟩, _⟩
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl
  omega

/-- The finite set $\mathcal{U}_m(n)$ of unimodal compositions of $n + m$ in which the maximal part
appears with multiplicity $m$. -/
def unimodalCompositionsMult (m n : ℕ) : Finset (Composition (n + m)) :=
  Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun ∧ compMaxPartCount c = m

theorem unimodalCompositionsMult_def (m n : ℕ) :
    unimodalCompositionsMult m n =
      Finset.univ.filter fun c ↦ IsUnimodalFin c.blocksFun ∧ compMaxPartCount c = m := by rfl

@[simp, grind =]
theorem mem_unimodalCompositionsMult_iff {m n : ℕ} {c : Composition (n + m)} :
    c ∈ unimodalCompositionsMult m n ↔ IsUnimodalFin c.blocksFun ∧ compMaxPartCount c = m := by
  simp [unimodalCompositionsMult_def]

theorem unimodalCompositionsMult_zero_right {m : ℕ} (hm : 0 < m) :
    unimodalCompositionsMult m 0 = {(Composition.ones m).cast (Nat.zero_add m).symm} := by
  ext c
  simp only [mem_unimodalCompositionsMult_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcnt⟩
    have hm' : 0 < 0 + m := by omega
    have hmul := compMaxPartCount_mul_le c
    have hpos := compMaxPart_pos hm' c
    have hmax1 : compMaxPart c = 1 := by rw [hcnt] at hmul; nlinarith
    have hc_ones : c = Composition.ones (0 + m) := by
      rw [Composition.eq_ones_iff]
      intro x hx
      have h1 : 1 ≤ x := c.one_le_blocks hx
      have h2 : x ≤ 1 := hmax1 ▸ mem_blocks_le_compMaxPart hx
      omega
    ext1; simp [hc_ones, Composition.cast, Composition.ones_blocks]
  · rintro rfl
    have hc_eq : (Composition.ones m).cast (Nat.zero_add m).symm = Composition.ones (0 + m) := by
      ext1; simp [Composition.cast, Composition.ones_blocks]
    rw [hc_eq]
    refine ⟨?_, by simpa using compMaxPartCount_ones (by omega : 0 < 0 + m)⟩
    rw [isUnimodalFin_iff]
    have hlen : (Composition.ones (0 + m)).length = 0 + m := Composition.ones_length _
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [isModeOfFin_iff]; simp [Composition.ones_blocksFun]

/-- Unimodal composition count $u_m(n)$:
* $u_0(n)$ counts unimodal compositions of $n$ (with $u_0(0) = 0$);
* for $m > 0$, $u_m(n)$ counts unimodal compositions of $n + m$ whose maximal part appears
  $m$ times (with $u_m(0) = 1$). -/
def unimodalCount (m n : ℕ) : ℕ :=
  if m = 0 then #(unimodalCompositionsZero n) else #(unimodalCompositionsMult m n)

theorem unimodalCount_def (m n : ℕ) :
    unimodalCount m n =
      if m = 0 then #(unimodalCompositionsZero n) else #(unimodalCompositionsMult m n) := by rfl

@[simp] theorem unimodalCount_zero_left (n : ℕ) :
    unimodalCount 0 n = #(unimodalCompositionsZero n) := by rfl

theorem unimodalCount_of_pos {m : ℕ} (hm : 0 < m) (n : ℕ) :
    unimodalCount m n = #(unimodalCompositionsMult m n) := by simp [unimodalCount_def, hm.ne']

@[simp] theorem unimodalCount_succ_left (m n : ℕ) :
    unimodalCount (m + 1) n = #(unimodalCompositionsMult (m + 1) n) := by rfl

theorem unimodalCount_zero_zero : unimodalCount 0 0 = 0 := by simp

theorem unimodalCount_pos_zero {m : ℕ} (hm : 0 < m) : unimodalCount m 0 = 1 := by
  rw [unimodalCount_of_pos hm, unimodalCompositionsMult_zero_right hm, Finset.card_singleton]

/-- Formal power series $\sum_{n=0}^\infty u_m(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
def unimodalSeries (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (unimodalCount m n : ℤ)

theorem unimodalSeries_def (m : ℕ) :
    unimodalSeries m = PowerSeries.mk fun n ↦ (unimodalCount m n : ℤ) := by rfl

@[simp] theorem coeff_unimodalSeries (m n : ℕ) :
    PowerSeries.coeff n (unimodalSeries m) = (unimodalCount m n : ℤ) := by
  simp [unimodalSeries_def]

/-! ### Andrews–Garvan partition crank and $C_m(n)$ -/

/-- Number $\omega(\lambda)$ of parts equal to $1$ in an integer partition $\lambda$. -/
def onesCount {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.count 1

theorem onesCount_def {n : ℕ} (p : n.Partition) : onesCount p = p.parts.count 1 := by rfl

@[simp]
theorem onesCount_zero (p : Nat.Partition 0) : onesCount p = 0 := by
  rw [onesCount_def, Nat.Partition.partition_zero_parts p]
  rfl

@[simp]
theorem onesCount_one (p : Nat.Partition 1) : onesCount p = 1 := by
  rw [onesCount_def, Nat.Partition.partition_one_parts p]
  rfl

/-- Number $\mu(\lambda)$ of parts strictly larger than $\omega(\lambda)$ in a partition
$\lambda$. -/
def partsGtOnesCount {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (onesCount p < ·)).card

theorem partsGtOnesCount_def {n : ℕ} (p : n.Partition) :
    partsGtOnesCount p = (p.parts.filter (onesCount p < ·)).card := by rfl

@[simp]
theorem partsGtOnesCount_zero (p : Nat.Partition 0) : partsGtOnesCount p = 0 := by
  rw [partsGtOnesCount_def, Nat.Partition.partition_zero_parts p]
  rfl

@[simp]
theorem partsGtOnesCount_one (p : Nat.Partition 1) : partsGtOnesCount p = 0 := by
  rw [partsGtOnesCount_def, onesCount_one, Nat.Partition.partition_one_parts p]
  rfl

/-- The Andrews–Garvan crank $c(\lambda) \in \mathbb{Z}$ of an integer partition $\lambda$:
equal to the largest part $\lambda_1$ if $\omega(\lambda) = 0$, and to
$\mu(\lambda) - \omega(\lambda)$ if $\omega(\lambda) > 0$. -/
def partitionCrank {n : ℕ} (p : n.Partition) : ℤ :=
  if onesCount p = 0 then
    (p.largestPart : ℤ)
  else
    (partsGtOnesCount p : ℤ) - (onesCount p : ℤ)

theorem partitionCrank_def {n : ℕ} (p : n.Partition) :
    partitionCrank p =
      if onesCount p = 0 then (p.largestPart : ℤ)
      else (partsGtOnesCount p : ℤ) - (onesCount p : ℤ) := by rfl

theorem partitionCrank_of_onesCount_eq_zero {n : ℕ} {p : n.Partition} (h : onesCount p = 0) :
    partitionCrank p = (p.largestPart : ℤ) := by
  simp [partitionCrank_def, h]

theorem partitionCrank_of_onesCount_pos {n : ℕ} {p : n.Partition} (h : 0 < onesCount p) :
    partitionCrank p = (partsGtOnesCount p : ℤ) - (onesCount p : ℤ) := by
  simp [partitionCrank_def, h.ne']

@[simp]
theorem partitionCrank_zero (p : Nat.Partition 0) : partitionCrank p = 0 := by
  simp [partitionCrank_def, Nat.Partition.largestPart_zero]

@[simp]
theorem partitionCrank_one (p : Nat.Partition 1) : partitionCrank p = -1 := by
  simp [partitionCrank_def]

/-- Crank partition count $C_m(n)$ for $m \in \{0, 1, 2\}$:
for $n \ne 1$, $C_0(n)$, $C_1(n)$, $C_2(n)$ count partitions of $n$ with crank $> 0$, $\ge 0$,
and $= 0$ respectively, and $C_0(1) = 1$, $C_1(1) = 0$, $C_2(1) = -1$ (set to `0` for $m > 2$). -/
def crankCount (m n : ℕ) : ℤ :=
  if n = 1 then
    match m with
    | 0 => 1
    | 1 => 0
    | 2 => -1
    | _ => 0
  else
    match m with
    | 0 => (#(Finset.univ.filter fun p : n.Partition ↦ 0 < partitionCrank p) : ℤ)
    | 1 => (#(Finset.univ.filter fun p : n.Partition ↦ 0 ≤ partitionCrank p) : ℤ)
    | 2 => (#(Finset.univ.filter fun p : n.Partition ↦ partitionCrank p = 0) : ℤ)
    | _ => 0

theorem crankCount_def (m n : ℕ) :
    crankCount m n =
      if n = 1 then
        match m with | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0
      else
        match m with
        | 0 => (#(Finset.univ.filter fun p : n.Partition ↦ 0 < partitionCrank p) : ℤ)
        | 1 => (#(Finset.univ.filter fun p : n.Partition ↦ 0 ≤ partitionCrank p) : ℤ)
        | 2 => (#(Finset.univ.filter fun p : n.Partition ↦ partitionCrank p = 0) : ℤ)
        | _ => 0 := by rfl

@[simp] theorem crankCount_zero_one : crankCount 0 1 = 1 := by rfl
@[simp] theorem crankCount_one_one : crankCount 1 1 = 0 := by rfl
@[simp] theorem crankCount_two_one : crankCount 2 1 = -1 := by rfl

theorem crankCount_zero_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    crankCount 0 n = (#(Finset.univ.filter fun p : n.Partition ↦ 0 < partitionCrank p) : ℤ) := by
  simp [crankCount_def, hn]

theorem crankCount_one_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    crankCount 1 n = (#(Finset.univ.filter fun p : n.Partition ↦ 0 ≤ partitionCrank p) : ℤ) := by
  simp [crankCount_def, hn]

theorem crankCount_two_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    crankCount 2 n = (#(Finset.univ.filter fun p : n.Partition ↦ partitionCrank p = 0) : ℤ) := by
  simp [crankCount_def, hn]

@[simp]
theorem crankCount_zero_zero : crankCount 0 0 = 0 := by
  rw [crankCount_zero_of_ne_one (by decide)]
  simp

@[simp]
theorem crankCount_one_zero : crankCount 1 0 = 1 := by
  rw [crankCount_one_of_ne_one (by decide)]
  have huniv :
      (Finset.univ.filter fun p : Nat.Partition 0 ↦ 0 ≤ partitionCrank p) = Finset.univ := by
    ext p
    simp
  rw [huniv, Finset.card_univ, Fintype.card_unique]
  rfl

@[simp]
theorem crankCount_two_zero : crankCount 2 0 = 1 := by
  rw [crankCount_two_of_ne_one (by decide)]
  have huniv :
      (Finset.univ.filter fun p : Nat.Partition 0 ↦ partitionCrank p = 0) = Finset.univ := by
    ext p
    simp
  rw [huniv, Finset.card_univ, Fintype.card_unique]
  rfl

/-- Subtraction identity $C_2(n) = C_1(n) - C_0(n)$ for all $n \ge 0$. -/
theorem crankCount_two_eq_sub (n : ℕ) :
    crankCount 2 n = crankCount 1 n - crankCount 0 n := by
  by_cases hn : n = 1
  · subst hn; simp
  · rw [crankCount_zero_of_ne_one hn, crankCount_one_of_ne_one hn, crankCount_two_of_ne_one hn]
    have hunion :
        (Finset.univ.filter fun p : n.Partition ↦ 0 ≤ partitionCrank p) =
          (Finset.univ.filter fun p : n.Partition ↦ partitionCrank p = 0) ∪
            (Finset.univ.filter fun p : n.Partition ↦ 0 < partitionCrank p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj :
        Disjoint (Finset.univ.filter fun p : n.Partition ↦ partitionCrank p = 0)
          (Finset.univ.filter fun p : n.Partition ↦ 0 < partitionCrank p) := by
      rw [Finset.disjoint_filter]
      intro p _ h0 hpos
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring

/-- Formal power series $\sum_{n=0}^\infty C_m(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
def crankSeries (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ crankCount m n

theorem crankSeries_def (m : ℕ) :
    crankSeries m = PowerSeries.mk fun n ↦ crankCount m n := by rfl

@[simp]
theorem coeff_crankSeries (m n : ℕ) :
    PowerSeries.coeff n (crankSeries m) = crankCount m n := by
  simp [crankSeries_def]

/-! ### Andrews–Merca $M_k(n)$ and Xia–Zhao $\widetilde{P}_k(n)$ -/

/-- Predicate for partitions counted by Andrews–Merca's $M_k(n)$: $k$ is the least positive
integer that is not a part of $p$, and $p$ has strictly more parts larger than $k$ than parts
smaller than $k$. -/
def IsAndrewsMercaPartition (k : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  (∀ i, 1 ≤ i → i < k → i ∈ p.parts) ∧
    k ∉ p.parts ∧
    (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card

theorem isAndrewsMercaPartition_def (k : ℕ) {n : ℕ} (p : n.Partition) :
    IsAndrewsMercaPartition k p =
      ((∀ i, 1 ≤ i → i < k → i ∈ p.parts) ∧
        k ∉ p.parts ∧
        (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card) := by rfl

@[simp, grind =]
theorem isAndrewsMercaPartition_iff {k n : ℕ} {p : n.Partition} :
    IsAndrewsMercaPartition k p ↔
      (∀ i, 1 ≤ i → i < k → i ∈ p.parts) ∧
        k ∉ p.parts ∧
        (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card := by
  rw [isAndrewsMercaPartition_def]

/-- Computable decidability of `IsAndrewsMercaPartition`. -/
scoped instance instDecidableIsAndrewsMercaPartition (k : ℕ) {n : ℕ} (p : n.Partition) :
    Decidable (IsAndrewsMercaPartition k p) :=
  decidable_of_iff
    ((∀ i : Fin k, 1 ≤ i.1 → i.1 ∈ p.parts) ∧
      k ∉ p.parts ∧
      (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card)
    (by
      rw [isAndrewsMercaPartition_iff]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro h i hi1 hik; exact h ⟨i, hik⟩ hi1
      · intro h i hi1; exact h i.1 hi1 i.2)

/-- Finite set of partitions of $n$ counted by $M_k(n)$. -/
def andrewsMercaSet (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsAndrewsMercaPartition k)

theorem andrewsMercaSet_def (k n : ℕ) :
    andrewsMercaSet k n = Finset.univ.filter (IsAndrewsMercaPartition k) := by rfl

@[simp, grind =]
theorem mem_andrewsMercaSet_iff {k n : ℕ} {p : n.Partition} :
    p ∈ andrewsMercaSet k n ↔ IsAndrewsMercaPartition k p := by simp [andrewsMercaSet_def]

/-- Andrews–Merca partition count $M_k(n)$. -/
def andrewsMercaCount (k n : ℕ) : ℕ := #(andrewsMercaSet k n)

theorem andrewsMercaCount_def (k n : ℕ) :
    andrewsMercaCount k n = #(andrewsMercaSet k n) := by rfl

@[simp]
theorem andrewsMercaCount_zero_right (k : ℕ) : andrewsMercaCount k 0 = 0 := by
  rw [andrewsMercaCount_def, andrewsMercaSet_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; rw [isAndrewsMercaPartition_iff, Nat.Partition.partition_zero_parts p]; simp

/-- Formal power series $\sum_{n=0}^\infty M_k(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
def andrewsMercaSeries (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (andrewsMercaCount k n : ℤ)

theorem andrewsMercaSeries_def (k : ℕ) :
    andrewsMercaSeries k = PowerSeries.mk fun n ↦ (andrewsMercaCount k n : ℤ) := by rfl

@[simp] theorem coeff_andrewsMercaSeries (k n : ℕ) :
    PowerSeries.coeff n (andrewsMercaSeries k) = (andrewsMercaCount k n : ℤ) := by
  simp [andrewsMercaSeries_def]

/-- Predicate for partitions in Xia–Zhao's $\widetilde{\mathcal{P}}_k(n)$: every positive integer
$\le k$ occurs as a part at least once, and there is a smallest part strictly larger than $k$,
which occurs at least $k + 1$ times. -/
def IsXiaZhaoPartition (k : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  (∀ i, 1 ≤ i → i ≤ k → i ∈ p.parts) ∧
    ∃ y ∈ p.parts, k < y ∧ (∀ z ∈ p.parts, k < z → y ≤ z) ∧ k + 1 ≤ p.parts.count y

theorem isXiaZhaoPartition_def (k : ℕ) {n : ℕ} (p : n.Partition) :
    IsXiaZhaoPartition k p =
      ((∀ i, 1 ≤ i → i ≤ k → i ∈ p.parts) ∧
        ∃ y ∈ p.parts, k < y ∧ (∀ z ∈ p.parts, k < z → y ≤ z) ∧ k + 1 ≤ p.parts.count y) := by
  rfl

@[simp, grind =]
theorem isXiaZhaoPartition_iff {k n : ℕ} {p : n.Partition} :
    IsXiaZhaoPartition k p ↔
      (∀ i, 1 ≤ i → i ≤ k → i ∈ p.parts) ∧
        ∃ y ∈ p.parts, k < y ∧ (∀ z ∈ p.parts, k < z → y ≤ z) ∧ k + 1 ≤ p.parts.count y := by
  rw [isXiaZhaoPartition_def]

/-- Computable decidability of `IsXiaZhaoPartition` via `Fin` bounds on part sizes. -/
scoped instance instDecidableIsXiaZhaoPartition (k : ℕ) {n : ℕ} (p : n.Partition) :
    Decidable (IsXiaZhaoPartition k p) :=
  decidable_of_iff
    ((∀ i : Fin (k + 1), 1 ≤ i.1 → i.1 ∈ p.parts) ∧
      ∃ y : Fin (n + 1), y.1 ∈ p.parts ∧ k < y.1 ∧
        (∀ z : Fin (n + 1), z.1 ∈ p.parts → k < z.1 → y.1 ≤ z.1) ∧ k + 1 ≤ p.parts.count y.1)
    (by
      rw [isXiaZhaoPartition_iff]
      refine and_congr ?_ ?_
      · constructor
        · intro h i hi1 hik; exact h ⟨i, Nat.lt_succ_of_le hik⟩ hi1
        · intro h i hi1; exact h i.1 hi1 (Nat.le_of_lt_succ i.2)
      · constructor
        · rintro ⟨y, hy, hky, hmin, hcnt⟩
          exact ⟨y.1, hy, hky, fun z hz hkz ↦
            hmin ⟨z, Nat.lt_succ_of_le (p.le_of_mem_parts hz)⟩ hz hkz, hcnt⟩
        · rintro ⟨y, hy, hky, hmin, hcnt⟩
          exact ⟨⟨y, Nat.lt_succ_of_le (p.le_of_mem_parts hy)⟩, hy, hky,
            fun z hz hkz ↦ hmin z.1 hz hkz, hcnt⟩)

/-- Finite set $\widetilde{\mathcal{P}}_k(n)$ of Xia–Zhao partitions of $n$. -/
def xiaZhaoSet (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter (IsXiaZhaoPartition k)

theorem xiaZhaoSet_def (k n : ℕ) :
    xiaZhaoSet k n = Finset.univ.filter (IsXiaZhaoPartition k) := by rfl

@[simp, grind =]
theorem mem_xiaZhaoSet_iff {k n : ℕ} {p : n.Partition} :
    p ∈ xiaZhaoSet k n ↔ IsXiaZhaoPartition k p := by
  simp [xiaZhaoSet_def]

/-- Xia–Zhao partition count $\widetilde{P}_k(n) = |\widetilde{\mathcal{P}}_k(n)|$. -/
def xiaZhaoCount (k n : ℕ) : ℕ :=
  #(xiaZhaoSet k n)

theorem xiaZhaoCount_def (k n : ℕ) :
    xiaZhaoCount k n = #(xiaZhaoSet k n) := by rfl

@[simp]
theorem xiaZhaoCount_zero_right (k : ℕ) : xiaZhaoCount k 0 = 0 := by
  rw [xiaZhaoCount_def, xiaZhaoSet_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  rw [isXiaZhaoPartition_iff, Nat.Partition.partition_zero_parts p]
  simp

/-- Formal power series $\sum_{n=0}^\infty \widetilde{P}_k(n) X^n \in \mathbb{Z}\llbracket X
\rrbracket$. -/
def xiaZhaoSeries (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (xiaZhaoCount k n : ℤ)

theorem xiaZhaoSeries_def (k : ℕ) :
    xiaZhaoSeries k = PowerSeries.mk fun n ↦ (xiaZhaoCount k n : ℤ) := by rfl

@[simp]
theorem coeff_xiaZhaoSeries (k n : ℕ) :
    PowerSeries.coeff n (xiaZhaoSeries k) = (xiaZhaoCount k n : ℤ) := by
  simp [xiaZhaoSeries_def]

/-! ### Garvan vector partitions and $N_V(k, n)$ -/

/-- A Garvan vector partition $\pi = (\pi_1, \pi_2, \pi_3)$ of $n$: $\pi_1$ has distinct parts,
$\pi_2$ and $\pi_3$ are unrestricted partitions, and $|\pi_1| + |\pi_2| + |\pi_3| = n$. -/
@[ext]
structure VectorPartition (n : ℕ) where
  /-- Size $|\pi_1|$ of the distinct-parts component. -/
  size₁ : ℕ
  /-- Size $|\pi_2|$ of the second component. -/
  size₂ : ℕ
  /-- Size $|\pi_3|$ of the third component. -/
  size₃ : ℕ
  /-- First partition $\pi_1$ (with distinct parts). -/
  part₁ : size₁.Partition
  /-- Second unrestricted partition $\pi_2$. -/
  part₂ : size₂.Partition
  /-- Third unrestricted partition $\pi_3$. -/
  part₃ : size₃.Partition
  /-- Distinct-parts condition on $\pi_1$. -/
  part₁_distinct : part₁ ∈ Nat.Partition.distincts size₁
  /-- Total size relation $|\pi_1| + |\pi_2| + |\pi_3| = n$. -/
  size_sum : size₁ + size₂ + size₃ = n
deriving DecidableEq

/-- Equivalence packaging `VectorPartition n` as a finite dependent tuple over `Finset.Iic n`. -/
def vectorPartitionEquivSigma (n : ℕ) :
    VectorPartition n ≃
      Σ ab : {p : ℕ × ℕ // p ∈ (Finset.Iic n ×ˢ Finset.Iic n).filter fun p ↦ p.1 + p.2 ≤ n},
        {p₁ : ab.1.1.Partition // p₁ ∈ Nat.Partition.distincts ab.1.1} ×
          ab.1.2.Partition × (n - ab.1.1 - ab.1.2).Partition where
  toFun π :=
    ⟨⟨(π.size₁, π.size₂), by
        have hs := π.size_sum
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
        omega⟩,
      ⟨π.part₁, π.part₁_distinct⟩, π.part₂,
      Equiv.cast
        (congrArg Nat.Partition (by have hs := π.size_sum; omega : π.size₃ = n - π.size₁ - π.size₂))
        π.part₃⟩
  invFun x :=
    { size₁ := x.1.1.1
      size₂ := x.1.1.2
      size₃ := n - x.1.1.1 - x.1.1.2
      part₁ := x.2.1.1
      part₂ := x.2.2.1
      part₃ := x.2.2.2
      part₁_distinct := x.2.1.2
      size_sum := by
        have h := x.1.2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at h
        omega }
  left_inv π := by
    rcases π with ⟨s₁, s₂, s₃, p₁, p₂, p₃, hd, hsum⟩
    have hs₃ : n - s₁ - s₂ = s₃ := by omega
    subst hs₃
    rfl
  right_inv x := by
    rcases x with ⟨⟨⟨s₁, s₂⟩, hmem⟩, ⟨p₁, hd⟩, p₂, p₃⟩
    rfl

/-- Finite enumeration of Garvan vector partitions of $n$. -/
instance instFintypeVectorPartition (n : ℕ) : Fintype (VectorPartition n) :=
  Fintype.ofEquiv _ (vectorPartitionEquivSigma n).symm

/-- Garvan's crank $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$ of a vector partition $\pi$. -/
def vectorCrank {n : ℕ} (π : VectorPartition n) : ℤ :=
  (π.part₂.parts.card : ℤ) - (π.part₃.parts.card : ℤ)

theorem vectorCrank_def {n : ℕ} (π : VectorPartition n) :
    vectorCrank π = (π.part₂.parts.card : ℤ) - (π.part₃.parts.card : ℤ) := by rfl

/-- Weighted count $N_V(k, n) = \sum_{|\pi| = n,\, r(\pi) = k} (-1)^{\ell(\pi_1)}$ of vector
partitions of $n$ with crank $k$. -/
def weightedVectorCount (k : ℤ) (n : ℕ) : ℤ :=
  ∑ π ∈ Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = k),
    (-1 : ℤ) ^ π.part₁.parts.card

theorem weightedVectorCount_def (k : ℤ) (n : ℕ) :
    weightedVectorCount k n =
      ∑ π ∈ Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = k),
        (-1 : ℤ) ^ π.part₁.parts.card := by rfl

/-! ### Concrete paper witnesses (`main.tex` Section 1 examples) -/

/-- Concrete benchmark witnesses on unimodal compositions, partition cranks, Andrews–Merca
partitions, and Xia–Zhao partitions:
* `(1, 2, 1)` belongs to $\mathcal{U}_0(4)$ while valley `(2, 1, 2)` is not unimodal;
* on `Nat.Partition 5`, `(5)` has crank `5 > 0`, `(4, 1)` has crank `0`, and `(3, 1, 1)` has
  crank `-1 < 0`;
* `(5, 5, 5, 2, 1)` belongs to `andrewsMercaSet 3 18`;
* `(5, 3, 3, 3, 2, 1)` belongs to `xiaZhaoSet 2 17`. -/
theorem section_one_concrete_witnesses :
    (∃ c ∈ unimodalCompositionsZero 4, c.blocks = [1, 2, 1]) ∧
    (∃ c : Composition 5, c.blocks = [2, 1, 2] ∧ c ∉ unimodalCompositionsZero 5) ∧
    (∃ p : Nat.Partition 5, p.parts = {5} ∧ partitionCrank p = 5) ∧
    (∃ p : Nat.Partition 5, p.parts = {4, 1} ∧ partitionCrank p = 0) ∧
    (∃ p : Nat.Partition 5, p.parts = {3, 1, 1} ∧ partitionCrank p = -1) ∧
    (∃ p ∈ andrewsMercaSet 3 18, p.parts = {5, 5, 5, 2, 1}) ∧
    (∃ p ∈ xiaZhaoSet 2 17, p.parts = {5, 3, 3, 3, 2, 1}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let c : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩
    refine ⟨c, ?_, rfl⟩
    rw [mem_unimodalCompositionsZero_iff, isUnimodalFin_iff]
    refine ⟨⟨1, by decide⟩, ?_⟩
    rw [isModeOfFin_iff]
    decide
  · let c : Composition 5 := ⟨[2, 1, 2], by decide, by decide⟩
    refine ⟨c, rfl, ?_⟩
    rw [mem_unimodalCompositionsZero_iff]
    intro hc
    rw [isUnimodalFin_iff] at hc
    rcases hc with ⟨t, ht⟩
    rw [isModeOfFin_iff] at ht
    revert t ht
    decide
  · refine ⟨Nat.Partition.indiscrete 5, Nat.Partition.indiscrete_parts (by decide), ?_⟩
    have hw : onesCount (Nat.Partition.indiscrete 5) = 0 := by
      rw [onesCount_def, Nat.Partition.indiscrete_parts (by decide)]
      decide
    rw [partitionCrank_of_onesCount_eq_zero hw, Nat.Partition.largestPart_indiscrete]
    rfl
  · let p : Nat.Partition 5 := ⟨{4, 1}, by decide, by decide⟩
    refine ⟨p, rfl, ?_⟩
    have hw : onesCount p = 1 := by rw [onesCount_def]; decide
    have hmu : partsGtOnesCount p = 1 := by rw [partsGtOnesCount_def, hw]; decide
    rw [partitionCrank_of_onesCount_pos (by omega), hw, hmu]
    rfl
  · let p : Nat.Partition 5 := ⟨{3, 1, 1}, by decide, by decide⟩
    refine ⟨p, rfl, ?_⟩
    have hw : onesCount p = 2 := by rw [onesCount_def]; decide
    have hmu : partsGtOnesCount p = 1 := by rw [partsGtOnesCount_def, hw]; decide
    rw [partitionCrank_of_onesCount_pos (by omega), hw, hmu]
    rfl
  · let p : Nat.Partition 18 := ⟨{5, 5, 5, 2, 1}, by decide, by decide⟩
    refine ⟨p, ?_, rfl⟩
    rw [mem_andrewsMercaSet_iff, isAndrewsMercaPartition_iff]
    refine ⟨?_, by decide, by decide⟩
    intro i hi1 hi3
    interval_cases i <;> decide
  · let p : Nat.Partition 17 := ⟨{5, 3, 3, 3, 2, 1}, by decide, by decide⟩
    refine ⟨p, ?_, rfl⟩
    rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff]
    refine ⟨?_, 3, by decide, by omega, ?_, by decide⟩
    · intro i hi1 hi2
      interval_cases i <;> decide
    · intro z hz hk
      have hz' : z = 5 ∨ z = 3 ∨ z = 2 ∨ z = 1 := by
        simpa [p] using hz
      omega

/-! ### Finite $q$-Pochhammer power series $(X; X)_k$ -/

/-- Finite $q$-Pochhammer power series $(X; X)_k = \prod_{i=0}^{k-1} (1 - X^{i+1}) \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def finiteQPoch (k : ℕ) : ℤ⟦X⟧ :=
  QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X : ℤ⟦X⟧) k

/-- Definitional unfolding of `finiteQPoch`. -/
theorem finiteQPoch_def (k : ℕ) :
    finiteQPoch k = QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X : ℤ⟦X⟧) k := by
  rfl

/-- Product representation $(X; X)_k = \prod_{i \in \mathrm{range}\, k} (1 - X^{i+1})$. -/
theorem finiteQPoch_eq_prod_range (k : ℕ) :
    finiteQPoch k = ∏ i ∈ Finset.range k, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) := by
  rw [finiteQPoch_def, QAnalogue.qPochhammer_self_eq_prod_range]

@[simp]
theorem finiteQPoch_zero : finiteQPoch 0 = 1 := by simp [finiteQPoch_def]

/-- Step recurrence $(X; X)_{k+1} = (X; X)_k (1 - X^{k+1})$. -/
theorem finiteQPoch_succ (k : ℕ) :
    finiteQPoch (k + 1) = finiteQPoch k * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) := by
  rw [finiteQPoch_eq_prod_range, finiteQPoch_eq_prod_range, Finset.prod_range_succ]

@[simp]
theorem constantCoeff_finiteQPoch (k : ℕ) : PowerSeries.constantCoeff (finiteQPoch k) = 1 := by
  rw [finiteQPoch_eq_prod_range, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Every finite $q$-Pochhammer series $(X; X)_k$ is a unit in $\mathbb{Z}\llbracket X
\rrbracket$. -/
theorem isUnit_finiteQPoch (k : ℕ) : IsUnit (finiteQPoch k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_finiteQPoch]
  exact isUnit_one

private theorem mk_restricted_le_mul_finiteQPoch (k : ℕ) :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : ℤ)) * finiteQPoch k = 1 := by
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (· ≤ k),
    tprod_eq_prod (s := Finset.range k) fun i hi ↦ by
      have : ¬ i + 1 ≤ k := by rw [Finset.mem_range] at hi; omega
      simp [this],
    finiteQPoch_eq_prod_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hik : i + 1 ≤ k := Finset.mem_range.mp hi
  simp only [hik, ↓reduceIte, pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- Generating series identity $(X; X)_k^{-1} = \sum_{n=0}^\infty p_{\le k}(n) X^n$. -/
theorem ringInverse_finiteQPoch_eq_mk (k : ℕ) :
    Ring.inverse (finiteQPoch k) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : ℤ) := by
  have h := mk_restricted_le_mul_finiteQPoch k
  calc Ring.inverse (finiteQPoch k)
      = ((PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : ℤ)) * finiteQPoch k) *
          Ring.inverse (finiteQPoch k) := by rw [h, one_mul]
    _ = (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : ℤ)) *
          (finiteQPoch k * Ring.inverse (finiteQPoch k)) := mul_assoc _ _ _
    _ = PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : ℤ) := by
          rw [Ring.mul_inverse_cancel _ (isUnit_finiteQPoch k), mul_one]

/-- Coefficient of $(X; X)_k^{-1}$ as the count of partitions of $n$ into parts $\le k$. -/
theorem coeff_ringInverse_finiteQPoch (k n : ℕ) :
    PowerSeries.coeff n (Ring.inverse (finiteQPoch k)) =
      (#(Nat.Partition.restricted n (· ≤ k)) : ℤ) := by
  rw [ringInverse_finiteQPoch_eq_mk, PowerSeries.coeff_mk]

/-- Conjugation duality between partitions of $n$ into parts $\le k$ and partitions with at most
$k$ parts. -/
theorem card_restricted_le_eq_card_parts_le (k n : ℕ) :
    #(Nat.Partition.restricted n (· ≤ k)) = #{p : n.Partition | p.parts.card ≤ k} := by
  refine Finset.card_equiv
    ⟨Nat.Partition.conjugate, Nat.Partition.conjugate,
      Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate⟩ fun p ↦ ?_
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_fn_mk, Nat.Partition.card_conjugate_parts]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ⟨fun h ↦ h _ (Nat.Partition.largestPart_mem_parts hn p),
      fun h a ha ↦ (Nat.Partition.le_largestPart_of_mem ha).trans h⟩

/-- Coefficient of $(X; X)_k^{-1}$ as the count of partitions of $n$ with at most $k$ parts. -/
theorem coeff_ringInverse_finiteQPoch_eq_card_parts_le (k n : ℕ) :
    PowerSeries.coeff n (Ring.inverse (finiteQPoch k)) =
      (#{p : n.Partition | p.parts.card ≤ k} : ℤ) := by
  rw [coeff_ringInverse_finiteQPoch, card_restricted_le_eq_card_parts_le]

end Papers.arxiv_2203_02061

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, "On the Erd\H{o}s-Tuza-Valtr
   Conjecture", arXiv:2206.04260, https://arxiv.org/abs/2206.04260. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2206_04260.Configuration

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Weak and Strong $(a, b)$-Gons, Freeness, and Set-Theoretic Erdős–Tuza–Valtr Conjectures

This module defines weak and strong $(a, b)$-gons, weak and strong $n$-gons, cap/cup/$n$-gon
freeness, admissible triplets, and the set-theoretic Erdős–Szekeres and Erdős–Tuza–Valtr extremal
numbers and conjectures on `Configuration V`:

1. **Weak and strong $(a, b)$-gons and $n$-gons**: `Configuration.IsWeakABGon`,
   `Configuration.HasWeakABGon`, `Configuration.IsWeakNGon`, `Configuration.HasWeakNGon`,
   `Configuration.IsStrongABGon`, `Configuration.HasStrongABGon`, `Configuration.IsStrongNGon`,
   `Configuration.HasStrongNGon`, together with implication lemmas and endpoint-pair conversions
   from `a`-caps and `b`-cups.
2. **Freeness and symmetry invariance**: `Configuration.IsCapFree`, `Configuration.IsCupFree`,
   `Configuration.IsWeakNGonFree`, `Configuration.IsStrongNGonFree`, restriction monotonicity,
   mirror-reflection (`Configuration.op`) invariance, and order-isomorphism
   (`Configuration.mapOrderIso`) invariance.
3. **Extremal numbers and conjectures**: `IsTriplet`, `setErdosSzekeresNumber`,
   `setErdosTuzaValtrNumber`, `SetErdosSzekeresConjecture`, `SetErdosTuzaValtrConjecture`, the
   index-shift identity `sum_Icc_choose_sub_two_eq`, and the base case
   `setErdosSzekeresNumber_two`.

## Main declarations

- `Papers.arxiv_2206_04260.Configuration.IsWeakABGon`,
  `Papers.arxiv_2206_04260.Configuration.HasWeakABGon`,
  `Papers.arxiv_2206_04260.Configuration.IsWeakNGon`,
  `Papers.arxiv_2206_04260.Configuration.HasWeakNGon`: weak $(a, b)$-gon and $n$-gon predicates.
- `Papers.arxiv_2206_04260.Configuration.IsStrongABGon`,
  `Papers.arxiv_2206_04260.Configuration.HasStrongABGon`,
  `Papers.arxiv_2206_04260.Configuration.IsStrongNGon`,
  `Papers.arxiv_2206_04260.Configuration.HasStrongNGon`: strong $(a, b)$-gon and $n$-gon
  predicates.
- `Papers.arxiv_2206_04260.Configuration.IsCapFree`,
  `Papers.arxiv_2206_04260.Configuration.IsCupFree`,
  `Papers.arxiv_2206_04260.Configuration.IsWeakNGonFree`,
  `Papers.arxiv_2206_04260.Configuration.IsStrongNGonFree`: freeness predicates and symmetry
  invariance under `Configuration.op` and `Configuration.mapOrderIso`.
- `Papers.arxiv_2206_04260.IsTriplet`,
  `Papers.arxiv_2206_04260.setErdosSzekeresNumber`,
  `Papers.arxiv_2206_04260.setErdosTuzaValtrNumber`,
  `Papers.arxiv_2206_04260.SetErdosSzekeresConjecture`,
  `Papers.arxiv_2206_04260.SetErdosTuzaValtrConjecture`,
  `Papers.arxiv_2206_04260.sum_Icc_choose_sub_two_eq`,
  `Papers.arxiv_2206_04260.setErdosSzekeresNumber_two`: admissible triplets, extremal numbers, and
  set-theoretic conjecture statements.

## Source correspondence

- Section `\label{sec:set}`: `Configuration.IsWeakABGon`, `Configuration.IsWeakNGon`,
  `Configuration.IsStrongABGon`, `Configuration.IsStrongNGon`, `Configuration.IsCapFree`,
  `Configuration.IsCupFree`, `Configuration.IsWeakNGonFree`, `Configuration.IsStrongNGonFree`.
- `\label{conj:es-set}`: `setErdosSzekeresNumber`, `SetErdosSzekeresConjecture`,
  `setErdosSzekeresNumber_two`.
- `\label{conj:main-conj}`: `IsTriplet`, `setErdosTuzaValtrNumber`,
  `SetErdosTuzaValtrConjecture`, `sum_Icc_choose_sub_two_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_04260

/-! ### Weak and strong $(a, b)$-gons, $n$-gons, and freeness -/

section GonsAndFreeness

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- `(C₁, C₂)` forms a weak `(a, b)`-gon in `S` when `C₁` is an `a`-cap and `C₂` is a `b`-cup
sharing the same left and right endpoints. -/
def Configuration.IsWeakABGon (S : Configuration V) (a b : ℕ) (C₁ C₂ : Finset V) : Prop :=
  ∃ x y : V, S.IsCapFromTo a x y C₁ ∧ S.IsCupFromTo b x y C₂

/-- `S` contains a weak `(a, b)`-gon. -/
def Configuration.HasWeakABGon (S : Configuration V) (a b : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset V, S.IsWeakABGon a b C₁ C₂

/-- `(C₁, C₂)` forms a weak `n`-gon in `S` when it is a weak `(a, b)`-gon with `a + b = n + 2`. -/
def Configuration.IsWeakNGon (S : Configuration V) (n : ℕ) (C₁ C₂ : Finset V) : Prop :=
  ∃ a b : ℕ, a + b = n + 2 ∧ S.IsWeakABGon a b C₁ C₂

/-- `S` contains a weak `n`-gon. -/
def Configuration.HasWeakNGon (S : Configuration V) (n : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset V, S.IsWeakNGon n C₁ C₂

/-- `(C₁, C₂)` forms a strong `(a, b)`-gon in `S` when `C₁` is an `a`-cap from `x` to `y`, `C₂` is
a `b`-cup from `x` to `y`, and `C₁ ∩ C₂ = {x, y}`. -/
def Configuration.IsStrongABGon (S : Configuration V) (a b : ℕ) (C₁ C₂ : Finset V) : Prop :=
  ∃ x y : V, S.IsCapFromTo a x y C₁ ∧ S.IsCupFromTo b x y C₂ ∧ C₁ ∩ C₂ = {x, y}

/-- `S` contains a strong `(a, b)`-gon. -/
def Configuration.HasStrongABGon (S : Configuration V) (a b : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset V, S.IsStrongABGon a b C₁ C₂

/-- `(C₁, C₂)` forms a strong `n`-gon in `S` when it is a strong `(a, b)`-gon with
`a + b = n + 2`. -/
def Configuration.IsStrongNGon (S : Configuration V) (n : ℕ) (C₁ C₂ : Finset V) : Prop :=
  ∃ a b : ℕ, a + b = n + 2 ∧ S.IsStrongABGon a b C₁ C₂

/-- `S` contains a strong `n`-gon. -/
def Configuration.HasStrongNGon (S : Configuration V) (n : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset V, S.IsStrongNGon n C₁ C₂

@[grind =] lemma Configuration.isWeakABGon_iff {S : Configuration V} {a b : ℕ}
    {C₁ C₂ : Finset V} :
    S.IsWeakABGon a b C₁ C₂ ↔ ∃ x y : V, S.IsCapFromTo a x y C₁ ∧ S.IsCupFromTo b x y C₂ := by rfl
@[grind =] lemma Configuration.hasWeakABGon_iff {S : Configuration V} {a b : ℕ} :
    S.HasWeakABGon a b ↔ ∃ C₁ C₂ : Finset V, S.IsWeakABGon a b C₁ C₂ := by rfl
@[grind =] lemma Configuration.isWeakNGon_iff {S : Configuration V} {n : ℕ}
    {C₁ C₂ : Finset V} :
    S.IsWeakNGon n C₁ C₂ ↔ ∃ a b : ℕ, a + b = n + 2 ∧ S.IsWeakABGon a b C₁ C₂ := by rfl
@[grind =] lemma Configuration.hasWeakNGon_iff {S : Configuration V} {n : ℕ} :
    S.HasWeakNGon n ↔ ∃ C₁ C₂ : Finset V, S.IsWeakNGon n C₁ C₂ := by rfl
@[grind =] lemma Configuration.isStrongABGon_iff {S : Configuration V} {a b : ℕ}
    {C₁ C₂ : Finset V} : S.IsStrongABGon a b C₁ C₂ ↔
      ∃ x y : V, S.IsCapFromTo a x y C₁ ∧ S.IsCupFromTo b x y C₂ ∧ C₁ ∩ C₂ = {x, y} := by rfl
@[grind =] lemma Configuration.hasStrongABGon_iff {S : Configuration V} {a b : ℕ} :
    S.HasStrongABGon a b ↔ ∃ C₁ C₂ : Finset V, S.IsStrongABGon a b C₁ C₂ := by rfl
@[grind =] lemma Configuration.isStrongNGon_iff {S : Configuration V} {n : ℕ}
    {C₁ C₂ : Finset V} :
    S.IsStrongNGon n C₁ C₂ ↔ ∃ a b : ℕ, a + b = n + 2 ∧ S.IsStrongABGon a b C₁ C₂ := by rfl
@[grind =] lemma Configuration.hasStrongNGon_iff {S : Configuration V} {n : ℕ} :
    S.HasStrongNGon n ↔ ∃ C₁ C₂ : Finset V, S.IsStrongNGon n C₁ C₂ := by rfl

lemma Configuration.IsStrongABGon.isWeakABGon {S : Configuration V} {a b : ℕ} {C₁ C₂ : Finset V}
    (h : S.IsStrongABGon a b C₁ C₂) : S.IsWeakABGon a b C₁ C₂ :=
  let ⟨x, y, h₁, h₂, _⟩ := h; ⟨x, y, h₁, h₂⟩
lemma Configuration.HasStrongABGon.hasWeakABGon {S : Configuration V} {a b : ℕ}
    (h : S.HasStrongABGon a b) : S.HasWeakABGon a b :=
  let ⟨C₁, C₂, hg⟩ := h; ⟨C₁, C₂, hg.isWeakABGon⟩
lemma Configuration.IsStrongNGon.isWeakNGon {S : Configuration V} {n : ℕ} {C₁ C₂ : Finset V}
    (h : S.IsStrongNGon n C₁ C₂) : S.IsWeakNGon n C₁ C₂ :=
  let ⟨a, b, hab, hg⟩ := h; ⟨a, b, hab, hg.isWeakABGon⟩
lemma Configuration.HasStrongNGon.hasWeakNGon {S : Configuration V} {n : ℕ}
    (h : S.HasStrongNGon n) : S.HasWeakNGon n :=
  let ⟨C₁, C₂, hg⟩ := h; ⟨C₁, C₂, hg.isWeakNGon⟩
lemma Configuration.HasWeakABGon.hasWeakNGon {S : Configuration V} {a b n : ℕ}
    (h : S.HasWeakABGon a b) (hab : a + b = n + 2) : S.HasWeakNGon n :=
  let ⟨C₁, C₂, hg⟩ := h; ⟨C₁, C₂, a, b, hab, hg⟩
lemma Configuration.HasWeakABGon.hasWeakNGon_of_three_sub_one {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (h : S.HasWeakABGon 3 (n - 1)) : S.HasWeakNGon n := h.hasWeakNGon (by omega)

private lemma min'_max'_pair_of_lt {x y : V} (hxy : x < y) :
    ∃ hne : ({x, y} : Finset V).Nonempty,
      ({x, y} : Finset V).min' hne = x ∧ ({x, y} : Finset V).max' hne = y := by
  have hne : ({x, y} : Finset V).Nonempty := Finset.insert_nonempty x {y}
  refine ⟨hne, (Finset.min'_eq_iff _ hne x).mpr ⟨by simp, fun w hw ↦ ?_⟩,
    (Finset.max'_eq_iff _ hne y).mpr ⟨by simp, fun w hw ↦ ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exacts [le_rfl, hxy.le]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exacts [hxy.le, le_rfl]

/-- Every `n`-cap (`2 ≤ n`) in `S` forms a strong `(n, 2)`-gon with its endpoint pair, hence yields
`S.HasStrongNGon n`. -/
lemma Configuration.IsACap.hasStrongNGon {S : Configuration V} {n : ℕ}
    {C : Finset V} (hC : S.IsACap n C) (hn : 2 ≤ n) : S.HasStrongNGon n := by
  have hne := hC.nonempty
  have hxy : C.min' hne < C.max' hne := min'_lt_max'_of_two_le_card hne (hC.card_eq ▸ hn)
  have hpair : S.IsCupFromTo 2 (C.min' hne) (C.max' hne) {C.min' hne, C.max' hne} :=
    isCupFromTo_iff.mpr
      ⟨S.isACup_two_pair (hC.subset (C.min'_mem hne)) (hC.subset (C.max'_mem hne)) hxy,
        min'_max'_pair_of_lt hxy⟩
  exact ⟨C, {C.min' hne, C.max' hne}, n, 2, rfl, C.min' hne, C.max' hne,
    isCapFromTo_iff.mpr ⟨hC, hne, rfl, rfl⟩, hpair,
    Finset.inter_eq_right.mpr (subset_pair (C.min'_mem hne) (C.max'_mem hne))⟩

/-- Every `n`-cup (`2 ≤ n`) in `S` forms a strong `(2, n)`-gon with its endpoint pair, hence yields
`S.HasStrongNGon n`. -/
lemma Configuration.IsACup.hasStrongNGon {S : Configuration V} {n : ℕ}
    {C : Finset V} (hC : S.IsACup n C) (hn : 2 ≤ n) : S.HasStrongNGon n := by
  have hne := hC.nonempty
  have hxy : C.min' hne < C.max' hne := min'_lt_max'_of_two_le_card hne (hC.card_eq ▸ hn)
  have hpair : S.IsCapFromTo 2 (C.min' hne) (C.max' hne) {C.min' hne, C.max' hne} :=
    isCapFromTo_iff.mpr
      ⟨S.isACap_two_pair (hC.subset (C.min'_mem hne)) (hC.subset (C.max'_mem hne)) hxy,
        min'_max'_pair_of_lt hxy⟩
  exact ⟨{C.min' hne, C.max' hne}, C, 2, n, by omega, C.min' hne, C.max' hne, hpair,
    isCupFromTo_iff.mpr ⟨hC, hne, rfl, rfl⟩,
    Finset.inter_eq_left.mpr (subset_pair (C.min'_mem hne) (C.max'_mem hne))⟩

lemma Configuration.IsACap.hasWeakNGon {S : Configuration V} {n : ℕ} {C : Finset V}
    (hC : S.IsACap n C) (hn : 2 ≤ n) : S.HasWeakNGon n := (hC.hasStrongNGon hn).hasWeakNGon
lemma Configuration.IsACup.hasWeakNGon {S : Configuration V} {n : ℕ} {C : Finset V}
    (hC : S.IsACup n C) (hn : 2 ≤ n) : S.HasWeakNGon n := (hC.hasStrongNGon hn).hasWeakNGon

lemma Configuration.op_hasWeakABGon_iff {S : Configuration V} {a b : ℕ} :
    S.op.HasWeakABGon a b ↔ S.HasWeakABGon a b := by
  constructor
  · rintro ⟨C₁, C₂, x, y, h₁, h₂⟩
    let D₁ := C₁.map OrderDual.ofDual.toEmbedding; let D₂ := C₂.map OrderDual.ofDual.toEmbedding
    have hD₁ : finsetOp D₁ = C₁ := finsetOp_map_ofDual C₁
    have hD₂ : finsetOp D₂ = C₂ := finsetOp_map_ofDual C₂
    rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← hD₁] at h₁
    rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← hD₂] at h₂
    exact ⟨D₁, D₂, OrderDual.ofDual y, OrderDual.ofDual x,
      S.op_isCapFromTo_finsetOp_iff.mp h₁, S.op_isCupFromTo_finsetOp_iff.mp h₂⟩
  · rintro ⟨C₁, C₂, x, y, h₁, h₂⟩
    exact ⟨finsetOp C₁, finsetOp C₂, OrderDual.toDual y, OrderDual.toDual x,
      S.op_isCapFromTo_finsetOp_iff.mpr h₁, S.op_isCupFromTo_finsetOp_iff.mpr h₂⟩

lemma Configuration.op_hasWeakNGon_iff {S : Configuration V} {n : ℕ} :
    S.op.HasWeakNGon n ↔ S.HasWeakNGon n :=
  ⟨fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := S.op_hasWeakABGon_iff.mp ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩,
   fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := S.op_hasWeakABGon_iff.mpr ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩⟩

lemma Configuration.op_hasStrongABGon_iff {S : Configuration V} {a b : ℕ} :
    S.op.HasStrongABGon a b ↔ S.HasStrongABGon a b := by
  constructor
  · rintro ⟨C₁, C₂, x, y, h₁, h₂, hinter⟩
    let D₁ := C₁.map OrderDual.ofDual.toEmbedding; let D₂ := C₂.map OrderDual.ofDual.toEmbedding
    have hD₁ : finsetOp D₁ = C₁ := finsetOp_map_ofDual C₁
    have hD₂ : finsetOp D₂ = C₂ := finsetOp_map_ofDual C₂
    have hint : D₁ ∩ D₂ = {OrderDual.ofDual y, OrderDual.ofDual x} := by
      apply finsetOp_inj.mp; rw [finsetOp_inter, hD₁, hD₂, hinter]; ext z; simp [or_comm]
    rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← hD₁] at h₁
    rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← hD₂] at h₂
    exact ⟨D₁, D₂, OrderDual.ofDual y, OrderDual.ofDual x,
      S.op_isCapFromTo_finsetOp_iff.mp h₁, S.op_isCupFromTo_finsetOp_iff.mp h₂, hint⟩
  · rintro ⟨C₁, C₂, x, y, h₁, h₂, hinter⟩
    have hint : finsetOp C₁ ∩ finsetOp C₂ = {OrderDual.toDual y, OrderDual.toDual x} := by
      rw [← finsetOp_inter, hinter]; ext z; simp [← OrderDual.ofDual_inj, or_comm]
    exact ⟨finsetOp C₁, finsetOp C₂, OrderDual.toDual y, OrderDual.toDual x,
      S.op_isCapFromTo_finsetOp_iff.mpr h₁, S.op_isCupFromTo_finsetOp_iff.mpr h₂, hint⟩

lemma Configuration.op_hasStrongNGon_iff {S : Configuration V} {n : ℕ} :
    S.op.HasStrongNGon n ↔ S.HasStrongNGon n :=
  ⟨fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := S.op_hasStrongABGon_iff.mp ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩,
   fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := S.op_hasStrongABGon_iff.mpr ⟨C₁, C₂, hg⟩; ⟨D₁, D₂, a, b, hab, hg'⟩⟩

lemma Configuration.mapOrderIso_hasWeakABGon_iff (e : V ≃o W) {S : Configuration V}
    {a b : ℕ} : (S.mapOrderIso e).HasWeakABGon a b ↔ S.HasWeakABGon a b := by
  constructor
  · rintro ⟨C₁, C₂, x, y, h₁, h₂⟩
    let D₁ := C₁.map e.symm.toEquiv.toEmbedding; let D₂ := C₂.map e.symm.toEquiv.toEmbedding
    have hD₁ : D₁.map e.toEquiv.toEmbedding = C₁ := by ext z; simp [D₁]
    have hD₂ : D₂.map e.toEquiv.toEmbedding = C₂ := by ext z; simp [D₂]
    refine ⟨D₁, D₂, e.symm x, e.symm y, ?_, ?_⟩
    · apply (S.mapOrderIso_isCapFromTo_map_iff e).mp; simpa [hD₁] using h₁
    · apply (S.mapOrderIso_isCupFromTo_map_iff e).mp; simpa [hD₂] using h₂
  · rintro ⟨C₁, C₂, x, y, h₁, h₂⟩
    exact ⟨C₁.map e.toEquiv.toEmbedding, C₂.map e.toEquiv.toEmbedding, e x, e y,
      (S.mapOrderIso_isCapFromTo_map_iff e).mpr h₁, (S.mapOrderIso_isCupFromTo_map_iff e).mpr h₂⟩

lemma Configuration.mapOrderIso_hasWeakNGon_iff (e : V ≃o W) {S : Configuration V}
    {n : ℕ} : (S.mapOrderIso e).HasWeakNGon n ↔ S.HasWeakNGon n :=
  ⟨fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := (S.mapOrderIso_hasWeakABGon_iff e).mp ⟨C₁, C₂, hg⟩
     ⟨D₁, D₂, a, b, hab, hg'⟩,
   fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := (S.mapOrderIso_hasWeakABGon_iff e).mpr ⟨C₁, C₂, hg⟩
     ⟨D₁, D₂, a, b, hab, hg'⟩⟩

private lemma inter_map_orderIso_eq_pair {e : V ≃o W} {C₁ C₂ : Finset V} {x y : V}
    (h : C₁ ∩ C₂ = {x, y}) :
    C₁.map e.toEquiv.toEmbedding ∩ C₂.map e.toEquiv.toEmbedding = {e x, e y} := by
  ext z; simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩
    have hvu : v = u := e.injective (hv_eq.trans hu_eq.symm)
    rw [hvu] at hv
    have huv : u ∈ C₁ ∩ C₂ := Finset.mem_inter.mpr ⟨hu, hv⟩
    rw [h, Finset.mem_insert, Finset.mem_singleton] at huv
    rcases huv with rfl | rfl
    · exact .inl hu_eq.symm
    · exact .inr hu_eq.symm
  · have hx : x ∈ C₁ ∩ C₂ := h ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ C₁ ∩ C₂ := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    rintro (rfl | rfl)
    · exact ⟨⟨x, (Finset.mem_inter.mp hx).1, rfl⟩, ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩⟩
    · exact ⟨⟨y, (Finset.mem_inter.mp hy).1, rfl⟩, ⟨y, (Finset.mem_inter.mp hy).2, rfl⟩⟩

lemma Configuration.mapOrderIso_hasStrongABGon_iff (e : V ≃o W) {S : Configuration V}
    {a b : ℕ} : (S.mapOrderIso e).HasStrongABGon a b ↔ S.HasStrongABGon a b := by
  constructor
  · rintro ⟨C₁, C₂, x, y, h₁, h₂, hinter⟩
    let D₁ := C₁.map e.symm.toEquiv.toEmbedding; let D₂ := C₂.map e.symm.toEquiv.toEmbedding
    have hD₁ : D₁.map e.toEquiv.toEmbedding = C₁ := by ext z; simp [D₁]
    have hD₂ : D₂.map e.toEquiv.toEmbedding = C₂ := by ext z; simp [D₂]
    refine ⟨D₁, D₂, e.symm x, e.symm y, ?_, ?_, inter_map_orderIso_eq_pair hinter⟩
    · apply (S.mapOrderIso_isCapFromTo_map_iff e).mp; simpa [hD₁] using h₁
    · apply (S.mapOrderIso_isCupFromTo_map_iff e).mp; simpa [hD₂] using h₂
  · rintro ⟨C₁, C₂, x, y, h₁, h₂, hinter⟩
    exact ⟨C₁.map e.toEquiv.toEmbedding, C₂.map e.toEquiv.toEmbedding, e x, e y,
      (S.mapOrderIso_isCapFromTo_map_iff e).mpr h₁,
      (S.mapOrderIso_isCupFromTo_map_iff e).mpr h₂, inter_map_orderIso_eq_pair hinter⟩

lemma Configuration.mapOrderIso_hasStrongNGon_iff (e : V ≃o W) {S : Configuration V}
    {n : ℕ} : (S.mapOrderIso e).HasStrongNGon n ↔ S.HasStrongNGon n :=
  ⟨fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := (S.mapOrderIso_hasStrongABGon_iff e).mp ⟨C₁, C₂, hg⟩
     ⟨D₁, D₂, a, b, hab, hg'⟩,
   fun ⟨C₁, C₂, a, b, hab, hg⟩ ↦
     let ⟨D₁, D₂, hg'⟩ := (S.mapOrderIso_hasStrongABGon_iff e).mpr ⟨C₁, C₂, hg⟩
     ⟨D₁, D₂, a, b, hab, hg'⟩⟩

/-- `S` is `a`-cap free when it contains no `a`-cap. -/
def Configuration.IsCapFree (S : Configuration V) (a : ℕ) : Prop := ¬ ∃ C, S.IsACap a C

/-- `S` is `b`-cup free when it contains no `b`-cup. -/
def Configuration.IsCupFree (S : Configuration V) (b : ℕ) : Prop := ¬ ∃ C, S.IsACup b C

/-- `S` is weak `n`-gon free when it contains no weak `n`-gon. -/
def Configuration.IsWeakNGonFree (S : Configuration V) (n : ℕ) : Prop := ¬ S.HasWeakNGon n

/-- `S` is strong `n`-gon free when it contains no strong `n`-gon. -/
def Configuration.IsStrongNGonFree (S : Configuration V) (n : ℕ) : Prop := ¬ S.HasStrongNGon n

@[grind =] lemma Configuration.isCapFree_iff {S : Configuration V} {a : ℕ} :
    S.IsCapFree a ↔ ¬ ∃ C, S.IsACap a C := by rfl
@[grind =] lemma Configuration.isCupFree_iff {S : Configuration V} {b : ℕ} :
    S.IsCupFree b ↔ ¬ ∃ C, S.IsACup b C := by rfl
@[grind =] lemma Configuration.isWeakNGonFree_iff {S : Configuration V} {n : ℕ} :
    S.IsWeakNGonFree n ↔ ¬ S.HasWeakNGon n := by rfl
@[grind =] lemma Configuration.isStrongNGonFree_iff {S : Configuration V} {n : ℕ} :
    S.IsStrongNGonFree n ↔ ¬ S.HasStrongNGon n := by rfl

lemma Configuration.IsCapFree.restrict {S : Configuration V} {a : ℕ}
    (h : S.IsCapFree a) (S' : Finset V) : (S.restrict S').IsCapFree a :=
  fun ⟨C, hC⟩ ↦ h ⟨C, (S.restrict_isACap_iff.mp hC).2⟩
lemma Configuration.IsCupFree.restrict {S : Configuration V} {b : ℕ}
    (h : S.IsCupFree b) (S' : Finset V) : (S.restrict S').IsCupFree b :=
  fun ⟨C, hC⟩ ↦ h ⟨C, (S.restrict_isACup_iff.mp hC).2⟩
lemma Configuration.IsWeakNGonFree.restrict {S : Configuration V} {n : ℕ}
    (h : S.IsWeakNGonFree n) (S' : Finset V) : (S.restrict S').IsWeakNGonFree n :=
  fun ⟨C₁, C₂, a, b, hab, x, y, h₁, h₂⟩ ↦
    h ⟨C₁, C₂, a, b, hab, x, y, (S.restrict_isCapFromTo_iff.mp h₁).2,
      (S.restrict_isCupFromTo_iff.mp h₂).2⟩
lemma Configuration.IsStrongNGonFree.restrict {S : Configuration V} {n : ℕ}
    (h : S.IsStrongNGonFree n) (S' : Finset V) : (S.restrict S').IsStrongNGonFree n :=
  fun ⟨C₁, C₂, a, b, hab, x, y, h₁, h₂, hint⟩ ↦
    h ⟨C₁, C₂, a, b, hab, x, y, (S.restrict_isCapFromTo_iff.mp h₁).2,
      (S.restrict_isCupFromTo_iff.mp h₂).2, hint⟩

lemma Configuration.op_isCapFree_iff {S : Configuration V} {a : ℕ} :
    S.op.IsCapFree a ↔ S.IsCapFree a :=
  ⟨fun h ⟨C, hC⟩ ↦ h ⟨finsetOp C, S.op_isACap_finsetOp_iff.mpr hC⟩, fun h ⟨C, hC⟩ ↦ by
    let D := C.map OrderDual.ofDual.toEmbedding
    have hD : finsetOp D = C := finsetOp_map_ofDual C
    exact h ⟨D, S.op_isACap_finsetOp_iff.mp (hD.symm ▸ hC)⟩⟩

lemma Configuration.op_isCupFree_iff {S : Configuration V} {b : ℕ} :
    S.op.IsCupFree b ↔ S.IsCupFree b :=
  ⟨fun h ⟨C, hC⟩ ↦ h ⟨finsetOp C, S.op_isACup_finsetOp_iff.mpr hC⟩, fun h ⟨C, hC⟩ ↦ by
    let D := C.map OrderDual.ofDual.toEmbedding
    have hD : finsetOp D = C := finsetOp_map_ofDual C
    exact h ⟨D, S.op_isACup_finsetOp_iff.mp (hD.symm ▸ hC)⟩⟩

lemma Configuration.op_isWeakNGonFree_iff {S : Configuration V} {n : ℕ} :
    S.op.IsWeakNGonFree n ↔ S.IsWeakNGonFree n := not_congr S.op_hasWeakNGon_iff
lemma Configuration.op_isStrongNGonFree_iff {S : Configuration V} {n : ℕ} :
    S.op.IsStrongNGonFree n ↔ S.IsStrongNGonFree n := not_congr S.op_hasStrongNGon_iff

lemma Configuration.mapOrderIso_isCapFree_iff (e : V ≃o W) {S : Configuration V} {a : ℕ} :
    (S.mapOrderIso e).IsCapFree a ↔ S.IsCapFree a :=
  ⟨fun h ⟨C, hC⟩ ↦ h ⟨C.map e.toEquiv.toEmbedding, (S.mapOrderIso_isACap_map_iff e).mpr hC⟩,
   fun h ⟨C, hC⟩ ↦ by
     let D := C.map e.symm.toEquiv.toEmbedding
     have hD : D.map e.toEquiv.toEmbedding = C := by ext x; simp [D]
     exact h ⟨D, (S.mapOrderIso_isACap_map_iff e).mp (hD.symm ▸ hC)⟩⟩

lemma Configuration.mapOrderIso_isCupFree_iff (e : V ≃o W) {S : Configuration V} {b : ℕ} :
    (S.mapOrderIso e).IsCupFree b ↔ S.IsCupFree b :=
  ⟨fun h ⟨C, hC⟩ ↦ h ⟨C.map e.toEquiv.toEmbedding, (S.mapOrderIso_isACup_map_iff e).mpr hC⟩,
   fun h ⟨C, hC⟩ ↦ by
     let D := C.map e.symm.toEquiv.toEmbedding
     have hD : D.map e.toEquiv.toEmbedding = C := by ext x; simp [D]
     exact h ⟨D, (S.mapOrderIso_isACup_map_iff e).mp (hD.symm ▸ hC)⟩⟩

lemma Configuration.mapOrderIso_isWeakNGonFree_iff (e : V ≃o W) {S : Configuration V}
    {n : ℕ} : (S.mapOrderIso e).IsWeakNGonFree n ↔ S.IsWeakNGonFree n :=
  not_congr (S.mapOrderIso_hasWeakNGon_iff e)
lemma Configuration.mapOrderIso_isStrongNGonFree_iff (e : V ≃o W) {S : Configuration V}
    {n : ℕ} : (S.mapOrderIso e).IsStrongNGonFree n ↔ S.IsStrongNGonFree n :=
  not_congr (S.mapOrderIso_hasStrongNGon_iff e)

end GonsAndFreeness

/-! ### Triplets, extremal numbers, and set-theoretic Erdős–Tuza–Valtr conjectures -/

section Conjectures

/-- Admissible parameter triplet `(n, a, b)` satisfying `2 ≤ a, b ≤ n ≤ a + b - 2`. -/
def IsTriplet (n a b : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ a ≤ n ∧ b ≤ n ∧ n ≤ a + b - 2

lemma isTriplet_def (n a b : ℕ) :
    IsTriplet n a b ↔ 2 ≤ a ∧ 2 ≤ b ∧ a ≤ n ∧ b ≤ n ∧ n ≤ a + b - 2 := by rfl
@[grind =] lemma isTriplet_iff {n a b : ℕ} :
    IsTriplet n a b ↔ 2 ≤ a ∧ 2 ≤ b ∧ a ≤ n ∧ b ≤ n ∧ n ≤ a + b - 2 := by rfl

/-- The set-theoretic Erdős–Szekeres extremal number $\widehat{N}(n)$: the maximum size of a weak
`n`-gon free configuration. -/
noncomputable def setErdosSzekeresNumber (n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ S : Configuration (Fin k), S.verts = Finset.univ ∧ S.IsWeakNGonFree n }

/-- Unfolding equality for `setErdosSzekeresNumber`. -/
lemma setErdosSzekeresNumber_def (n : ℕ) :
    setErdosSzekeresNumber n =
      sSup { k : ℕ | ∃ S : Configuration (Fin k), S.verts = Finset.univ ∧ S.IsWeakNGonFree n } := by
  rfl

/-- The set-theoretic Erdős–Tuza–Valtr extremal number $\widehat{N}(n, a, b)$: the maximum size of
a configuration that is simultaneously weak `n`-gon free, `a`-cap free, and `b`-cup free. -/
noncomputable def setErdosTuzaValtrNumber (n a b : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ S : Configuration (Fin k),
    S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b }

/-- Unfolding equality for `setErdosTuzaValtrNumber`. -/
lemma setErdosTuzaValtrNumber_def (n a b : ℕ) :
    setErdosTuzaValtrNumber n a b =
      sSup { k : ℕ | ∃ S : Configuration (Fin k),
        S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b } := by
  rfl

/-- Set-theoretic Erdős–Szekeres conjecture: for all $n \ge 2$, the maximum size of a weak $n$-gon
free configuration is $2^{n - 2}$. -/
def SetErdosSzekeresConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → setErdosSzekeresNumber n = 2 ^ (n - 2)

lemma setErdosSzekeresConjecture_def :
    SetErdosSzekeresConjecture ↔ ∀ n : ℕ, 2 ≤ n → setErdosSzekeresNumber n = 2 ^ (n - 2) := by rfl
@[grind =] lemma setErdosSzekeresConjecture_iff :
    SetErdosSzekeresConjecture ↔ ∀ n : ℕ, 2 ≤ n → setErdosSzekeresNumber n = 2 ^ (n - 2) := by rfl

/-- Set-theoretic Erdős–Tuza–Valtr conjecture: for every admissible triplet $(n, a, b)$,
$\widehat{N}(n, a, b) = \sum_{i = n + 2 - b}^{a} \binom{n - 2}{i - 2}$. -/
def SetErdosTuzaValtrConjecture : Prop :=
  ∀ n a b : ℕ, IsTriplet n a b →
    setErdosTuzaValtrNumber n a b = ∑ i ∈ Finset.Icc (n + 2 - b) a, (n - 2).choose (i - 2)

lemma setErdosTuzaValtrConjecture_def :
    SetErdosTuzaValtrConjecture ↔
      ∀ n a b : ℕ, IsTriplet n a b →
        setErdosTuzaValtrNumber n a b =
          ∑ i ∈ Finset.Icc (n + 2 - b) a, (n - 2).choose (i - 2) := by rfl
@[grind =] lemma setErdosTuzaValtrConjecture_iff :
    SetErdosTuzaValtrConjecture ↔
      ∀ n a b : ℕ, IsTriplet n a b →
        setErdosTuzaValtrNumber n a b =
          ∑ i ∈ Finset.Icc (n + 2 - b) a, (n - 2).choose (i - 2) := by rfl

/-- Index-shift identity matching the two binomial sum forms $\sum_{i = n + 2 - b}^{a}
\binom{n - 2}{i - 2}$ and $\sum_{j = n - b}^{a - 2} \binom{n - 2}{j}$ when $2 \le a$ and
$b \le n$. -/
theorem sum_Icc_choose_sub_two_eq {n a b : ℕ} (ha : 2 ≤ a) (hb : b ≤ n) :
    ∑ i ∈ Finset.Icc (n + 2 - b) a, (n - 2).choose (i - 2) =
      ∑ j ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose j := by
  refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Base-case verification $\widehat{N}(2) = 1$: a 1-vertex configuration has no weak 2-gon, while
every configuration of size at least 2 contains a 2-cap (hence a weak 2-gon). -/
theorem setErdosSzekeresNumber_two : setErdosSzekeresNumber 2 = 1 := by
  let A : Set ℕ := { k : ℕ | ∃ S : Configuration (Fin k),
    S.verts = Finset.univ ∧ S.IsWeakNGonFree 2 }
  change sSup A = 1
  have h1 : 1 ∈ A := by
    refine ⟨⟨Finset.univ, fun _ ↦ False, fun _ h ↦ h.elim⟩, rfl, ?_⟩
    rintro ⟨C₁, C₂, a, b, hab, _, _, hcap, hcup⟩
    have ha := hcap.pos; have hb := hcup.pos
    have hcard₁ : C₁.card ≤ 1 := by simpa using Finset.card_le_univ C₁
    have hcard₂ : C₂.card ≤ 1 := by simpa using Finset.card_le_univ C₂
    have : a ≤ 1 := hcap.card_eq ▸ hcard₁; have : b ≤ 1 := hcup.card_eq ▸ hcard₂
    omega
  have hub : ∀ k ∈ A, k ≤ 1 := by
    rintro k ⟨S, hverts, hfree⟩; by_contra hgt
    let x : Fin k := ⟨0, by omega⟩; let y : Fin k := ⟨1, by omega⟩
    exact hfree ((S.isACap_two_pair (hverts ▸ Finset.mem_univ x) (hverts ▸ Finset.mem_univ y)
      Nat.zero_lt_one).hasWeakNGon le_rfl)
  exact le_antisymm (csSup_le ⟨1, h1⟩ hub) (le_csSup ⟨1, hub⟩ h1)

end Conjectures

end Papers.arxiv_2206_04260

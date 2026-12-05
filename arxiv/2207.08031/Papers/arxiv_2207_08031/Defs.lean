module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LeeMetric.Basic
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases

/-!
# Definitions for Component-Wise Weight Functions, FWS, and MWS Codes

This module introduces the paper-specific definitions of Section 2 of Alderson–Morine
(`arXiv:2207.08031v3`) on top of the canonical coding carriers `TauCeti.LinearCode`,
`TauCeti.LinearCode.IsFullLength`, `Function.support`, `Matrix.generatedBy`,
`ZMod.leeWeight`, `InformationTheory.Coding.leeNorm`, and `hammingNorm`.

## Main declarations

* `Papers.arxiv_2207_08031.IsCoordWeight`, `coordWeight`, `elemWeightSet`, `maxElemWeight`:
  component-wise integer-valued weight functions, word weights, alphabet weight sets, and
  maximum nonzero alphabet weight $m$.
* `Papers.arxiv_2207_08031.weightSet`, `lineMaxWeightCard`, `IsFWS`, `IsMWS`:
  code weight sets $\mathrm{w}_\mu(\mathcal{C})$, maximum 1-dimensional weight-set cardinality
  $\Delta$, $\mu$-FWS codes, and $\mu$-MWS codes.
* `Papers.arxiv_2207_08031.maxWeightSetCardAtLen`, `maxWeightSetCard`, `minMWSLength`,
  `maxFWSLength`: extremal parameters $L_\mu(n, k, q)$, $L_\mu(k, q)$, $M(\mu, k, q)$, and
  $N(\mu, k, q)$.
* `Papers.arxiv_2207_08031.repeatColMatrix`, `repeatColCode`: generator matrices and
  reindexed codes built by repeating column vectors with prescribed multiplicities.

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex` (Section 2, lines 146–255):
  `defn: FWS codes general`, `defn: delta`,
  `prop: Maximum Weight Spectrum and Full Weight Spectrum Codes`,
  `defn: linear MWS codes general`, and extremal length definitions.
-/

public section

open Finset Function Matrix Set TauCeti

namespace Papers.arxiv_2207_08031

/-! ### 1. Component-wise weight functions and word weights -/

section CoordWeight

variable {A : Type*}

/-- A natural-number-valued alphabet weight function `w : A → ℕ` vanishes precisely at `0`. -/
def IsCoordWeight [Zero A] (w : A → ℕ) : Prop :=
  ∀ a : A, w a = 0 ↔ a = 0

/-- Definitional expansion of `IsCoordWeight`. -/
theorem isCoordWeight_def [Zero A] (w : A → ℕ) :
    IsCoordWeight w = (∀ a : A, w a = 0 ↔ a = 0) := by rfl

/-- Characterization of `IsCoordWeight`. -/
@[simp, grind =]
theorem isCoordWeight_iff [Zero A] {w : A → ℕ} :
    IsCoordWeight w ↔ ∀ a : A, w a = 0 ↔ a = 0 := by rfl

/-- A coordinate weight function maps `0` to `0`. -/
theorem IsCoordWeight.map_zero [Zero A] {w : A → ℕ} (hw : IsCoordWeight w) : w 0 = 0 :=
  ((isCoordWeight_iff.mp hw) 0).mpr rfl

/-- A coordinate weight function vanishes at `a` iff `a = 0`. -/
theorem IsCoordWeight.eq_zero_iff [Zero A] {w : A → ℕ} (hw : IsCoordWeight w) {a : A} :
    w a = 0 ↔ a = 0 := isCoordWeight_iff.mp hw a

/-- A coordinate weight function is strictly positive at nonzero elements. -/
theorem IsCoordWeight.pos_iff [Zero A] {w : A → ℕ} (hw : IsCoordWeight w) {a : A} :
    0 < w a ↔ a ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hw.eq_zero_iff]

/-- Every nonzero alphabet element has weight at least `1`. -/
theorem IsCoordWeight.one_le [Zero A] {w : A → ℕ} (hw : IsCoordWeight w) {a : A} (ha : a ≠ 0) :
    1 ≤ w a :=
  hw.pos_iff.mpr ha

/-- The Hamming alphabet indicator is a coordinate weight function. -/
theorem isCoordWeight_hamming [Zero A] [DecidableEq A] :
    IsCoordWeight (fun a : A ↦ if a = 0 then 0 else 1) := by
  rw [isCoordWeight_iff]
  intro a
  split_ifs with h <;> simp [h]

/-- Elementwise Lee weight on `ZMod q` (`q ≠ 0`) is a coordinate weight function. -/
theorem isCoordWeight_leeWeight {q : ℕ} [NeZero q] :
    IsCoordWeight (ZMod.leeWeight (q := q)) := by
  rw [isCoordWeight_iff]
  intro _
  exact ZMod.leeWeight_eq_zero_iff

/-- Elementwise Manhattan weight `ZMod.val` on `ZMod q` is a coordinate weight function. -/
theorem isCoordWeight_zmodVal {q : ℕ} :
    IsCoordWeight (ZMod.val (n := q)) := by
  rw [isCoordWeight_iff]
  intro _
  exact ZMod.val_eq_zero _

/-- The component-wise weight of a word `x : ι → A` induced by `w : A → ℕ`. -/
def coordWeight {ι : Type*} [Fintype ι] (w : A → ℕ) (x : ι → A) : ℕ :=
  ∑ i : ι, w (x i)

/-- Definitional formula for `coordWeight`. -/
theorem coordWeight_def {ι : Type*} [Fintype ι] (w : A → ℕ) (x : ι → A) :
    coordWeight w x = ∑ i : ι, w (x i) := by rfl

/-- Evaluation formula for `coordWeight`. -/
theorem coordWeight_apply {ι : Type*} [Fintype ι] (w : A → ℕ) (x : ι → A) :
    coordWeight w x = ∑ i : ι, w (x i) := by rfl

/-- The zero word has zero `coordWeight` whenever `w 0 = 0`. -/
theorem coordWeight_zero {ι : Type*} [Fintype ι] [Zero A] {w : A → ℕ} (hw0 : w 0 = 0) :
    coordWeight w (0 : ι → A) = 0 := by
  simp [coordWeight_apply, hw0]

/-- A word has `coordWeight w x = 0` iff `x = 0` when `w` is a coordinate weight function. -/
theorem coordWeight_eq_zero_iff {ι : Type*} [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {x : ι → A} :
    coordWeight w x = 0 ↔ x = 0 := by
  simp [coordWeight_apply, Finset.sum_eq_zero_iff, hw.eq_zero_iff, funext_iff]

/-- A word has positive `coordWeight` iff it is nonzero. -/
theorem coordWeight_pos_iff {ι : Type*} [Fintype ι] [Zero A] {w : A → ℕ}
    (hw : IsCoordWeight w) {x : ι → A} :
    0 < coordWeight w x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, coordWeight_eq_zero_iff hw]

/-- `coordWeight` for `ZMod.leeWeight` is literally `InformationTheory.Coding.leeNorm`. -/
@[simp]
theorem coordWeight_leeWeight {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) :
    coordWeight ZMod.leeWeight x = InformationTheory.Coding.leeNorm x := by
  rw [coordWeight_apply, InformationTheory.Coding.leeNorm_def]

/-- `coordWeight` for the Hamming indicator is literally `hammingNorm`. -/
@[simp]
theorem coordWeight_hamming {ι : Type*} [Fintype ι] [Zero A] [DecidableEq A] (x : ι → A) :
    coordWeight (fun a : A ↦ if a = 0 then 0 else 1) x = hammingNorm x := by
  simp [coordWeight_apply, hammingNorm, Finset.card_filter]

/-- Coordinate reindexing preserves `coordWeight`. -/
@[simp]
theorem coordWeight_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (w : A → ℕ)
    (e : κ ≃ ι) (x : ι → A) :
    coordWeight w (x ∘ e) = coordWeight w x := by
  simp only [coordWeight_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun i ↦ w (x i)

/-- Disjoint union concatenation adds `coordWeight`. -/
@[simp]
theorem coordWeight_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ] (w : A → ℕ)
    (x : ι → A) (y : κ → A) :
    coordWeight w (Sum.elim x y) = coordWeight w x + coordWeight w y := by
  simp [coordWeight_apply, Fintype.sum_sum_type]

/-- Hamming weight is at most `coordWeight w x` for any coordinate weight function `w`. -/
theorem hammingNorm_le_coordWeight {ι : Type*} [Fintype ι] [Zero A] [DecidableEq A]
    {w : A → ℕ} (hw : IsCoordWeight w) (x : ι → A) :
    hammingNorm x ≤ coordWeight w x := by
  rw [hammingNorm, coordWeight_apply, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [hi]
  · simp [hi, hw.one_le hi]

/-- The set of nonzero alphabet weights `w_μ(A) = {w a | a ≠ 0}`. -/
def elemWeightSet [Zero A] (w : A → ℕ) : Set ℕ :=
  w '' {a : A | a ≠ 0}

/-- Definitional formula for `elemWeightSet`. -/
theorem elemWeightSet_def [Zero A] (w : A → ℕ) :
    elemWeightSet w = w '' {a : A | a ≠ 0} := by rfl

/-- Membership in `elemWeightSet`. -/
@[simp, grind =]
theorem mem_elemWeightSet [Zero A] {w : A → ℕ} {d : ℕ} :
    d ∈ elemWeightSet w ↔ ∃ a : A, a ≠ 0 ∧ w a = d := by
  rw [elemWeightSet_def]; rfl

/-- `elemWeightSet w` is finite when `A` is finite. -/
theorem elemWeightSet_finite [Zero A] [Finite A] (w : A → ℕ) :
    (elemWeightSet w).Finite := by
  rw [elemWeightSet_def]
  exact (Set.toFinite _).image w

/-- `elemWeightSet w` is bounded above when `A` is finite. -/
theorem bddAbove_elemWeightSet [Zero A] [Finite A] (w : A → ℕ) :
    BddAbove (elemWeightSet w) :=
  (elemWeightSet_finite w).bddAbove

/-- Maximum nonzero alphabet weight `m = max w_μ(A)`. -/
noncomputable def maxElemWeight [Zero A] (w : A → ℕ) : ℕ :=
  sSup (elemWeightSet w)

/-- Definitional formula for `maxElemWeight`. -/
theorem maxElemWeight_def [Zero A] (w : A → ℕ) :
    maxElemWeight w = sSup (elemWeightSet w) := by rfl

/-- Every element weight `w a` is bounded above by `maxElemWeight w` when `A` is finite and
`w 0 = 0`. -/
theorem le_maxElemWeight [Zero A] [Finite A] {w : A → ℕ} (hw0 : w 0 = 0) (a : A) :
    w a ≤ maxElemWeight w := by
  rw [maxElemWeight_def]
  by_cases ha : a = 0
  · subst ha; simp [hw0]
  · exact le_csSup (bddAbove_elemWeightSet w) (mem_elemWeightSet.mpr ⟨a, ha, rfl⟩)

/-- Upper-bound characterization of `maxElemWeight w`. -/
theorem maxElemWeight_le_iff [Zero A] [Finite A] {w : A → ℕ} {m : ℕ} :
    maxElemWeight w ≤ m ↔ ∀ a : A, a ≠ 0 → w a ≤ m := by
  rw [maxElemWeight_def]
  constructor
  · intro hm a ha
    exact (le_csSup (bddAbove_elemWeightSet w) (mem_elemWeightSet.mpr ⟨a, ha, rfl⟩)).trans hm
  · intro h
    by_cases hne : (elemWeightSet w).Nonempty
    · refine csSup_le hne ?_
      rintro d ⟨a, ha, rfl⟩
      exact h a ha
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le m

/-- For a nontrivial finite alphabet, `1 ≤ maxElemWeight w`. -/
theorem one_le_maxElemWeight [Zero A] [Finite A] [Nontrivial A] {w : A → ℕ}
    (hw : IsCoordWeight w) :
    1 ≤ maxElemWeight w := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact (hw.one_le ha).trans (le_maxElemWeight hw.map_zero a)

/-- When `elemWeightSet w = Set.Icc 1 m` with `1 ≤ m`, `maxElemWeight w = m`. -/
theorem maxElemWeight_eq_of_elemWeightSet_eq_Icc [Zero A] {w : A → ℕ} {m : ℕ}
    (hm : 1 ≤ m) (h : elemWeightSet w = Set.Icc 1 m) :
    maxElemWeight w = m := by
  rw [maxElemWeight_def, h]
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.nonempty_Icc.mpr hm)
    (fun _ hx ↦ hx.2) (fun k hk ↦ ⟨m, ⟨hm, le_rfl⟩, hk⟩)

/-- `coordWeight w x` is at most `hammingNorm x * maxElemWeight w`. -/
theorem coordWeight_le_hammingNorm_mul [Zero A] [Finite A] [DecidableEq A] {ι : Type*}
    [Fintype ι] {w : A → ℕ} (hw0 : w 0 = 0) (x : ι → A) :
    coordWeight w x ≤ hammingNorm x * maxElemWeight w := by
  rw [coordWeight_apply, hammingNorm, Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [hi, hw0]
  · simp [hi, le_maxElemWeight hw0 (x i)]

/-- `coordWeight w x` is at most `Fintype.card ι * maxElemWeight w`. -/
theorem coordWeight_le_card_mul [Zero A] [Finite A] {ι : Type*} [Fintype ι]
    {w : A → ℕ} (hw0 : w 0 = 0) (x : ι → A) :
    coordWeight w x ≤ Fintype.card ι * maxElemWeight w := by
  classical
  exact (coordWeight_le_hammingNorm_mul hw0 x).trans
    (Nat.mul_le_mul_right _ hammingNorm_le_card_fintype)

end CoordWeight

/-! ### 2. Weight sets, FWS codes, MWS codes, and extremal length invariants -/

section WeightSpectrum

variable {A F ι : Type*}

/-- The `μ`-weight set `w_μ(C) = {w_μ(c) | c ∈ C \ {0}}` of a code `C ⊆ ι → A`. -/
def weightSet [Fintype ι] [Zero A] (w : A → ℕ) (C : Set (ι → A)) : Set ℕ :=
  coordWeight w '' (C \ {0})

/-- Definitional formula for `weightSet`. -/
theorem weightSet_def [Fintype ι] [Zero A] (w : A → ℕ) (C : Set (ι → A)) :
    weightSet w C = coordWeight w '' (C \ {0}) := by rfl

/-- Membership characterization for `weightSet`. -/
@[simp, grind =]
theorem mem_weightSet [Fintype ι] [Zero A] {w : A → ℕ} {C : Set (ι → A)} {d : ℕ} :
    d ∈ weightSet w C ↔ ∃ c ∈ C, c ≠ 0 ∧ coordWeight w c = d := by
  rw [weightSet_def]
  simp [Set.mem_sdiff, Set.mem_singleton_iff, and_assoc]

/-- Inclusion of codes induces inclusion of weight sets. -/
theorem weightSet_mono [Fintype ι] [Zero A] (w : A → ℕ) {C D : Set (ι → A)} (hCD : C ⊆ D) :
    weightSet w C ⊆ weightSet w D := by
  rw [weightSet_def, weightSet_def]
  exact Set.image_mono (Set.sdiff_subset_sdiff_left hCD)

/-- Every weight in `weightSet w C` lies in `[1, card ι * maxElemWeight w]`. -/
theorem weightSet_subset_Icc [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) (C : Set (ι → A)) :
    weightSet w C ⊆ Set.Icc 1 (Fintype.card ι * maxElemWeight w) := by
  rintro d hd
  obtain ⟨c, -, hc0, rfl⟩ := mem_weightSet.mp hd
  exact ⟨(coordWeight_pos_iff hw).mpr hc0, coordWeight_le_card_mul hw.map_zero c⟩

/-- `weightSet w C` is finite when `A` is finite and `w` is a coordinate weight function. -/
theorem weightSet_finite [Fintype ι] [Zero A] [Finite A] {w : A → ℕ}
    (hw : IsCoordWeight w) (C : Set (ι → A)) :
    (weightSet w C).Finite :=
  (Set.finite_Icc 1 (Fintype.card ι * maxElemWeight w)).subset (weightSet_subset_Icc hw C)

/-- `weightSet w C` is empty on an empty coordinate set. -/
@[simp]
theorem weightSet_of_isEmpty [Fintype ι] [IsEmpty ι] [Zero A] (w : A → ℕ) (C : Set (ι → A)) :
    weightSet w C = ∅ := by
  ext d
  simp only [mem_weightSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro c _ hc _
  exact hc (Subsingleton.elim c 0)

/-- The zero code has empty weight set. -/
theorem weightSet_bot [Fintype ι] [Semiring F] (w : F → ℕ) :
    weightSet w ((⊥ : LinearCode F ι) : Set (ι → F)) = ∅ := by
  ext d
  simp

/-- The singleton zero-word set has empty weight set. -/
@[simp]
theorem weightSet_singleton_zero [Fintype ι] [Zero A] (w : A → ℕ) :
    weightSet w ({0} : Set (ι → A)) = ∅ := by
  ext d
  simp

/-- `weightSet` of the ambient 1-coordinate word space equals `elemWeightSet`. -/
@[simp]
theorem weightSet_univ_fin_one [Zero A] (w : A → ℕ) :
    weightSet w (Set.univ : Set (Fin 1 → A)) = elemWeightSet w := by
  ext d
  simp only [mem_weightSet, Set.mem_univ, true_and, mem_elemWeightSet]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c 0, ?_, by simp [coordWeight_apply]⟩
    intro h0
    apply hc
    ext i
    fin_cases i
    exact h0
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ ↦ a, ?_, by simp [coordWeight_apply]⟩
    intro h0
    exact ha (congrFun h0 0)

/-- Coordinate reindexing preserves `weightSet` for linear codes. -/
@[simp]
theorem weightSet_reindex [Field F] [Fintype ι] {κ : Type*} [Fintype κ]
    (w : F → ℕ) (C : LinearCode F ι) (e : κ ≃ ι) :
    weightSet w (TauCeti.reindex C e : Set (κ → F)) = weightSet w (C : Set (ι → F)) := by
  ext d
  simp only [mem_weightSet, SetLike.mem_coe, TauCeti.mem_reindex]
  constructor
  · rintro ⟨y, ⟨x, hxC, hxy⟩, hy0, rfl⟩
    have hx0 : x ≠ 0 := by
      intro hx
      apply hy0
      ext j
      simpa [hx] using (hxy j).symm
    have hyeq : y = x ∘ e := funext fun j ↦ (hxy j).symm
    refine ⟨x, hxC, hx0, ?_⟩
    rw [hyeq, coordWeight_comp_equiv]
  · rintro ⟨x, hxC, hx0, rfl⟩
    refine ⟨x ∘ e, ⟨x, hxC, fun _ ↦ rfl⟩, ?_, coordWeight_comp_equiv w e x⟩
    intro hcomp
    apply hx0
    ext i
    simpa using congrFun hcomp (e.symm i)

/-- Maximum `μ`-weight set cardinality `Δ = max_{n ≥ k} {|w_μ(⟨u⟩)| | u ∈ F_q^n}` over all
1-dimensional subspaces of length `n ≥ k`. -/
noncomputable def lineMaxWeightCard (F : Type*) [Field F]
    (w : F → ℕ) (k : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (_ : k ≤ n) (u : Fin n → F),
    (weightSet w (Submodule.span F {u} : Set (Fin n → F))).ncard = d}

/-- Definitional formula for `lineMaxWeightCard`. -/
theorem lineMaxWeightCard_def (F : Type*) [Field F] (w : F → ℕ) (k : ℕ) :
    lineMaxWeightCard F w k =
      sSup {d : ℕ | ∃ (n : ℕ) (_ : k ≤ n) (u : Fin n → F),
        (weightSet w (Submodule.span F {u} : Set (Fin n → F))).ncard = d} := by rfl

/-- Any 1-dimensional subspace has weight set cardinality at most `Fintype.card F - 1`. -/
theorem ncard_weightSet_span_singleton_le [Field F] [Fintype F] [Fintype ι]
    (w : F → ℕ) (u : ι → F) :
    (weightSet w (Submodule.span F {u} : Set (ι → F))).ncard ≤ Fintype.card F - 1 := by
  classical
  have himg : weightSet w (Submodule.span F {u} : Set (ι → F)) ⊆
      (fun a : F ↦ coordWeight w (a • u)) '' {a : F | a ≠ 0} := by
    rintro d hd
    obtain ⟨c, hc, hc0, rfl⟩ := mem_weightSet.mp hd
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have ha : a ≠ 0 := by rintro rfl; exact hc0 (zero_smul F u)
    exact ⟨a, ha, rfl⟩
  calc
    (weightSet w (Submodule.span F {u} : Set (ι → F))).ncard
      ≤ ((fun a : F ↦ coordWeight w (a • u)) '' {a : F | a ≠ 0}).ncard :=
          Set.ncard_le_ncard himg (Set.toFinite _)
    _ ≤ ({a : F | a ≠ 0} : Set F).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card F - 1 := by
          rw [Set.ncard_eq_toFinset_card']
          have hset : ({a : F | a ≠ 0} : Set F).toFinset = Finset.univ.erase (0 : F) := by
            ext a; simp
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- `lineMaxWeightCard F w k` is bounded above by `Fintype.card F - 1`. -/
theorem lineMaxWeightCard_le_card_sub_one (F : Type*) [Field F] [Fintype F]
    (w : F → ℕ) (k : ℕ) :
    lineMaxWeightCard F w k ≤ Fintype.card F - 1 := by
  rw [lineMaxWeightCard_def]
  refine csSup_le ⟨0, k, le_rfl, 0, ?_⟩ ?_
  · rw [Submodule.span_eq_bot.mpr (by simp), weightSet_bot, Set.ncard_empty]
  rintro d ⟨n, -, u, rfl⟩
  exact ncard_weightSet_span_singleton_le w u

/-- Upper-bound characterization of `lineMaxWeightCard`: every 1-dimensional subspace in
`Fin n → F` (`k ≤ n`) has weight set cardinality at most `lineMaxWeightCard F w k`. -/
theorem ncard_weightSet_span_singleton_le_lineMaxWeightCard {F : Type*} [Field F] [Finite F]
    (w : F → ℕ) {k n : ℕ} (hkn : k ≤ n) (u : Fin n → F) :
    (weightSet w (Submodule.span F {u} : Set (Fin n → F))).ncard ≤ lineMaxWeightCard F w k := by
  let := Fintype.ofFinite F
  rw [lineMaxWeightCard_def]
  refine le_csSup ⟨Fintype.card F - 1, ?_⟩ ⟨n, hkn, u, rfl⟩
  rintro d ⟨m, -, v, rfl⟩
  exact ncard_weightSet_span_singleton_le w v

/-- Any 1-dimensional subspace over any finite coordinate type `ι` has weight set cardinality at
most `lineMaxWeightCard F w k` (padding by zeros when `card ι < k`). -/
theorem ncard_weightSet_span_singleton_le_lineMaxWeightCard_any {F ι : Type*} [Field F]
    [Finite F] [Fintype ι] {w : F → ℕ} (hw0 : w 0 = 0) (k : ℕ) (u : ι → F) :
    (weightSet w (Submodule.span F {u} : Set (ι → F))).ncard ≤ lineMaxWeightCard F w k := by
  classical
  let m := max k (Fintype.card ι)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let v : Fin m → F := fun i ↦ if h : i.1 < Fintype.card ι then u (e.symm ⟨i.1, h⟩) else 0
  have heq : weightSet w (Submodule.span F {u} : Set (ι → F)) =
      weightSet w (Submodule.span F {v} : Set (Fin m → F)) := by
    ext d
    simp only [mem_weightSet, SetLike.mem_coe, Submodule.mem_span_singleton]
    have hnorm : ∀ a : F, coordWeight w (a • v) = coordWeight w (a • u) := fun a ↦ by
      simp only [coordWeight_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun i : Fin m ↦ i.1 < Fintype.card ι)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < Fintype.card ι),
          w (a * v i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot := (Finset.mem_filter.mp hi).2
        simp [v, hnot, mul_zero, hw0]
      rw [hzero, add_zero]
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < Fintype.card ι), w (a * v i) =
          ∑ j : ι, w (a * u j) := by
        refine Finset.sum_bij (fun i hi ↦ e.symm ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hfin : (⟨i₁.1, h1⟩ : Fin (Fintype.card ι)) = ⟨i₂.1, h2⟩ := e.symm.injective h
          exact Fin.ext (Fin.mk.inj hfin)
        · intro j _
          have hlt : (e j).1 < m := lt_of_lt_of_le (e j).2 (le_max_right _ _)
          refine ⟨⟨(e j).1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e j).2⟩, ?_⟩
          simp
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          simp [v, hlt]
      exact hbij
    constructor
    · rintro ⟨c, ⟨a, rfl⟩, hc0, rfl⟩
      have ha : a ≠ 0 := by rintro rfl; exact hc0 (zero_smul F u)
      refine ⟨a • v, ⟨a, rfl⟩, ?_, hnorm a⟩
      intro hav
      apply hc0
      ext j
      have hlt : (e j).1 < m := lt_of_lt_of_le (e j).2 (le_max_right _ _)
      have h0 := congrFun hav ⟨(e j).1, hlt⟩
      simpa [v, (e j).2] using h0
    · rintro ⟨c, ⟨a, rfl⟩, hc0, rfl⟩
      have ha : a ≠ 0 := by rintro rfl; exact hc0 (zero_smul F v)
      refine ⟨a • u, ⟨a, rfl⟩, ?_, (hnorm a).symm⟩
      intro hau
      apply hc0
      ext i
      by_cases hi : i.1 < Fintype.card ι
      · have h0 := congrFun hau (e.symm ⟨i.1, hi⟩)
        simpa [v, hi] using h0
      · simp [v, hi]
  rw [heq]
  exact ncard_weightSet_span_singleton_le_lineMaxWeightCard w (le_max_left k _) v

/-- `(elemWeightSet w).ncard ≤ lineMaxWeightCard F w k` when `w 0 = 0`. -/
theorem ncard_elemWeightSet_le_lineMaxWeightCard {F : Type*} [Field F] [Finite F]
    {w : F → ℕ} (hw0 : w 0 = 0) (k : ℕ) :
    (elemWeightSet w).ncard ≤ lineMaxWeightCard F w k := by
  have h : weightSet w (Submodule.span F {(fun _ : Fin 1 ↦ (1 : F))} : Set (Fin 1 → F)) =
      elemWeightSet w := by
    ext d
    simp only [mem_weightSet, SetLike.mem_coe, Submodule.mem_span_singleton, mem_elemWeightSet]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, ha0, rfl⟩
      refine ⟨a, ?_, by simp [coordWeight_apply]⟩
      rintro rfl
      exact ha0 (zero_smul F _)
    · rintro ⟨a, ha0, rfl⟩
      refine ⟨a • (fun _ : Fin 1 ↦ 1), ⟨a, rfl⟩, ?_, by simp [coordWeight_apply]⟩
      intro h0
      exact ha0 (by simpa using congrFun h0 0)
  rw [← h]
  exact ncard_weightSet_span_singleton_le_lineMaxWeightCard_any hw0 k _

/-- A code `C ⊆ ι → A` is `μ`-Full Weight Spectrum (`μ`-FWS) iff `w_μ(C) = w_μ(A^ι)`. -/
def IsFWS [Fintype ι] [Zero A] (w : A → ℕ) (C : Set (ι → A)) : Prop :=
  weightSet w C = weightSet w (Set.univ : Set (ι → A))

/-- Definitional formula for `IsFWS`. -/
theorem isFWS_def [Fintype ι] [Zero A] (w : A → ℕ) (C : Set (ι → A)) :
    IsFWS w C = (weightSet w C = weightSet w (Set.univ : Set (ι → A))) := by rfl

/-- Characterization of `IsFWS`. -/
@[simp, grind =]
theorem isFWS_iff [Fintype ι] [Zero A] {w : A → ℕ} {C : Set (ι → A)} :
    IsFWS w C ↔ weightSet w C = weightSet w (Set.univ : Set (ι → A)) := by rfl

/-- Coordinate reindexing preserves `IsFWS` for linear codes. -/
theorem isFWS_reindex_iff [Field F] [Fintype ι] {κ : Type*} [Fintype κ]
    {w : F → ℕ} (C : LinearCode F ι) (e : κ ≃ ι) :
    IsFWS w (TauCeti.reindex C e : Set (κ → F)) ↔ IsFWS w (C : Set (ι → F)) := by
  simp only [isFWS_iff, weightSet_reindex]
  have huniv : weightSet w (Set.univ : Set (κ → F)) = weightSet w (Set.univ : Set (ι → F)) := by
    ext d
    simp only [mem_weightSet, Set.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      refine ⟨y ∘ e.symm, ?_, ?_⟩
      · intro h0; apply hy0; ext j; simpa using congrFun h0 (e j)
      · exact coordWeight_comp_equiv w e.symm y
    · rintro ⟨x, hx0, rfl⟩
      refine ⟨x ∘ e, ?_, coordWeight_comp_equiv w e x⟩
      intro h0; apply hx0; ext i; simpa using congrFun h0 (e.symm i)
  rw [huniv]

/-- A linear code `C ≤ F^ι` is `μ`-Maximum Weight Spectrum (`μ`-MWS) iff
`|w_μ(C)| = ((q^k - 1)/(q - 1)) * Δ` where `k = Module.finrank F C`. -/
noncomputable def IsMWS [Field F] [Fintype F] [Fintype ι]
    (w : F → ℕ) (C : LinearCode F ι) : Prop :=
  (weightSet w (C : Set (ι → F))).ncard =
    ((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
      lineMaxWeightCard F w (Module.finrank F C)

/-- Definitional formula for `IsMWS`. -/
theorem isMWS_def [Field F] [Fintype F] [Fintype ι] (w : F → ℕ) (C : LinearCode F ι) :
    IsMWS w C = ((weightSet w (C : Set (ι → F))).ncard =
      ((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
        lineMaxWeightCard F w (Module.finrank F C)) := by rfl

/-- Characterization of `IsMWS`. -/
@[simp, grind =]
theorem isMWS_iff [Field F] [Fintype F] [Fintype ι] {w : F → ℕ} {C : LinearCode F ι} :
    IsMWS w C ↔ (weightSet w (C : Set (ι → F))).ncard =
      ((Fintype.card F ^ Module.finrank F C - 1) / (Fintype.card F - 1)) *
        lineMaxWeightCard F w (Module.finrank F C) := by rfl

/-- Coordinate reindexing preserves `IsMWS`. -/
theorem isMWS_reindex_iff [Field F] [Fintype F] [Fintype ι] {κ : Type*} [Fintype κ]
    {w : F → ℕ} (C : LinearCode F ι) (e : κ ≃ ι) :
    IsMWS w (TauCeti.reindex C e) ↔ IsMWS w C := by
  simp only [isMWS_iff, weightSet_reindex, TauCeti.finrank_reindex]

/-- Geometric-sum division identity `(q ^ k - 1) / (q - 1) = ∑ i ∈ range k, q ^ i` for `1 < q`. -/
theorem pow_sub_one_div_eq_geomSum {q : ℕ} (hq : 1 < q) (k : ℕ) :
    (q ^ k - 1) / (q - 1) = ∑ i ∈ Finset.range k, q ^ i := by
  have hmul : (∑ i ∈ Finset.range k, q ^ i) * (q - 1) = q ^ k - 1 := by
    have h := geom_sum_mul (q : ℤ) k
    have hq1 : (1 : ℤ) ≤ q := by omega
    have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    zify [hq1, hqk1]
    exact h
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

/-- Maximum number of distinct nonzero `μ`-weights `L_μ(n, k, q)` among full-length `[n, k]_q`
linear codes. -/
noncomputable def maxWeightSetCardAtLen (F : Type*) [Field F]
    (w : F → ℕ) (n k : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ C : LinearCode F (Fin n),
    C.IsFullLength ∧ Module.finrank F C = k ∧
      (weightSet w (C : Set (Fin n → F))).ncard = d}

/-- Definitional formula for `maxWeightSetCardAtLen`. -/
theorem maxWeightSetCardAtLen_def (F : Type*) [Field F]
    (w : F → ℕ) (n k : ℕ) :
    maxWeightSetCardAtLen F w n k =
      sSup {d : ℕ | ∃ C : LinearCode F (Fin n),
        C.IsFullLength ∧ Module.finrank F C = k ∧
          (weightSet w (C : Set (Fin n → F))).ncard = d} := by rfl

/-- Maximum number of distinct nonzero `μ`-weights `L_μ(k, q)` among all full-length `k`-dim
linear codes over `F`. -/
noncomputable def maxWeightSetCard (F : Type*) [Field F]
    (w : F → ℕ) (k : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (C : LinearCode F (Fin n)),
    C.IsFullLength ∧ Module.finrank F C = k ∧
      (weightSet w (C : Set (Fin n → F))).ncard = d}

/-- Definitional formula for `maxWeightSetCard`. -/
theorem maxWeightSetCard_def (F : Type*) [Field F] (w : F → ℕ) (k : ℕ) :
    maxWeightSetCard F w k =
      sSup {d : ℕ | ∃ (n : ℕ) (C : LinearCode F (Fin n)),
        C.IsFullLength ∧ Module.finrank F C = k ∧
          (weightSet w (C : Set (Fin n → F))).ncard = d} := by rfl

/-- Minimum block length `M(μ, k, q)` of a full-length `[n, k]_q` `μ`-MWS code. -/
noncomputable def minMWSLength (F : Type*) [Field F] [Fintype F] (w : F → ℕ) (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ C : LinearCode F (Fin n),
    C.IsFullLength ∧ Module.finrank F C = k ∧ IsMWS w C}

/-- Definitional formula for `minMWSLength`. -/
theorem minMWSLength_def (F : Type*) [Field F] [Fintype F] (w : F → ℕ) (k : ℕ) :
    minMWSLength F w k =
      sInf {n : ℕ | ∃ C : LinearCode F (Fin n),
        C.IsFullLength ∧ Module.finrank F C = k ∧ IsMWS w C} := by rfl

/-- Maximum block length `N(μ, k, q)` of a full-length `[n, k]_q` `μ`-FWS code. -/
noncomputable def maxFWSLength (F : Type*) [Field F] (w : F → ℕ) (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ C : LinearCode F (Fin n),
    C.IsFullLength ∧ Module.finrank F C = k ∧ IsFWS w (C : Set (Fin n → F))}

/-- Definitional formula for `maxFWSLength`. -/
theorem maxFWSLength_def (F : Type*) [Field F] (w : F → ℕ) (k : ℕ) :
    maxFWSLength F w k =
      sSup {n : ℕ | ∃ C : LinearCode F (Fin n),
        C.IsFullLength ∧ Module.finrank F C = k ∧ IsFWS w (C : Set (Fin n → F))} := by rfl

/-- Any full-length `[n, k]_q` `μ`-MWS code gives an upper bound on `minMWSLength`. -/
theorem minMWSLength_le {F : Type*} [Field F] [Fintype F] {w : F → ℕ} {n k : ℕ}
    {C : LinearCode F (Fin n)} (hfull : C.IsFullLength) (hdim : Module.finrank F C = k)
    (hmws : IsMWS w C) :
    minMWSLength F w k ≤ n := by
  rw [minMWSLength_def]
  exact Nat.sInf_le ⟨C, hfull, hdim, hmws⟩

/-- Lower bound on `minMWSLength` from a universal lower bound on all `[n, k]_q` `μ`-MWS codes,
provided at least one `[n, k]_q` `μ`-MWS code exists. -/
theorem le_minMWSLength {F : Type*} [Field F] [Fintype F] {w : F → ℕ} {k b : ℕ}
    (hne : ∃ (n : ℕ) (C : LinearCode F (Fin n)),
      C.IsFullLength ∧ Module.finrank F C = k ∧ IsMWS w C)
    (hlb : ∀ (n : ℕ) (C : LinearCode F (Fin n)),
      C.IsFullLength → Module.finrank F C = k → IsMWS w C → b ≤ n) :
    b ≤ minMWSLength F w k := by
  rw [minMWSLength_def]
  exact le_csInf hne fun n ⟨C, hf, hd, hm⟩ ↦ hlb n C hf hd hm

end WeightSpectrum

/-! ### 3. Column-repetition generator matrices -/

section RepeatColMatrix

variable {F : Type*} [Field F] {k r : ℕ}

/-- Generator matrix `G = [ v_0^{a_0} | ... | v_{r-1}^{a_{r-1}} ]` on the sigma coordinate type
`(j : Fin r) × Fin (a j)`. -/
def repeatColMatrix (v : Fin r → Fin k → F) (a : Fin r → ℕ) :
    Matrix (Fin k) ((j : Fin r) × Fin (a j)) F :=
  Matrix.of fun i p ↦ v p.1 i

omit [Field F] in
/-- Entry formula for `repeatColMatrix`. -/
@[simp]
theorem repeatColMatrix_apply (v : Fin r → Fin k → F) (a : Fin r → ℕ)
    (i : Fin k) (p : (j : Fin r) × Fin (a j)) :
    repeatColMatrix v a i p = v p.1 i := by rfl

/-- Vector-matrix product with `repeatColMatrix` evaluates to `dotProduct u (v p.1)` at `p`. -/
@[simp]
theorem vecMul_repeatColMatrix (v : Fin r → Fin k → F) (a : Fin r → ℕ) (u : Fin k → F)
    (p : (j : Fin r) × Fin (a j)) :
    (u ᵥ* repeatColMatrix v a) p = dotProduct u (v p.1) := by
  simp [Matrix.vecMul, dotProduct]

/-- Component-wise weight of a codeword `u ᵥ* repeatColMatrix v a`. -/
theorem coordWeight_vecMul_repeatColMatrix (w : F → ℕ) (v : Fin r → Fin k → F)
    (a : Fin r → ℕ) (u : Fin k → F) :
    coordWeight w (u ᵥ* repeatColMatrix v a) = ∑ j : Fin r, a j * w (dotProduct u (v j)) := by
  simp [coordWeight_apply, Fintype.sum_sigma]

/-- Coordinate reindexing equivalence between `Fin (∑ j, a j)` and `(j : Fin r) × Fin (a j)`. -/
noncomputable def repeatColEquiv (a : Fin r → ℕ) :
    Fin (∑ j : Fin r, a j) ≃ (j : Fin r) × Fin (a j) :=
  let hcard : Fintype.card ((j : Fin r) × Fin (a j)) = ∑ j : Fin r, a j := by simp
  (Fin.castOrderIso hcard).symm.toEquiv.trans
    (Fintype.equivFin ((j : Fin r) × Fin (a j))).symm

/-- Reindexed linear code on `Fin (∑ j, a j)` generated by `repeatColMatrix v a`. -/
noncomputable def repeatColCode (v : Fin r → Fin k → F) (a : Fin r → ℕ) :
    LinearCode F (Fin (∑ j : Fin r, a j)) :=
  TauCeti.reindex (repeatColMatrix v a).generatedBy (repeatColEquiv a)

/-- Definitional formula for `repeatColCode`. -/
theorem repeatColCode_def (v : Fin r → Fin k → F) (a : Fin r → ℕ) :
    repeatColCode v a =
      TauCeti.reindex (repeatColMatrix v a).generatedBy (repeatColEquiv a) := by rfl

/-- Weight set of `repeatColCode v a` equals that of `(repeatColMatrix v a).generatedBy`. -/
@[simp]
theorem weightSet_repeatColCode (w : F → ℕ) (v : Fin r → Fin k → F) (a : Fin r → ℕ) :
    weightSet w (repeatColCode v a : Set (Fin (∑ j : Fin r, a j) → F)) =
      weightSet w ((repeatColMatrix v a).generatedBy : Set (((j : Fin r) × Fin (a j)) → F)) := by
  rw [repeatColCode_def, weightSet_reindex]

/-- If every column `v j` with `a j ≠ 0` is nonzero, `repeatColCode v a` has full length. -/
theorem isFullLength_repeatColCode {v : Fin r → Fin k → F} {a : Fin r → ℕ}
    (hv : ∀ j : Fin r, a j ≠ 0 → v j ≠ 0) :
    (repeatColCode v a).IsFullLength := by
  rw [repeatColCode_def, LinearCode.isFullLength_reindex_iff, LinearCode.isFullLength_iff]
  intro p
  have ha : a p.1 ≠ 0 := Nat.ne_zero_of_lt p.2.isLt
  have hne : ∃ i : Fin k, v p.1 i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv p.1 ha (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact ⟨(repeatColMatrix v a).row i, Matrix.row_mem_generatedBy _ i, hi⟩

/-- If the columns `v j` with `a j ≠ 0` span `Fin k → F` (or `vecMulLinear` is injective), then
`repeatColCode v a` has dimension `k`. -/
theorem finrank_repeatColCode_of_inj {v : Fin r → Fin k → F} {a : Fin r → ℕ}
    (hinj : ∀ u : Fin k → F, (∀ j : Fin r, a j ≠ 0 → dotProduct u (v j) = 0) → u = 0) :
    Module.finrank F (repeatColCode v a) = k := by
  rw [repeatColCode_def, TauCeti.finrank_reindex, Matrix.generatedBy_def]
  have hker : LinearMap.ker (repeatColMatrix v a).vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    refine hinj u fun j hj ↦ ?_
    have h0 := congrFun hu ⟨j, ⟨0, Nat.pos_of_ne_zero hj⟩⟩
    simpa [Matrix.vecMulLinear_apply] using h0
  have h := (repeatColMatrix v a).vecMulLinear.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h

/-- `repeatColCode v a` has full weight set equal to `{coordWeight w (u ᵥ* G) | u ≠ 0}` when
`vecMulLinear` is injective. -/
theorem weightSet_repeatColCode_eq_of_inj (w : F → ℕ) {v : Fin r → Fin k → F} {a : Fin r → ℕ}
    (hinj : ∀ u : Fin k → F, (∀ j : Fin r, a j ≠ 0 → dotProduct u (v j) = 0) → u = 0) :
    weightSet w (repeatColCode v a : Set (Fin (∑ j : Fin r, a j) → F)) =
      (fun u : Fin k → F ↦ ∑ j : Fin r, a j * w (dotProduct u (v j))) ''
        {u : Fin k → F | u ≠ 0} := by
  rw [weightSet_repeatColCode]
  ext d
  simp only [mem_weightSet, SetLike.mem_coe, Matrix.mem_generatedBy_iff, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, hc0, rfl⟩
    have hu : u ≠ 0 := by rintro rfl; exact hc0 (Matrix.zero_vecMul _)
    exact ⟨u, hu, (coordWeight_vecMul_repeatColMatrix w v a u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u ᵥ* repeatColMatrix v a, ⟨u, rfl⟩, ?_, coordWeight_vecMul_repeatColMatrix w v a u⟩
    intro h0
    apply hu
    refine hinj u fun j hj ↦ ?_
    simpa using congrFun h0 ⟨j, ⟨0, Nat.pos_of_ne_zero hj⟩⟩

end RepeatColMatrix

end Papers.arxiv_2207_08031

end

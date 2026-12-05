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

public import Papers.arxiv_2207_08031.Defs
public import Papers.arxiv_2207_08031.GeneralBounds

import PaperLib.InformationTheory.Coding.LeeMetric.Basic
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Manhattan Weight, MWS Codes, and FWS Codes

This module formalizes the Manhattan weight setup and Manhattan MWS/FWS theory of
Alderson–Morine (`arXiv:2207.08031v3`) over prime fields `ZMod q`.

## Main declarations

* `manhattanDistInt`, `manhattanNorm`, `manhattanNorm_eq_hammingNorm_two`,
  `manhattanNorm_eq_leeNorm_two`: integer Manhattan distance, modular Manhattan weight, and
  coincidence with Hamming/Lee weights for `q = 2`.
* `elemWeightSet_zmodVal`, `maxElemWeight_zmodVal`, `lineMaxWeightCard_zmodVal`: alphabet weight
  set `{1, ..., q - 1}`, `m = q - 1`, and `Δ = q - 1`.
* `ncard_weightSet_span_singleton_zmodVal_lt_imp_dvd`, `maxWeightSetCard_zmodVal_le`,
  `maxWeightSetCardAtLen_zmodVal_one`: 1-dimensional deficiency divisibility and `k = 1` values.
* `ncard_weightSet_zmodVal_le`, `maxWeightSetCard_zmodVal_le_mul_of_isMWS`,
  `mul_sub_one_eq_maxWeightSetCard_iff_weightSet_eq_Icc`: MWS length bound and equality
  characterization.
* `manhattanMWSGeneratorMatrix`, `manhattanMWSCode`, `maxWeightSetCard_zmodVal`,
  `minMWSLength_zmodVal`: base-`q` code `G_{k,q}` giving `L_M(k, q) = q ^ k - 1` and
  `M(M, k, q) = (q ^ k - 1) / (q - 1)`.
* `exists_isFWS_zmodVal_iff`, `maxFWSLength_zmodVal_eq`, `maxWeightSetCardAtLen_zmodVal_of_isFWS`,
  and `table2_three_two_three`–`table2_six_two_five`: FWS threshold
  `k ≤ n ≤ (q ^ k - 1) / (q - 1)`, `N(M, k, q) = M(M, k, q)`, and optimal bounds for
  `k = 2, q ∈ {3, 5}` (Table 5).

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex` (Section 4 setup, lines 522–527; Section 2 `tab:2`,
  lines 287–298; Subsections 4.5–4.6, lines 732–798; Section 5, line 806): Table 5,
  `lem: ub on MMWS length`, `thm: MMWS bound determined`, and `thm: ub length of MFWS`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Set TauCeti

namespace Papers.arxiv_2207_08031

local instance instFactPrimeFiveManhattan : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Manhattan distance, Manhattan weight, and alphabet invariants -/

section ManhattanSetup

/-- The integer Manhattan distance `d_M(x, y) = ∑ i, |x i - y i|` on `ι → ℤ`. -/
def manhattanDistInt {ι : Type*} [Fintype ι] (x y : ι → ℤ) : ℕ := ∑ i : ι, (x i - y i).natAbs

/-- Definitional formula for `manhattanDistInt`. -/
theorem manhattanDistInt_def {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    manhattanDistInt x y = ∑ i : ι, (x i - y i).natAbs := by rfl

/-- Evaluation formula for `manhattanDistInt`. -/
@[simp, grind =]
theorem manhattanDistInt_apply {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    manhattanDistInt x y = ∑ i : ι, (x i - y i).natAbs := by rfl

/-- The Manhattan weight `w_M(x) = ∑ i, (x i).val` of a word `x : ι → ZMod q`. -/
def manhattanNorm {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) : ℕ := coordWeight ZMod.val x

/-- Definitional expansion of `manhattanNorm` in terms of `coordWeight`. -/
theorem manhattanNorm_def {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) :
    manhattanNorm x = coordWeight ZMod.val x := by rfl

/-- Evaluation formula for `manhattanNorm`. -/
@[simp, grind =]
theorem manhattanNorm_apply {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) :
    manhattanNorm x = ∑ i : ι, (x i).val := by rw [manhattanNorm_def, coordWeight_apply]

/-- Treating residue representatives in `ZMod q` as integers, `manhattanNorm x` equals the integer
Manhattan distance from `0`. -/
theorem manhattanDistInt_zero_right_of_zmod {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) :
    manhattanDistInt (fun i ↦ ((x i).val : ℤ)) 0 = manhattanNorm x := by
  simp [manhattanDistInt_apply, manhattanNorm_apply]

/-- The zero word has Manhattan weight `0`. -/
theorem manhattanNorm_zero {q : ℕ} {ι : Type*} [Fintype ι] :
    manhattanNorm (0 : ι → ZMod q) = 0 := by simp [manhattanNorm_apply]

/-- A word has Manhattan weight `0` iff it is the zero word. -/
theorem manhattanNorm_eq_zero_iff {q : ℕ} {ι : Type*} [Fintype ι] {x : ι → ZMod q} :
    manhattanNorm x = 0 ↔ x = 0 := by
  rw [manhattanNorm_def]; exact coordWeight_eq_zero_iff isCoordWeight_zmodVal

/-- A word has positive Manhattan weight iff it is nonzero. -/
theorem manhattanNorm_pos_iff {q : ℕ} {ι : Type*} [Fintype ι] {x : ι → ZMod q} :
    0 < manhattanNorm x ↔ x ≠ 0 := by
  rw [manhattanNorm_def]; exact coordWeight_pos_iff isCoordWeight_zmodVal

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

/-- For `q = 2`, Manhattan weight coincides identically with Hamming weight. -/
theorem manhattanNorm_eq_hammingNorm_two {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    manhattanNorm x = hammingNorm x := by
  rw [manhattanNorm_apply, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases (x i) with h | h <;> rw [h] <;> decide

/-- For `q = 2`, Manhattan weight coincides identically with Lee weight. -/
theorem manhattanNorm_eq_leeNorm_two {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    manhattanNorm x = InformationTheory.Coding.leeNorm x := by
  rw [manhattanNorm_eq_hammingNorm_two,
    InformationTheory.Coding.leeNorm_eq_hammingNorm_of_le_three (Or.inl rfl)]

/-- For `q ≠ 0`, the Manhattan alphabet weight set on `ZMod q` is `{1, ..., q - 1}`. -/
theorem elemWeightSet_zmodVal (q : ℕ) [NeZero q] :
    elemWeightSet (ZMod.val (n := q)) = Set.Icc 1 (q - 1) := by
  ext d; simp only [mem_elemWeightSet, Set.mem_Icc]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Nat.pos_of_ne_zero fun h ↦ ha ((ZMod.val_eq_zero a).mp h), Nat.le_pred_of_lt a.val_lt⟩
  · rintro ⟨hd1, hdle⟩
    have hdlt : d < q := by have := NeZero.pos q; omega
    refine ⟨(d : ZMod q), fun h0 ↦ ?_, ZMod.val_natCast_of_lt hdlt⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hdlt, ZMod.val_zero] at hval; omega

/-- For `q ≠ 0`, the maximum Manhattan element weight on `ZMod q` is `q - 1`. -/
theorem maxElemWeight_zmodVal (q : ℕ) [NeZero q] :
    maxElemWeight (ZMod.val (n := q)) = q - 1 :=
  maxElemWeight_eq_of_elemWeightSet_eq_Icc_any (elemWeightSet_zmodVal q)

private lemma ncard_Icc_one (N : ℕ) : (Set.Icc 1 N).ncard = N := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [← Finset.coe_Icc 1 N, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- For any prime `q` and any `k : ℕ`, `lineMaxWeightCard (ZMod q) ZMod.val k = q - 1`. -/
theorem lineMaxWeightCard_zmodVal (q : ℕ) [Fact q.Prime] (k : ℕ) :
    lineMaxWeightCard (ZMod q) ZMod.val k = q - 1 := by
  refine le_antisymm ?_ ?_
  · simpa [ZMod.card] using lineMaxWeightCard_le_card_sub_one (ZMod q) ZMod.val k
  · simpa [elemWeightSet_zmodVal q, ncard_Icc_one] using
      ncard_elemWeightSet_le_lineMaxWeightCard (F := ZMod q) isCoordWeight_zmodVal.map_zero k

end ManhattanSetup

/-! ### 2. Manhattan MWS codes -/

section ManhattanMWS

private lemma ncard_nonzero_zmod (q : ℕ) [NeZero q] :
    ({a : ZMod q | a ≠ 0} : Set (ZMod q)).ncard = q - 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hset : (Set.toFinite ({a : ZMod q | a ≠ 0} : Set (ZMod q))).toFinset =
      Finset.univ.erase (0 : ZMod q) := by ext a; simp
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private lemma zmodCast_manhattanNorm_smul {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (a : ZMod q) (u : ι → ZMod q) :
    ((manhattanNorm (a • u) : ℕ) : ZMod q) = a * ((manhattanNorm u : ℕ) : ZMod q) := by
  rw [manhattanNorm_apply, manhattanNorm_apply, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- If `u : ι → ZMod q` (`q` prime) satisfies `¬ q ∣ manhattanNorm u`, then its span achieves
all `q - 1` nonzero Manhattan weights. -/
theorem ncard_weightSet_span_singleton_zmodVal_eq_of_not_dvd {q : ℕ} [Fact q.Prime]
    {ι : Type*} [Fintype ι] {u : ι → ZMod q} (hdvd : ¬ q ∣ manhattanNorm u) :
    (weightSet ZMod.val (Submodule.span (ZMod q) {u} : Set (ι → ZMod q))).ncard = q - 1 := by
  have hu0 : u ≠ 0 := fun h0 ↦ hdvd (by subst h0; simp)
  have hu_cast : ((manhattanNorm u : ℕ) : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hub : (weightSet ZMod.val (Submodule.span (ZMod q) {u} : Set (ι → ZMod q))).ncard ≤
      q - 1 := by simpa [ZMod.card] using ncard_weightSet_span_singleton_le ZMod.val u
  let f : ZMod q → ℕ := fun a ↦ manhattanNorm (a • u)
  have hsub : f '' {a : ZMod q | a ≠ 0} ⊆
      weightSet ZMod.val (Submodule.span (ZMod q) {u} : Set (ι → ZMod q)) := by
    rintro d ⟨a, ha, rfl⟩
    exact mem_weightSet.mpr ⟨a • u, Submodule.smul_mem _ a
      (Submodule.subset_span (Set.mem_singleton u)), smul_ne_zero ha hu0,
      (manhattanNorm_def _).symm⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hcast : ((manhattanNorm (a • u) : ℕ) : ZMod q) =
        ((manhattanNorm (b • u) : ℕ) : ZMod q) := congrArg Nat.cast hab
    rw [zmodCast_manhattanNorm_smul, zmodCast_manhattanNorm_smul] at hcast
    exact mul_right_cancel₀ hu_cast hcast
  refine le_antisymm hub ?_
  calc
    q - 1 = ({a : ZMod q | a ≠ 0} : Set (ZMod q)).ncard := (ncard_nonzero_zmod q).symm
    _ = (f '' {a : ZMod q | a ≠ 0}).ncard := (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (weightSet ZMod.val (Submodule.span (ZMod q) {u} : Set (ι → ZMod q))).ncard :=
        Set.ncard_le_ncard hsub (weightSet_finite isCoordWeight_zmodVal _)

/-- For `u : ι → ZMod q` (`q` prime), strict deficiency `|w_M(⟨u⟩)| < q - 1` implies
`q ∣ manhattanNorm u`. -/
theorem ncard_weightSet_span_singleton_zmodVal_lt_imp_dvd {q : ℕ} [Fact q.Prime]
    {ι : Type*} [Fintype ι] (u : ι → ZMod q)
    (hlt : (weightSet ZMod.val (Submodule.span (ZMod q) {u} : Set (ι → ZMod q))).ncard < q - 1) :
    q ∣ manhattanNorm u := by
  by_contra hdvd
  have heq := ncard_weightSet_span_singleton_zmodVal_eq_of_not_dvd hdvd; omega

/-- Every standard basis vector `e_i` spans a 1-dimensional subspace with `q - 1` weights. -/
theorem ncard_weightSet_span_single_one_zmodVal {q n : ℕ} [Fact q.Prime] (i₀ : Fin n) :
    (weightSet ZMod.val
      (Submodule.span (ZMod q) {(Pi.single i₀ (1 : ZMod q) : Fin n → ZMod q)} :
        Set (Fin n → ZMod q))).ncard = q - 1 := by
  classical
  refine ncard_weightSet_span_singleton_zmodVal_eq_of_not_dvd ?_
  have hnorm : manhattanNorm (Pi.single i₀ (1 : ZMod q)) = 1 := by
    rw [manhattanNorm_apply, Finset.sum_eq_single i₀]
    · simp [ZMod.val_one]
    · intro j _ hj; simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  rw [hnorm]; exact Nat.Prime.not_dvd_one Fact.out

private lemma pow_sub_one_div_mul_sub_one {q : ℕ} (hq : 1 < q) (k : ℕ) :
    ((q ^ k - 1) / (q - 1)) * (q - 1) = q ^ k - 1 := by
  rw [pow_sub_one_div_eq_geomSum hq k]
  have hq1 : (1 : ℤ) ≤ q := by omega
  have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  zify [hq1, hqk1]; exact geom_sum_mul (q : ℤ) k

/-- For any prime `q` and any `k : ℕ`, `maxWeightSetCard (ZMod q) ZMod.val k ≤ q ^ k - 1`. -/
theorem maxWeightSetCard_zmodVal_le (q : ℕ) [Fact q.Prime] (k : ℕ) :
    maxWeightSetCard (ZMod q) ZMod.val k ≤ q ^ k - 1 := by
  have h := maxWeightSetCard_le (ZMod q) ZMod.val k
  rwa [ZMod.card, lineMaxWeightCard_zmodVal q k,
    pow_sub_one_div_mul_sub_one (Fact.out : q.Prime).one_lt k] at h

private lemma bddAbove_weightSetCardAtLen (q n k : ℕ) [Fact q.Prime] :
    BddAbove {d : ℕ | ∃ C : LinearCode (ZMod q) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
        (weightSet ZMod.val (C : Set (Fin n → ZMod q))).ncard = d} :=
  ⟨n * (q - 1), fun _ ⟨C, _, _, h⟩ ↦ h ▸ by
    simpa [Fintype.card_fin, maxElemWeight_zmodVal q] using
      ncard_weightSet_le isCoordWeight_zmodVal (C : Set (Fin n → ZMod q))⟩

private lemma repetitionCode_eq_span_ones (q n : ℕ) [Fact q.Prime] :
    repetitionCode (ZMod q) (Fin n) =
      Submodule.span (ZMod q) {fun _ : Fin n ↦ (1 : ZMod q)} := by
  ext x; rw [TauCeti.mem_repetitionCode, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, h⟩ ↦ ⟨a, funext fun i ↦ by simpa using congrFun h i⟩,
    fun ⟨a, h⟩ ↦ ⟨a, funext fun i ↦ by simpa using congrFun h i⟩⟩

private lemma repetitionCode_full_dim (q : ℕ) [Fact q.Prime] {n : ℕ} (hn : 1 ≤ n) :
    LinearCode.IsFullLength (repetitionCode (ZMod q) (Fin n)) ∧
      Module.finrank (ZMod q) (repetitionCode (ZMod q) (Fin n)) = 1 := by
  have hfull : LinearCode.IsFullLength (repetitionCode (ZMod q) (Fin n)) := by
    rw [LinearCode.isFullLength_iff]
    exact fun _ ↦ ⟨Function.const (Fin n) (1 : ZMod q),
      (TauCeti.mem_repetitionCode (ZMod q) (Fin n)).mpr ⟨1, rfl⟩, by simp⟩
  have hne : (fun _ : Fin n ↦ (1 : ZMod q)) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hn⟩)
  exact ⟨hfull, by rw [repetitionCode_eq_span_ones, finrank_span_singleton hne]⟩

/-- For any prime `q` and any `n ≥ 1`, `maxWeightSetCardAtLen (ZMod q) ZMod.val n 1 = q - 1`. -/
theorem maxWeightSetCardAtLen_zmodVal_one (q : ℕ) [Fact q.Prime] {n : ℕ} (hn : 1 ≤ n) :
    maxWeightSetCardAtLen (ZMod q) ZMod.val n 1 = q - 1 := by
  have hub : maxWeightSetCardAtLen (ZMod q) ZMod.val n 1 ≤ q - 1 :=
    (maxWeightSetCardAtLen_le_maxWeightSetCard (ZMod q) ZMod.val n 1).trans
      (by simpa using maxWeightSetCard_zmodVal_le q 1)
  have hlb : q - 1 ≤ maxWeightSetCardAtLen (ZMod q) ZMod.val n 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    rw [maxWeightSetCardAtLen_def]
    by_cases hq2 : q = 2
    · subst hq2; obtain ⟨hfull, hdim⟩ := repetitionCode_full_dim 2 (Nat.succ_pos m)
      have hne : (weightSet ZMod.val (repetitionCode (ZMod 2) (Fin (m + 1)) :
          Set (Fin (m + 1) → ZMod 2))).Nonempty :=
        ⟨_, mem_weightSet.mpr ⟨Function.const (Fin (m + 1)) 1,
          by rw [SetLike.mem_coe, TauCeti.mem_repetitionCode]; exact ⟨1, rfl⟩,
          fun h0 ↦ one_ne_zero (congrFun h0 0), (manhattanNorm_def _).symm⟩⟩
      exact (Nat.succ_le_of_lt ((Set.ncard_pos (weightSet_finite isCoordWeight_zmodVal _)).mpr
        hne)).trans (le_csSup (bddAbove_weightSetCardAtLen 2 (m + 1) 1) ⟨_, hfull, hdim, rfl⟩)
    · have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
      by_cases hdvd : q ∣ m + 1
      · let u : Fin (m + 1) → ZMod q := Fin.cons 2 fun _ ↦ 1
        have h2val : ((2 : ZMod q)).val = 2 := by
          simpa using ZMod.val_natCast_of_lt (n := q) (a := 2) (by omega)
        have hu_coord : ∀ i : Fin (m + 1), u i ≠ 0 := Fin.cases
          (fun h0 ↦ absurd (by simpa [u] using congrArg ZMod.val h0 : ((2 : ZMod q)).val = 0)
            (by omega))
          (fun _ ↦ one_ne_zero)
        have hfull : LinearCode.IsFullLength (Submodule.span (ZMod q) {u}) := by
          rw [LinearCode.isFullLength_iff]
          exact fun i ↦ ⟨u, Submodule.subset_span (Set.mem_singleton u), hu_coord i⟩
        have hnorm : manhattanNorm u = m + 1 + 1 := by
          rw [manhattanNorm_apply, Fin.sum_univ_succ]; simp [u, h2val, ZMod.val_one, add_comm 2 m]
        have hnotdvd : ¬ q ∣ manhattanNorm u := fun hq_n1 ↦
          Nat.Prime.not_dvd_one Fact.out ((Nat.dvd_add_right hdvd).mp (hnorm ▸ hq_n1))
        exact le_csSup (bddAbove_weightSetCardAtLen q (m + 1) 1)
          ⟨_, hfull, finrank_span_singleton (fun h0 ↦ hu_coord 0 (congrFun h0 0)),
            ncard_weightSet_span_singleton_zmodVal_eq_of_not_dvd hnotdvd⟩
      · obtain ⟨hfull, hdim⟩ := repetitionCode_full_dim q (Nat.succ_pos m)
        have hcard : (weightSet ZMod.val (repetitionCode (ZMod q) (Fin (m + 1)) :
            Set (Fin (m + 1) → ZMod q))).ncard = q - 1 := by
          rw [repetitionCode_eq_span_ones q (m + 1)]
          exact ncard_weightSet_span_singleton_zmodVal_eq_of_not_dvd
            (by simpa [manhattanNorm_apply, ZMod.val_one] using hdvd)
        exact le_csSup (bddAbove_weightSetCardAtLen q (m + 1) 1) ⟨_, hfull, hdim, hcard⟩
  exact le_antisymm hub hlb

/-- For any prime `q`, `maxWeightSetCard (ZMod q) ZMod.val 1 = q - 1`. -/
theorem maxWeightSetCard_zmodVal_one (q : ℕ) [Fact q.Prime] :
    maxWeightSetCard (ZMod q) ZMod.val 1 = q - 1 :=
  le_antisymm (by simpa using maxWeightSetCard_zmodVal_le q 1)
    ((maxWeightSetCardAtLen_zmodVal_one q le_rfl).symm.trans_le
      (maxWeightSetCardAtLen_le_maxWeightSetCard (ZMod q) ZMod.val 1 1))

/-- Any code `C ⊆ Fin n → ZMod q` (`q ≠ 0`) has `(weightSet ZMod.val C).ncard ≤ n * (q - 1)`. -/
theorem ncard_weightSet_zmodVal_le {q n : ℕ} [NeZero q] (C : Set (Fin n → ZMod q)) :
    (weightSet ZMod.val C).ncard ≤ n * (q - 1) := by
  simpa [Fintype.card_fin, maxElemWeight_zmodVal q] using
    ncard_weightSet_le isCoordWeight_zmodVal C

private lemma div_sub_one_le_of_le_mul {a n q : ℕ} (hq : 1 ≤ q) (h : a ≤ n * (q - 1)) :
    (a : ℚ) / ((q : ℚ) - 1) ≤ (n : ℚ) := by
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have : q = 1 := by omega
    subst this; simp
  · have hpos : (0 : ℚ) < (q : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hq2)
    rw [div_le_iff₀ hpos, ← Nat.cast_one, ← Nat.cast_sub hq]; exact_mod_cast h

/-- Rational division length bound `((weightSet ZMod.val C).ncard : ℚ) / (q - 1) ≤ n`. -/
theorem ncard_weightSet_zmodVal_div_le {q n : ℕ} [NeZero q] (C : Set (Fin n → ZMod q)) :
    ((weightSet ZMod.val C).ncard : ℚ) / ((q : ℚ) - 1) ≤ (n : ℚ) :=
  div_sub_one_le_of_le_mul (NeZero.pos q) (ncard_weightSet_zmodVal_le C)

private lemma ncard_weightSet_zmodVal_eq_of_isMWS {q n k : ℕ} [Fact q.Prime]
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.val C) :
    (weightSet ZMod.val (C : Set (Fin n → ZMod q))).ncard = q ^ k - 1 := by
  rwa [isMWS_iff, hdim, ZMod.card, lineMaxWeightCard_zmodVal q k,
    pow_sub_one_div_mul_sub_one (Fact.out : q.Prime).one_lt k] at hmws

/-- If `C` is a `k`-dimensional Manhattan-MWS code of length `n` over `ZMod q` (`q` prime), then
`maxWeightSetCard (ZMod q) ZMod.val k ≤ n * (q - 1)`. -/
theorem maxWeightSetCard_zmodVal_le_mul_of_isMWS {q n k : ℕ} [Fact q.Prime]
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.val C) :
    maxWeightSetCard (ZMod q) ZMod.val k ≤ n * (q - 1) :=
  ((maxWeightSetCard_zmodVal_le q k).trans_eq
    (ncard_weightSet_zmodVal_eq_of_isMWS hdim hmws).symm).trans (ncard_weightSet_zmodVal_le _)

/-- Rational division form: if `C` is a `k`-dimensional Manhattan-MWS code of length `n` over
`ZMod q` (`q` prime), then `(maxWeightSetCard (ZMod q) ZMod.val k : ℚ) / (q - 1) ≤ n`. -/
theorem maxWeightSetCard_zmodVal_div_le_of_isMWS {q n k : ℕ} [Fact q.Prime]
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.val C) :
    (maxWeightSetCard (ZMod q) ZMod.val k : ℚ) / ((q : ℚ) - 1) ≤ (n : ℚ) :=
  div_sub_one_le_of_le_mul (Fact.out : q.Prime).pos
    (maxWeightSetCard_zmodVal_le_mul_of_isMWS hdim hmws)

/-- For a `k`-dimensional Manhattan-MWS code `C` of length `n` over `ZMod q` (`q` prime),
`n * (q - 1) = maxWeightSetCard (ZMod q) ZMod.val k` iff `w_M(C) = Set.Icc 1 (n * (q - 1))`. -/
theorem mul_sub_one_eq_maxWeightSetCard_iff_weightSet_eq_Icc {q n k : ℕ} [Fact q.Prime]
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.val C) :
    n * (q - 1) = maxWeightSetCard (ZMod q) ZMod.val k ↔
      weightSet ZMod.val (C : Set (Fin n → ZMod q)) = Set.Icc 1 (n * (q - 1)) := by
  have hcard := ncard_weightSet_zmodVal_eq_of_isMWS hdim hmws
  have hsub : weightSet ZMod.val (C : Set (Fin n → ZMod q)) ⊆ Set.Icc 1 (n * (q - 1)) := by
    simpa [Fintype.card_fin, maxElemWeight_zmodVal q] using
      weightSet_subset_Icc isCoordWeight_zmodVal (C : Set (Fin n → ZMod q))
  constructor
  · intro heq; have hL_le := maxWeightSetCard_zmodVal_le q k
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_Icc _ _)
    rw [ncard_Icc_one]; omega
  · intro hw_eq
    have hfws : IsFWS ZMod.val (C : Set (Fin n → ZMod q)) :=
      (isFWS_iff_Icc_subset isCoordWeight_zmodVal (elemWeightSet_zmodVal q) _).mpr fun d hd ↦
        by rw [hw_eq]; simpa [Fintype.card_fin] using hd
    refine le_antisymm ?_ (maxWeightSetCard_zmodVal_le_mul_of_isMWS hdim hmws)
    rw [maxWeightSetCard_def]
    exact le_csSup (bddAbove_weightSetCard (ZMod q) ZMod.val k)
      ⟨n, C, isFullLength_of_isFWS isCoordWeight_zmodVal (elemWeightSet_zmodVal q) hfws,
        hdim, by rw [hw_eq, ncard_Icc_one]⟩

/-- Rational equality characterization: for a `k`-dimensional Manhattan-MWS code `C` of length
`n` over `ZMod q` (`q` prime), `(maxWeightSetCard (ZMod q) ZMod.val k : ℚ) / (q - 1) = n` iff
`w_M(C) = Set.Icc 1 (n * (q - 1))`. -/
theorem maxWeightSetCard_zmodVal_div_eq_iff_weightSet_eq_Icc {q n k : ℕ} [Fact q.Prime]
    {C : LinearCode (ZMod q) (Fin n)} (hdim : Module.finrank (ZMod q) C = k)
    (hmws : IsMWS ZMod.val C) :
    (maxWeightSetCard (ZMod q) ZMod.val k : ℚ) / ((q : ℚ) - 1) = (n : ℚ) ↔
      weightSet ZMod.val (C : Set (Fin n → ZMod q)) = Set.Icc 1 (n * (q - 1)) := by
  have hpos : (0 : ℚ) < (q : ℚ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (Fact.out : q.Prime).two_le)
  have hsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (Fact.out : q.Prime).pos
  have hiff : (maxWeightSetCard (ZMod q) ZMod.val k : ℚ) / ((q : ℚ) - 1) = (n : ℚ) ↔
      n * (q - 1) = maxWeightSetCard (ZMod q) ZMod.val k := by
    rw [div_eq_iff hpos.ne', eq_comm, ← hsub]; exact_mod_cast Iff.rfl
  exact hiff.trans (mul_sub_one_eq_maxWeightSetCard_iff_weightSet_eq_Icc hdim hmws)

/-- Generator matrix `G_{k,q} = [e_0 | e_1^q | ... | e_{k-1}^{q^{k-1}}]` for the optimal
Manhattan MWS and FWS code. -/
def manhattanMWSGeneratorMatrix (q k : ℕ) :
    Matrix (Fin k) ((j : Fin k) × Fin (q ^ j.1)) (ZMod q) :=
  repeatColMatrix (fun j i ↦ if i = j then (1 : ZMod q) else 0) (fun j ↦ q ^ j.1)

/-- Definitional expansion of `manhattanMWSGeneratorMatrix`. -/
theorem manhattanMWSGeneratorMatrix_def (q k : ℕ) :
    manhattanMWSGeneratorMatrix q k =
      repeatColMatrix (fun j i ↦ if i = j then (1 : ZMod q) else 0) (fun j ↦ q ^ j.1) := by rfl

/-- Manhattan weight of `u ᵥ* G_{k,q}` as the base-`q` evaluation `∑ i, (u i).val * q ^ i.1`. -/
theorem manhattanNorm_vecMul_manhattanMWSGeneratorMatrix {q k : ℕ} (u : Fin k → ZMod q) :
    manhattanNorm (u ᵥ* manhattanMWSGeneratorMatrix q k) = ∑ i : Fin k, (u i).val * q ^ i.1 := by
  rw [manhattanNorm_apply, manhattanMWSGeneratorMatrix_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : ∀ p : Fin (q ^ j.1),
      (u ᵥ* repeatColMatrix (fun j i ↦ if i = j then (1 : ZMod q) else 0)
        (fun j ↦ q ^ j.1)) ⟨j, p⟩ = u j :=
    fun _ ↦ by simp [Matrix.vecMul, dotProduct, repeatColMatrix_apply]
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma baseQ_sum_inj {q : ℕ} (hq : 0 < q) :
    ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, a i < q) → (∀ i, b i < q) →
      (∑ i : Fin k, a i * q ^ i.1 = ∑ i : Fin k, b i * q ^ i.1) → a = b := by
  intro k; induction k with
  | zero => intro a b _ _ _; exact Subsingleton.elim a b
  | succ k ih =>
    intro a b ha hb hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
    have hsplit : ∀ f : Fin k → ℕ,
        ∑ i : Fin k, f i * q ^ (i.1 + 1) = q * ∑ i : Fin k, f i * q ^ i.1 :=
      fun f ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [hsplit (fun i ↦ a i.succ), hsplit (fun i ↦ b i.succ)] at hsum
    have hmod : (a 0 + q * ∑ i : Fin k, a i.succ * q ^ i.1) % q =
        (b 0 + q * ∑ i : Fin k, b i.succ * q ^ i.1) % q := congrArg (· % q) hsum
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
    have hsucc := ih (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ ha i.succ)
      (fun i ↦ hb i.succ) (Nat.eq_of_mul_eq_mul_left hq (by omega))
    ext i; exact Fin.cases hmod (fun j ↦ congrFun hsucc j) i

/-- Base-`q` digit uniqueness: `u ᵥ* G_{k,q}` and `v ᵥ* G_{k,q}` have equal Manhattan weight
iff `u = v`. -/
theorem manhattanNorm_vecMul_manhattanMWSGeneratorMatrix_injective {q k : ℕ} [NeZero q] :
    Function.Injective
      (fun u : Fin k → ZMod q ↦ manhattanNorm (u ᵥ* manhattanMWSGeneratorMatrix q k)) := by
  intro u v huv; dsimp only at huv
  rw [manhattanNorm_vecMul_manhattanMWSGeneratorMatrix,
    manhattanNorm_vecMul_manhattanMWSGeneratorMatrix] at huv
  have hval := baseQ_sum_inj (NeZero.pos q) k (fun i ↦ (u i).val) (fun i ↦ (v i).val)
    (fun i ↦ (u i).val_lt) (fun i ↦ (v i).val_lt) huv
  ext i; exact ZMod.val_injective q (congrFun hval i)

private lemma sum_pow_eq_pow_sub_one_div {q : ℕ} (hq : 1 < q) (k : ℕ) :
    ∑ j : Fin k, q ^ j.1 = (q ^ k - 1) / (q - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) k, pow_sub_one_div_eq_geomSum hq k]

/-- Optimal `[(q^k - 1)/(q - 1), k]_q` Manhattan MWS and FWS linear code generated by
`G_{k,q}`. -/
noncomputable def manhattanMWSCode (q k : ℕ) [Fact q.Prime] :
    LinearCode (ZMod q) (Fin ((q ^ k - 1) / (q - 1))) :=
  TauCeti.reindex (repeatColCode (fun j i ↦ if i = j then (1 : ZMod q) else 0) (fun j ↦ q ^ j.1))
    (finCongr (sum_pow_eq_pow_sub_one_div (Fact.out : q.Prime).one_lt k).symm)

private lemma manhattanMWSCols_inj (q k : ℕ) [Fact q.Prime] :
    ∀ u : Fin k → ZMod q, (∀ j : Fin k, q ^ j.1 ≠ 0 →
      dotProduct u (fun i ↦ if i = j then (1 : ZMod q) else 0) = 0) → u = 0 := fun u hu ↦ by
  ext j; simpa [dotProduct] using hu j (pow_ne_zero j.1 (Fact.out : q.Prime).ne_zero)

/-- `manhattanMWSCode q k` is a full-length code. -/
theorem isFullLength_manhattanMWSCode (q k : ℕ) [Fact q.Prime] :
    (manhattanMWSCode q k).IsFullLength := by
  rw [manhattanMWSCode, LinearCode.isFullLength_reindex_iff]
  exact isFullLength_repeatColCode fun j _ h0 ↦
    one_ne_zero (by simpa using congrFun h0 j : (1 : ZMod q) = 0)

/-- `manhattanMWSCode q k` has dimension `k`. -/
theorem finrank_manhattanMWSCode (q k : ℕ) [Fact q.Prime] :
    Module.finrank (ZMod q) (manhattanMWSCode q k) = k := by
  rw [manhattanMWSCode, TauCeti.finrank_reindex]
  exact finrank_repeatColCode_of_inj (manhattanMWSCols_inj q k)

/-- All `q^k - 1` nonzero codewords of `manhattanMWSCode q k` have distinct Manhattan weights. -/
theorem ncard_weightSet_manhattanMWSCode (q k : ℕ) [Fact q.Prime] :
    (weightSet ZMod.val
      (manhattanMWSCode q k : Set (Fin ((q ^ k - 1) / (q - 1)) → ZMod q))).ncard =
      q ^ k - 1 := by
  classical
  rw [manhattanMWSCode, weightSet_reindex,
    weightSet_repeatColCode_eq_of_inj ZMod.val (manhattanMWSCols_inj q k)]
  have hfn_eq : (fun u : Fin k → ZMod q ↦
      ∑ j : Fin k, q ^ j.1 * (dotProduct u (fun i ↦ if i = j then (1 : ZMod q) else 0)).val) =
      fun u ↦ manhattanNorm (u ᵥ* manhattanMWSGeneratorMatrix q k) := by
    ext u; rw [manhattanNorm_vecMul_manhattanMWSGeneratorMatrix]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [dotProduct, mul_comm]
  rw [hfn_eq, Set.ncard_image_of_injective _
    manhattanNorm_vecMul_manhattanMWSGeneratorMatrix_injective,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hset : (Set.toFinite ({u : Fin k → ZMod q | u ≠ 0} : Set (Fin k → ZMod q))).toFinset =
      Finset.univ.erase (0 : Fin k → ZMod q) := by ext u; simp
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- `manhattanMWSCode q k` is a Manhattan-MWS code. -/
theorem isMWS_manhattanMWSCode (q k : ℕ) [Fact q.Prime] :
    IsMWS ZMod.val (manhattanMWSCode q k) := by
  rw [isMWS_iff, ncard_weightSet_manhattanMWSCode, finrank_manhattanMWSCode, ZMod.card,
    lineMaxWeightCard_zmodVal, pow_sub_one_div_mul_sub_one (Fact.out : q.Prime).one_lt k]

/-- `manhattanMWSCode q k` is a Manhattan-FWS code. -/
theorem isFWS_manhattanMWSCode (q k : ℕ) [Fact q.Prime] :
    IsFWS ZMod.val (manhattanMWSCode q k : Set (Fin ((q ^ k - 1) / (q - 1)) → ZMod q)) := by
  rw [isFWS_iff_ncard_weightSet_eq isCoordWeight_zmodVal (elemWeightSet_zmodVal q),
    Fintype.card_fin, ncard_weightSet_manhattanMWSCode,
    pow_sub_one_div_mul_sub_one (Fact.out : q.Prime).one_lt k]

/-- For any prime `q` and any `k : ℕ`, `maxWeightSetCard (ZMod q) ZMod.val k = q ^ k - 1`. -/
theorem maxWeightSetCard_zmodVal (q : ℕ) [Fact q.Prime] (k : ℕ) :
    maxWeightSetCard (ZMod q) ZMod.val k = q ^ k - 1 := by
  refine le_antisymm (maxWeightSetCard_zmodVal_le q k) ?_
  rw [maxWeightSetCard_def]
  exact le_csSup (bddAbove_weightSetCard (ZMod q) ZMod.val k)
    ⟨_, manhattanMWSCode q k, isFullLength_manhattanMWSCode q k,
      finrank_manhattanMWSCode q k, ncard_weightSet_manhattanMWSCode q k⟩

/-- For any prime `q` and any `k : ℕ`, `minMWSLength (ZMod q) ZMod.val k = (q ^ k - 1) / (q - 1)`.
-/
theorem minMWSLength_zmodVal (q : ℕ) [Fact q.Prime] (k : ℕ) :
    minMWSLength (ZMod q) ZMod.val k = (q ^ k - 1) / (q - 1) := by
  refine le_antisymm (minMWSLength_le (isFullLength_manhattanMWSCode q k)
    (finrank_manhattanMWSCode q k) (isMWS_manhattanMWSCode q k)) ?_
  refine le_minMWSLength ⟨_, manhattanMWSCode q k, isFullLength_manhattanMWSCode q k,
    finrank_manhattanMWSCode q k, isMWS_manhattanMWSCode q k⟩ fun n C _ hdim hmws ↦ ?_
  have hmul := maxWeightSetCard_zmodVal_le_mul_of_isMWS hdim hmws
  rw [maxWeightSetCard_zmodVal q k,
    ← pow_sub_one_div_mul_sub_one (Fact.out : q.Prime).one_lt k] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt)

end ManhattanMWS

/-! ### 3. Manhattan FWS codes and small values -/

section ManhattanFWS

/-- A full-length `[n, k]_q` Manhattan-FWS linear code exists over `ZMod q` (`q` prime) iff
`k ≤ n` and `n ≤ (q ^ k - 1) / (q - 1)`. -/
theorem exists_isFWS_zmodVal_iff (q : ℕ) [Fact q.Prime] (n k : ℕ) :
    (∃ C : LinearCode (ZMod q) (Fin n), C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
      IsFWS ZMod.val (C : Set (Fin n → ZMod q))) ↔ k ≤ n ∧ n ≤ (q ^ k - 1) / (q - 1) := by
  have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
  rw [exists_isFWS_iff (ZMod q) isCoordWeight_zmodVal (elemWeightSet_zmodVal q),
    Nat.sub_add_cancel hq1.le, pow_sub_one_div_eq_geomSum hq1 k]

/-- Existence threshold for `[n, k]_q` Manhattan-FWS codes without an explicit full-length
condition. -/
theorem exists_isFWS_zmodVal_iff' (q : ℕ) [Fact q.Prime] (n k : ℕ) :
    (∃ C : LinearCode (ZMod q) (Fin n), Module.finrank (ZMod q) C = k ∧
      IsFWS ZMod.val (C : Set (Fin n → ZMod q))) ↔ k ≤ n ∧ n ≤ (q ^ k - 1) / (q - 1) := by
  have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
  rw [exists_isFWS_iff' (ZMod q) isCoordWeight_zmodVal (elemWeightSet_zmodVal q),
    Nat.sub_add_cancel hq1.le, pow_sub_one_div_eq_geomSum hq1 k]

/-- For any prime `q` and any `k : ℕ`, `maxFWSLength (ZMod q) ZMod.val k = (q ^ k - 1) / (q - 1)`.
-/
theorem maxFWSLength_zmodVal_eq (q : ℕ) [Fact q.Prime] (k : ℕ) :
    maxFWSLength (ZMod q) ZMod.val k = (q ^ k - 1) / (q - 1) := by
  rw [maxFWSLength_eq_div (ZMod q) isCoordWeight_zmodVal (elemWeightSet_zmodVal q) k,
    Nat.sub_add_cancel (Fact.out : q.Prime).one_lt.le]

/-- Under Manhattan weight over `ZMod q` (`q` prime), `maxFWSLength` equals `minMWSLength`. -/
theorem maxFWSLength_zmodVal_eq_minMWSLength (q : ℕ) [Fact q.Prime] (k : ℕ) :
    maxFWSLength (ZMod q) ZMod.val k = minMWSLength (ZMod q) ZMod.val k := by
  rw [maxFWSLength_zmodVal_eq, minMWSLength_zmodVal]

/-- Whenever `k ≤ n ≤ (q ^ k - 1) / (q - 1)`, `maxWeightSetCardAtLen (ZMod q) ZMod.val n k`
equals `n * (q - 1)`. -/
theorem maxWeightSetCardAtLen_zmodVal_of_isFWS {q n k : ℕ} [Fact q.Prime]
    (hkn : k ≤ n) (hnub : n ≤ (q ^ k - 1) / (q - 1)) :
    maxWeightSetCardAtLen (ZMod q) ZMod.val n k = n * (q - 1) := by
  obtain ⟨C, hfull, hdim, hfws⟩ := (exists_isFWS_zmodVal_iff q n k).mpr ⟨hkn, hnub⟩
  have hcard : (weightSet ZMod.val (C : Set (Fin n → ZMod q))).ncard = n * (q - 1) := by
    simpa [Fintype.card_fin] using (isFWS_iff_ncard_weightSet_eq isCoordWeight_zmodVal
      (elemWeightSet_zmodVal q) (C : Set (Fin n → ZMod q))).mp hfws
  rw [maxWeightSetCardAtLen_def]
  exact le_antisymm (csSup_le ⟨n * (q - 1), C, hfull, hdim, hcard⟩
      fun _ ⟨D, _, _, h⟩ ↦ h ▸ ncard_weightSet_zmodVal_le _)
    (le_csSup (bddAbove_weightSetCardAtLen q n k) ⟨C, hfull, hdim, hcard⟩)

/-- No `k`-dimensional linear code of length `n < (q ^ k - 1) / (q - 1)` over `ZMod q` (`q`
prime) can be Manhattan-MWS. -/
theorem not_exists_isMWS_zmodVal_of_lt {q n k : ℕ} [Fact q.Prime]
    (hlt : n < (q ^ k - 1) / (q - 1)) :
    ¬ ∃ C : LinearCode (ZMod q) (Fin n), Module.finrank (ZMod q) C = k ∧ IsMWS ZMod.val C := by
  rintro ⟨C, hdim, hmws⟩
  have hmul := maxWeightSetCard_zmodVal_le_mul_of_isMWS hdim hmws
  rw [maxWeightSetCard_zmodVal q k,
    ← pow_sub_one_div_mul_sub_one (Fact.out : q.Prime).one_lt k] at hmul
  have := Nat.le_of_mul_le_mul_right hmul (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt); omega

/-- At the critical length `n = (q ^ k - 1) / (q - 1)`, a full-length `[n, k]_q` code exists that
is simultaneously Manhattan-MWS and Manhattan-FWS. -/
theorem exists_isMWS_and_isFWS_zmodVal (q : ℕ) [Fact q.Prime] (k : ℕ) :
    ∃ C : LinearCode (ZMod q) (Fin ((q ^ k - 1) / (q - 1))),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧ IsMWS ZMod.val C ∧
        IsFWS ZMod.val (C : Set (Fin ((q ^ k - 1) / (q - 1)) → ZMod q)) :=
  ⟨manhattanMWSCode q k, isFullLength_manhattanMWSCode q k, finrank_manhattanMWSCode q k,
    isMWS_manhattanMWSCode q k, isFWS_manhattanMWSCode q k⟩

private lemma table2_no_mws_aux (q n k : ℕ) [Fact q.Prime] {val : ℕ}
    (hk : k ≤ n) (hlt : n < (q ^ k - 1) / (q - 1)) (hval : n * (q - 1) = val) :
    maxWeightSetCardAtLen (ZMod q) ZMod.val n k = val ∧
    (¬ ∃ C : LinearCode (ZMod q) (Fin n), Module.finrank (ZMod q) C = k ∧ IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod q) (Fin n), C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
      IsFWS ZMod.val (C : Set (Fin n → ZMod q))) :=
  ⟨(maxWeightSetCardAtLen_zmodVal_of_isFWS hk hlt.le).trans hval,
    not_exists_isMWS_zmodVal_of_lt hlt, (exists_isFWS_zmodVal_iff q n k).mpr ⟨hk, hlt.le⟩⟩

private lemma table2_yes_mws_aux (q n k : ℕ) [Fact q.Prime] {val : ℕ}
    (hk : k ≤ n) (heq : (q ^ k - 1) / (q - 1) = n) (hval : n * (q - 1) = val) :
    maxWeightSetCardAtLen (ZMod q) ZMod.val n k = val ∧
    (∃ C : LinearCode (ZMod q) (Fin n), C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
      IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod q) (Fin n), C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
      IsFWS ZMod.val (C : Set (Fin n → ZMod q))) := by
  subst heq; obtain ⟨C, hfull, hdim, hmws, hfws⟩ := exists_isMWS_and_isFWS_zmodVal q k
  exact ⟨(maxWeightSetCardAtLen_zmodVal_of_isFWS hk le_rfl).trans hval,
    ⟨C, hfull, hdim, hmws⟩, ⟨C, hfull, hdim, hfws⟩⟩

/-- Optimal value `L_M(3, 2, 3) = 6`, with FWS existence and MWS nonexistence. -/
theorem table2_three_two_three : maxWeightSetCardAtLen (ZMod 3) ZMod.val 3 2 = 6 ∧
    (¬ ∃ C : LinearCode (ZMod 3) (Fin 3), Module.finrank (ZMod 3) C = 2 ∧ IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod 3) (Fin 3), C.IsFullLength ∧ Module.finrank (ZMod 3) C = 2 ∧
      IsFWS ZMod.val (C : Set (Fin 3 → ZMod 3))) :=
  table2_no_mws_aux 3 3 2 (by decide) (by decide) (by decide)

/-- Optimal value `L_M(4, 2, 3) = 8`, with simultaneous MWS and FWS existence. -/
theorem table2_four_two_three : maxWeightSetCardAtLen (ZMod 3) ZMod.val 4 2 = 8 ∧
    (∃ C : LinearCode (ZMod 3) (Fin 4), C.IsFullLength ∧ Module.finrank (ZMod 3) C = 2 ∧
      IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod 3) (Fin 4), C.IsFullLength ∧ Module.finrank (ZMod 3) C = 2 ∧
      IsFWS ZMod.val (C : Set (Fin 4 → ZMod 3))) :=
  table2_yes_mws_aux 3 4 2 (by decide) (by decide) (by decide)

/-- Optimal value `L_M(3, 2, 5) = 12`, with FWS existence and MWS nonexistence. -/
theorem table2_three_two_five : maxWeightSetCardAtLen (ZMod 5) ZMod.val 3 2 = 12 ∧
    (¬ ∃ C : LinearCode (ZMod 5) (Fin 3), Module.finrank (ZMod 5) C = 2 ∧ IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod 5) (Fin 3), C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
      IsFWS ZMod.val (C : Set (Fin 3 → ZMod 5))) :=
  table2_no_mws_aux 5 3 2 (by decide) (by decide) (by decide)

/-- Optimal value `L_M(4, 2, 5) = 16`, with FWS existence and MWS nonexistence. -/
theorem table2_four_two_five : maxWeightSetCardAtLen (ZMod 5) ZMod.val 4 2 = 16 ∧
    (¬ ∃ C : LinearCode (ZMod 5) (Fin 4), Module.finrank (ZMod 5) C = 2 ∧ IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod 5) (Fin 4), C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
      IsFWS ZMod.val (C : Set (Fin 4 → ZMod 5))) :=
  table2_no_mws_aux 5 4 2 (by decide) (by decide) (by decide)

/-- Optimal value `L_M(5, 2, 5) = 20`, with FWS existence and MWS nonexistence. -/
theorem table2_five_two_five : maxWeightSetCardAtLen (ZMod 5) ZMod.val 5 2 = 20 ∧
    (¬ ∃ C : LinearCode (ZMod 5) (Fin 5), Module.finrank (ZMod 5) C = 2 ∧ IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod 5) (Fin 5), C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
      IsFWS ZMod.val (C : Set (Fin 5 → ZMod 5))) :=
  table2_no_mws_aux 5 5 2 (by decide) (by decide) (by decide)

/-- Optimal value `L_M(6, 2, 5) = 24`, with simultaneous MWS and FWS existence. -/
theorem table2_six_two_five : maxWeightSetCardAtLen (ZMod 5) ZMod.val 6 2 = 24 ∧
    (∃ C : LinearCode (ZMod 5) (Fin 6), C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
      IsMWS ZMod.val C) ∧
    (∃ C : LinearCode (ZMod 5) (Fin 6), C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
      IsFWS ZMod.val (C : Set (Fin 6 → ZMod 5))) :=
  table2_yes_mws_aux 5 6 2 (by decide) (by decide) (by decide)

end ManhattanFWS

end Papers.arxiv_2207_08031

end

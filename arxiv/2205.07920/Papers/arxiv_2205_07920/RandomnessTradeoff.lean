module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Nunes, Mike Heddes, Tony Givargis,
   Alexandru Nicolau, "An Extension to Basis-Hypervectors for Learning from Circular Data in
   Hyperdimensional Computing", arXiv:2205.07920 (v1), https://arxiv.org/abs/2205.07920.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07920.CircularHypervectors
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Randomness-Correlation Trade-off (`r`-Hyperparameter) and Evaluation Metrics

This module formalizes Section 5.2 and Section 6.3 of Nunes, Heddes,
Givargis, and Nicolau (`arXiv:2205.07920v1`).

## Main declarations

* `Papers.arxiv_2205_07920.transitionsPerBlock`: transition count `n = r + (1 - r)(m - 1)` per
  concatenated level-hypervector block for `r ∈ [0, 1]`.
* `Papers.arxiv_2205_07920.concatLevelThreshold`, `Papers.arxiv_2205_07920.rConcatLevel`:
  stacked multi-block interpolation threshold `τ_l = 1 - ((l - 1) mod n) / n`, stacked level
  hypervectors, exact reduction to Algorithm 1 at `r = 0` (`rConcatLevel_zero_interior`), and
  exact reduction to independent random hypervectors at `r = 1` (`rConcatLevel_one_of_lt_one`).
* `Papers.arxiv_2205_07920.expected_normalizedHammingDist_randomBasis`,
  `Papers.arxiv_2205_07920.expected_normalizedHammingDist_circular_random`: pairwise
  quasi-orthogonality (`𝔼[δ(X_i, X_j)] = 1 / 2` for all `i ≠ j`) in the `r = 1` random limit for
  both level and circular hypervectors.
* `Papers.arxiv_2205_07920.normalizedAccuracyError`: normalized accuracy error
  `(1 - α) / (1 - ᾱ)` used to aggregate classification and regression results across `r ∈ [0, 1]`.

## Source correspondence

* ,  (`content/circularHVs.tex`,
  `content/images/r-circular-impact.tex`): `transitionsPerBlock`, `concatLevelThreshold`,
  `rConcatLevel`, `rConcatLevel_zero_interior`, `rConcatLevel_one_of_lt_one`,
  `expected_normalizedHammingDist_randomBasis`, `expected_normalizedHammingDist_circular_random`.
*  (`content/experiments.tex`): `normalizedAccuracyError`,
  `normalizedAccuracyError_self`, `normalizedAccuracyError_lt_one_of_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07920

open Finset MeasureTheory

/-! ### 1. Transition-count interpolation `n = r + (1 - r)(m - 1)` and modular thresholds -/

/-- Number of transitions `n = r + (1 - r)(m - 1)` per concatenated level-hypervector block for
trade-off hyperparameter `r ∈ [0, 1]`. -/
noncomputable def transitionsPerBlock (m : ℕ) (r : ℝ) : ℝ :=
  r + (1 - r) * ((m - 1 : ℕ) : ℝ)

/-- Definitional expansion of `transitionsPerBlock`. -/
theorem transitionsPerBlock_def (m : ℕ) (r : ℝ) :
    transitionsPerBlock m r = r + (1 - r) * ((m - 1 : ℕ) : ℝ) := rfl

/-- At `r = 0`, the entire set of `m` levels forms a single block with `m - 1` transitions. -/
@[simp, grind =]
theorem transitionsPerBlock_zero (m : ℕ) :
    transitionsPerBlock m 0 = ((m - 1 : ℕ) : ℝ) := by
  simp [transitionsPerBlock_def]

/-- At `r = 1`, each block contains `1` transition (two boundary random hypervectors). -/
@[simp, grind =]
theorem transitionsPerBlock_one (m : ℕ) :
    transitionsPerBlock m 1 = 1 := by
  simp [transitionsPerBlock_def]

/-- For `m ≥ 2` and `r ≤ 1`, `transitionsPerBlock m r ≥ 1`. -/
theorem transitionsPerBlock_ge_one {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ≤ 1) :
    1 ≤ transitionsPerBlock m r := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  rw [transitionsPerBlock_def]
  nlinarith

/-- For `m ≥ 2` and `r ≤ 1`, `transitionsPerBlock m r` is strictly positive. -/
theorem transitionsPerBlock_pos {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ≤ 1) :
    0 < transitionsPerBlock m r :=
  lt_of_lt_of_le zero_lt_one (transitionsPerBlock_ge_one hm hr)

/-- For `m ≥ 2` and `0 ≤ r`, `transitionsPerBlock m r ≤ m - 1`. -/
theorem transitionsPerBlock_le {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    transitionsPerBlock m r ≤ ((m - 1 : ℕ) : ℝ) := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  rw [transitionsPerBlock_def]
  nlinarith

/-- Transition count per block is antitone in `r` for `m ≥ 2`. -/
theorem transitionsPerBlock_anti {m : ℕ} (hm : 2 ≤ m) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    transitionsPerBlock m r₂ ≤ transitionsPerBlock m r₁ := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  rw [transitionsPerBlock_def, transitionsPerBlock_def]
  nlinarith

/-- Real-valued modular remainder `x mod n = x - ⌊x / n⌋ n` for `n > 0`. -/
noncomputable def realMod (x n : ℝ) : ℝ :=
  x - (Int.floor (x / n) : ℝ) * n

/-- Definitional expansion of `realMod`. -/
theorem realMod_def (x n : ℝ) :
    realMod x n = x - (Int.floor (x / n) : ℝ) * n := rfl

/-- Real modular remainder is nonnegative for `0 < n`. -/
theorem realMod_nonneg (x : ℝ) {n : ℝ} (hn : 0 < n) : 0 ≤ realMod x n := by
  have hfl : (Int.floor (x / n) : ℝ) ≤ x / n := Int.floor_le (x / n)
  have hmul : (Int.floor (x / n) : ℝ) * n ≤ x := (le_div_iff₀ hn).mp hfl
  rw [realMod_def]
  linarith

/-- Real modular remainder is strictly less than `n` for `0 < n`. -/
theorem realMod_lt (x : ℝ) {n : ℝ} (hn : 0 < n) : realMod x n < n := by
  have hfl : x / n < (Int.floor (x / n) : ℝ) + 1 := Int.lt_floor_add_one (x / n)
  have hmul : x < ((Int.floor (x / n) : ℝ) + 1) * n := (div_lt_iff₀ hn).mp hfl
  rw [realMod_def]
  linarith

/-- When `0 ≤ x < n`, `realMod x n = x`. -/
theorem realMod_of_nonneg_lt {x n : ℝ} (hx0 : 0 ≤ x) (hxn : x < n) : realMod x n = x := by
  have hn : 0 < n := lt_of_le_of_lt hx0 hxn
  have hfl : Int.floor (x / n) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx0 hn.le, (div_lt_one hn).mpr hxn⟩
  simp [realMod_def, hfl]

/-- For every integer `k : ℤ`, `realMod (k : ℝ) 1 = 0`. -/
@[simp, grind =]
theorem realMod_int_one (k : ℤ) : realMod (k : ℝ) 1 = 0 := by
  simp [realMod_def]

/-- Stacked level-hypervector interpolation threshold `τ_l = 1 - (l mod n) / n` (0-indexed
`l : Fin m`) for randomness trade-off parameter `r`. -/
noncomputable def concatLevelThreshold (m : ℕ) (r : ℝ) (l : Fin m) : ℝ :=
  1 - realMod (l.val : ℝ) (transitionsPerBlock m r) / transitionsPerBlock m r

/-- Definitional expansion of `concatLevelThreshold`. -/
theorem concatLevelThreshold_def (m : ℕ) (r : ℝ) (l : Fin m) :
    concatLevelThreshold m r l =
      1 - realMod (l.val : ℝ) (transitionsPerBlock m r) / transitionsPerBlock m r := rfl

/-- For `m ≥ 2` and `r ≤ 1`, `concatLevelThreshold m r l` lies in `(0, 1]`. -/
theorem concatLevelThreshold_pos {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ≤ 1) (l : Fin m) :
    0 < concatLevelThreshold m r l := by
  have hn : 0 < transitionsPerBlock m r := transitionsPerBlock_pos hm hr
  have hlt : realMod (l.val : ℝ) (transitionsPerBlock m r) / transitionsPerBlock m r < 1 :=
    (div_lt_one hn).mpr (realMod_lt _ hn)
  rw [concatLevelThreshold_def]
  linarith

/-- For `m ≥ 2` and `r ≤ 1`, `concatLevelThreshold m r l ≤ 1`. -/
theorem concatLevelThreshold_le_one {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ≤ 1) (l : Fin m) :
    concatLevelThreshold m r l ≤ 1 := by
  have hn : 0 < transitionsPerBlock m r := transitionsPerBlock_pos hm hr
  have hnn : 0 ≤ realMod (l.val : ℝ) (transitionsPerBlock m r) / transitionsPerBlock m r :=
    div_nonneg (realMod_nonneg _ hn) hn.le
  rw [concatLevelThreshold_def]
  linarith

/-- At `r = 0`, `concatLevelThreshold m 0 l` coincides with `levelThreshold m l` for all
non-terminal levels `l.val < m - 1`. -/
theorem concatLevelThreshold_zero {m : ℕ} {l : Fin m} (hl : l.val < m - 1) :
    concatLevelThreshold m 0 l = levelThreshold m l := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (l.val : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hl
  rw [concatLevelThreshold_def, transitionsPerBlock_zero,
    realMod_of_nonneg_lt (Nat.cast_nonneg _) hlt, levelThreshold_def]
  have hsub : ((m - 1 - l.val : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (l.val : ℝ) :=
    Nat.cast_sub (by omega)
  rw [hsub]
  field_simp [hm1_pos.ne']

/-- At `r = 1`, `concatLevelThreshold m 1 l = 1` for every level `l : Fin m`. -/
@[simp, grind =]
theorem concatLevelThreshold_one (m : ℕ) (l : Fin m) :
    concatLevelThreshold m 1 l = 1 := by
  have hcast : ((l.val : ℝ)) = ((l.val : ℤ) : ℝ) := by norm_cast
  rw [concatLevelThreshold_def, transitionsPerBlock_one, hcast, realMod_int_one]
  norm_num

/-! ### 2. Stacked multi-block level hypervectors and `r = 0` / `r = 1` specializations -/

/-- Block index `⌊l / n⌋` assigning level `l : Fin m` to its concatenated level-hypervector
segment. -/
noncomputable def concatBlockIndex (m : ℕ) (r : ℝ) (l : Fin m) : ℕ :=
  Int.toNat (Int.floor ((l.val : ℝ) / transitionsPerBlock m r))

/-- Definitional expansion of `concatBlockIndex`. -/
theorem concatBlockIndex_def (m : ℕ) (r : ℝ) (l : Fin m) :
    concatBlockIndex m r l = Int.toNat (Int.floor ((l.val : ℝ) / transitionsPerBlock m r)) := rfl

/-- For `m ≥ 2` and `r ≤ 1`, `concatBlockIndex m r l < m`. -/
theorem concatBlockIndex_lt {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ≤ 1) (l : Fin m) :
    concatBlockIndex m r l < m := by
  have hn1 : 1 ≤ transitionsPerBlock m r := transitionsPerBlock_ge_one hm hr
  have hdiv : (l.val : ℝ) / transitionsPerBlock m r ≤ (l.val : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hn1
  have hfl : Int.floor ((l.val : ℝ) / transitionsPerBlock m r) ≤ (l.val : ℤ) :=
    Int.floor_le_iff.mpr (by exact_mod_cast lt_of_le_of_lt hdiv (lt_add_one (l.val : ℝ)))
  rw [concatBlockIndex_def]
  omega

/-- At `r = 0`, every level `l.val < m - 1` lies in block `0`. -/
theorem concatBlockIndex_zero (m : ℕ) {l : Fin m} (hl : l.val < m - 1) :
    concatBlockIndex m 0 l = 0 := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (l.val : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hl
  have hfl : Int.floor ((l.val : ℝ) / ((m - 1 : ℕ) : ℝ)) = 0 :=
    Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (Nat.cast_nonneg _) hm1_pos.le, (div_lt_one hm1_pos).mpr hlt⟩
  simp [concatBlockIndex_def, transitionsPerBlock_zero, hfl]

/-- At `r = 1`, level `l : Fin m` lies in block `l.val`. -/
@[simp, grind =]
theorem concatBlockIndex_one (m : ℕ) (l : Fin m) :
    concatBlockIndex m 1 l = l.val := by
  have hcast : ((l.val : ℝ)) = ((l.val : ℤ) : ℝ) := by norm_cast
  rw [concatBlockIndex_def, transitionsPerBlock_one, div_one, hcast, Int.floor_intCast,
    Int.toNat_natCast]

/-- Stacked multi-block level hypervectors interpolating between boundary random hypervectors
`B_0, …, B_m` via per-block uniform filters `Φ_0, …, Φ_{m-1}`. -/
noncomputable def rConcatLevel {d : ℕ} (m : ℕ) (r : ℝ)
    (B : Fin (m + 1) → Hypervector d) (Φ : Fin m → (Fin d → ℝ)) (l : Fin m) : Hypervector d :=
  fun k ↦
    if hb : concatBlockIndex m r l < m then
      if Φ ⟨concatBlockIndex m r l, hb⟩ k < concatLevelThreshold m r l then
        B ⟨concatBlockIndex m r l, Nat.lt_succ_of_lt hb⟩ k
      else
        B ⟨concatBlockIndex m r l + 1, Nat.succ_lt_succ hb⟩ k
    else
      B ⟨m, Nat.lt_succ_self m⟩ k

/-- At `r = 0`, `rConcatLevel` agrees identically with Algorithm 1 on all interior levels
`0 < l.val < m - 1`. -/
theorem rConcatLevel_zero_interior {d m : ℕ} (hm : 2 ≤ m)
    (B : Fin (m + 1) → Hypervector d) (Φ : Fin m → (Fin d → ℝ))
    {l : Fin m} (hl0 : l.val ≠ 0) (hlm : l.val ≠ m - 1) :
    rConcatLevel m 0 B Φ l =
      algorithm1Level m (fun k : Fin d ↦
        (B ⟨0, Nat.zero_lt_succ m⟩ k, B ⟨1, by omega⟩ k, Φ ⟨0, by omega⟩ k)) l := by
  have hlt : l.val < m - 1 := by omega
  have hb : concatBlockIndex m 0 l = 0 := concatBlockIndex_zero m hlt
  have hτ : concatLevelThreshold m 0 l = levelThreshold m l := concatLevelThreshold_zero hlt
  ext k
  simp [rConcatLevel, hb, hτ, algorithm1Level_apply, algoCoord_def, hl0, hlm,
    Nat.zero_lt_of_lt l.isLt]

/-- At `r = 1`, whenever filter coordinates satisfy `Φ_l^k < 1` (which holds almost surely on
`[0, 1]^d`), `rConcatLevel` reduces to the independent random-hypervector basis `B_l`. -/
theorem rConcatLevel_one_of_lt_one {d m : ℕ} (B : Fin (m + 1) → Hypervector d)
    (Φ : Fin m → (Fin d → ℝ)) (l : Fin m) {k : Fin d} (hΦ : Φ l k < 1) :
    rConcatLevel m 1 B Φ l k = B ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩ k := by
  simp [rConcatLevel, concatBlockIndex_one, concatLevelThreshold_one, l.isLt, hΦ]

/-! ### 3. Random-basis quasi-orthogonality at `r = 1` for level and circular hypervectors -/

/-- Product probability measure on `Fin N → Hypervector d` modeling `N` independent uniformly
sampled `d`-dimensional binary hypervectors (`r = 1` random-basis limit). -/
noncomputable def randomBasisMeasure (N d : ℕ) : Measure (Fin N → Hypervector d) :=
  Measure.pi (fun _ : Fin N ↦ Measure.pi (fun _ : Fin d ↦ uniformBoolMeasure))

/-- `randomBasisMeasure N d` is a probability measure. -/
instance instIsProbabilityMeasureRandomBasis (N d : ℕ) :
    IsProbabilityMeasure (randomBasisMeasure N d) := by
  unfold randomBasisMeasure
  infer_instance

private def xorFinset {α : Type*} (S : Finset α) (v : α → Bool) : Bool :=
  decide ((S.filter (fun r ↦ v r = true)).card % 2 = 1)

private lemma xorFinset_empty {α : Type*} (v : α → Bool) :
    xorFinset ∅ v = false := by
  simp [xorFinset]

private lemma xorFinset_singleton {α : Type*} (a : α) (v : α → Bool) :
    xorFinset {a} v = v a := by
  by_cases h : v a = true
  · have hfilt : ({a} : Finset α).filter (fun r ↦ v r = true) = {a} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, hr ▸ h⟩⟩
    simp [xorFinset, hfilt, h]
  · have hf : v a = false := Bool.eq_false_iff.mpr h
    have hfilt : ({a} : Finset α).filter (fun r ↦ v r = true) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact h
    simp [xorFinset, hfilt, hf]

private lemma xorFinset_insert {α : Type*} [DecidableEq α] {a : α} {S : Finset α} (ha : a ∉ S)
    (v : α → Bool) :
    xorFinset (insert a S) v = Bool.xor (v a) (xorFinset S v) := by
  by_cases hv : v a = true
  · have hnot : a ∉ S.filter (fun r ↦ v r = true) := by simp [ha]
    have hfilt : (insert a S).filter (fun r ↦ v r = true) =
        insert a (S.filter (fun r ↦ v r = true)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hr, hvr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, hvr⟩
      · rintro (rfl | ⟨hr, hvr⟩)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr hr, hvr⟩
    simp only [xorFinset, hfilt, Finset.card_insert_of_notMem hnot, hv, Bool.true_xor]
    set n := (S.filter (fun r ↦ v r = true)).card
    by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega
  · have hvf : v a = false := Bool.eq_false_iff.mpr hv
    have hfilt : (insert a S).filter (fun r ↦ v r = true) =
        S.filter (fun r ↦ v r = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hr, hvr⟩
        · exact absurd hvr hv
        · exact ⟨hr, hvr⟩
      · rintro ⟨hr, hvr⟩
        exact ⟨Or.inr hr, hvr⟩
    simp only [xorFinset, hfilt, hvf, Bool.false_xor]

private lemma xorFinset_pair {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j) (v : α → Bool) :
    xorFinset {i, j} v = Bool.xor (v i) (v j) := by
  rw [xorFinset_insert (Finset.notMem_singleton.mpr hij), xorFinset_singleton]

private lemma xorFinset_symmDiff {α : Type*} [DecidableEq α] (S T : Finset α) (v : α → Bool) :
    Bool.xor (xorFinset S v) (xorFinset T v) = xorFinset (symmDiff S T) v := by
  induction S using Finset.induction_on with
  | empty =>
    rw [← Finset.bot_eq_empty, bot_symmDiff, Finset.bot_eq_empty, xorFinset_empty, Bool.false_xor]
  | insert a S ha ih =>
    rw [xorFinset_insert ha, Bool.xor_assoc, ih]
    by_cases haT : a ∈ T
    · have h1 : symmDiff (insert a S) T = (symmDiff S T).erase a := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (⟨rfl | hxS, hxT⟩ | ⟨hxT, hxnot⟩)
          · exact absurd haT hxT
          · refine ⟨?_, Or.inl ⟨hxS, hxT⟩⟩
            rintro rfl; exact ha hxS
          · refine ⟨?_, Or.inr ⟨hxT, fun hxS ↦ hxnot (Or.inr hxS)⟩⟩
            rintro rfl; exact hxnot (Or.inl rfl)
        · rintro ⟨hxa, ⟨hxS, hxT⟩ | ⟨hxT, hxS⟩⟩
          · exact Or.inl ⟨Or.inr hxS, hxT⟩
          · exact Or.inr ⟨hxT, fun h ↦ h.elim hxa hxS⟩
      have haST : a ∈ symmDiff S T := Finset.mem_symmDiff.mpr (Or.inr ⟨haT, ha⟩)
      have hins : insert a ((symmDiff S T).erase a) = symmDiff S T := Finset.insert_erase haST
      have hstep : xorFinset (symmDiff S T) v =
          Bool.xor (v a) (xorFinset ((symmDiff S T).erase a) v) := by
        conv_lhs => rw [← hins]
        exact xorFinset_insert (Finset.notMem_erase a (symmDiff S T)) v
      rw [h1, hstep, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · have h1 : symmDiff (insert a S) T = insert a (symmDiff S T) := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert]
        constructor
        · rintro (⟨rfl | hxS, hxT⟩ | ⟨hxT, hxnot⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hxS, hxT⟩)
          · exact Or.inr (Or.inr ⟨hxT, fun hxS ↦ hxnot (Or.inr hxS)⟩)
        · rintro (rfl | ⟨hxS, hxT⟩ | ⟨hxT, hxS⟩)
          · exact Or.inl ⟨Or.inl rfl, haT⟩
          · exact Or.inl ⟨Or.inr hxS, hxT⟩
          · refine Or.inr ⟨hxT, fun h ↦ ?_⟩
            rcases h with rfl | hxS'
            · exact haT hxT
            · exact hxS hxS'
      have haST : a ∉ symmDiff S T := by simp [Finset.mem_symmDiff, ha, haT]
      rw [h1, xorFinset_insert haST]

private lemma uniformBool_xor_finset_prob {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) :
    (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)).real
      {v : Fin N → Bool | xorFinset S v = true} = 1 / 2 := by
  obtain ⟨i₀, hi₀⟩ := hS
  let S' := S.erase i₀
  have hfold : ∀ v : Fin N → Bool,
      xorFinset S v = Bool.xor (v i₀) (xorFinset S' v) := by
    intro v
    have hins : insert i₀ S' = S := Finset.insert_erase hi₀
    conv_lhs => rw [← hins]
    exact xorFinset_insert (Finset.notMem_erase i₀ S) v
  let boolNotEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let toggle : (Fin N → Bool) ≃ᵐ (Fin N → Bool) :=
    { toEquiv := Equiv.piCongrRight fun i ↦ if i = i₀ then boolNotEquiv else Equiv.refl Bool
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hmp : MeasurePreserving toggle
      (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure))
      (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) := by
    refine ⟨Measurable.of_discrete, ?_⟩
    symm
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
    have hpre : toggle ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i ↦ if i = i₀ then boolNotEquiv ⁻¹' s i else s i := by
      ext v
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, toggle,
        MeasurableEquiv.coe_mk, Equiv.piCongrRight_apply]
      refine forall_congr' fun i ↦ ?_
      split_ifs with hi <;> simp [hi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · by_cases hs0 : false ∈ s i <;> by_cases hs1 : true ∈ s i
      · have hsi : s i = Set.univ := by
          ext b; cases b <;> simp [hs0, hs1]
        have hsi' : boolNotEquiv ⁻¹' s i = Set.univ := by
          rw [hsi]; rfl
        rw [hsi', hsi]
      · have hsi : s i = {false} := by
          ext b; cases b <;> simp [hs0, hs1]
        have hsi' : boolNotEquiv ⁻¹' s i = {true} := by
          rw [hsi]; ext b; cases b <;> simp [boolNotEquiv]
        rw [hsi', hsi]
        simp [uniformBoolMeasure_def]
      · have hsi : s i = {true} := by
          ext b; cases b <;> simp [hs0, hs1]
        have hsi' : boolNotEquiv ⁻¹' s i = {false} := by
          rw [hsi]; ext b; cases b <;> simp [boolNotEquiv]
        rw [hsi', hsi]
        simp [uniformBoolMeasure_def]
      · have hsi : s i = ∅ := by
          ext b; cases b <;> simp [hs0, hs1]
        have hsi' : boolNotEquiv ⁻¹' s i = ∅ := by
          rw [hsi]; rfl
        rw [hsi', hsi]
    · rfl
  let A : Set (Fin N → Bool) := {v | xorFinset S v = true}
  have hpreA : toggle ⁻¹' A = Aᶜ := by
    ext v
    have hrest : xorFinset S' (toggle v) = xorFinset S' v := by
      have hfilt : S'.filter (fun r ↦ toggle v r = true) = S'.filter (fun r ↦ v r = true) := by
        refine Finset.filter_congr fun i hi ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [toggle, hne]
      simp [xorFinset, hfilt]
    have hi0_val : toggle v i₀ = !(v i₀) := by simp [toggle, boolNotEquiv]
    simp only [A, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, hfold, hi0_val, hrest]
    cases v i₀ <;> cases xorFinset S' v <;> simp
  have hmeasA : MeasurableSet A := MeasurableSet.of_discrete
  have hcompl_eq : (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) Aᶜ =
      (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) A := by
    rw [← hpreA, ← Measure.map_apply Measurable.of_discrete hmeasA, hmp.map_eq]
  have hsum : (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) A +
      (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) Aᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hmeasA.compl, Set.union_compl_self, measure_univ]
  rw [hcompl_eq, ← two_mul] at hsum
  have hA_enn : (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) A = 2⁻¹ := by
    calc (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) A
        = 2⁻¹ * (2 * (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      _ = 2⁻¹ * 1 := by rw [hsum]
      _ = 2⁻¹ := mul_one _
  rw [measureReal_def, hA_enn]
  norm_num

/-- For independent uniformly sampled binary hypervectors `B_0, …, B_{N-1}`, any two distinct
hypervectors `B_i` and `B_j` (`i ≠ j`) are quasi-orthogonal in expectation
(`𝔼[δ(B_i, B_j)] = 1 / 2`). -/
theorem expected_normalizedHammingDist_randomBasis {N d : ℕ} (hd : 0 < d)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ B, normalizedHammingDist (B i) (B j) ∂randomBasisMeasure N d = 1 / 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let E : Set (Fin N → Bool) := {v : Fin N → Bool | xorFinset ({i, j} : Finset (Fin N)) v = true}
  have hpoint : ∀ B : Fin N → Hypervector d,
      normalizedHammingDist (B i) (B j) =
        (∑ k : Fin d, E.indicator (fun _ ↦ (1 : ℝ)) (fun r : Fin N ↦ B r k)) / (d : ℝ) := by
    intro B
    rw [normalizedHammingDist_def, hammingDist, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfold : xorFinset ({i, j} : Finset (Fin N)) (fun r : Fin N ↦ B r k) =
        Bool.xor (B i k) (B j k) := xorFinset_pair hij _
    by_cases h : B i k = B j k <;> simp [E, Set.mem_ofPred_eq, hfold, h]
  simp_rw [hpoint]
  rw [integral_div]
  have hmeasE : MeasurableSet E := MeasurableSet.of_discrete
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun B : Fin N → Hypervector d ↦ E.indicator (fun _ ↦ (1 : ℝ)) (fun r ↦ B r k))
        (randomBasisMeasure N d) := by
    intro k _
    have heq : (fun B : Fin N → Hypervector d ↦ E.indicator (fun _ ↦ (1 : ℝ)) (fun r ↦ B r k)) =
        {B : Fin N → Hypervector d | (fun r ↦ B r k) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext B; rfl
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  rw [integral_finsetSum _ hint]
  have hterm : ∀ k : Fin d,
      (∫ B : Fin N → Hypervector d, E.indicator (fun _ ↦ (1 : ℝ)) (fun r ↦ B r k)
        ∂randomBasisMeasure N d) = 1 / 2 := by
    intro k
    let evalK : (Fin N → Hypervector d) → (Fin N → Bool) := fun B r ↦ B r k
    have hmp : MeasurePreserving evalK (randomBasisMeasure N d)
        (Measure.pi (fun _ : Fin N ↦ uniformBoolMeasure)) := by
      unfold randomBasisMeasure
      refine ⟨Measurable.of_discrete, ?_⟩
      symm
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete
        (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
      have hpre : evalK ⁻¹' (Set.univ.pi s) =
          Set.univ.pi fun r : Fin N ↦ Set.univ.pi fun k' : Fin d ↦
            if k' = k then s r else Set.univ := by
        ext B
        simp only [evalK, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro h r k'
          split_ifs with hk'
          · subst hk'; exact h r
          · trivial
        · intro h r
          simpa using h r k
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Measure.pi_pi]
      have hprod : (∏ k' : Fin d, uniformBoolMeasure (if k' = k then s r else Set.univ)) =
          uniformBoolMeasure (s r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [reduceIte]
        have hrest : (∏ k' ∈ Finset.univ.erase k,
            uniformBoolMeasure (if k' = k then s r else Set.univ)) = 1 := by
          refine Finset.prod_eq_one fun k' hk' ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk')]
          exact measure_univ
        rw [hrest, mul_one]
      exact hprod
    have hpre : (fun B : Fin N → Hypervector d ↦ E.indicator (fun _ ↦ (1 : ℝ)) (evalK B)) =
        (evalK ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := by
      ext B; rfl
    rw [hpre, MeasureTheory.integral_indicator (hmp.measurable hmeasE),
      MeasureTheory.setIntegral_const, hmp.measureReal_preimage hmeasE.nullMeasurableSet,
      smul_eq_mul, mul_one]
    simpa [E] using uniformBool_xor_finset_prob
      ({i, j} : Finset (Fin N)) ⟨i, Finset.mem_insert_self i _⟩
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_ne]

private def circularSupportSet (h : ℕ) (i : Fin (2 * h)) : Finset (Fin (h + 1)) :=
  if hi : i.val ≤ h then
    {⟨i.val, Nat.lt_succ_of_le hi⟩}
  else
    {⟨h, Nat.lt_succ_self h⟩, ⟨0, Nat.zero_lt_succ h⟩, ⟨i.val - h, by omega⟩}

private lemma circularHV_coord_eq_fold {d h : ℕ} (B : Fin (h + 1) → Hypervector d)
    (i : Fin (2 * h)) (k : Fin d) :
    circularHV h B i k = xorFinset (circularSupportSet h i) (fun r ↦ B r k) := by
  by_cases hi : i.val ≤ h
  · rw [circularHV_phase1 h B hi]
    simp [circularSupportSet, hi, xorFinset_singleton]
  · have h1 : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) ∉
        ({⟨0, Nat.zero_lt_succ h⟩, ⟨i.val - h, by omega⟩} : Finset (Fin (h + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have h2 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) ∉
        ({⟨i.val - h, by omega⟩} : Finset (Fin (h + 1))) := by
      simp only [Finset.mem_singleton, Fin.ext_iff]
      omega
    simp only [circularHV_def, circularSupportSet, hi, dite_false, bind_apply]
    rw [xorFinset_insert h1, xorFinset_insert h2, xorFinset_singleton]

private lemma symmDiff_circularSupportSet_nonempty {h : ℕ} {i j : Fin (2 * h)} (hij : i ≠ j) :
    (symmDiff (circularSupportSet h i) (circularSupportSet h j)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, symmDiff_eq_empty] at hemp
  apply hij
  ext
  by_cases hi : i.val ≤ h <;> by_cases hj : j.val ≤ h
  · have hmem : (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (h + 1)) ∈ circularSupportSet h j := by
      rw [← hemp]
      simp [circularSupportSet, hi]
    simp only [circularSupportSet, hj, dite_true, Finset.mem_singleton, Fin.ext_iff] at hmem
    exact hmem
  · have hcard1 : (circularSupportSet h i).card = 1 := by simp [circularSupportSet, hi]
    have hcard2 : (circularSupportSet h j).card = 3 := by
      have h1 : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) ∉
          ({⟨0, Nat.zero_lt_succ h⟩, ⟨j.val - h, by omega⟩} : Finset (Fin (h + 1))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have h2 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) ∉
          ({⟨j.val - h, by omega⟩} : Finset (Fin (h + 1))) := by
        simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      simp only [circularSupportSet, hj, dite_false]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    rw [hemp] at hcard1
    omega
  · have hcard1 : (circularSupportSet h i).card = 3 := by
      have h1 : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) ∉
          ({⟨0, Nat.zero_lt_succ h⟩, ⟨i.val - h, by omega⟩} : Finset (Fin (h + 1))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have h2 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) ∉
          ({⟨i.val - h, by omega⟩} : Finset (Fin (h + 1))) := by
        simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      simp only [circularSupportSet, hi, dite_false]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hcard2 : (circularSupportSet h j).card = 1 := by simp [circularSupportSet, hj]
    rw [hemp] at hcard1
    omega
  · have hmem : (⟨i.val - h, by omega⟩ : Fin (h + 1)) ∈ circularSupportSet h j := by
      rw [← hemp]
      simp [circularSupportSet, hi]
    simp only [circularSupportSet, hj, dite_false, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff] at hmem
    omega

/-- **Circular `r = 1` random limit**: when `r = 1` in Phase 1 (so `L_0, …, L_h` are independent
uniform random hypervectors), every pair of distinct circular hypervectors `C_i` and `C_j`
(`i ≠ j` in `Fin (2 * h)`) is quasi-orthogonal in expectation (`𝔼[δ(C_i, C_j)] = 1 / 2`). -/
theorem expected_normalizedHammingDist_circular_random {h d : ℕ} (hd : 0 < d)
    {i j : Fin (2 * h)} (hij : i ≠ j) :
    ∫ B, normalizedHammingDist (circularHV h B i) (circularHV h B j)
      ∂randomBasisMeasure (h + 1) d = 1 / 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let S := symmDiff (circularSupportSet h i) (circularSupportSet h j)
  let E : Set (Fin (h + 1) → Bool) := {v | xorFinset S v = true}
  have hpoint : ∀ B : Fin (h + 1) → Hypervector d,
      normalizedHammingDist (circularHV h B i) (circularHV h B j) =
        (∑ k : Fin d, E.indicator (fun _ ↦ (1 : ℝ)) (fun r : Fin (h + 1) ↦ B r k)) / (d : ℝ) := by
    intro B
    rw [normalizedHammingDist_def, hammingDist, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxor : xorFinset S (fun r ↦ B r k) =
        Bool.xor (circularHV h B i k) (circularHV h B j k) := by
      rw [circularHV_coord_eq_fold, circularHV_coord_eq_fold, xorFinset_symmDiff]
    by_cases h : circularHV h B i k = circularHV h B j k <;>
      simp [E, Set.mem_ofPred_eq, hxor, h]
  simp_rw [hpoint]
  rw [integral_div]
  have hmeasE : MeasurableSet E := MeasurableSet.of_discrete
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Integrable
        (fun B : Fin (h + 1) → Hypervector d ↦ E.indicator (fun _ ↦ (1 : ℝ)) (fun r ↦ B r k))
        (randomBasisMeasure (h + 1) d) := by
    intro k _
    have heq :
        (fun B : Fin (h + 1) → Hypervector d ↦ E.indicator (fun _ ↦ (1 : ℝ)) (fun r ↦ B r k)) =
        {B : Fin (h + 1) → Hypervector d | (fun r ↦ B r k) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext B; rfl
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  rw [integral_finsetSum _ hint]
  have hterm : ∀ k : Fin d,
      (∫ B : Fin (h + 1) → Hypervector d, E.indicator (fun _ ↦ (1 : ℝ)) (fun r ↦ B r k)
        ∂randomBasisMeasure (h + 1) d) = 1 / 2 := by
    intro k
    let evalK : (Fin (h + 1) → Hypervector d) → (Fin (h + 1) → Bool) := fun B r ↦ B r k
    have hmp : MeasurePreserving evalK (randomBasisMeasure (h + 1) d)
        (Measure.pi (fun _ : Fin (h + 1) ↦ uniformBoolMeasure)) := by
      unfold randomBasisMeasure
      refine ⟨Measurable.of_discrete, ?_⟩
      symm
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete
        (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
      have hpre : evalK ⁻¹' (Set.univ.pi s) =
          Set.univ.pi fun r : Fin (h + 1) ↦ Set.univ.pi fun k' : Fin d ↦
            if k' = k then s r else Set.univ := by
        ext B
        simp only [evalK, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro h r k'
          split_ifs with hk'
          · subst hk'; exact h r
          · trivial
        · intro h r
          simpa using h r k
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Measure.pi_pi]
      have hprod : (∏ k' : Fin d, uniformBoolMeasure (if k' = k then s r else Set.univ)) =
          uniformBoolMeasure (s r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [reduceIte]
        have hrest : (∏ k' ∈ Finset.univ.erase k,
            uniformBoolMeasure (if k' = k then s r else Set.univ)) = 1 := by
          refine Finset.prod_eq_one fun k' hk' ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk')]
          exact measure_univ
        rw [hrest, mul_one]
      exact hprod
    have hpre : (fun B : Fin (h + 1) → Hypervector d ↦ E.indicator (fun _ ↦ (1 : ℝ)) (evalK B)) =
        (evalK ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := by
      ext B; rfl
    rw [hpre, MeasureTheory.integral_indicator (hmp.measurable hmeasE),
      MeasureTheory.setIntegral_const, hmp.measureReal_preimage hmeasE.nullMeasurableSet,
      smul_eq_mul, mul_one]
    simpa [E] using uniformBool_xor_finset_prob S (symmDiff_circularSupportSet_nonempty hij)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_ne]

/-! ### 4. Normalized accuracy error -/

/-- Normalized accuracy error `(1 - α) / (1 - ᾱ)` comparing model accuracy `α` against reference
random-hypervector accuracy `ᾱ` (`experiments.tex:67`). -/
noncomputable def normalizedAccuracyError (α αRef : ℝ) : ℝ :=
  (1 - α) / (1 - αRef)

/-- Definitional expansion of `normalizedAccuracyError`. -/
theorem normalizedAccuracyError_def (α αRef : ℝ) :
    normalizedAccuracyError α αRef = (1 - α) / (1 - αRef) := rfl

/-- At reference accuracy `α = ᾱ < 1`, the normalized accuracy error equals `1`. -/
theorem normalizedAccuracyError_self {αRef : ℝ} (hRef : αRef < 1) :
    normalizedAccuracyError αRef αRef = 1 := by
  have hne : 1 - αRef ≠ 0 := by linarith
  rw [normalizedAccuracyError_def, div_self hne]

/-- Whenever `ᾱ < α` and `ᾱ < 1`, the normalized accuracy error is strictly less than `1`. -/
theorem normalizedAccuracyError_lt_one_of_gt {α αRef : ℝ} (hgt : αRef < α) (hRef : αRef < 1) :
    normalizedAccuracyError α αRef < 1 := by
  have hpos : 0 < 1 - αRef := by linarith
  rw [normalizedAccuracyError_def, div_lt_one hpos]
  linarith

/-- Normalized accuracy error is nonnegative whenever `α ≤ 1` and `ᾱ < 1`. -/
theorem normalizedAccuracyError_nonneg {α αRef : ℝ} (hα : α ≤ 1) (hRef : αRef < 1) :
    0 ≤ normalizedAccuracyError α αRef := by
  rw [normalizedAccuracyError_def]
  exact div_nonneg (by linarith) (by linarith)

/-- Perfect classification accuracy `α = 1` achieves normalized accuracy error `0`. -/
theorem normalizedAccuracyError_perfect (αRef : ℝ) :
    normalizedAccuracyError 1 αRef = 0 := by
  simp [normalizedAccuracyError_def]

end Papers.arxiv_2205_07920

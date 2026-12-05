module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Alonistiotis, Antonis Antonopoulos,
   Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis, "Approximating
   Subset Sum Ratio via Partition Computations", arXiv:2201.04165,
   https://arxiv.org/abs/2201.04165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2201_04165.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bin Partition, Lemma 1, and Cardinality Bound on Large Elements

Formalizes Section 3.2 (`main.tex:274–335`) of `arXiv:2201.04165`:
splitting `[0, n · a_n]` into bins of width `l = ε² · a_n`, Lemma 1
(`lem:two_sets_one_bin`), the exact cardinality bound `2 ^ |L| ≤ n / ε²`
(`|L| ≤ log₂(n / ε²)`), and the early-terminating bin-filling collision detector
with `TimeM ℕ` step bound `O(n / ε²)`.

## Main definitions

- `Papers.arxiv_2201_04165.binWidth`, `binIndex`: bin width `l = ε² · a_n` and bin index
  `⌊s / l⌋₊`.
- `Papers.arxiv_2201_04165.findBinCollisionM`: bin-filling subset-sum scan in `TimeM ℕ`.

## Main results

- `Papers.arxiv_2201_04165.lem_two_sets_one_bin`: Lemma 1 (`lem:two_sets_one_bin`,
  `main.tex:295–330`).
- `Papers.arxiv_2201_04165.card_powerset_largeElems_le` and
  `Papers.arxiv_2201_04165.card_largeElems_le_logb`: exact bin-count bounds
  `2 ^ |L| ≤ n / ε²` and `|L| ≤ log₂(n / ε²)` (`main.tex:265, 334–335, 380–382`).
- `Papers.arxiv_2201_04165.findBinCollisionM_spec` and
  `Papers.arxiv_2201_04165.findBinCollisionM_time_le`: correctness and `O(n / ε²)`
  step-count bound of the bin-filling loop (`main.tex:259–263, 291–293, 561–562`).
-/

public section

namespace Papers.arxiv_2201_04165

open Cslib.Algorithms.Lean

/-! ### Bin Definitions (`main.tex:278–289`) -/

/-- The bin width `l = ε² · a_n` (`main.tex:278`). -/
@[expose] noncomputable def binWidth (a_n : ℕ) (ε : ℝ) : ℝ :=
  ε ^ 2 * (a_n : ℝ)

theorem binWidth_pos {a_n : ℕ} {ε : ℝ} (ha : 0 < a_n) (hε : 0 < ε) :
    0 < binWidth a_n ε := by
  unfold binWidth
  positivity

theorem binWidth_lt_of_sq_mul_lt {a_n : ℕ} {ε c : ℝ} (h : ε ^ 2 * (a_n : ℝ) < c) :
    binWidth a_n ε < c :=
  h

/-- The bin index `⌊s / l⌋₊` of a subset sum `s` (`main.tex:287–289`). -/
noncomputable def binIndex (a_n : ℕ) (ε : ℝ) (s : ℕ) : ℕ :=
  ⌊(s : ℝ) / binWidth a_n ε⌋₊

/-- Two subset sums mapped to the same bin differ by strictly less than `l = ε² · a_n`
(in particular at most `l`, `main.tex:289`). -/
theorem sameBin_abs_sub_le {a_n s₁ s₂ : ℕ} {ε : ℝ} (ha : 0 < a_n) (hε : 0 < ε)
    (hbin : binIndex a_n ε s₁ = binIndex a_n ε s₂) :
    |(s₂ : ℝ) - (s₁ : ℝ)| ≤ binWidth a_n ε := by
  have hl : 0 < binWidth a_n ε := binWidth_pos ha hε
  set k := binIndex a_n ε s₁ with hk
  have hk₁ : (k : ℝ) ≤ (s₁ : ℝ) / binWidth a_n ε :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hl.le)
  have hk₁' : (s₁ : ℝ) / binWidth a_n ε < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk₂ : (k : ℝ) ≤ (s₂ : ℝ) / binWidth a_n ε := by
    rw [hbin]
    exact Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hl.le)
  have hk₂' : (s₂ : ℝ) / binWidth a_n ε < (k : ℝ) + 1 := by
    rw [hbin]
    exact Nat.lt_floor_add_one _
  have h1 : (k : ℝ) * binWidth a_n ε ≤ (s₁ : ℝ) := (le_div_iff₀ hl).mp hk₁
  have h1' : (s₁ : ℝ) < ((k : ℝ) + 1) * binWidth a_n ε := (div_lt_iff₀ hl).mp hk₁'
  have h2 : (k : ℝ) * binWidth a_n ε ≤ (s₂ : ℝ) := (le_div_iff₀ hl).mp hk₂
  have h2' : (s₂ : ℝ) < ((k : ℝ) + 1) * binWidth a_n ε := (div_lt_iff₀ hl).mp hk₂'
  rw [abs_le]
  constructor <;> linarith

/-! ### Lemma 1 (`lem:two_sets_one_bin`, `main.tex:295–330`) -/

/-- Core calculation for Lemma 1 when `Σ(L₁) ≤ Σ(L₂)` and `Σ(L₂) - Σ(L₁) ≤ l`. -/
private theorem lem_two_sets_one_bin_ordered {A L₁ L₂ : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL₁ : L₁ ⊆ largeElems A hA ε) (hL₂ : L₂ ⊆ largeElems A hA ε)
    (hne : L₁ ≠ L₂) (hle : setSum L₁ ≤ setSum L₂)
    (hdiff : (setSum L₂ : ℝ) - (setSum L₁ : ℝ) ≤ binWidth (A.max' hA) ε) :
    IsValidSSRPair A (L₁ \ L₂) (L₂ \ L₁) ∧
      subsetSumRatio (L₁ \ L₂) (L₂ \ L₁) ≤ 1 + ε := by
  set a_n := A.max' hA
  have ha_pos : 0 < a_n := hpos a_n (A.max'_mem hA)
  have ha_posR : (0 : ℝ) < (a_n : ℝ) := by exact_mod_cast ha_pos
  set L₁' := L₁ \ L₂
  set L₂' := L₂ \ L₁
  -- Express Σ(L₂') - Σ(L₁') = Σ(L₂) - Σ(L₁).
  have hsum1 : setSum L₁' + setSum (L₁ ∩ L₂) = setSum L₁ := setSum_sdiff_add_inter L₁ L₂
  have hsum2 : setSum L₂' + setSum (L₁ ∩ L₂) = setSum L₂ := by
    simpa [Finset.inter_comm] using setSum_sdiff_add_inter L₂ L₁
  have hle' : setSum L₁' ≤ setSum L₂' := by omega
  have hdiff' : (setSum L₂' : ℝ) - (setSum L₁' : ℝ) ≤ binWidth a_n ε := by
    have h1R : (setSum L₁' : ℝ) + (setSum (L₁ ∩ L₂) : ℝ) = (setSum L₁ : ℝ) := by
      exact_mod_cast hsum1
    have h2R : (setSum L₂' : ℝ) + (setSum (L₁ ∩ L₂) : ℝ) = (setSum L₂ : ℝ) := by
      exact_mod_cast hsum2
    linarith
  -- Step 1: Prove L₁' is nonempty by contradiction (`main.tex:320–329`).
  have hL₁'_ne : L₁'.Nonempty := by
    by_contra hEmpty
    have hL₁'_eq : L₁' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hsub : L₁ ⊆ L₂ := Finset.sdiff_eq_empty_iff_subset.mp hL₁'_eq
    have hL₂'_ne : L₂'.Nonempty := by
      by_contra hEmpty2
      have hsub2 : L₂ ⊆ L₁ :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hEmpty2)
      exact hne (Finset.Subset.antisymm hsub hsub2)
    obtain ⟨x, hx⟩ := hL₂'_ne
    have hxL : x ∈ largeElems A hA ε := hL₂ (Finset.mem_sdiff.mp hx).1
    have hx_ge : ε * (a_n : ℝ) ≤ (x : ℝ) := (mem_largeElems.mp hxL).2
    have hx_le_sum : (x : ℝ) ≤ (setSum L₂' : ℝ) := by
      exact_mod_cast le_setSum_of_mem hx
    have hL₁'_sum : (setSum L₁' : ℝ) = 0 := by
      rw [hL₁'_eq, setSum_empty, Nat.cast_zero]
    have hεsq : ε ^ 2 < ε := by nlinarith
    have hl_lt : binWidth a_n ε < ε * (a_n : ℝ) := by
      unfold binWidth
      exact mul_lt_mul_of_pos_right hεsq ha_posR
    linarith
  -- Step 2: Lower bound Σ(L₁') ≥ ε · a_n > 0 (`main.tex:318`).
  obtain ⟨y, hy⟩ := hL₁'_ne
  have hy_ge : ε * (a_n : ℝ) ≤ (y : ℝ) := (mem_largeElems.mp (hL₁ (Finset.mem_sdiff.mp hy).1)).2
  have hsum1'_ge : ε * (a_n : ℝ) ≤ (setSum L₁' : ℝ) :=
    hy_ge.trans (by exact_mod_cast le_setSum_of_mem hy)
  have hsum1'_posR : (0 : ℝ) < (setSum L₁' : ℝ) := lt_of_lt_of_le (by positivity) hsum1'_ge
  have hsum1'_pos : 0 < setSum L₁' := by exact_mod_cast hsum1'_posR
  have hL₂'_ne : L₂'.Nonempty := nonempty_of_setSum_pos (lt_of_lt_of_le hsum1'_pos hle')
  -- Step 3: Validity and ratio bound (`main.tex:310–318`).
  have hvalid : IsValidSSRPair A L₁' L₂' := by
    refine isValidSSRPair_iff.mpr
      ⟨Finset.sdiff_subset.trans (hL₁.trans (largeElems_subset A hA ε)),
        Finset.sdiff_subset.trans (hL₂.trans (largeElems_subset A hA ε)), ?_, ⟨y, hy⟩, hL₂'_ne⟩
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  refine ⟨hvalid, ?_⟩
  rw [subsetSumRatio_eq_div_of_le hle']
  have hratio1 : (setSum L₂' : ℝ) / (setSum L₁' : ℝ) ≤
      1 + binWidth a_n ε / (setSum L₁' : ℝ) := by
    rw [div_le_iff₀ hsum1'_posR]
    have hmul : (1 + binWidth a_n ε / (setSum L₁' : ℝ)) * (setSum L₁' : ℝ) =
        (setSum L₁' : ℝ) + binWidth a_n ε := by
      field_simp [hsum1'_posR.ne']
    linarith
  have hratio2 : binWidth a_n ε / (setSum L₁' : ℝ) ≤ ε := by
    rw [div_le_iff₀ hsum1'_posR]
    unfold binWidth
    nlinarith
  linarith

/-- **Lemma 1** (`lem:two_sets_one_bin`, `main.tex:295–330`): If two distinct subsets `L₁, L₂` of
the large elements `L(A, ε)` correspond to the same bin of width `l = ε² · a_n`, then the disjoint
subsets `L₁ \ L₂` and `L₂ \ L₁` form a valid `(1 + ε)`-approximate SSR solution on `A` (achieving
ratio at most `1 + ε`, hence at most `(1 + ε) · r_opt` for any valid SSR solution). -/
theorem lem_two_sets_one_bin {A L₁ L₂ : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL₁ : L₁ ⊆ largeElems A hA ε) (hL₂ : L₂ ⊆ largeElems A hA ε)
    (hne : L₁ ≠ L₂)
    (hbin : binIndex (A.max' hA) ε (setSum L₁) = binIndex (A.max' hA) ε (setSum L₂)) :
    IsValidSSRPair A (L₁ \ L₂) (L₂ \ L₁) ∧
      subsetSumRatio (L₁ \ L₂) (L₂ \ L₁) ≤ 1 + ε := by
  have ha_pos : 0 < A.max' hA := hpos _ (A.max'_mem hA)
  have habs := sameBin_abs_sub_le ha_pos hε0 hbin
  rcases le_total (setSum L₁) (setSum L₂) with hle | hge
  · exact lem_two_sets_one_bin_ordered hA hpos hε0 hε1 hL₁ hL₂ hne hle (abs_le.mp habs).2
  · have hres := lem_two_sets_one_bin_ordered hA hpos hε0 hε1 hL₂ hL₁ hne.symm hge
      (by linarith [(abs_le.mp habs).1])
    refine ⟨hres.1.symm, ?_⟩
    rw [subsetSumRatio_comm]
    exact hres.2

/-- Any valid SSR pair with ratio at most `1 + ε` is a `(1 + ε)`-approximation to every valid SSR
pair (`main.tex:532–535`). -/
theorem ratio_le_one_add_mul_of_le_one_add {A P₁ P₂ S₁ S₂ : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hr : subsetSumRatio P₁ P₂ ≤ 1 + ε) (hS : IsValidSSRPair A S₁ S₂) :
    subsetSumRatio P₁ P₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂ := by
  have h1 : 1 ≤ subsetSumRatio S₁ S₂ := hS.one_le_ratio hpos
  nlinarith

/-! ### Exact Cardinality Bound on Large Elements (`main.tex:265, 334–335, 378–382`) -/

/-- Every subset `S ⊆ L` has bin index strictly less than `⌊n / ε²⌋₊ + 1` (in fact `< n / ε²`). -/
theorem binIndex_lt_div_sq {A S : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hSA : S ⊆ A) :
    (binIndex (A.max' hA) ε (setSum S) : ℝ) < (A.card : ℝ) / ε ^ 2 := by
  have ha_pos : 0 < A.max' hA := hpos _ (A.max'_mem hA)
  have hl : 0 < binWidth (A.max' hA) ε := binWidth_pos ha_pos hε0
  have hsum_lt : setSum S < A.card * A.max' hA :=
    lt_of_le_of_lt (setSum_mono hSA) (setSum_lt_card_mul_max' hA hcard)
  have hfl : (binIndex (A.max' hA) ε (setSum S) : ℝ) ≤ (setSum S : ℝ) / binWidth (A.max' hA) ε :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hl.le)
  have hdiv : (setSum S : ℝ) / binWidth (A.max' hA) ε < (A.card : ℝ) / ε ^ 2 := by
    unfold binWidth
    have hha : (0 : ℝ) < (A.max' hA : ℝ) := by exact_mod_cast ha_pos
    have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
    have hsumR : (setSum S : ℝ) < (A.card : ℝ) * (A.max' hA : ℝ) := by exact_mod_cast hsum_lt
    rw [div_lt_div_iff₀ (by positivity) hε2]
    nlinarith
  exact lt_of_le_of_lt hfl hdiv

/-- Every subset `S ⊆ A` has `binIndex (A.max' hA) ε (setSum S) ≤ ⌊n / ε²⌋₊`. -/
theorem binIndex_le_floor_div_sq {A S : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hSA : S ⊆ A) :
    binIndex (A.max' hA) ε (setSum S) ≤ ⌊(A.card : ℝ) / ε ^ 2⌋₊ := by
  have hlt := binIndex_lt_div_sq hA hcard hpos hε0 hSA
  exact Nat.le_floor hlt.le

/-- Helper for the singleton pigeonhole bound when `ε > 1 / 2`. -/
private theorem card_largeElems_le_of_injOn_singletons {A : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hinj : Set.InjOn (fun S ↦ binIndex (A.max' hA) ε (setSum S))
      ((largeElems A hA ε).powerset : Set (Finset ℕ)))
    {k : ℕ} (hk : (1 : ℝ) / ε ^ 2 < (k : ℝ) + 1) :
    (largeElems A hA ε).card ≤ k := by
  set L := largeElems A hA ε
  set a_n := A.max' hA
  have ha_pos : 0 < a_n := hpos a_n (A.max'_mem hA)
  have ha_posR : (0 : ℝ) < (a_n : ℝ) := by exact_mod_cast ha_pos
  have hl : 0 < binWidth a_n ε := binWidth_pos ha_pos hε0
  -- Map each x ∈ L to binIndex a_n ε x, which lies in [1, k].
  let f : ℕ → ℕ := fun x ↦ binIndex a_n ε x
  have hf_maps : ∀ x ∈ L, f x ∈ Finset.Icc 1 k := by
    intro x hx
    rw [Finset.mem_Icc]
    have hxA : x ∈ A := (mem_largeElems.mp hx).1
    have hx_ge : ε * (a_n : ℝ) ≤ (x : ℝ) := (mem_largeElems.mp hx).2
    have hx_le : (x : ℝ) ≤ (a_n : ℝ) := by exact_mod_cast A.le_max' x hxA
    constructor
    · change 1 ≤ ⌊(x : ℝ) / binWidth a_n ε⌋₊
      apply Nat.le_floor
      rw [Nat.cast_one, one_le_div hl]
      unfold binWidth
      have hεsq : ε ^ 2 < ε := by nlinarith
      have : ε ^ 2 * (a_n : ℝ) ≤ ε * (a_n : ℝ) :=
        mul_le_mul_of_nonneg_right hεsq.le ha_posR.le
      linarith
    · change ⌊(x : ℝ) / binWidth a_n ε⌋₊ ≤ k
      have hlt : (x : ℝ) / binWidth a_n ε < ((k.succ : ℕ) : ℝ) := by
        have h1 : (x : ℝ) / binWidth a_n ε ≤ 1 / ε ^ 2 := by
          unfold binWidth
          have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
          rw [div_le_div_iff₀ (by positivity) hε2]
          nlinarith
        rw [Nat.cast_succ]
        linarith
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hl.le)).mpr hlt)
  have hf_inj : Set.InjOn f (L : Set ℕ) := by
    intro x hx y hy hxy
    have hxP : ({x} : Finset ℕ) ∈ (L.powerset : Set (Finset ℕ)) :=
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx)
    have hyP : ({y} : Finset ℕ) ∈ (L.powerset : Set (Finset ℕ)) :=
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hy)
    have heq : ({x} : Finset ℕ) = {y} := hinj hxP hyP (by simpa [f] using hxy)
    exact Finset.singleton_injective heq
  have hcard_le : L.card ≤ (Finset.Icc 1 k).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  simpa using hcard_le

/-- **Exact Bin-Count Bound** (`main.tex:265, 334–335, 380`): If all subsets of `L(A, ε)` map to
distinct bins of width `l = ε² · a_n`, then `2 ^ |L| ≤ n / ε²` (with `n = |A| ≥ 2`). -/
theorem card_powerset_largeElems_le {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hinj : Set.InjOn (fun S ↦ binIndex (A.max' hA) ε (setSum S))
      ((largeElems A hA ε).powerset : Set (Finset ℕ))) :
    (2 : ℝ) ^ (largeElems A hA ε).card ≤ (A.card : ℝ) / ε ^ 2 := by
  set L := largeElems A hA ε
  set a_n := A.max' hA
  have ha_pos : 0 < a_n := hpos a_n (A.max'_mem hA)
  have ha_posR : (0 : ℝ) < (a_n : ℝ) := by exact_mod_cast ha_pos
  have hl : 0 < binWidth a_n ε := binWidth_pos ha_pos hε0
  by_cases hε_half : ε ≤ 1 / 2
  · -- When ε ≤ 1/2, every nonempty subset of L has sum ≥ ε·a_n ≥ 2·ε²·a_n = 2l,
    -- so bin 1 is unoccupied; all 2^|L| subsets inject into (range (⌊n/ε²⌋₊ + 1)).erase 1,
    -- whose cardinality is ⌊n/ε²⌋₊ ≤ n / ε².
    set N := ⌊(A.card : ℝ) / ε ^ 2⌋₊
    have hN_ge : 2 ≤ N := by
      apply Nat.le_floor
      rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
      have hn : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      nlinarith
    let target : Finset ℕ := (Finset.range (N + 1)).erase 1
    have hmaps : ∀ S ∈ L.powerset, binIndex a_n ε (setSum S) ∈ target := by
      intro S hSP
      have hSL : S ⊆ L := Finset.mem_powerset.mp hSP
      have hSA : S ⊆ A := hSL.trans (largeElems_subset A hA ε)
      have hle : binIndex a_n ε (setSum S) ≤ N := binIndex_le_floor_div_sq hA hcard hpos hε0 hSA
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp [binIndex]
      · have hx_ge : ε * (a_n : ℝ) ≤ (x : ℝ) := (mem_largeElems.mp (hSL hx)).2
        have hsum_ge : ε * (a_n : ℝ) ≤ (setSum S : ℝ) :=
          hx_ge.trans (by exact_mod_cast le_setSum_of_mem hx)
        have hge2 : 2 ≤ binIndex a_n ε (setSum S) := by
          apply Nat.le_floor
          rw [Nat.cast_ofNat, le_div_iff₀ hl]
          unfold binWidth
          nlinarith
        omega
    have hcard_pow : L.powerset.card ≤ target.card :=
      Finset.card_le_card_of_injOn (fun S ↦ binIndex a_n ε (setSum S)) hmaps hinj
    have htarget_card : target.card = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    rw [Finset.card_powerset, htarget_card] at hcard_pow
    have hpowR : (2 : ℝ) ^ L.card ≤ (N : ℝ) := by exact_mod_cast hcard_pow
    exact hpowR.trans (Nat.floor_le (by positivity))
  · -- When 1/2 < ε < 1, 1/ε² < 4 so |L| ≤ 3 by singleton pigeonhole.
    push Not at hε_half
    have hL_le3 : L.card ≤ 3 := by
      apply card_largeElems_le_of_injOn_singletons hA hpos hε0 hε1 hinj
      rw [div_lt_iff₀ (by positivity)]
      norm_num
      nlinarith
    have hL_le_n : L.card ≤ A.card := Finset.card_le_card (largeElems_subset A hA ε)
    have hcases : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 ∨ L.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0, pow_zero]
      rw [one_le_div (by positivity)]
      have hn : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      nlinarith
    · rw [h1, pow_one]
      rw [le_div_iff₀ (by positivity)]
      have hn : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      nlinarith
    · rw [h2]
      by_contra hlt
      push Not at hlt
      have hn : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      have h1_lt : (1 : ℝ) / ε ^ 2 < (1 : ℕ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hlt
        norm_num at hlt ⊢
        nlinarith
      have hle1 : L.card ≤ 1 := card_largeElems_le_of_injOn_singletons hA hpos hε0 hε1 hinj h1_lt
      omega
    · rw [h3]
      by_contra hlt
      push Not at hlt
      have hn : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (h3 ▸ hL_le_n)
      have h2_lt : (1 : ℝ) / ε ^ 2 < (2 : ℕ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hlt
        norm_num at hlt ⊢
        nlinarith
      have hle2 : L.card ≤ 2 := card_largeElems_le_of_injOn_singletons hA hpos hε0 hε1 hinj h2_lt
      omega

/-- **Logarithmic Bound on `|L|`** (`main.tex:265, 380–382`): If all subsets of `L(A, ε)` map to
distinct bins of width `l = ε² · a_n`, then `|L| ≤ log₂(n / ε²)`. -/
theorem card_largeElems_le_logb {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hinj : Set.InjOn (fun S ↦ binIndex (A.max' hA) ε (setSum S))
      ((largeElems A hA ε).powerset : Set (Finset ℕ))) :
    ((largeElems A hA ε).card : ℝ) ≤ Real.logb 2 ((A.card : ℝ) / ε ^ 2) := by
  have hpow := card_powerset_largeElems_le hA hcard hpos hε0 hε1 hinj
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (largeElems A hA ε).card := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2pos hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-- Number of subsets of `L` containing `max(A)` is `2 ^ (|L| - 1)` (`main.tex:267, 362`). -/
theorem card_powerset_largeElems_mem_max' {A : Finset ℕ} (hA : A.Nonempty)
    {ε : ℝ} (hε1 : ε ≤ 1) :
    ((largeElems A hA ε).powerset.filter fun S ↦ A.max' hA ∈ S).card =
      2 ^ ((largeElems A hA ε).card - 1) := by
  set L := largeElems A hA ε
  set a_n := A.max' hA
  have hmem : a_n ∈ L := max'_mem_largeElems hA hε1
  have hbij :
      (L.powerset.filter fun S ↦ a_n ∈ S) = (L.erase a_n).powerset.image (insert a_n) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSL, haS⟩
      refine ⟨S.erase a_n, Finset.erase_subset_erase a_n hSL, Finset.insert_erase haS⟩
    · rintro ⟨T, hTL, rfl⟩
      exact ⟨Finset.insert_subset_iff.mpr ⟨hmem, hTL.trans (Finset.erase_subset _ _)⟩,
        Finset.mem_insert_self _ _⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem hmem]
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : a_n ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
    have h2 : a_n ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
    have := congrArg (fun S ↦ S.erase a_n) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

/-! ### Early-Terminating Bin-Filling Scan in `TimeM ℕ` (`main.tex:259–263, 291–293, 561–562`) -/

/-- Recursive bin-filling scan over a list of subsets, charging `1` unit of time per subset
inserted into the bin table and terminating immediately on the first bin collision. -/
def findBinCollisionAux (bin : Finset ℕ → ℕ) :
    List (Finset ℕ) → List (ℕ × Finset ℕ) → TimeM ℕ (Option (Finset ℕ × Finset ℕ))
  | [], _ => pure none
  | S :: rest, seen =>
    let b := bin S
    match seen.find? (fun p ↦ p.1 == b) with
    | some (_, S₀) => TimeM.tick 1 >>= fun _ ↦ pure (some (S₀, S))
    | none => TimeM.tick 1 >>= fun _ ↦ findBinCollisionAux bin rest ((b, S) :: seen)

/-- Top-level bin-filling collision detector for a list of candidate subsets (`main.tex:259–263`).
-/
def findBinCollisionM (bin : Finset ℕ → ℕ) (subs : List (Finset ℕ)) :
    TimeM ℕ (Option (Finset ℕ × Finset ℕ)) :=
  findBinCollisionAux bin subs []

private theorem findBinCollisionAux_some {bin : Finset ℕ → ℕ}
    {subs : List (Finset ℕ)} {seen : List (ℕ × Finset ℕ)} {S₁ S₂ : Finset ℕ}
    (hseen_key : ∀ p ∈ seen, p.1 = bin p.2)
    (hseen_disj : ∀ p ∈ seen, p.2 ∉ subs)
    (hnodup : subs.Nodup)
    (hret : (findBinCollisionAux bin subs seen).ret = some (S₁, S₂)) :
    (S₁ ∈ seen.map Prod.snd ∨ S₁ ∈ subs) ∧ S₂ ∈ subs ∧ S₁ ≠ S₂ ∧ bin S₁ = bin S₂ := by
  induction subs generalizing seen with
  | nil => simp [findBinCollisionAux] at hret
  | cons S rest ih =>
    simp only [findBinCollisionAux] at hret
    cases hfind : seen.find? (fun p ↦ p.1 == bin S) with
    | some p =>
      rw [hfind] at hret
      simp only [TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      have hp_mem : p ∈ seen := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = bin S := by
        have := List.find?_some hfind
        simpa using this
      refine ⟨Or.inl (List.mem_map.mpr ⟨p, hp_mem, rfl⟩), List.mem_cons_self, ?_, ?_⟩
      · intro hEq
        exact hseen_disj p hp_mem (hEq ▸ List.mem_cons_self)
      · rw [← hseen_key p hp_mem, hp_eq]
    | none =>
      rw [hfind] at hret
      simp only [TimeM.ret_bind] at hret
      have hS_not_rest : S ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hkey' : ∀ p ∈ (bin S, S) :: seen, p.1 = bin p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hseen_key p hp'
      have hdisj' : ∀ p ∈ (bin S, S) :: seen, p.2 ∉ rest := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hS_not_rest
        · intro hmem
          exact hseen_disj p hp' (List.mem_cons_of_mem S hmem)
      obtain ⟨h1, h2, hne, hbin⟩ := ih hkey' hdisj' hrest_nodup hret
      refine ⟨?_, List.mem_cons_of_mem S h2, hne, hbin⟩
      rcases h1 with h1' | h1'
      · simp only [List.map_cons, List.mem_cons] at h1'
        rcases h1' with rfl | h1''
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h1''
      · exact Or.inr (List.mem_cons_of_mem S h1')

private theorem findBinCollisionAux_none_seen_ne {bin : Finset ℕ → ℕ}
    {subs : List (Finset ℕ)} {seen : List (ℕ × Finset ℕ)}
    (hseen_key : ∀ p ∈ seen, p.1 = bin p.2)
    (hret : (findBinCollisionAux bin subs seen).ret = none) :
    ∀ p ∈ seen, ∀ T ∈ subs, bin p.2 ≠ bin T := by
  induction subs generalizing seen with
  | nil => intro _ _ _ hT; cases hT
  | cons R rest ih =>
    simp only [findBinCollisionAux] at hret
    cases hf : seen.find? (fun q ↦ q.1 == bin R) with
    | some q =>
      rw [hf] at hret
      simp only [TimeM.ret_bind, TimeM.ret_pure, reduceCtorEq] at hret
    | none =>
      rw [hf] at hret
      simp only [TimeM.ret_bind] at hret
      intro p hp T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · intro hEq
        have hfalse := List.find?_eq_none.mp hf p hp
        exact hfalse (by rw [hseen_key p hp, hEq]; simp)
      · refine ih (fun q hq ↦ ?_) hret p (List.mem_cons_of_mem _ hp) T hT'
        rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exact hseen_key q hq'

private theorem findBinCollisionAux_none {bin : Finset ℕ → ℕ}
    {subs : List (Finset ℕ)} {seen : List (ℕ × Finset ℕ)}
    (hseen_key : ∀ p ∈ seen, p.1 = bin p.2)
    (hret : (findBinCollisionAux bin subs seen).ret = none) :
    ∀ S₁ ∈ subs, ∀ S₂ ∈ subs, bin S₁ = bin S₂ → S₁ = S₂ := by
  induction subs generalizing seen with
  | nil => intro _ h; cases h
  | cons S rest ih =>
    simp only [findBinCollisionAux] at hret
    cases hfind : seen.find? (fun p ↦ p.1 == bin S) with
    | some p =>
      rw [hfind] at hret
      simp only [TimeM.ret_bind, TimeM.ret_pure, reduceCtorEq] at hret
    | none =>
      rw [hfind] at hret
      simp only [TimeM.ret_bind] at hret
      have hkey' : ∀ p ∈ (bin S, S) :: seen, p.1 = bin p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hseen_key p hp'
      have hrest := ih hkey' hret
      have hne_seen := findBinCollisionAux_none_seen_ne hkey' hret
      intro S₁ h₁ S₂ h₂ hEq
      rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
      rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd hEq (hne_seen (bin S₁, S₁) List.mem_cons_self S₂ h₂')
      · exact absurd hEq.symm (hne_seen (bin S₂, S₂) List.mem_cons_self S₁ h₁')
      · exact hrest S₁ h₁' S₂ h₂' hEq

private theorem findBinCollisionAux_time_le {bin : Finset ℕ → ℕ} {B : ℕ}
    {subs : List (Finset ℕ)} {seen : List (ℕ × Finset ℕ)}
    (hbound : ∀ S ∈ subs, bin S < B)
    (hseen_bound : ∀ p ∈ seen, p.1 < B)
    (hseen_nodup : (seen.map Prod.fst).Nodup) :
    (findBinCollisionAux bin subs seen).time + seen.length ≤ B + 1 := by
  induction subs generalizing seen with
  | nil =>
    have hcard : seen.length ≤ B := by
      have hsub : (seen.map Prod.fst).toFinset ⊆ Finset.range B := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact Finset.mem_range.mpr (hseen_bound p hp)
      have hlen : (seen.map Prod.fst).toFinset.card = seen.length := by
        rw [List.toFinset_card_of_nodup hseen_nodup, List.length_map]
      have hle := Finset.card_le_card hsub
      rw [hlen, Finset.card_range] at hle
      exact hle
    simp only [findBinCollisionAux, TimeM.time_pure, zero_add]
    omega
  | cons S rest ih =>
    simp only [findBinCollisionAux]
    cases hfind : seen.find? (fun p ↦ p.1 == bin S) with
    | some p =>
      have hcard : seen.length ≤ B := by
        have hsub : (seen.map Prod.fst).toFinset ⊆ Finset.range B := by
          intro x hx
          rw [List.mem_toFinset, List.mem_map] at hx
          obtain ⟨q, hq, rfl⟩ := hx
          exact Finset.mem_range.mpr (hseen_bound q hq)
        have hlen : (seen.map Prod.fst).toFinset.card = seen.length := by
          rw [List.toFinset_card_of_nodup hseen_nodup, List.length_map]
        have hle := Finset.card_le_card hsub
        rw [hlen, Finset.card_range] at hle
        exact hle
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega
    | none =>
      have hnotmem : bin S ∉ seen.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨p, hp, hEq⟩
        have := List.find?_eq_none.mp hfind p hp
        exact this (by rw [hEq]; simp)
      have hnodup' : (((bin S, S) :: seen).map Prod.fst).Nodup :=
        List.nodup_cons.mpr ⟨hnotmem, hseen_nodup⟩
      have hbound' : ∀ p ∈ (bin S, S) :: seen, p.1 < B := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hbound S List.mem_cons_self
        · exact hseen_bound p hp'
      have hih := ih (fun T hT ↦ hbound T (List.mem_cons_of_mem S hT)) hbound' hnodup'
      simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons] at hih ⊢
      omega

/-- **Correctness of `findBinCollisionM`** (`main.tex:259–263`):
- On `some (L₁, L₂)`: `L₁, L₂ ∈ subs`, `L₁ ≠ L₂`, and `bin L₁ = bin L₂`.
- On `none`: `bin` is injective on `{S | S ∈ subs}`. -/
theorem findBinCollisionM_spec {bin : Finset ℕ → ℕ} {subs : List (Finset ℕ)}
    (hnodup : subs.Nodup) :
    match (findBinCollisionM bin subs).ret with
    | some (L₁, L₂) => L₁ ∈ subs ∧ L₂ ∈ subs ∧ L₁ ≠ L₂ ∧ bin L₁ = bin L₂
    | none => ∀ S₁ ∈ subs, ∀ S₂ ∈ subs, bin S₁ = bin S₂ → S₁ = S₂ := by
  unfold findBinCollisionM
  cases h : (findBinCollisionAux bin subs []).ret with
  | some p =>
    obtain ⟨L₁, L₂⟩ := p
    obtain ⟨h1, h2, hne, hbin⟩ :=
      findBinCollisionAux_some (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hnodup h
    exact ⟨h1.resolve_left (by simp), h2, hne, hbin⟩
  | none =>
    exact findBinCollisionAux_none (fun _ h ↦ by cases h) h

/-- **Step-Count Bound for `findBinCollisionM`** (`main.tex:261, 293, 561–562`):
If every subset in `subs` maps to a bin index `< B`, then `findBinCollisionM` inspects at most
`B + 1` subsets before terminating. For `subs` drawn from `L(A, ε).powerset` (`|A| = n ≥ 2`),
this yields at most `⌊n / ε²⌋₊ + 2` steps (`O(n / ε²)`). -/
theorem findBinCollisionM_time_le {bin : Finset ℕ → ℕ} {B : ℕ} {subs : List (Finset ℕ)}
    (hbound : ∀ S ∈ subs, bin S < B) :
    (findBinCollisionM bin subs).time ≤ B + 1 := by
  have h := findBinCollisionAux_time_le (seen := []) hbound (fun _ h ↦ by cases h) List.nodup_nil
  simpa [findBinCollisionM] using h

/-- Concrete `O(n / ε²)` step bound for bin-filling on subsets of `L(A, ε)`. -/
theorem findBinCollisionM_largeElems_time_le {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) {ε : ℝ} (hε0 : 0 < ε) {subs : List (Finset ℕ)}
    (hsubs : ∀ S ∈ subs, S ⊆ largeElems A hA ε) :
    ((findBinCollisionM (fun S ↦ binIndex (A.max' hA) ε (setSum S)) subs).time : ℝ) ≤
      (A.card : ℝ) / ε ^ 2 + 2 := by
  have hbound : ∀ S ∈ subs,
      binIndex (A.max' hA) ε (setSum S) < ⌊(A.card : ℝ) / ε ^ 2⌋₊ + 1 := by
    intro S hS
    exact Nat.lt_succ_of_le
      (binIndex_le_floor_div_sq hA hcard hpos hε0
        ((hsubs S hS).trans (largeElems_subset A hA ε)))
  have htime : (findBinCollisionM (fun S ↦ binIndex (A.max' hA) ε (setSum S)) subs).time ≤
      ⌊(A.card : ℝ) / ε ^ 2⌋₊ + 2 := by
    simpa [Nat.add_assoc] using findBinCollisionM_time_le hbound
  have hfl : (⌊(A.card : ℝ) / ε ^ 2⌋₊ : ℝ) ≤ (A.card : ℝ) / ε ^ 2 :=
    Nat.floor_le (by positivity)
  have htimeR :
      ((findBinCollisionM (fun S ↦ binIndex (A.max' hA) ε (setSum S)) subs).time : ℝ) ≤
        (⌊(A.card : ℝ) / ε ^ 2⌋₊ : ℝ) + 2 := by
    exact_mod_cast htime
  linarith

end Papers.arxiv_2201_04165

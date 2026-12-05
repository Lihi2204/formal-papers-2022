module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Smoothed, Poissonized, Infinite Dartboard Model for `arXiv:2208.10578`

This module formalizes Definition 2 (`def:smoothedPoisson`, `main.tex:567-593`) from Seth Pettie
and Dingyu Wang, *Simpler and Better Cardinality Estimators for HyperLogLog and PCSA*
(`arXiv:2208.10578`).

Darts arriving on the infinite dartboard `[0, 1) × (0, ∞)` at cardinality (density) `λ > 0` are
modeled by a genuine Poisson random measure `N` with intensity `λ · Leb|_{[0,1) × (0,∞)}`,
constructed directly via `MeasureTheory.Measure.poissonLaw` from `TauCeti`.

## Main definitions

- `Papers.arxiv_2208_10578.dartboard`: the infinite dartboard `[0, 1) × (0, ∞)`.
- `Papers.arxiv_2208_10578.dartboardIntensity`: intensity measure `λ · vol|_{dartboard}`.
- `Papers.arxiv_2208_10578.dartboardLaw`: Poisson point process law on the infinite dartboard.
- `Papers.arxiv_2208_10578.dartboardColumn`, `Papers.arxiv_2208_10578.dartboardCell`,
  `Papers.arxiv_2208_10578.dartboardUpperStrip`: columns, cells `(2^{-j-r}, 2^{-(j-1)-r}]`, and
  upper strips `(0, 2^{-k-r}]`.
- `Papers.arxiv_2208_10578.scaleY`, `Papers.arxiv_2208_10578.shiftColScaleY`: measure-preserving
  vertical scaling and cyclic column-permutation maps.

## Main results

- `dartboardLaw_cell_free_prob`, `dartboardLaw_upperStrip_free_prob`: exact Poisson emptiness
  probabilities `exp(-λ m⁻¹ 2^{-(j + r)})`.
- `iIndepFun_restrict_dartboardColumn`, `iIndepFun_dartboardCell_eval`: mutual independence across
  columns and across cells.
- `identDistrib_map_scaleY_dartboardLaw`, `identDistrib_map_shiftColScaleY_dartboardLaw`: exact
  distributional invariance of the Poisson dartboard under vertical scaling and cyclic column
  shifts.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_10578

/-! ### Infinite dartboard, intensity measure, and Poisson point process law -/

/-- The infinite dartboard `[0, 1) × (0, ∞)` (Definition 2, `main.tex:583-587`). -/
@[expose] def dartboard : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)

/-- Intensity measure of density `λ` on the infinite dartboard (Definition 2, `main.tex:589`). -/
noncomputable def dartboardIntensity (lam : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal lam • volume.restrict dartboard

/-- The dartboard intensity measure is `SigmaFinite`. -/
instance instSigmaFiniteDartboardIntensity (lam : ℝ) : SigmaFinite (dartboardIntensity lam) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      unfold dartboardIntensity
      rw [smul_apply, smul_eq_mul]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    spanning := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, mem_prod, mem_Ioo, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (max |x| |y|)
      have hx : |x| < n := lt_of_le_of_lt (le_max_left _ _) hn
      have hy : |y| < n := lt_of_le_of_lt (le_max_right _ _) hn
      exact ⟨n, ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩,
        ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩⟩
  }⟩⟩

/-- Law of the Poisson point process of density `λ` on the infinite dartboard
(Definition 2, `main.tex:589-590`). -/
noncomputable def dartboardLaw (lam : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  (dartboardIntensity lam).poissonLaw

/-- Column `i` of an `m`-subsketch dartboard: `[i/m, (i+1)/m) × (0, ∞)`. -/
@[expose] noncomputable def dartboardColumn (m : ℕ) (i : Fin m) : Set (ℝ × ℝ) :=
  Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ×ˢ Ioi (0 : ℝ)

/-- Cell `j ∈ ℤ` of column `i` with offset `r`: `[i/m, (i+1)/m) × (2^{-j-r}, 2^{-(j-1)-r}]`
(Definition 2, `main.tex:572-573`). -/
@[expose] noncomputable def dartboardCell (m : ℕ) (i : Fin m) (r : ℝ) (j : ℤ) : Set (ℝ × ℝ) :=
  Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ×ˢ
    Ioc ((2 : ℝ) ^ (-(j : ℝ) - r)) ((2 : ℝ) ^ (-((j : ℝ) - 1) - r))

/-- Upper strip above index `k ∈ ℤ` in column `i` with offset `r`:
`[i/m, (i+1)/m) × (0, 2^{-k-r}]`, the union of all cells `j ≥ k + 1` (`main.tex:794-796`). -/
@[expose] noncomputable def dartboardUpperStrip (m : ℕ) (i : Fin m) (r : ℝ) (k : ℤ) :
    Set (ℝ × ℝ) :=
  Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ×ˢ Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℝ) - r))

/-- Membership characterization for `dartboardUpperStrip`. -/
theorem mem_dartboardUpperStrip {m : ℕ} {i : Fin m} {r : ℝ} {k : ℤ} {p : ℝ × ℝ} :
    p ∈ dartboardUpperStrip m i r k ↔
      p.1 ∈ Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ∧
        0 < p.2 ∧ p.2 ≤ (2 : ℝ) ^ (-(k : ℝ) - r) := by
  simp [dartboardUpperStrip]

/-- The Poisson dartboard law is a probability measure. -/
instance instIsProbabilityMeasureDartboardLaw (lam : ℝ) :
    IsProbabilityMeasure (dartboardLaw lam) := by
  unfold dartboardLaw
  infer_instance

/-- The identity map on `Measure (ℝ × ℝ)` under `dartboardLaw lam` is a Poisson random measure
with intensity `dartboardIntensity lam`. -/
theorem isPoissonRandomMeasure_dartboardLaw (lam : ℝ) :
    IsPoissonRandomMeasure (dartboardLaw lam) id (dartboardIntensity lam) :=
  Measure.isPoissonRandomMeasure_poissonLaw (dartboardIntensity lam)

/-! ### Measurability, disjointness, and area formulas -/

/-- `dartboard` is measurable. -/
theorem measurableSet_dartboard : MeasurableSet dartboard :=
  measurableSet_Ico.prod measurableSet_Ioi

/-- Every `dartboardColumn` is measurable. -/
theorem measurableSet_dartboardColumn (m : ℕ) (i : Fin m) :
    MeasurableSet (dartboardColumn m i) :=
  measurableSet_Ico.prod measurableSet_Ioi

/-- Every `dartboardCell` is measurable. -/
theorem measurableSet_dartboardCell (m : ℕ) (i : Fin m) (r : ℝ) (j : ℤ) :
    MeasurableSet (dartboardCell m i r j) :=
  measurableSet_Ico.prod measurableSet_Ioc

/-- Every `dartboardUpperStrip` is measurable. -/
theorem measurableSet_dartboardUpperStrip (m : ℕ) (i : Fin m) (r : ℝ) (k : ℤ) :
    MeasurableSet (dartboardUpperStrip m i r k) :=
  measurableSet_Ico.prod measurableSet_Ioc

/-- Each column is a subset of `dartboard`. -/
theorem dartboardColumn_subset_dartboard (m : ℕ) (i : Fin m) :
    dartboardColumn m i ⊆ dartboard := by
  intro p hp
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  refine ⟨⟨?_, ?_⟩, hp.2⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg i) hm.le) hp.1.1
  · have hi1 : ((i : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact hp.1.2.trans_le ((div_le_one hm).mpr hi1)

/-- Each cell is a subset of its column. -/
theorem dartboardCell_subset_dartboardColumn (m : ℕ) (i : Fin m) (r : ℝ) (j : ℤ) :
    dartboardCell m i r j ⊆ dartboardColumn m i :=
  fun _ hp ↦ ⟨hp.1, (Real.rpow_pos_of_pos two_pos _).trans hp.2.1⟩

/-- Each upper strip is a subset of its column. -/
theorem dartboardUpperStrip_subset_dartboardColumn (m : ℕ) (i : Fin m) (r : ℝ) (k : ℤ) :
    dartboardUpperStrip m i r k ⊆ dartboardColumn m i :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Distinct columns are pairwise disjoint. -/
theorem pairwise_disjoint_dartboardColumn (m : ℕ) :
    Pairwise (Function.onFun Disjoint (dartboardColumn m)) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i₁)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have h1 : ((i₁ : ℕ) + 1 : ℝ) ≤ (i₂ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((i₁ : ℕ) + 1 : ℝ) / m ≤ (i₂ : ℝ) / m := div_le_div_of_nonneg_right h1 hm.le
    linarith [hp₁.1.2, hp₂.1.1]
  · have h1 : ((i₂ : ℕ) + 1 : ℝ) ≤ (i₁ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((i₂ : ℕ) + 1 : ℝ) / m ≤ (i₁ : ℝ) / m := div_le_div_of_nonneg_right h1 hm.le
    linarith [hp₂.1.2, hp₁.1.1]

/-- Cells within a single column are pairwise disjoint across `j ∈ ℤ`. -/
theorem pairwise_disjoint_dartboardCell_col (m : ℕ) (i : Fin m) (r : ℝ) :
    Pairwise (Function.onFun Disjoint (dartboardCell m i r)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (j₁ : ℝ) ≤ (j₂ : ℝ) - 1 := by
      have : j₁ + 1 ≤ j₂ := Int.add_one_le_iff.mpr hlt
      have : (j₁ : ℝ) + 1 ≤ j₂ := by exact_mod_cast this
      linarith
    have hpow : (2 : ℝ) ^ (-((j₂ : ℝ) - 1) - r) ≤ (2 : ℝ) ^ (-(j₁ : ℝ) - r) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith [hp₁.2.1, hp₂.2.2]
  · have h1 : (j₂ : ℝ) ≤ (j₁ : ℝ) - 1 := by
      have : j₂ + 1 ≤ j₁ := Int.add_one_le_iff.mpr hgt
      have : (j₂ : ℝ) + 1 ≤ j₁ := by exact_mod_cast this
      linarith
    have hpow : (2 : ℝ) ^ (-((j₁ : ℝ) - 1) - r) ≤ (2 : ℝ) ^ (-(j₂ : ℝ) - r) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith [hp₂.2.1, hp₁.2.2]

/-- For any offset vector `R : Fin m → ℝ`, all cells `(i, j) : Fin m × ℤ` are pairwise disjoint. -/
theorem pairwise_disjoint_dartboardCell (m : ℕ) (R : Fin m → ℝ) :
    Pairwise (Function.onFun Disjoint
      (fun p : Fin m × ℤ ↦ dartboardCell m p.1 (R p.1) p.2)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  by_cases hi : i₁ = i₂
  · subst hi
    have hj : j₁ ≠ j₂ := fun h ↦ hne (by simp [h])
    exact pairwise_disjoint_dartboardCell_col m i₁ (R i₁) hj
  · exact (pairwise_disjoint_dartboardColumn m hi).mono
      (dartboardCell_subset_dartboardColumn m i₁ (R i₁) j₁)
      (dartboardCell_subset_dartboardColumn m i₂ (R i₂) j₂)

/-- Upper strips are antitone in the threshold `k ∈ ℤ`. -/
theorem dartboardUpperStrip_antitone (m : ℕ) (i : Fin m) (r : ℝ) :
    Antitone (dartboardUpperStrip m i r) := by
  intro k₁ k₂ hle p hp
  refine ⟨hp.1, hp.2.1, hp.2.2.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith [show (k₁ : ℝ) ≤ k₂ by exact_mod_cast hle])

/-- Cell `k` is the difference `upperStrip (k - 1) \ upperStrip k`. -/
theorem dartboardUpperStrip_diff (m : ℕ) (i : Fin m) (r : ℝ) (k : ℤ) :
    dartboardUpperStrip m i r (k - 1) \ dartboardUpperStrip m i r k = dartboardCell m i r k := by
  ext p
  simp only [mem_sdiff, dartboardUpperStrip, dartboardCell, mem_prod, mem_Ioc, Int.cast_sub,
    Int.cast_one]
  constructor
  · rintro ⟨⟨hx, hy0, hyle⟩, hnot⟩
    refine ⟨hx, ?_, hyle⟩
    by_contra hle
    exact hnot ⟨hx, hy0, not_lt.mp hle⟩
  · rintro ⟨hx, hylt, hyle⟩
    exact ⟨⟨hx, (Real.rpow_pos_of_pos two_pos _).trans hylt, hyle⟩,
      fun h ↦ not_le.mpr hylt h.2.2⟩

/-- The union of all upper strips `k ∈ ℤ` equals the entire column `i`. -/
theorem iUnion_dartboardUpperStrip (m : ℕ) (i : Fin m) (r : ℝ) :
    ⋃ k : ℤ, dartboardUpperStrip m i r k = dartboardColumn m i := by
  ext p
  simp only [mem_iUnion, dartboardUpperStrip, dartboardColumn, mem_prod, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, hx, hy0, _⟩
    exact ⟨hx, hy0⟩
  · rintro ⟨hx, hy0⟩
    refine ⟨⌊-Real.logb 2 p.2 - r⌋, hx, hy0, ?_⟩
    have hfl : (⌊-Real.logb 2 p.2 - r⌋ : ℝ) ≤ -Real.logb 2 p.2 - r := Int.floor_le _
    have hexp : Real.logb 2 p.2 ≤ -(⌊-Real.logb 2 p.2 - r⌋ : ℝ) - r := by linarith
    calc
      p.2 = (2 : ℝ) ^ Real.logb 2 p.2 := (Real.rpow_logb two_pos one_lt_two.ne' hy0).symm
      _ ≤ (2 : ℝ) ^ (-(⌊-Real.logb 2 p.2 - r⌋ : ℝ) - r) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp

/-- The intersection of all upper strips `k ∈ ℕ` is empty. -/
theorem iInter_dartboardUpperStrip_nat (m : ℕ) (i : Fin m) (r : ℝ) :
    ⋂ k : ℕ, dartboardUpperStrip m i r (k : ℤ) = ∅ := by
  ext p
  simp only [mem_iInter, dartboardUpperStrip, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false,
    not_forall]
  by_cases hy : 0 < p.2
  · obtain ⟨k, hk⟩ := exists_nat_gt (-Real.logb 2 p.2 - r)
    refine ⟨k, fun h ↦ ?_⟩
    have hexp : -((k : ℤ) : ℝ) - r < Real.logb 2 p.2 := by push_cast; linarith
    have hlt : (2 : ℝ) ^ (-((k : ℤ) : ℝ) - r) < p.2 := by
      calc
        (2 : ℝ) ^ (-((k : ℤ) : ℝ) - r) < (2 : ℝ) ^ Real.logb 2 p.2 :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
        _ = p.2 := Real.rpow_logb two_pos one_lt_two.ne' hy
    linarith [h.2.2]
  · exact ⟨0, fun h ↦ hy h.2.1⟩

/-- Exact Lebesgue area of `dartboardCell m i r j`: `m⁻¹ * 2 ^ (-(j + r))`. -/
theorem volume_dartboardCell (m : ℕ) (i : Fin m) (r : ℝ) (j : ℤ) :
    volume (dartboardCell m i r j) = ENNReal.ofReal ((m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  unfold dartboardCell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc]
  have hw : (((i : ℕ) + 1 : ℝ) / m) - (i : ℝ) / m = (m : ℝ)⁻¹ := by
    field_simp [hm.ne']; ring
  have hh :
      (2 : ℝ) ^ (-((j : ℝ) - 1) - r) - (2 : ℝ) ^ (-(j : ℝ) - r) = (2 : ℝ) ^ (-(j : ℝ) - r) := by
    have h1 : -((j : ℝ) - 1) - r = (-(j : ℝ) - r) + 1 := by ring
    rw [h1, Real.rpow_add two_pos, Real.rpow_one]; ring
  rw [hw, hh, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]

/-- Exact Lebesgue area of `dartboardUpperStrip m i r k`: `m⁻¹ * 2 ^ (-(k + r))`. -/
theorem volume_dartboardUpperStrip (m : ℕ) (i : Fin m) (r : ℝ) (k : ℤ) :
    volume (dartboardUpperStrip m i r k) =
      ENNReal.ofReal ((m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  unfold dartboardUpperStrip
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc, sub_zero]
  have hw : (((i : ℕ) + 1 : ℝ) / m) - (i : ℝ) / m = (m : ℝ)⁻¹ := by
    field_simp [hm.ne']; ring
  rw [hw, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]

/-- Intensity measure of `dartboardCell m i r j` under density `λ > 0`. -/
theorem dartboardIntensity_cell {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (i : Fin m) (r : ℝ) (j : ℤ) :
    dartboardIntensity lam (dartboardCell m i r j) =
      ENNReal.ofReal (lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)) := by
  unfold dartboardIntensity
  have hsub : dartboardCell m i r j ⊆ dartboard :=
    (dartboardCell_subset_dartboardColumn m i r j).trans (dartboardColumn_subset_dartboard m i)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_dartboardCell m i r j),
    inter_eq_self_of_subset_left hsub, volume_dartboardCell, ← ENNReal.ofReal_mul hlam.le,
    mul_assoc]

/-- Intensity measure of `dartboardUpperStrip m i r k` under density `λ > 0`. -/
theorem dartboardIntensity_upperStrip {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (i : Fin m) (r : ℝ)
    (k : ℤ) :
    dartboardIntensity lam (dartboardUpperStrip m i r k) =
      ENNReal.ofReal (lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r)) := by
  unfold dartboardIntensity
  have hsub : dartboardUpperStrip m i r k ⊆ dartboard :=
    (dartboardUpperStrip_subset_dartboardColumn m i r k).trans
      (dartboardColumn_subset_dartboard m i)
  rw [smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_dartboardUpperStrip m i r k),
    inter_eq_self_of_subset_left hsub, volume_dartboardUpperStrip, ← ENNReal.ofReal_mul hlam.le,
    mul_assoc]

/-- Every column has infinite intensity under `dartboardIntensity lam` for `λ > 0`. -/
theorem dartboardIntensity_column_eq_top {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (i : Fin m) :
    dartboardIntensity lam (dartboardColumn m i) = ⊤ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  unfold dartboardIntensity
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_dartboardColumn m i),
    inter_eq_self_of_subset_left (dartboardColumn_subset_dartboard m i)]
  unfold dartboardColumn
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioi]
  have hw : (((i : ℕ) + 1 : ℝ) / m) - (i : ℝ) / m = (m : ℝ)⁻¹ := by
    field_simp [hm.ne']; ring
  rw [hw]
  have h1 : ENNReal.ofReal (m : ℝ)⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [inv_pos.mpr hm]
  have h2 : ENNReal.ofReal lam ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  rw [ENNReal.mul_top h1, ENNReal.mul_top h2]

/-! ### Poisson emptiness probabilities and independence -/

/-- Exact probability that a dartboard cell `dartboardCell m i r j` is free under
`dartboardLaw lam` (Definition 2, `main.tex:590`). -/
theorem dartboardLaw_cell_free_prob {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (i : Fin m) (r : ℝ)
    (j : ℤ) :
    (dartboardLaw lam).real {N : Measure (ℝ × ℝ) | N (dartboardCell m i r j) = 0} =
      Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) := by
  have hP := isPoissonRandomMeasure_dartboardLaw lam
  have hA := measurableSet_dartboardCell m i r j
  have hΛ := dartboardIntensity_cell hlam m i r j
  have hfin : dartboardIntensity lam (dartboardCell m i r j) < ⊤ := by
    rw [hΛ]; exact ENNReal.ofReal_lt_top
  have hlaw := hP.hasLaw hA hfin
  have hmeas_eval : Measurable (fun N : Measure (ℝ × ℝ) ↦ N (dartboardCell m i r j)) :=
    Measure.measurable_coe hA
  have h1 : dartboardLaw lam {N : Measure (ℝ × ℝ) | N (dartboardCell m i r j) = 0} =
      poissonMeasure (dartboardIntensity lam (dartboardCell m i r j)).toNNReal {0} := by
    have hpre : (fun N : Measure (ℝ × ℝ) ↦ N (dartboardCell m i r j)) ⁻¹' {0} =
        {N : Measure (ℝ × ℝ) | N (dartboardCell m i r j) = 0} := rfl
    rw [← hpre, ← Measure.map_apply hmeas_eval (measurableSet_singleton 0)]
    have hmap : Measure.map (fun N : Measure (ℝ × ℝ) ↦ N (dartboardCell m i r j))
        (dartboardLaw lam) =
        (poissonMeasure (dartboardIntensity lam (dartboardCell m i r j)).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞) := hlaw.map_eq
    rw [hmap, Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
    congr 1; ext n; simp
  rw [Measure.real, h1]
  let val : ℝ≥0 := ⟨lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r), by positivity⟩
  have hnn : (dartboardIntensity lam (dartboardCell m i r j)).toNNReal = val := by
    ext
    rw [hΛ]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hnn]
  exact poissonMeasure_real_singleton_zero val

/-- Exact probability that an upper strip `dartboardUpperStrip m i r k` is free under
`dartboardLaw lam` (`main.tex:800`). -/
theorem dartboardLaw_upperStrip_free_prob {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (i : Fin m) (r : ℝ)
    (k : ℤ) :
    (dartboardLaw lam).real {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i r k) = 0} =
      Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r))) := by
  have hP := isPoissonRandomMeasure_dartboardLaw lam
  have hA := measurableSet_dartboardUpperStrip m i r k
  have hΛ := dartboardIntensity_upperStrip hlam m i r k
  have hfin : dartboardIntensity lam (dartboardUpperStrip m i r k) < ⊤ := by
    rw [hΛ]; exact ENNReal.ofReal_lt_top
  have hlaw := hP.hasLaw hA hfin
  have hmeas_eval : Measurable (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i r k)) :=
    Measure.measurable_coe hA
  have h1 : dartboardLaw lam {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i r k) = 0} =
      poissonMeasure (dartboardIntensity lam (dartboardUpperStrip m i r k)).toNNReal {0} := by
    have hpre : (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i r k)) ⁻¹' {0} =
        {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i r k) = 0} := rfl
    rw [← hpre, ← Measure.map_apply hmeas_eval (measurableSet_singleton 0)]
    have hmap : Measure.map (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i r k))
        (dartboardLaw lam) =
        (poissonMeasure (dartboardIntensity lam (dartboardUpperStrip m i r k)).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞) := hlaw.map_eq
    rw [hmap, Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
    congr 1; ext n; simp
  rw [Measure.real, h1]
  let val : ℝ≥0 := ⟨lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r), by positivity⟩
  have hnn : (dartboardIntensity lam (dartboardUpperStrip m i r k)).toNNReal = val := by
    ext
    rw [hΛ]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hnn]
  exact poissonMeasure_real_singleton_zero val

/-- Restrictions of the Poisson dartboard measure to the `m` disjoint columns are mutually
independent. -/
theorem iIndepFun_restrict_dartboardColumn (lam : ℝ) (m : ℕ) :
    iIndepFun (fun i (N : Measure (ℝ × ℝ)) ↦ N.restrict (dartboardColumn m i)) (dartboardLaw lam) :=
  (isPoissonRandomMeasure_dartboardLaw lam).iIndepFun_restrict
    (measurableSet_dartboardColumn m) (pairwise_disjoint_dartboardColumn m)

/-- For any offset vector `R : Fin m → ℝ`, dart counts across all cells `(i, j) : Fin m × ℤ` are
mutually independent under `dartboardLaw lam`. -/
theorem iIndepFun_dartboardCell_eval (lam : ℝ) (m : ℕ) (R : Fin m → ℝ) :
    iIndepFun (fun (p : Fin m × ℤ) (N : Measure (ℝ × ℝ)) ↦
      N (dartboardCell m p.1 (R p.1) p.2)) (dartboardLaw lam) :=
  (isPoissonRandomMeasure_dartboardLaw lam).iIndepFun_eval
    (fun p ↦ measurableSet_dartboardCell m p.1 (R p.1) p.2)
    (pairwise_disjoint_dartboardCell m R)

/-! ### Vertical scaling and cyclic column-permutation symmetries -/

/-- Vertical scaling map `(x, y) ↦ (x, λ * y)` on the dartboard. -/
@[expose] def scaleY (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, lam * p.2)

/-- Measurability of `scaleY`. -/
@[fun_prop]
theorem measurable_scaleY (lam : ℝ) : Measurable (scaleY lam) :=
  measurable_fst.prodMk (measurable_const.mul measurable_snd)

/-- Horizontal cyclic permutation of the `m` columns `[i/m, (i+1)/m)` by `k` steps (`mod m`),
acting as the identity outside `[0, 1)`. -/
@[expose] noncomputable def shiftColX (m : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 then
    x - (⌊x * m⌋ : ℝ) / m + (((⌊x * m⌋ + k) % (m : ℤ) : ℤ) : ℝ) / m
  else x

/-- Combined cyclic column permutation by `k` and vertical scaling by `λ`. -/
@[expose] noncomputable def shiftColScaleY (m : ℕ) (k : ℤ) (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (shiftColX m k p.1, lam * p.2)

/-- Outside `[0, 1)`, `shiftColX` acts as the identity. -/
theorem shiftColX_eq_self_of_not_mem_Ico {m : ℕ} (k : ℤ) {x : ℝ} (hx : ¬ (0 ≤ x ∧ x < 1)) :
    shiftColX m k x = x := by
  simp [shiftColX, hx]

/-- Preimage of a dartboard cell under vertical scaling `scaleY lam`. -/
theorem preimage_scaleY_dartboardCell {m : ℕ} (i : Fin m) {lam c r r' : ℝ} (hlam : 0 < lam)
    (hlam2 : (2 : ℝ) ^ c = lam) {k : ℤ} (hr : r - c = (k : ℝ) + r') (j : ℤ) :
    scaleY lam ⁻¹' dartboardCell m i r' (j + k) = dartboardCell m i r j := by
  ext ⟨x, y⟩
  simp only [mem_preimage, scaleY, dartboardCell, mem_prod, mem_Ioc, Int.cast_add]
  have he1 : (2 : ℝ) ^ (-((j : ℝ) + (k : ℝ)) - r') = lam * (2 : ℝ) ^ (-(j : ℝ) - r) := by
    rw [← hlam2, ← Real.rpow_add two_pos]; congr 1; linarith
  have he2 : (2 : ℝ) ^ (-(((j : ℝ) + (k : ℝ)) - 1) - r') =
      lam * (2 : ℝ) ^ (-((j : ℝ) - 1) - r) := by
    rw [← hlam2, ← Real.rpow_add two_pos]; congr 1; linarith
  rw [he1, he2, mul_lt_mul_iff_right₀ hlam, mul_le_mul_iff_right₀ hlam]

/-- Preimage of a dartboard cell under combined column shift and vertical scaling
`shiftColScaleY m k lam`. -/
theorem preimage_shiftColScaleY_dartboardCell {m : ℕ} (k : ℤ) {i i' : Fin m}
    {lam c r r' : ℝ} (hlam : 0 < lam) (hlam2 : (2 : ℝ) ^ c = lam)
    {q : ℤ} (hr : (q : ℝ) + r' = r - c)
    (hpre_x : shiftColX m k ⁻¹' Ico ((i' : ℝ) / m) (((i' : ℕ) + 1 : ℝ) / m) =
      Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m)) (j : ℤ) :
    shiftColScaleY m k lam ⁻¹' dartboardCell m i' r' (j + q) = dartboardCell m i r j := by
  ext ⟨x, y⟩
  simp only [mem_preimage, shiftColScaleY, dartboardCell, mem_prod, mem_Ioc, Int.cast_add]
  have hx_iff : shiftColX m k x ∈ Ico ((i' : ℝ) / m) (((i' : ℕ) + 1 : ℝ) / m) ↔
      x ∈ Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) :=
    Iff.of_eq (by
      simpa only [mem_preimage] using congrFun (congrArg Membership.mem hpre_x) x)
  have he1 : (2 : ℝ) ^ (-((j : ℝ) + (q : ℝ)) - r') = lam * (2 : ℝ) ^ (-(j : ℝ) - r) := by
    rw [← hlam2, ← Real.rpow_add two_pos]; congr 1; linarith
  have he2 : (2 : ℝ) ^ (-(((j : ℝ) + (q : ℝ)) - 1) - r') =
      lam * (2 : ℝ) ^ (-((j : ℝ) - 1) - r) := by
    rw [← hlam2, ← Real.rpow_add two_pos]; congr 1; linarith
  rw [hx_iff, he1, he2, mul_lt_mul_iff_right₀ hlam, mul_le_mul_iff_right₀ hlam]

/-- Measurability of `shiftColX`. -/
@[fun_prop]
theorem measurable_shiftColX (m : ℕ) (k : ℤ) : Measurable (shiftColX m k) := by
  unfold shiftColX
  have hcond : MeasurableSet {x : ℝ | 0 ≤ x ∧ x < 1} := measurableSet_Ico
  refine Measurable.ite hcond ?_ measurable_id
  have hfl : Measurable fun x : ℝ ↦ ⌊x * (m : ℝ)⌋ :=
    (measurable_id.mul measurable_const).floor
  have h1 : Measurable fun x : ℝ ↦ ((⌊x * (m : ℝ)⌋ : ℤ) : ℝ) / (m : ℝ) :=
    ((measurable_from_top (f := fun z : ℤ ↦ (z : ℝ))).comp hfl).div_const (m : ℝ)
  have h2 : Measurable fun x : ℝ ↦ (((⌊x * (m : ℝ)⌋ + k) % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) :=
    ((measurable_from_top (f := fun z : ℤ ↦ (((z + k) % (m : ℤ) : ℤ) : ℝ))).comp hfl).div_const
      (m : ℝ)
  exact (measurable_id.sub h1).add h2

/-- Measurability of `shiftColScaleY`. -/
@[fun_prop]
theorem measurable_shiftColScaleY (m : ℕ) (k : ℤ) (lam : ℝ) :
    Measurable (shiftColScaleY m k lam) :=
  ((measurable_shiftColX m k).comp measurable_fst).prodMk (measurable_const.mul measurable_snd)

/-- `volume.restrict (Ioi 0)` pushed forward by `(· * lam)` scales by `lam⁻¹`. -/
private lemma map_mul_left_volume_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun y : ℝ ↦ lam * y) =
      ENNReal.ofReal lam⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul lam) hs, smul_apply,
    Measure.restrict_apply ((measurable_const_mul lam) hs),
    Measure.restrict_apply hs, smul_eq_mul]
  have hpre : (fun y : ℝ ↦ lam * y) ⁻¹' s ∩ Ioi (0 : ℝ) =
      (fun y : ℝ ↦ lam * y) ⁻¹' (s ∩ Ioi (0 : ℝ)) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨hy, hy0⟩; exact ⟨hy, mul_pos hlam hy0⟩
    · rintro ⟨hy, hly⟩; exact ⟨hy, pos_of_mul_pos_right hly hlam.le⟩
  rw [hpre, Real.volume_preimage_mul_left hlam.ne' (s ∩ Ioi 0)]
  simp [abs_of_pos hlam]

/-- Pushing forward `dartboardIntensity lam` by `scaleY lam` yields `dartboardIntensity 1`. -/
theorem dartboardIntensity_map_scaleY {lam : ℝ} (hlam : 0 < lam) :
    (dartboardIntensity lam).map (scaleY lam) = dartboardIntensity 1 := by
  unfold dartboardIntensity dartboard
  rw [Measure.map_smul, Measure.volume_eq_prod, ← Measure.prod_restrict]
  · rw [show scaleY lam = Prod.map id (fun y : ℝ ↦ lam * y) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul lam),
      Measure.map_id, map_mul_left_volume_Ioi hlam, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne']
  · exact (measurable_scaleY lam).aemeasurable

/-- Vertical scaling `N ↦ N.map (scaleY lam)` transports `dartboardLaw lam` to `dartboardLaw 1`. -/
theorem identDistrib_map_scaleY_dartboardLaw {lam : ℝ} (hlam : 0 < lam) :
    IdentDistrib (fun N : Measure (ℝ × ℝ) ↦ N.map (scaleY lam)) id
      (dartboardLaw lam) (dartboardLaw 1) := by
  have hP := (isPoissonRandomMeasure_dartboardLaw lam).map (measurable_scaleY lam)
  rw [dartboardIntensity_map_scaleY hlam] at hP
  exact hP.identDistrib (isPoissonRandomMeasure_dartboardLaw 1)

/-- On column `i : Fin m`, `shiftColX m k` is rigid translation by `(((i + k) % m) - i) / m`. -/
theorem shiftColX_eq_of_mem_Ico {m : ℕ} (k : ℤ) (i : Fin m) {x : ℝ}
    (hx : x ∈ Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m)) :
    shiftColX m k x =
      x - (i : ℝ) / m + ((((i : ℤ) + k) % (m : ℤ) : ℤ) : ℝ) / m := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have h0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg i) hm.le).trans hx.1
  have h1 : x < 1 :=
    hx.2.trans_le ((div_le_one hm).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
  have hfl : ⌊x * (m : ℝ)⌋ = (i : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast (div_le_iff₀ hm).mp hx.1
    · have hlt := (lt_div_iff₀ hm).mp hx.2
      exact_mod_cast hlt
  simp only [shiftColX, h0, h1, and_self, ↓reduceIte, hfl, Int.cast_natCast]

/-- `shiftColX m k` preserves Lebesgue measure on `[0, 1)`. -/
theorem map_shiftColX_volume_Ico {m : ℕ} (hm : 0 < m) (k : ℤ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (shiftColX m k) = volume.restrict (Ico (0 : ℝ) 1) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let I : Fin m → Set ℝ := fun i ↦ Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m)
  have hI_meas : ∀ i : Fin m, MeasurableSet (I i) := fun _ ↦ measurableSet_Ico
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : ((i₁ : ℕ) + 1 : ℝ) ≤ (i₂ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiv : ((i₁ : ℕ) + 1 : ℝ) / m ≤ (i₂ : ℝ) / m := div_le_div_of_nonneg_right h1 hmR.le
      linarith [hx₁.2, hx₂.1]
    · have h1 : ((i₂ : ℕ) + 1 : ℝ) ≤ (i₁ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hdiv : ((i₂ : ℕ) + 1 : ℝ) / m ≤ (i₁ : ℝ) / m := div_le_div_of_nonneg_right h1 hmR.le
      linarith [hx₂.2, hx₁.1]
  have hI_union : ⋃ i : Fin m, I i = Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, mem_Ico, I]
    constructor
    · rintro ⟨i, hx1, hx2⟩
      exact ⟨(div_nonneg (Nat.cast_nonneg i) hmR.le).trans hx1,
        hx2.trans_le ((div_le_one hmR).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩
    · rintro ⟨hx0, hx1⟩
      have hlt_m : ⌊x * m⌋₊ < m := by
        rw [Nat.floor_lt (mul_nonneg hx0 hmR.le)]
        nlinarith
      refine ⟨⟨⌊x * m⌋₊, hlt_m⟩, ?_, ?_⟩
      · exact (div_le_iff₀ hmR).mpr (Nat.floor_le (mul_nonneg hx0 hmR.le))
      · exact (lt_div_iff₀ hmR).mpr (Nat.lt_floor_add_one (x * m))
  let σfun : Fin m → Fin m := fun i ↦
    ⟨Int.toNat (((i : ℤ) + k) % (m : ℤ)), by
      have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
      have hnn := Int.emod_nonneg ((i : ℤ) + k) hmZ.ne'
      have hlt := Int.emod_lt_of_pos ((i : ℤ) + k) hmZ
      omega⟩
  have hσ_val : ∀ i : Fin m, ((σfun i : ℕ) : ℤ) = ((i : ℤ) + k) % (m : ℤ) := fun i ↦ by
    have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hσ_bij : Function.Bijective σfun := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro i₁ i₂ h
    have heq : ((i₁ : ℤ) + k) % (m : ℤ) = ((i₂ : ℤ) + k) % (m : ℤ) := by
      rw [← hσ_val i₁, ← hσ_val i₂, h]
    have hdiv1 := Int.mul_ediv_add_emod ((i₁ : ℤ) + k) (m : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod ((i₂ : ℤ) + k) (m : ℤ)
    set q : ℤ := ((i₁ : ℤ) + k) / (m : ℤ) - ((i₂ : ℤ) + k) / (m : ℤ)
    have hq : (i₁ : ℤ) - (i₂ : ℤ) = (m : ℤ) * q := by
      simp only [q]; linarith
    have hlt1 : (i₁ : ℤ) < m := Int.ofNat_lt.mpr i₁.isLt
    have hlt2 : (i₂ : ℤ) < m := Int.ofNat_lt.mpr i₂.isLt
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    exact Fin.ext (by omega)
  have hstep : ∀ i : Fin m,
      (volume.restrict (I i)).map (shiftColX m k) = volume.restrict (I (σfun i)) := by
    intro i
    let c : ℝ := (((σfun i : ℕ) : ℝ) - (i : ℝ)) / m
    have hcongr : (volume.restrict (I i)).map (shiftColX m k) =
        (volume.restrict (I i)).map (fun x : ℝ ↦ x + c) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem (hI_meas i)] with x hx
      rw [shiftColX_eq_of_mem_Ico k i hx, ← hσ_val i]
      simp only [c, Int.cast_natCast]
      ring
    rw [hcongr]
    ext s hs
    rw [Measure.map_apply (measurable_add_const c) hs,
      Measure.restrict_apply ((measurable_add_const c) hs), Measure.restrict_apply hs]
    have hpre : (fun x : ℝ ↦ x + c) ⁻¹' s ∩ I i = (fun x : ℝ ↦ x + c) ⁻¹' (s ∩ I (σfun i)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ico, I, c]
      constructor
      · rintro ⟨hxs, hx1, hx2⟩
        refine ⟨hxs, ?_, ?_⟩ <;> linarith [show ((σfun i : ℕ) : ℝ) / m - (i : ℝ) / m =
          (((σfun i : ℕ) : ℝ) - (i : ℝ)) / m by ring,
          show (((σfun i : ℕ) + 1 : ℝ) / m) - (((i : ℕ) + 1 : ℝ) / m) =
          (((σfun i : ℕ) : ℝ) - (i : ℝ)) / m by ring]
      · rintro ⟨hxs, hx1, hx2⟩
        refine ⟨hxs, ?_, ?_⟩ <;> linarith [show ((σfun i : ℕ) : ℝ) / m - (i : ℝ) / m =
          (((σfun i : ℕ) : ℝ) - (i : ℝ)) / m by ring,
          show (((σfun i : ℕ) + 1 : ℝ) / m) - (((i : ℕ) + 1 : ℝ) / m) =
          (((σfun i : ℕ) : ℝ) - (i : ℝ)) / m by ring]
    rw [hpre, measure_preimage_add_right]
  have hsum_lhs :
      volume.restrict (Ico (0 : ℝ) 1) = Measure.sum (fun i : Fin m ↦ volume.restrict (I i)) := by
    rw [← hI_union, Measure.restrict_iUnion hI_disj hI_meas]
  rw [hsum_lhs, Measure.map_sum (measurable_shiftColX m k).aemeasurable]
  simp_rw [hstep]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact (Equiv.ofBijective σfun hσ_bij).tsum_eq (fun i ↦ volume.restrict (I i) s)

/-- Pushing forward `dartboardIntensity lam` by `shiftColScaleY m k lam` yields
`dartboardIntensity 1`. -/
theorem dartboardIntensity_map_shiftColScaleY {m : ℕ} (hm : 0 < m) (k : ℤ) {lam : ℝ}
    (hlam : 0 < lam) :
    (dartboardIntensity lam).map (shiftColScaleY m k lam) = dartboardIntensity 1 := by
  unfold dartboardIntensity dartboard
  rw [Measure.map_smul, Measure.volume_eq_prod, ← Measure.prod_restrict]
  · rw [show shiftColScaleY m k lam = Prod.map (shiftColX m k) (fun y : ℝ ↦ lam * y) from rfl,
      ← Measure.map_prod_map _ _ (measurable_shiftColX m k) (measurable_const_mul lam),
      map_shiftColX_volume_Ico hm k, map_mul_left_volume_Ioi hlam, Measure.prod_smul_right,
      smul_smul, ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne']
  · exact (measurable_shiftColScaleY m k lam).aemeasurable

/-- Combined cyclic column shift and vertical scaling transports `dartboardLaw lam` to
`dartboardLaw 1`. -/
theorem identDistrib_map_shiftColScaleY_dartboardLaw {m : ℕ} (hm : 0 < m) (k : ℤ) {lam : ℝ}
    (hlam : 0 < lam) :
    IdentDistrib (fun N : Measure (ℝ × ℝ) ↦ N.map (shiftColScaleY m k lam)) id
      (dartboardLaw lam) (dartboardLaw 1) := by
  have hP := (isPoissonRandomMeasure_dartboardLaw lam).map (measurable_shiftColScaleY m k lam)
  rw [dartboardIntensity_map_shiftColScaleY hm k hlam] at hP
  exact hP.identDistrib (isPoissonRandomMeasure_dartboardLaw 1)

end Papers.arxiv_2208_10578

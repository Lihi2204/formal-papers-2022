module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for High-Dimensional Multiple Packing

This module defines bounded and unbounded multiple packings (list-decodable codes),
average-radius multiple packings, Chebyshev and average squared radii, code rates in `EReal`,
and admissible dilation windows in `EuclideanSpace ℝ (Fin n)`, formalized under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».centroid`, `chebRadSq`, `avgRadSq`: centroid, squared Chebyshev
  radius, and average squared radius of an `L`-tuple in `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2211.04406».IsUnboundedMultiplePacking`, `IsBoundedMultiplePacking`,
  `IsSphericalCode`: Euclidean `(N, L - 1)`- and `(P, N, L - 1)`-multiple packings.
- `Papers.«arxiv-2211.04406».IsUnboundedAvgRadPacking`, `IsBoundedAvgRadPacking`: average-radius
  multiple packings.
- `Papers.«arxiv-2211.04406».codeChebRadSq`, `codeAvgRadSq`: squared `(L - 1)`-list-decoding and
  average-radius list-decoding radii of a code.
- `Papers.«arxiv-2211.04406».boundedRate`, `IsAdmissibleWindow`, `unboundedRateWith`,
  `unboundedRate`: normalized logarithmic cardinality and normalized logarithmic density.

## Source correspondence

Corresponds to Section 9 (`\label{sec:def}`, `\label{def:packing-ball}`,
`\label{def:packing-euclidean}`, `\label{def:cheb-rad-avg-rad}`,
`\label{def:cheb-rad-avg-rad-code}`, `\label{def:avg-rad-multi-pack-bounded}`,
`\label{def:avg-rad-multi-pack-unbounded}`) of `arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open scoped Pointwise ENNReal
open MeasureTheory Metric Set Filter

private lemma ereal_mul_le_mul_of_nonneg_left {a b c : EReal} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  induction a using EReal.rec with
  | bot => exact absurd ha (not_le_of_gt (by decide : (⊥ : EReal) < 0))
  | top =>
    induction b using EReal.rec with
    | bot =>
      rw [EReal.top_mul_bot]
      exact bot_le
    | top =>
      have hc : c = ⊤ := top_unique hbc
      rw [hc]
    | coe x =>
      induction c using EReal.rec with
      | bot => exact absurd hbc (not_le_of_gt (EReal.bot_lt_coe x))
      | top =>
        rw [EReal.top_mul_top]
        exact le_top
      | coe y =>
        have hxy : x ≤ y := EReal.coe_le_coe_iff.1 hbc
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · rw [EReal.top_mul_of_neg (EReal.coe_lt_coe_iff.2 hx)]
          exact bot_le
        · rcases lt_or_eq_of_le hxy with hy | rfl
          · rw [EReal.coe_zero, mul_zero, EReal.top_mul_of_pos (EReal.coe_lt_coe_iff.2 hy)]
            exact le_top
          · rfl
        · rw [EReal.top_mul_of_pos (EReal.coe_lt_coe_iff.2 hx),
            EReal.top_mul_of_pos (EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le hx hxy))]
  | coe x =>
    have hx : 0 ≤ x := EReal.coe_le_coe_iff.1 ha
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · induction b using EReal.rec with
      | bot =>
        rw [EReal.coe_mul_bot_of_pos hxpos]
        exact bot_le
      | top =>
        have hc : c = ⊤ := top_unique hbc
        rw [hc]
      | coe y =>
        induction c using EReal.rec with
        | bot => exact absurd hbc (not_le_of_gt (EReal.bot_lt_coe y))
        | top =>
          rw [EReal.coe_mul_top_of_pos hxpos]
          exact le_top
        | coe z =>
          rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hbc) hxpos.le

public section

/-! ### Centroid, Chebyshev Radius, and Average Squared Radius -/

/-- The centroid `L⁻¹ ∑ i, x i` of `L` points in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def centroid {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((L : ℝ)⁻¹) • ∑ i : Fin L, x i

theorem centroid_def {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    centroid x = ((L : ℝ)⁻¹) • ∑ i : Fin L, x i := by
  rfl

/-- The squared Chebyshev radius of an `L`-tuple in `EuclideanSpace ℝ (Fin n)`, defined as the
infimum over all centers `y` of `max_i ‖x i - y‖ ^ 2`. -/
noncomputable def chebRadSq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin n), ∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ r}

theorem chebRadSq_def {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    chebRadSq x = sInf {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin n), ∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ r} :=
  by rfl

/-- The average squared radius `L⁻¹ ∑ i, ‖x i - centroid x‖ ^ 2` of an `L`-tuple in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def avgRadSq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - centroid x‖ ^ 2

theorem avgRadSq_def {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x = ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - centroid x‖ ^ 2 := by
  rfl

/-- The average squared radius is always nonnegative. -/
theorem avgRadSq_nonneg {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    0 ≤ avgRadSq x := by
  rw [avgRadSq_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any nonempty tuple (`1 ≤ L`), the squared Chebyshev radius is nonnegative. -/
theorem chebRadSq_nonneg {n L : ℕ} (hL : 1 ≤ L) (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    0 ≤ chebRadSq x := by
  rw [chebRadSq_def]
  refine Real.sInf_nonneg fun r hr ↦ ?_
  obtain ⟨y, hy⟩ := hr
  exact le_trans (sq_nonneg _) (hy ⟨0, by omega⟩)

/-- For any tuple and center `y`, if every point lies within squared distance `r` of `y`, then
`chebRadSq x ≤ r` (provided `1 ≤ L`). -/
theorem chebRadSq_le_of_forall_norm_sub_sq_le {n L : ℕ} (hL : 1 ≤ L)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (h : ∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ r) :
    chebRadSq x ≤ r := by
  rw [chebRadSq_def]
  refine csInf_le ?_ ⟨y, h⟩
  refine ⟨0, fun s hs ↦ ?_⟩
  obtain ⟨z, hz⟩ := hs
  exact le_trans (sq_nonneg _) (hz ⟨0, by omega⟩)

/-- The squared Chebyshev radius is invariant under reindexing by a permutation of `Fin L`. -/
theorem chebRadSq_comp_equiv {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (e : Fin L ≃ Fin L) :
    chebRadSq (x ∘ e) = chebRadSq x := by
  simp only [chebRadSq_def]
  congr 1
  ext r
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, fun i ↦ ?_⟩
  · simpa using hy (e.symm i)
  · exact hy (e i)

/-- The centroid is invariant under reindexing by a permutation of `Fin L`. -/
theorem centroid_comp_equiv {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (e : Fin L ≃ Fin L) :
    centroid (x ∘ e) = centroid x := by
  simp only [centroid_def, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp e x

/-- The average squared radius is invariant under reindexing by a permutation of `Fin L`. -/
theorem avgRadSq_comp_equiv {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (e : Fin L ≃ Fin L) :
    avgRadSq (x ∘ e) = avgRadSq x := by
  simp only [avgRadSq_def, centroid_comp_equiv, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp e (fun i ↦ ‖x i - centroid x‖ ^ 2)

/-- The centroid is translation-equivariant for `1 ≤ L`. -/
theorem centroid_add_const {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    centroid (fun i ↦ x i + v) = centroid x + v := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [centroid_def, centroid_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℝ L v, smul_smul, inv_mul_cancel₀ hL0,
    one_smul]

/-- The average squared radius is translation-invariant for `1 ≤ L`. -/
theorem avgRadSq_add_const {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    avgRadSq (fun i ↦ x i + v) = avgRadSq x := by
  simp only [avgRadSq_def, centroid_add_const hL, add_sub_add_right_eq_sub]

/-- The squared Chebyshev radius is translation-invariant. -/
theorem chebRadSq_add_const {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    chebRadSq (fun i ↦ x i + v) = chebRadSq x := by
  simp only [chebRadSq_def]
  congr 1
  ext r
  constructor <;> rintro ⟨y, hy⟩
  · refine ⟨y - v, fun i ↦ ?_⟩
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hy i
  · refine ⟨y + v, fun i ↦ ?_⟩
    simpa [add_sub_add_right_eq_sub] using hy i

/-- The centroid scales homogeneously under scalar multiplication. -/
theorem centroid_smul {n L : ℕ} (c : ℝ) (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    centroid (fun i ↦ c • x i) = c • centroid x := by
  rw [centroid_def, centroid_def, ← Finset.smul_sum, smul_comm]

/-- The average squared radius scales quadratically under scalar multiplication. -/
theorem avgRadSq_smul {n L : ℕ} (c : ℝ) (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq (fun i ↦ c • x i) = c ^ 2 * avgRadSq x := by
  rw [avgRadSq_def, avgRadSq_def, centroid_smul]
  have hterm : ∀ i : Fin L, ‖c • x i - c • centroid x‖ ^ 2 = c ^ 2 * ‖x i - centroid x‖ ^ 2 := by
    intro i
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- The average squared radius of a constant tuple is zero. -/
@[simp]
theorem avgRadSq_const {n L : ℕ} (hL : 1 ≤ L) (v : EuclideanSpace ℝ (Fin n)) :
    avgRadSq (fun _ : Fin L ↦ v) = 0 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : centroid (fun _ : Fin L ↦ v) = v := by
    rw [centroid_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ L v, smul_smul, inv_mul_cancel₀ hL0, one_smul]
  simp [avgRadSq_def, hc]

/-- The squared Chebyshev radius of a constant tuple (`1 ≤ L`) is zero. -/
@[simp]
theorem chebRadSq_const {n L : ℕ} (hL : 1 ≤ L) (v : EuclideanSpace ℝ (Fin n)) :
    chebRadSq (fun _ : Fin L ↦ v) = 0 :=
  le_antisymm (chebRadSq_le_of_forall_norm_sub_sq_le hL (y := v) (fun _ ↦ by simp))
    (chebRadSq_nonneg hL _)

/-! ### Multiple Packings and Average-Radius Multiple Packings -/

/-- A subset `C ⊆ EuclideanSpace ℝ (Fin n)` is an unbounded `(N, L - 1)`-multiple packing
(or `(N, L - 1)`-list-decodable code) if every closed Euclidean ball of radius `√(n * N)`
intersects `C` in at most `L - 1` points. -/
def IsUnboundedMultiplePacking (n : ℕ) (N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n),
    (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).encard ≤ (L - 1 : ℕ)

theorem isUnboundedMultiplePacking_def (n : ℕ) (N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnboundedMultiplePacking n N L C =
      ∀ y : EuclideanSpace ℝ (Fin n),
        (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).encard ≤ (L - 1 : ℕ) := by
  rfl

@[simp]
theorem isUnboundedMultiplePacking_iff {n : ℕ} {N : ℝ} {L : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedMultiplePacking n N L C ↔
      ∀ y : EuclideanSpace ℝ (Fin n),
        (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).encard ≤ (L - 1 : ℕ) := by
  rfl

/-- A subset `C ⊆ EuclideanSpace ℝ (Fin n)` is a bounded `(P, N, L - 1)`-multiple packing
(or `(P, N, L - 1)`-list-decodable code) if `C ⊆ closedBall 0 √(n * P)` and `C` is an
`(N, L - 1)`-multiple packing. -/
def IsBoundedMultiplePacking (n : ℕ) (P N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧ IsUnboundedMultiplePacking n N L C

theorem isBoundedMultiplePacking_def (n : ℕ) (P N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsBoundedMultiplePacking n P N L C =
      (C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧ IsUnboundedMultiplePacking n N L C) := by
  rfl

@[simp]
theorem isBoundedMultiplePacking_iff {n : ℕ} {P N : ℝ} {L : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsBoundedMultiplePacking n P N L C ↔
      C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧ IsUnboundedMultiplePacking n N L C := by
  rfl

/-- A code `C ⊆ EuclideanSpace ℝ (Fin n)` is a spherical code with power constraint `P` if every
codeword lies on the Euclidean sphere of radius `√(n * P)` centered at the origin. -/
def IsSphericalCode (n : ℕ) (P : ℝ) (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  C ⊆ sphere 0 (Real.sqrt ((n : ℝ) * P))

theorem isSphericalCode_def (n : ℕ) (P : ℝ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsSphericalCode n P C = (C ⊆ sphere 0 (Real.sqrt ((n : ℝ) * P))) := by
  rfl

@[simp]
theorem isSphericalCode_iff {n : ℕ} {P : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsSphericalCode n P C ↔ C ⊆ sphere 0 (Real.sqrt ((n : ℝ) * P)) := by
  rfl

/-- A subset `C ⊆ EuclideanSpace ℝ (Fin n)` is an unbounded `(N, L - 1)`-average-radius multiple
packing if every `L`-element subset of `C` has average squared radius strictly greater than
`n * N`. -/
def IsUnboundedAvgRadPacking (n : ℕ) (N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
    Function.Injective x → (∀ i : Fin L, x i ∈ C) → (n : ℝ) * N < avgRadSq x

theorem isUnboundedAvgRadPacking_def (n : ℕ) (N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnboundedAvgRadPacking n N L C =
      ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x → (∀ i : Fin L, x i ∈ C) → (n : ℝ) * N < avgRadSq x := by
  rfl

@[simp]
theorem isUnboundedAvgRadPacking_iff {n : ℕ} {N : ℝ} {L : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedAvgRadPacking n N L C ↔
      ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x → (∀ i : Fin L, x i ∈ C) → (n : ℝ) * N < avgRadSq x := by
  rfl

/-- A subset `C ⊆ EuclideanSpace ℝ (Fin n)` is a bounded `(P, N, L - 1)`-average-radius multiple
packing if `C ⊆ closedBall 0 √(n * P)` and `C` is an `(N, L - 1)`-average-radius multiple
packing. -/
def IsBoundedAvgRadPacking (n : ℕ) (P N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧ IsUnboundedAvgRadPacking n N L C

theorem isBoundedAvgRadPacking_def (n : ℕ) (P N : ℝ) (L : ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsBoundedAvgRadPacking n P N L C =
      (C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧ IsUnboundedAvgRadPacking n N L C) := by
  rfl

@[simp]
theorem isBoundedAvgRadPacking_iff {n : ℕ} {P N : ℝ} {L : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsBoundedAvgRadPacking n P N L C ↔
      C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧ IsUnboundedAvgRadPacking n N L C := by
  rfl

/-- The squared `(L - 1)`-list-decoding radius of a code `C` (in `EReal`, equal to `⊤` when
`C` has fewer than `L` elements). -/
noncomputable def codeChebRadSq (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  sInf {r : EReal | ∃ x : Fin L → EuclideanSpace ℝ (Fin n),
    Function.Injective x ∧ (∀ i, x i ∈ C) ∧ r = (chebRadSq x : EReal)}

theorem codeChebRadSq_def (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    codeChebRadSq n L C =
      sInf {r : EReal | ∃ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x ∧ (∀ i, x i ∈ C) ∧ r = (chebRadSq x : EReal)} := by
  rfl

/-- The `(L - 1)`-average squared radius of a code `C` (in `EReal`, equal to `⊤` when `C` has
fewer than `L` elements). -/
noncomputable def codeAvgRadSq (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  sInf {r : EReal | ∃ x : Fin L → EuclideanSpace ℝ (Fin n),
    Function.Injective x ∧ (∀ i, x i ∈ C) ∧ r = (avgRadSq x : EReal)}

theorem codeAvgRadSq_def (n L : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    codeAvgRadSq n L C =
      sInf {r : EReal | ∃ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x ∧ (∀ i, x i ∈ C) ∧ r = (avgRadSq x : EReal)} := by
  rfl

/-! ### Basic Monotonicity and Singleton Packing Properties -/

theorem IsUnboundedMultiplePacking.subset {n L : ℕ} {N : ℝ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedMultiplePacking n N L C)
    (hsub : C' ⊆ C) : IsUnboundedMultiplePacking n N L C' := by
  intro y
  exact (Set.encard_le_encard (Set.inter_subset_inter_left _ hsub)).trans (hC y)

theorem IsBoundedMultiplePacking.subset {n L : ℕ} {P N : ℝ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N L C)
    (hsub : C' ⊆ C) : IsBoundedMultiplePacking n P N L C' :=
  ⟨hsub.trans hC.1, hC.2.subset hsub⟩

theorem IsUnboundedAvgRadPacking.subset {n L : ℕ} {N : ℝ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedAvgRadPacking n N L C)
    (hsub : C' ⊆ C) : IsUnboundedAvgRadPacking n N L C' :=
  fun x hinj hx ↦ hC x hinj (fun i ↦ hsub (hx i))

theorem IsBoundedAvgRadPacking.subset {n L : ℕ} {P N : ℝ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedAvgRadPacking n P N L C)
    (hsub : C' ⊆ C) : IsBoundedAvgRadPacking n P N L C' :=
  ⟨hsub.trans hC.1, hC.2.subset hsub⟩

theorem IsUnboundedMultiplePacking.anti_noise {n L : ℕ} {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedMultiplePacking n N₂ L C) :
    IsUnboundedMultiplePacking n N₁ L C := by
  intro y
  have hle : Real.sqrt ((n : ℝ) * N₁) ≤ Real.sqrt ((n : ℝ) * N₂) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg n))
  have hsub := Set.inter_subset_inter_right C (closedBall_subset_closedBall (x := y) hle)
  exact (Set.encard_le_encard hsub).trans (hC y)

theorem IsBoundedMultiplePacking.anti_noise {n L : ℕ} {P N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N₂ L C) :
    IsBoundedMultiplePacking n P N₁ L C :=
  ⟨hC.1, hC.2.anti_noise hN⟩

theorem IsUnboundedAvgRadPacking.anti_noise {n L : ℕ} {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedAvgRadPacking n N₂ L C) :
    IsUnboundedAvgRadPacking n N₁ L C :=
  fun x hinj hx ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg n)) (hC x hinj hx)

theorem IsBoundedAvgRadPacking.anti_noise {n L : ℕ} {P N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedAvgRadPacking n P N₂ L C) :
    IsBoundedAvgRadPacking n P N₁ L C :=
  ⟨hC.1, hC.2.anti_noise hN⟩

theorem IsUnboundedMultiplePacking.mono_list {n L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedMultiplePacking n N L₁ C) :
    IsUnboundedMultiplePacking n N L₂ C := by
  intro y
  exact (hC y).trans (Nat.cast_le.2 (Nat.sub_le_sub_right hL 1))

theorem IsBoundedMultiplePacking.mono_list {n L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {P N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N L₁ C) :
    IsBoundedMultiplePacking n P N L₂ C :=
  ⟨hC.1, hC.2.mono_list hL⟩

theorem isUnboundedAvgRadPacking_of_encard_lt {n L : ℕ} {N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hcard : C.encard < (L : ℕ∞)) :
    IsUnboundedAvgRadPacking n N L C := by
  intro x hinj hx
  exfalso
  have hle : (L : ℕ∞) ≤ C.encard := by
    have h1 : (Set.range x).encard = (L : ℕ∞) := by
      rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    rw [← h1]
    exact Set.encard_le_encard (Set.range_subset_iff.2 hx)
  exact (not_le_of_gt hcard) hle

theorem isBoundedAvgRadPacking_singleton_zero {n L : ℕ} (hL : 2 ≤ L) {P N : ℝ} :
    IsBoundedAvgRadPacking n P N L ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨?_, isUnboundedAvgRadPacking_of_encard_lt ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact Metric.mem_closedBall_self (Real.sqrt_nonneg _)
  · rw [Set.encard_singleton]
    exact_mod_cast (by omega : 1 < L)

theorem isBoundedMultiplePacking_singleton_zero {n L : ℕ} (hL : 2 ≤ L) {P N : ℝ} :
    IsBoundedMultiplePacking n P N L ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact Metric.mem_closedBall_self (Real.sqrt_nonneg _)
  · calc ({0} ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).encard
        ≤ ({0} : Set (EuclideanSpace ℝ (Fin n))).encard :=
          Set.encard_le_encard Set.inter_subset_left
      _ = 1 := Set.encard_singleton 0
      _ ≤ (L - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ L - 1)

theorem IsUnboundedMultiplePacking.add_const {n L : ℕ} {N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedMultiplePacking n N L C)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsUnboundedMultiplePacking n N L ((· + v) '' C) := by
  intro y
  have hEq : ((· + v) '' C) ∩ closedBall y (Real.sqrt ((n : ℝ) * N)) =
      (· + v) '' (C ∩ closedBall (y - v) (Real.sqrt ((n : ℝ) * N))) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image, mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨⟨x, hxC, rfl⟩, hz⟩
      refine ⟨x, ⟨hxC, ?_⟩, rfl⟩
      simpa [sub_sub_eq_add_sub, add_sub_right_comm] using hz
    · rintro ⟨x, ⟨hxC, hxB⟩, rfl⟩
      refine ⟨⟨x, hxC, rfl⟩, ?_⟩
      simpa [sub_sub_eq_add_sub, add_sub_right_comm] using hxB
  rw [hEq, (add_left_injective v).encard_image]
  exact hC (y - v)

theorem IsUnboundedAvgRadPacking.add_const {n L : ℕ} (hL : 1 ≤ L) {N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedAvgRadPacking n N L C)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsUnboundedAvgRadPacking n N L ((· + v) '' C) := by
  intro x hinj hx
  let x' : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ x i - v
  have hx'C : ∀ i, x' i ∈ C := fun i ↦ by
    obtain ⟨w, hwC, hw⟩ := hx i
    have hEq : x' i = w := by dsimp [x']; rw [← hw, add_sub_cancel_right]
    rwa [hEq]
  have hx'inj : Function.Injective x' := fun i j h ↦ hinj (sub_left_inj.1 h)
  have hrew : x = fun i ↦ x' i + v := funext fun i ↦ by simp [x']
  rw [hrew, avgRadSq_add_const hL]
  exact hC x' hx'inj hx'C

/-! ### Code Rates and Admissible Windows -/

/-- The normalized logarithmic cardinality (rate) of a bounded code `C ⊆ ℝⁿ`, taking values in
`EReal` (`⊥` if `C = ∅`, `n⁻¹ * log |C|` if `C` is finite and nonempty, `⊤` if `C` is infinite
and `n ≥ 1`). -/
noncomputable def boundedRate (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENat.toENNReal C.encard)

theorem boundedRate_def (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    boundedRate n C = (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENat.toENNReal C.encard) := by
  rfl

/-- For a finite nonempty code `C` in dimension `n`, `boundedRate n C` equals the real number
`(n : ℝ)⁻¹ * Real.log C.ncard`. -/
theorem boundedRate_eq_of_finite_nonempty {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : C.Finite) (hne : C.Nonempty) :
    boundedRate n C = (((n : ℝ)⁻¹ * Real.log (C.ncard : ℝ) : ℝ) : EReal) := by
  have hpos : 0 < C.ncard := (Set.ncard_pos hfin).2 hne
  have hcard : ENat.toENNReal C.encard = ENNReal.ofReal (C.ncard : ℝ) := by
    rw [hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card C hfin]
    simp [ENNReal.ofReal_natCast]
  rw [boundedRate_def, hcard, ENNReal.log_ofReal_of_pos (Nat.cast_pos.2 hpos), ← EReal.coe_mul]

/-- The rate of a singleton code is `0`. -/
@[simp]
theorem boundedRate_singleton (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    boundedRate n ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [boundedRate_def, Set.encard_singleton]
  simp

/-- The rate of the empty code in dimension `n ≥ 1` is `⊥`. -/
theorem boundedRate_empty {n : ℕ} (hn : 1 ≤ n) :
    boundedRate n (∅ : Set (EuclideanSpace ℝ (Fin n))) = ⊥ := by
  rw [boundedRate_def, Set.encard_empty, ENat.toENNReal_zero, ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (inv_pos.2 (Nat.cast_pos.2 hn))

/-- Bounded rate is monotone under set inclusion. -/
theorem boundedRate_mono {n : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (h : C₁ ⊆ C₂) :
    boundedRate n C₁ ≤ boundedRate n C₂ := by
  rw [boundedRate_def, boundedRate_def]
  refine ereal_mul_le_mul_of_nonneg_left
    (EReal.coe_le_coe_iff.2 (inv_nonneg.2 (Nat.cast_nonneg n))) ?_
  exact ENNReal.logOrderIso.monotone (ENat.toENNReal_mono (Set.encard_le_encard h))

/-- A set `A ⊆ EuclideanSpace ℝ (Fin n)` is an admissible dilation window for unbounded packing
density if it is centrally symmetric, connected, compact, and has nonempty interior. -/
def IsAdmissibleWindow (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x, x ∈ A → -x ∈ A) ∧ IsConnected A ∧ IsCompact A ∧ (interior A).Nonempty

theorem isAdmissibleWindow_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleWindow n A =
      ((∀ x, x ∈ A → -x ∈ A) ∧ IsConnected A ∧ IsCompact A ∧ (interior A).Nonempty) := by
  rfl

@[simp]
theorem isAdmissibleWindow_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsAdmissibleWindow n A ↔
      (∀ x, x ∈ A → -x ∈ A) ∧ IsConnected A ∧ IsCompact A ∧ (interior A).Nonempty := by
  rfl

/-- The closed Euclidean unit ball `closedBall 0 1` is an admissible window in every dimension. -/
theorem isAdmissibleWindow_closedBall_one (n : ℕ) :
    IsAdmissibleWindow n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine ⟨fun x hx ↦ by simpa using hx, ?_, isCompact_closedBall 0 1, ?_⟩
  · exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isConnected
      ⟨0, mem_closedBall_self zero_le_one⟩
  · refine ⟨0, ?_⟩
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)

/-- The normalized logarithmic density (unbounded rate) of `C ⊆ ℝⁿ` measured with respect to a
window `A ⊆ ℝⁿ`, taking values in `EReal`. -/
noncomputable def unboundedRateWith (n : ℕ) (A C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  Filter.limsup
    (fun K : ℝ ↦
      (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENat.toENNReal (C ∩ (K • A)).encard / volume (K • A)))
    Filter.atTop

theorem unboundedRateWith_def (n : ℕ) (A C : Set (EuclideanSpace ℝ (Fin n))) :
    unboundedRateWith n A C =
      Filter.limsup
        (fun K : ℝ ↦
          (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (ENat.toENNReal (C ∩ (K • A)).encard / volume (K • A)))
        Filter.atTop := by
  rfl

/-- The normalized logarithmic density (unbounded rate) of `C ⊆ ℝⁿ` with respect to the Euclidean
unit ball `closedBall 0 1`. -/
noncomputable def unboundedRate (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  unboundedRateWith n (closedBall 0 1) C

theorem unboundedRate_def (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    unboundedRate n C = unboundedRateWith n (closedBall 0 1) C := by
  rfl

/-- Unbounded rate with respect to any window `A` is monotone in the code `C`. -/
theorem unboundedRateWith_mono {n : ℕ} {A C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (h : C₁ ⊆ C₂) :
    unboundedRateWith n A C₁ ≤ unboundedRateWith n A C₂ := by
  rw [unboundedRateWith_def, unboundedRateWith_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun K ↦ ?_)
  refine ereal_mul_le_mul_of_nonneg_left
    (EReal.coe_le_coe_iff.2 (inv_nonneg.2 (Nat.cast_nonneg n))) ?_
  exact ENNReal.logOrderIso.monotone (ENNReal.div_le_div_right
    (ENat.toENNReal_mono (Set.encard_le_encard (Set.inter_subset_inter_left _ h))) _)


end

end Papers.arxiv_2211_04406

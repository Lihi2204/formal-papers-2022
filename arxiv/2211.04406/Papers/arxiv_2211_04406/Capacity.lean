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

public import Papers.arxiv_2211_04406.Defs

/-!
# Asymptotic Capacities and List-Decoding Radii for Multiple Packing

This module defines the finite-`L` bounded and unbounded list-decoding capacities, average-radius
capacities, squared list-decoding radii, and large-`L` capacity limits for high-dimensional
multiple packing in `EuclideanSpace ℝ (Fin n)`, together with monotonicity and `Filter.limsup`
comparison lemmas, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».boundedCapacity`, `boundedAvgRadCapacity`: bounded `(P, N, L - 1)`
  list-decoding and average-radius capacities `C_{L-1}(P, N)` and `ol C_{L-1}(P, N)`.
- `Papers.«arxiv-2211.04406».unboundedCapacityWith`, `unboundedCapacity`,
  `unboundedAvgRadCapacityWith`, `unboundedAvgRadCapacity`: unbounded `(N, L - 1)` list-decoding
  and average-radius capacities `C_{L-1}(N)` and `ol C_{L-1}(N)`.
- `Papers.«arxiv-2211.04406».boundedRadiusSq`, `boundedAvgRadRadiusSq`, `unboundedRadiusSq`,
  `unboundedAvgRadRadiusSq`: squared list-decoding radii at rate `R`.
- `Papers.«arxiv-2211.04406».largeLBoundedCapacity`, `largeLBoundedAvgRadCapacity`,
  `largeLUnboundedCapacity`, `largeLUnboundedAvgRadCapacity`: large-`L` capacity limits.

## Source correspondence

Corresponds to Section 9 (`\label{def:avg-rad-multi-pack-bounded}`,
`\label{def:avg-rad-multi-pack-unbounded}`) and Section 4 (`\label{sec:listdec-cap-large}`) of
`arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open Metric Filter

public section

/-! ### Finite-`L` Capacities, List-Decoding Radii, and Large-`L` Limits -/

/-- The `(P, N, L - 1)`-list-decoding capacity (bounded multiple packing density)
`C_{L-1}(P, N)`. -/
noncomputable def boundedCapacity (P N : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal | ∃ C, IsBoundedMultiplePacking n P N L C ∧ r = boundedRate n C})
    Filter.atTop

theorem boundedCapacity_def (P N : ℝ) (L : ℕ) :
    boundedCapacity P N L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal | ∃ C, IsBoundedMultiplePacking n P N L C ∧ r = boundedRate n C})
        Filter.atTop := by
  rfl

/-- The `(P, N, L - 1)`-average-radius list-decoding capacity `ol C_{L-1}(P, N)`. -/
noncomputable def boundedAvgRadCapacity (P N : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal | ∃ C, IsBoundedAvgRadPacking n P N L C ∧ r = boundedRate n C})
    Filter.atTop

theorem boundedAvgRadCapacity_def (P N : ℝ) (L : ℕ) :
    boundedAvgRadCapacity P N L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal | ∃ C, IsBoundedAvgRadPacking n P N L C ∧ r = boundedRate n C})
        Filter.atTop := by
  rfl

/-- The `(N, L - 1)`-unbounded list-decoding capacity with respect to a family of windows `A n`. -/
noncomputable def unboundedCapacityWith
    (A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))) (N : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal |
        ∃ C, IsUnboundedMultiplePacking n N L C ∧ r = unboundedRateWith n (A n) C})
    Filter.atTop

theorem unboundedCapacityWith_def
    (A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))) (N : ℝ) (L : ℕ) :
    unboundedCapacityWith A N L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal |
            ∃ C, IsUnboundedMultiplePacking n N L C ∧ r = unboundedRateWith n (A n) C})
        Filter.atTop := by
  rfl

/-- The `(N, L - 1)`-unbounded list-decoding capacity `C_{L-1}(N)` with unit-ball windows. -/
noncomputable def unboundedCapacity (N : ℝ) (L : ℕ) : EReal :=
  unboundedCapacityWith (fun _ ↦ closedBall 0 1) N L

theorem unboundedCapacity_def (N : ℝ) (L : ℕ) :
    unboundedCapacity N L = unboundedCapacityWith (fun _ ↦ closedBall 0 1) N L := by
  rfl

/-- The `(N, L - 1)`-unbounded average-radius list-decoding capacity with respect to windows
`A n`. -/
noncomputable def unboundedAvgRadCapacityWith
    (A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))) (N : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal |
        ∃ C, IsUnboundedAvgRadPacking n N L C ∧ r = unboundedRateWith n (A n) C})
    Filter.atTop

theorem unboundedAvgRadCapacityWith_def
    (A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))) (N : ℝ) (L : ℕ) :
    unboundedAvgRadCapacityWith A N L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal |
            ∃ C, IsUnboundedAvgRadPacking n N L C ∧ r = unboundedRateWith n (A n) C})
        Filter.atTop := by
  rfl

/-- The `(N, L - 1)`-unbounded average-radius list-decoding capacity `ol C_{L-1}(N)` with
unit-ball windows. -/
noncomputable def unboundedAvgRadCapacity (N : ℝ) (L : ℕ) : EReal :=
  unboundedAvgRadCapacityWith (fun _ ↦ closedBall 0 1) N L

theorem unboundedAvgRadCapacity_def (N : ℝ) (L : ℕ) :
    unboundedAvgRadCapacity N L = unboundedAvgRadCapacityWith (fun _ ↦ closedBall 0 1) N L := by
  rfl

/-- The squared `(L - 1)`-list-decoding radius at rate `R` with input constraint `P`. -/
noncomputable def boundedRadiusSq (P R : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal |
        ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
          (R : EReal) ≤ boundedRate n C ∧ r = codeChebRadSq n L C})
    Filter.atTop

theorem boundedRadiusSq_def (P R : ℝ) (L : ℕ) :
    boundedRadiusSq P R L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal |
            ∃ C : Set (EuclideanSpace ℝ (Fin n)),
              C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
              (R : EReal) ≤ boundedRate n C ∧ r = codeChebRadSq n L C})
        Filter.atTop := by
  rfl

/-- The squared `(L - 1)`-average-radius list-decoding radius at rate `R` with input constraint
`P`. -/
noncomputable def boundedAvgRadRadiusSq (P R : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal |
        ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
          (R : EReal) ≤ boundedRate n C ∧ r = codeAvgRadSq n L C})
    Filter.atTop

theorem boundedAvgRadRadiusSq_def (P R : ℝ) (L : ℕ) :
    boundedAvgRadRadiusSq P R L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal |
            ∃ C : Set (EuclideanSpace ℝ (Fin n)),
              C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
              (R : EReal) ≤ boundedRate n C ∧ r = codeAvgRadSq n L C})
        Filter.atTop := by
  rfl

/-- The unbounded squared `(L - 1)`-list-decoding radius at rate `R`. -/
noncomputable def unboundedRadiusSq (R : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal |
        ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          (R : EReal) ≤ unboundedRate n C ∧ r = codeChebRadSq n L C})
    Filter.atTop

theorem unboundedRadiusSq_def (R : ℝ) (L : ℕ) :
    unboundedRadiusSq R L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal |
            ∃ C : Set (EuclideanSpace ℝ (Fin n)),
              (R : EReal) ≤ unboundedRate n C ∧ r = codeChebRadSq n L C})
        Filter.atTop := by
  rfl

/-- The unbounded squared `(L - 1)`-average-radius list-decoding radius at rate `R`. -/
noncomputable def unboundedAvgRadRadiusSq (R : ℝ) (L : ℕ) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      sSup {r : EReal |
        ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          (R : EReal) ≤ unboundedRate n C ∧ r = codeAvgRadSq n L C})
    Filter.atTop

theorem unboundedAvgRadRadiusSq_def (R : ℝ) (L : ℕ) :
    unboundedAvgRadRadiusSq R L =
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal |
            ∃ C : Set (EuclideanSpace ℝ (Fin n)),
              (R : EReal) ≤ unboundedRate n C ∧ r = codeAvgRadSq n L C})
        Filter.atTop := by
  rfl

/-- Large-`L` bounded list-decoding capacity `C_LD(P, N) = limsup_{L → ∞} C_{L-1}(P, N)`. -/
noncomputable def largeLBoundedCapacity (P N : ℝ) : EReal :=
  Filter.limsup (fun L : ℕ ↦ boundedCapacity P N L) Filter.atTop

theorem largeLBoundedCapacity_def (P N : ℝ) :
    largeLBoundedCapacity P N =
      Filter.limsup (fun L : ℕ ↦ boundedCapacity P N L) Filter.atTop := by
  rfl

/-- Large-`L` bounded average-radius list-decoding capacity `ol C_LD(P, N)`. -/
noncomputable def largeLBoundedAvgRadCapacity (P N : ℝ) : EReal :=
  Filter.limsup (fun L : ℕ ↦ boundedAvgRadCapacity P N L) Filter.atTop

theorem largeLBoundedAvgRadCapacity_def (P N : ℝ) :
    largeLBoundedAvgRadCapacity P N =
      Filter.limsup (fun L : ℕ ↦ boundedAvgRadCapacity P N L) Filter.atTop := by
  rfl

/-- Large-`L` unbounded list-decoding capacity `C_LD(N)`. -/
noncomputable def largeLUnboundedCapacity (N : ℝ) : EReal :=
  Filter.limsup (fun L : ℕ ↦ unboundedCapacity N L) Filter.atTop

theorem largeLUnboundedCapacity_def (N : ℝ) :
    largeLUnboundedCapacity N =
      Filter.limsup (fun L : ℕ ↦ unboundedCapacity N L) Filter.atTop := by
  rfl

/-- Large-`L` unbounded average-radius list-decoding capacity `ol C_LD(N)`. -/
noncomputable def largeLUnboundedAvgRadCapacity (N : ℝ) : EReal :=
  Filter.limsup (fun L : ℕ ↦ unboundedAvgRadCapacity N L) Filter.atTop

theorem largeLUnboundedAvgRadCapacity_def (N : ℝ) :
    largeLUnboundedAvgRadCapacity N =
      Filter.limsup (fun L : ℕ ↦ unboundedAvgRadCapacity N L) Filter.atTop := by
  rfl

/-! ### Capacity Comparison and Monotonicity API -/

/-- Bounded average-radius capacity is always at least `0` for `2 ≤ L` (witnessed by `{0}`). -/
theorem zero_le_boundedAvgRadCapacity {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) :
    (0 : EReal) ≤ boundedAvgRadCapacity P N L := by
  rw [boundedAvgRadCapacity_def]
  refine le_trans ?_ (Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦
      le_sSup (s := {r : EReal | ∃ C, IsBoundedAvgRadPacking n P N L C ∧ r = boundedRate n C})
        ⟨{0}, isBoundedAvgRadPacking_singleton_zero hL, (boundedRate_singleton n 0).symm⟩)))
  exact le_rfl

/-- Bounded capacity is always at least `0` for `2 ≤ L` (witnessed by `{0}`). -/
theorem zero_le_boundedCapacity {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) :
    (0 : EReal) ≤ boundedCapacity P N L := by
  rw [boundedCapacity_def]
  refine le_trans ?_ (Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦
      le_sSup (s := {r : EReal | ∃ C, IsBoundedMultiplePacking n P N L C ∧ r = boundedRate n C})
        ⟨{0}, isBoundedMultiplePacking_singleton_zero hL, (boundedRate_singleton n 0).symm⟩)))
  exact le_rfl

/-- Bounded capacity is antitone in the noise constraint `N`. -/
theorem boundedCapacity_anti_noise {P N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) (L : ℕ) :
    boundedCapacity P N₂ L ≤ boundedCapacity P N₁ L := by
  rw [boundedCapacity_def, boundedCapacity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, hC.anti_noise hN, rfl⟩

/-- Bounded average-radius capacity is antitone in the noise constraint `N`. -/
theorem boundedAvgRadCapacity_anti_noise {P N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) (L : ℕ) :
    boundedAvgRadCapacity P N₂ L ≤ boundedAvgRadCapacity P N₁ L := by
  rw [boundedAvgRadCapacity_def, boundedAvgRadCapacity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, hC.anti_noise hN, rfl⟩

/-- Bounded capacity is monotone in `L`. -/
theorem boundedCapacity_mono_list {P N : ℝ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    boundedCapacity P N L₁ ≤ boundedCapacity P N L₂ := by
  rw [boundedCapacity_def, boundedCapacity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, hC.mono_list hL, rfl⟩

/-- Unbounded capacity is monotone in `L`. -/
theorem unboundedCapacityWith_mono_list
    (A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))) {N : ℝ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    unboundedCapacityWith A N L₁ ≤ unboundedCapacityWith A N L₂ := by
  rw [unboundedCapacityWith_def, unboundedCapacityWith_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, hC.mono_list hL, rfl⟩

/-- Generic `Filter.limsup` lower-bound helper in `EReal`: if `R - ε` is eventually below `f n`
for every `ε > 0`, then `(R : EReal) ≤ limsup f atTop`. -/
theorem coe_le_limsup_of_forall_pos {f : ℕ → EReal} {R : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, ((R - ε : ℝ) : EReal) ≤ f n) :
    (R : EReal) ≤ Filter.limsup f Filter.atTop := by
  refine le_of_forall_lt fun a ha ↦ ?_
  induction a using EReal.rec with
  | bot =>
    have h0 : ((R - 1 : ℝ) : EReal) ≤ Filter.limsup f Filter.atTop :=
      Filter.le_limsup_of_frequently_le (h 1 zero_lt_one).frequently
    exact lt_of_lt_of_le (EReal.bot_lt_coe _) h0
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have hr : r < R := EReal.coe_lt_coe_iff.1 ha
    set ε := (R - r) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hr)
    refine lt_of_lt_of_le ?_ (Filter.le_limsup_of_frequently_le (h ε hε).frequently)
    exact EReal.coe_lt_coe_iff.2 (by dsimp [ε]; linarith)

/-- Generic `Filter.limsup` upper-bound helper in `EReal`: if `f n ≤ R + ε` eventually for every
`ε > 0`, then `limsup f atTop ≤ (R : EReal)`. -/
theorem limsup_le_coe_of_forall_pos {f : ℕ → EReal} {R : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, f n ≤ ((R + ε : ℝ) : EReal)) :
    Filter.limsup f Filter.atTop ≤ (R : EReal) := by
  refine le_of_forall_gt fun a ha ↦ ?_
  induction a using EReal.rec with
  | top =>
    have h0 : Filter.limsup f Filter.atTop ≤ ((R + 1 : ℝ) : EReal) :=
      Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ (h 1 zero_lt_one)
    exact lt_of_le_of_lt h0 (EReal.coe_lt_top _)
  | bot => exact absurd ha (not_lt_of_ge bot_le)
  | coe r =>
    have hr : R < r := EReal.coe_lt_coe_iff.1 ha
    set ε := (r - R) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hr)
    refine lt_of_le_of_lt (Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ (h ε hε)) ?_
    exact EReal.coe_lt_coe_iff.2 (by dsimp [ε]; linarith)

/-- Lower-bounding `boundedAvgRadCapacity` from an asymptotic sequence of average-radius
packings. -/
theorem le_boundedAvgRadCapacity_of_eventually {P N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        IsBoundedAvgRadPacking n P N L C ∧ ((R - ε : ℝ) : EReal) ≤ boundedRate n C) :
    (R : EReal) ≤ boundedAvgRadCapacity P N L := by
  rw [boundedAvgRadCapacity_def]
  exact coe_le_limsup_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n ⟨C, hC, hrate⟩ ↦ hrate.trans (le_sSup ⟨C, hC, rfl⟩)

/-- Lower-bounding `boundedCapacity` from an asymptotic sequence of bounded multiple packings. -/
theorem le_boundedCapacity_of_eventually {P N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        IsBoundedMultiplePacking n P N L C ∧ ((R - ε : ℝ) : EReal) ≤ boundedRate n C) :
    (R : EReal) ≤ boundedCapacity P N L := by
  rw [boundedCapacity_def]
  exact coe_le_limsup_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n ⟨C, hC, hrate⟩ ↦ hrate.trans (le_sSup ⟨C, hC, rfl⟩)

/-- Lower-bounding `unboundedAvgRadCapacityWith` from an asymptotic sequence of unbounded
average-radius packings. -/
theorem le_unboundedAvgRadCapacityWith_of_eventually
    {A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))} {N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        IsUnboundedAvgRadPacking n N L C ∧ ((R - ε : ℝ) : EReal) ≤ unboundedRateWith n (A n) C) :
    (R : EReal) ≤ unboundedAvgRadCapacityWith A N L := by
  rw [unboundedAvgRadCapacityWith_def]
  exact coe_le_limsup_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n ⟨C, hC, hrate⟩ ↦ hrate.trans (le_sSup ⟨C, hC, rfl⟩)

/-- Lower-bounding `unboundedCapacityWith` from an asymptotic sequence of unbounded multiple
packings. -/
theorem le_unboundedCapacityWith_of_eventually
    {A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))} {N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        IsUnboundedMultiplePacking n N L C ∧ ((R - ε : ℝ) : EReal) ≤ unboundedRateWith n (A n) C) :
    (R : EReal) ≤ unboundedCapacityWith A N L := by
  rw [unboundedCapacityWith_def]
  exact coe_le_limsup_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n ⟨C, hC, hrate⟩ ↦ hrate.trans (le_sSup ⟨C, hC, rfl⟩)

/-- Upper-bounding `boundedCapacity` from an asymptotic uniform rate upper bound. -/
theorem boundedCapacity_le_of_eventually {P N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Set (EuclideanSpace ℝ (Fin n)),
        IsBoundedMultiplePacking n P N L C → boundedRate n C ≤ ((R + ε : ℝ) : EReal)) :
    boundedCapacity P N L ≤ (R : EReal) := by
  rw [boundedCapacity_def]
  exact limsup_le_coe_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n hn ↦ sSup_le fun t ⟨C, hC, ht⟩ ↦ ht ▸ hn C hC

/-- Upper-bounding `boundedAvgRadCapacity` from an asymptotic uniform rate upper bound. -/
theorem boundedAvgRadCapacity_le_of_eventually {P N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Set (EuclideanSpace ℝ (Fin n)),
        IsBoundedAvgRadPacking n P N L C → boundedRate n C ≤ ((R + ε : ℝ) : EReal)) :
    boundedAvgRadCapacity P N L ≤ (R : EReal) := by
  rw [boundedAvgRadCapacity_def]
  exact limsup_le_coe_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n hn ↦ sSup_le fun t ⟨C, hC, ht⟩ ↦ ht ▸ hn C hC

/-- Upper-bounding `unboundedCapacityWith` from an asymptotic uniform rate upper bound. -/
theorem unboundedCapacityWith_le_of_eventually
    {A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))} {N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Set (EuclideanSpace ℝ (Fin n)),
        IsUnboundedMultiplePacking n N L C →
          unboundedRateWith n (A n) C ≤ ((R + ε : ℝ) : EReal)) :
    unboundedCapacityWith A N L ≤ (R : EReal) := by
  rw [unboundedCapacityWith_def]
  exact limsup_le_coe_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n hn ↦ sSup_le fun t ⟨C, hC, ht⟩ ↦ ht ▸ hn C hC

/-- Upper-bounding `unboundedAvgRadCapacityWith` from an asymptotic uniform rate upper bound. -/
theorem unboundedAvgRadCapacityWith_le_of_eventually
    {A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))} {N R : ℝ} {L : ℕ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Set (EuclideanSpace ℝ (Fin n)),
        IsUnboundedAvgRadPacking n N L C →
          unboundedRateWith n (A n) C ≤ ((R + ε : ℝ) : EReal)) :
    unboundedAvgRadCapacityWith A N L ≤ (R : EReal) := by
  rw [unboundedAvgRadCapacityWith_def]
  exact limsup_le_coe_of_forall_pos fun ε hε ↦
    (h ε hε).mono fun n hn ↦ sSup_le fun t ⟨C, hC, ht⟩ ↦ ht ▸ hn C hC

end

end Papers.arxiv_2211_04406

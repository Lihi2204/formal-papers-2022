module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, "Round and sleek
   topological spaces", arXiv:2210.15311, https://arxiv.org/abs/2210.15311. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.UniformSpace.Real

/-!
# Definitions of Round and Sleek Maps, Spaces, and Generalized Balls

This module formalizes the core definitions from Section 2 of Jitender Singh's
*Round and sleek topological spaces* (`arXiv:2210.15311`), together with their unfolding,
extremum, membership, preimage, topological, and inclusion APIs.

## Main declarations

- `IsRoundMap`: predicate for a continuous map $f : X \times X \to \mathbb{R}_{\ge 0}$ such that
  for every proper nonempty open subset $U \subseteq X$ and every $x \notin U$, the function
  $y \mapsto f(x, y)$ attains no minimum on $U$.
- `IsSleekMap`: predicate for a continuous map $f : X \times X \to \mathbb{R}_{\ge 0}$ such that
  for every nonempty open subset $U \subseteq X$ and every $x \in U$, the function
  $y \mapsto f(x, y)$ attains no maximum on $U$.
- `IsRoundSpace`, `IsSleekSpace`: predicates asserting that a topological space admits a round
  (respectively sleek) map.
- `roundOpenBall`, `roundClosedBall`: open and closed balls $B_f(x, r)$ and $B_f[x, r]$
  of radius $r \in \mathbb{R}$ centered at $x \in X$ induced by
  $f : X \times X \to \mathbb{R}_{\ge 0}$.
- Unfolding lemmas (`*_def`, `*_iff`), extremum characterizations
  (`isRoundMap_iff_not_exists_isMinOn`, `isSleekMap_iff_not_exists_isMaxOn`), openness/closedness
  of balls (`isOpen_roundOpenBall`, `isClosed_roundClosedBall`), and ball inclusions
  (`roundOpenBall_subset_roundClosedBall`, `closure_roundOpenBall_subset_roundClosedBall`,
  `roundOpenBall_subset_interior_roundClosedBall`).

## Source correspondence

- `main.tex`, Section 2 (lines 95–105 and 212–224):
  - Definition (Round map and round space): `IsRoundMap`, `IsRoundSpace`.
  - Definition (Sleek map and sleek space): `IsSleekMap`, `IsSleekSpace`.
  - Definition (Open and closed balls): `roundOpenBall`, `roundClosedBall`,
    `roundOpenBall_zero_eq_empty`, `roundClosedBall_zero_eq`, `roundOpenBall_eq_preimage`,
    `roundClosedBall_eq_preimage`, `isOpen_roundOpenBall`, `isClosed_roundClosedBall`.

## Formalization Notes

None in the definitions of Section 2 formalized here.
-/

public section

open Set
open scoped NNReal

namespace Papers.arxiv_2210_15311

/-! ### Round maps and round spaces -/

/-- A continuous map `f : X × X → ℝ≥0` is a *round map* for `X` if for every proper nonempty
open subset `U ⊆ X` and every `x ∉ U`, the map `y ↦ f (x, y)` has no minimum on `U`. -/
@[expose] def IsRoundMap {X : Type*} [TopologicalSpace X] (f : X × X → ℝ≥0) : Prop :=
  Continuous f ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → U ≠ Set.univ →
      ∀ x ∉ U, ∀ y ∈ U, ∃ u ∈ U, f (x, u) < f (x, y)

/-- Definitional unfolding of `IsRoundMap`. -/
lemma isRoundMap_def {X : Type*} [TopologicalSpace X] (f : X × X → ℝ≥0) :
    IsRoundMap f =
      (Continuous f ∧ ∀ U : Set X, IsOpen U → U.Nonempty → U ≠ Set.univ →
        ∀ x ∉ U, ∀ y ∈ U, ∃ u ∈ U, f (x, u) < f (x, y)) := rfl

/-- Characterization of `IsRoundMap` by its defining condition. -/
@[simp, grind =]
lemma isRoundMap_iff {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} :
    IsRoundMap f ↔
      Continuous f ∧ ∀ U : Set X, IsOpen U → U.Nonempty → U ≠ Set.univ →
        ∀ x ∉ U, ∀ y ∈ U, ∃ u ∈ U, f (x, u) < f (x, y) := Iff.rfl

/-- Characterization of `IsRoundMap` without the redundant nonemptiness and properness hypotheses
on `U`. -/
lemma isRoundMap_iff' {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} :
    IsRoundMap f ↔
      Continuous f ∧ ∀ U : Set X, IsOpen U → ∀ x ∉ U, ∀ y ∈ U, ∃ u ∈ U, f (x, u) < f (x, y) := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun U hU x hx y hy ↦ ?_⟩
    exact h U hU ⟨y, hy⟩ (fun hUuniv ↦ hx (hUuniv ▸ Set.mem_univ x)) x hx y hy
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun U hU _ _ x hx y hy ↦ h U hU x hx y hy⟩

/-- Characterization of `IsRoundMap` in terms of the nonexistence of a minimum on every proper
nonempty open subset `U` for any point `x ∉ U`. -/
lemma isRoundMap_iff_not_exists_isMinOn {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} :
    IsRoundMap f ↔
      Continuous f ∧ ∀ U : Set X, IsOpen U → U.Nonempty → U ≠ Set.univ →
        ∀ x ∉ U, ¬ ∃ y ∈ U, IsMinOn (fun u ↦ f (x, u)) U y := by
  simp only [isRoundMap_iff, isMinOn_iff, not_exists, not_and, not_forall, not_le, exists_prop]

/-- A round map is continuous on `X × X`. -/
lemma IsRoundMap.continuous {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsRoundMap f) : Continuous f := hf.1

/-- Extracting a strictly smaller value in `U` from `IsRoundMap`. -/
lemma IsRoundMap.exists_lt {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsRoundMap f) {U : Set X} (hU : IsOpen U) {x y : X} (hx : x ∉ U) (hy : y ∈ U) :
    ∃ u ∈ U, f (x, u) < f (x, y) :=
  (isRoundMap_iff'.1 hf).2 U hU x hx y hy

/-- A topological space `X` is a *round space* if it admits a round map `X × X → ℝ≥0`. -/
@[expose] def IsRoundSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : X × X → ℝ≥0, IsRoundMap f

/-- Definitional unfolding of `IsRoundSpace`. -/
lemma isRoundSpace_def (X : Type*) [TopologicalSpace X] :
    IsRoundSpace X = ∃ f : X × X → ℝ≥0, IsRoundMap f := rfl

/-- Unfolding characterization of `IsRoundSpace`. -/
@[simp, grind =]
lemma isRoundSpace_iff {X : Type*} [TopologicalSpace X] :
    IsRoundSpace X ↔ ∃ f : X × X → ℝ≥0, IsRoundMap f := Iff.rfl

/-! ### Sleek maps and sleek spaces -/

/-- A continuous map `f : X × X → ℝ≥0` is a *sleek map* for `X` if for every nonempty open
subset `U ⊆ X` and every `x ∈ U`, the map `y ↦ f (x, y)` has no maximum on `U`. -/
@[expose] def IsSleekMap {X : Type*} [TopologicalSpace X] (f : X × X → ℝ≥0) : Prop :=
  Continuous f ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ∀ x ∈ U, ∀ y ∈ U, ∃ u ∈ U, f (x, y) < f (x, u)

/-- Definitional unfolding of `IsSleekMap`. -/
lemma isSleekMap_def {X : Type*} [TopologicalSpace X] (f : X × X → ℝ≥0) :
    IsSleekMap f =
      (Continuous f ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∀ x ∈ U, ∀ y ∈ U, ∃ u ∈ U, f (x, y) < f (x, u)) := rfl

/-- Characterization of `IsSleekMap` by its defining condition. -/
@[simp, grind =]
lemma isSleekMap_iff {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} :
    IsSleekMap f ↔
      Continuous f ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∀ x ∈ U, ∀ y ∈ U, ∃ u ∈ U, f (x, y) < f (x, u) := Iff.rfl

/-- Characterization of `IsSleekMap` without the redundant nonemptiness hypothesis on `U`. -/
lemma isSleekMap_iff' {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} :
    IsSleekMap f ↔
      Continuous f ∧ ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∀ y ∈ U, ∃ u ∈ U, f (x, y) < f (x, u) := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun U hU x hx y hy ↦ h U hU ⟨x, hx⟩ x hx y hy⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun U hU _ x hx y hy ↦ h U hU x hx y hy⟩

/-- Characterization of `IsSleekMap` in terms of the nonexistence of a maximum on every
nonempty open subset `U` for any point `x ∈ U`. -/
lemma isSleekMap_iff_not_exists_isMaxOn {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} :
    IsSleekMap f ↔
      Continuous f ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∀ x ∈ U, ¬ ∃ y ∈ U, IsMaxOn (fun u ↦ f (x, u)) U y := by
  simp only [isSleekMap_iff, isMaxOn_iff, not_exists, not_and, not_forall, not_le, exists_prop]

/-- A sleek map is continuous on `X × X`. -/
lemma IsSleekMap.continuous {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsSleekMap f) : Continuous f := hf.1

/-- Extracting a strictly larger value in `U` from `IsSleekMap`. -/
lemma IsSleekMap.exists_gt {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : IsSleekMap f) {U : Set X} (hU : IsOpen U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ u ∈ U, f (x, y) < f (x, u) :=
  (isSleekMap_iff'.1 hf).2 U hU x hx y hy

/-- A topological space `X` is a *sleek space* if it admits a sleek map `X × X → ℝ≥0`. -/
@[expose] def IsSleekSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : X × X → ℝ≥0, IsSleekMap f

/-- Definitional unfolding of `IsSleekSpace`. -/
lemma isSleekSpace_def (X : Type*) [TopologicalSpace X] :
    IsSleekSpace X = ∃ f : X × X → ℝ≥0, IsSleekMap f := rfl

/-- Unfolding characterization of `IsSleekSpace`. -/
@[simp, grind =]
lemma isSleekSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSleekSpace X ↔ ∃ f : X × X → ℝ≥0, IsSleekMap f := Iff.rfl

/-! ### Generalized open and closed balls -/

/-- The open ball `B_f(x, r) = {y ∈ X | f (x, y) < r}` induced by `f : X × X → ℝ≥0`. -/
@[expose] def roundOpenBall {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) : Set X :=
  {y : X | (f (x, y) : ℝ) < r}

/-- The closed ball `B_f[x, r] = {y ∈ X | f (x, y) ≤ r}` induced by `f : X × X → ℝ≥0`. -/
@[expose] def roundClosedBall {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) : Set X :=
  {y : X | (f (x, y) : ℝ) ≤ r}

/-- Definitional unfolding of `roundOpenBall`. -/
lemma roundOpenBall_def {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) :
    roundOpenBall f x r = {y : X | (f (x, y) : ℝ) < r} := rfl

/-- Definitional unfolding of `roundClosedBall`. -/
lemma roundClosedBall_def {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) :
    roundClosedBall f x r = {y : X | (f (x, y) : ℝ) ≤ r} := rfl

/-- Membership characterization for `roundOpenBall`. -/
@[simp, grind =]
lemma mem_roundOpenBall_iff {X : Type*} {f : X × X → ℝ≥0} {x y : X} {r : ℝ} :
    y ∈ roundOpenBall f x r ↔ (f (x, y) : ℝ) < r := Iff.rfl

/-- Membership characterization for `roundClosedBall`. -/
@[simp, grind =]
lemma mem_roundClosedBall_iff {X : Type*} {f : X × X → ℝ≥0} {x y : X} {r : ℝ} :
    y ∈ roundClosedBall f x r ↔ (f (x, y) : ℝ) ≤ r := Iff.rfl

/-- Every open ball of nonpositive radius is empty. -/
lemma roundOpenBall_eq_empty_of_nonpos {X : Type*} (f : X × X → ℝ≥0) (x : X)
    {r : ℝ} (hr : r ≤ 0) : roundOpenBall f x r = ∅ := by
  ext y
  simp only [mem_roundOpenBall_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (f (x, y)).coe_nonneg

/-- The degenerate open ball of radius `0` is empty. -/
@[simp]
lemma roundOpenBall_zero_eq_empty {X : Type*} (f : X × X → ℝ≥0) (x : X) :
    roundOpenBall f x 0 = ∅ :=
  roundOpenBall_eq_empty_of_nonpos f x le_rfl

/-- The degenerate closed ball of radius `0` is the zero set `{y | f (x, y) = 0}`. -/
lemma roundClosedBall_zero_eq {X : Type*} (f : X × X → ℝ≥0) (x : X) :
    roundClosedBall f x 0 = {y : X | f (x, y) = 0} := by
  ext y
  simp only [mem_roundClosedBall_iff, mem_ofPred_eq]
  rw [← NNReal.coe_eq_zero]
  exact ⟨fun hy ↦ le_antisymm hy (f (x, y)).coe_nonneg, fun hy ↦ hy.le⟩

/-- When `f (x, y) = 0 ↔ y = x`, the degenerate closed ball of radius `0` is `{x}`. -/
lemma roundClosedBall_zero_eq_singleton {X : Type*} {f : X × X → ℝ≥0} {x : X}
    (hx : ∀ y : X, f (x, y) = 0 ↔ y = x) :
    roundClosedBall f x 0 = {x} := by
  ext y
  rw [roundClosedBall_zero_eq]
  exact hx y

/-- Preimage expression for `roundOpenBall` via `(fun y ↦ (f (x, y) : ℝ))`. -/
lemma roundOpenBall_eq_preimage {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) :
    roundOpenBall f x r = (fun y ↦ (f (x, y) : ℝ)) ⁻¹' Set.Iio r := rfl

/-- Preimage expression for `roundClosedBall` via `(fun y ↦ (f (x, y) : ℝ))`. -/
lemma roundClosedBall_eq_preimage {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) :
    roundClosedBall f x r = (fun y ↦ (f (x, y) : ℝ)) ⁻¹' Set.Iic r := rfl

/-- Preimage expression for `roundOpenBall` at a nonnegative radius in `ℝ≥0`. -/
lemma roundOpenBall_coe_eq_preimage {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ≥0) :
    roundOpenBall f x (r : ℝ) = (fun y ↦ f (x, y)) ⁻¹' Set.Iio r := by
  ext y
  exact NNReal.coe_lt_coe

/-- Preimage expression for `roundClosedBall` at a nonnegative radius in `ℝ≥0`. -/
lemma roundClosedBall_coe_eq_preimage {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ≥0) :
    roundClosedBall f x (r : ℝ) = (fun y ↦ f (x, y)) ⁻¹' Set.Iic r := by
  ext y
  exact NNReal.coe_le_coe

/-- An open ball `roundOpenBall f x r` is open whenever `y ↦ f (x, y)` is continuous. -/
lemma isOpen_roundOpenBall_apply {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} {x : X}
    (hf : Continuous (fun y ↦ f (x, y))) (r : ℝ) : IsOpen (roundOpenBall f x r) :=
  isOpen_Iio.preimage (NNReal.continuous_coe.comp hf)

/-- An open ball `roundOpenBall f x r` is open whenever `f` is continuous on `X × X`. -/
lemma isOpen_roundOpenBall {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : Continuous f) (x : X) (r : ℝ) : IsOpen (roundOpenBall f x r) :=
  isOpen_roundOpenBall_apply (hf.comp (continuous_const.prodMk continuous_id)) r

/-- A closed ball `roundClosedBall f x r` is closed whenever `y ↦ f (x, y)` is continuous. -/
lemma isClosed_roundClosedBall_apply {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0} {x : X}
    (hf : Continuous (fun y ↦ f (x, y))) (r : ℝ) : IsClosed (roundClosedBall f x r) :=
  isClosed_Iic.preimage (NNReal.continuous_coe.comp hf)

/-- A closed ball `roundClosedBall f x r` is closed whenever `f` is continuous on `X × X`. -/
lemma isClosed_roundClosedBall {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0}
    (hf : Continuous f) (x : X) (r : ℝ) : IsClosed (roundClosedBall f x r) :=
  isClosed_roundClosedBall_apply (hf.comp (continuous_const.prodMk continuous_id)) r

/-- The center `x` belongs to `roundOpenBall f x r` when `f (x, x) = 0` and `0 < r`. -/
lemma self_mem_roundOpenBall {X : Type*} {f : X × X → ℝ≥0} {x : X}
    (hx : f (x, x) = 0) {r : ℝ} (hr : 0 < r) : x ∈ roundOpenBall f x r := by
  simpa [hx] using hr

/-- The center `x` belongs to `roundClosedBall f x r` when `f (x, x) = 0` and `0 ≤ r`. -/
lemma self_mem_roundClosedBall {X : Type*} {f : X × X → ℝ≥0} {x : X}
    (hx : f (x, x) = 0) {r : ℝ} (hr : 0 ≤ r) : x ∈ roundClosedBall f x r := by
  simpa [hx] using hr

/-- Every open ball is contained in the corresponding closed ball. -/
lemma roundOpenBall_subset_roundClosedBall {X : Type*} (f : X × X → ℝ≥0) (x : X) (r : ℝ) :
    roundOpenBall f x r ⊆ roundClosedBall f x r :=
  fun _ hy ↦ mem_roundClosedBall_iff.mpr (le_of_lt (mem_roundOpenBall_iff.mp hy))

/-- For continuous `f`, the closure of `roundOpenBall f x r` is contained in
`roundClosedBall f x r`. -/
lemma closure_roundOpenBall_subset_roundClosedBall {X : Type*} [TopologicalSpace X]
    {f : X × X → ℝ≥0} (hf : Continuous f) (x : X) (r : ℝ) :
    closure (roundOpenBall f x r) ⊆ roundClosedBall f x r :=
  closure_minimal (roundOpenBall_subset_roundClosedBall f x r) (isClosed_roundClosedBall hf x r)

/-- For continuous `f`, `roundOpenBall f x r` is contained in the interior of
`roundClosedBall f x r`. -/
lemma roundOpenBall_subset_interior_roundClosedBall {X : Type*} [TopologicalSpace X]
    {f : X × X → ℝ≥0} (hf : Continuous f) (x : X) (r : ℝ) :
    roundOpenBall f x r ⊆ interior (roundClosedBall f x r) :=
  interior_maximal (roundOpenBall_subset_roundClosedBall f x r) (isOpen_roundOpenBall hf x r)

end Papers.arxiv_2210_15311

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Attracting Maps with Local Repellors (ALR-Maps) and Explicit Constructions

This module formalizes the dynamical definitions, interval characterizations, and gluing /
conjugacy constructions from Section 3 and Subsection 3.1 (through Lemma 3.11) of Magdalena
Nowak, *Pointwise attractors which are not strict* (`arXiv:2206.03244v3`), in Lean with standard
axioms:

1. **Local repellors, attracting maps, and ALR-maps** (Section 3, Definitions 3.1 and 3.4):
   - `IsWitnessingSeq`, `IsLocalRepellor`, `HasLocalRepellor`, closedness of
     `Function.fixedPoints` in Hausdorff spaces, and `IsWitnessingSeq.notMem_fixedPoints`.
   - `IsAttractingMap`, `isAttractingMap_iff_of_t2Space`, `isAttractingMap_id`, and `IsALRMap`.
   - Kwietniak's translation map `(x ↦ x + 1, ∞ ↦ ∞)` on `OnePoint ℝ` (`kwietniakRealMap`) as an
     `IsALRMap` with local repellor `∞` witnessed by `n ↦ ((-n : ℝ) : OnePoint ℝ)`.
2. **Closed-interval characterization and explicit maps** (Lemma 3.7, Example 3.9):
   - `isALRMap_of_fixedPoints_endpoints` (Lemma 3.7 `\label{pfonR}`): on a non-degenerate closed
     interval `Set.Icc a b` (`a < b`), every continuous self-map whose fixed-point set equals
     `{⟨a, ...⟩, ⟨b, ...⟩}` is an ALR-map; `not_isALRMap_subsingleton` shows no map on a
     `Subsingleton` (such as `Set.Icc a a`) can be an ALR-map.
   - `unitIntervalSqMap`, `unitIntervalSqrtMap`, `intervalQuadALR`, `intervalSqrtALR`.
3. **Gluing of attracting maps and homeomorphism conjugacy** (Lemmas 3.10 and 3.11):
   - `gluedMap` on `⋃ i, X_fam i`, `gluedMap_fixedPoints`, repaired `isALRMap_gluedMap`,
     `isALRMap_gluedMap_of_finite_isClosed`, `isALRMap_gluedMap_of_locallyFinite_isClosed`,
     infinite-family discontinuity counterexample `exists_gluedMap_not_continuous_on_Icc`,
     interval-subset ALR-map `exists_isALRMap_of_Icc_subset`, and conjugacy `isALRMap_conj_iff`.

## Main declarations

- `Papers.arxiv_2206_03244.IsWitnessingSeq`, `Papers.arxiv_2206_03244.IsLocalRepellor`,
  `Papers.arxiv_2206_03244.HasLocalRepellor`
- `Papers.arxiv_2206_03244.IsAttractingMap`, `Papers.arxiv_2206_03244.IsALRMap`,
  `Papers.arxiv_2206_03244.isALRMap_kwietniakRealMap`
- `Papers.arxiv_2206_03244.isALRMap_of_fixedPoints_endpoints`,
  `Papers.arxiv_2206_03244.not_isALRMap_subsingleton`,
  `Papers.arxiv_2206_03244.intervalQuadALR`, `Papers.arxiv_2206_03244.intervalSqrtALR`
- `Papers.arxiv_2206_03244.gluedMap`, `Papers.arxiv_2206_03244.isALRMap_gluedMap`,
  `Papers.arxiv_2206_03244.isALRMap_gluedMap_of_finite_isClosed`,
  `Papers.arxiv_2206_03244.exists_gluedMap_not_continuous_on_Icc`
- `Papers.arxiv_2206_03244.isALRMap_conj_iff`

## Source correspondence

- `arXiv:2206.03244v3`, Section 3:
  - Fixed points closedness (p. 4): `isClosed_fixedPoints_of_continuous`.
  - Definition 3.1: `IsWitnessingSeq`, `IsLocalRepellor`, `HasLocalRepellor`,
    `IsWitnessingSeq.notMem_fixedPoints`.
  - Observation on Example 1.4 (p. 5): `kwietniakRealMap`, `isALRMap_kwietniakRealMap`.
  - Definition 3.4: `IsAttractingMap`, `isAttractingMap_iff_of_t2Space`,
    `IsALRMap`.
- `arXiv:2206.03244v3`, Subsection 3.1:
  - Unit-interval examples (p. 5): `unitIntervalSqMap`, `unitIntervalSqrtMap`,
    `isALRMap_unitIntervalSqMap`, `isALRMap_unitIntervalSqrtMap`.
  - Lemma 3.7: `isALRMap_of_fixedPoints_endpoints`, `not_isALRMap_subsingleton`.
  - Example 3.9: `intervalQuadALR`, `intervalSqrtALR`,
    `isALRMap_intervalQuadALR`, `isALRMap_intervalSqrtALR`, `not_exists_isALRMap_Icc_self`.
  - Lemma 3.10: `gluedMap`, `gluedMap_fixedPoints`, `isALRMap_gluedMap`,
    `isALRMap_gluedMap_of_finite_isClosed`, `isALRMap_gluedMap_of_locallyFinite_isClosed`,
    `exists_gluedMap_not_continuous_on_Icc`, `exists_isALRMap_of_Icc_subset`.
  - Lemma 3.11: `isAttractingMap_conj_iff`, `hasLocalRepellor_conj_iff`,
    `isALRMap_conj_iff`.

## Formalization Notes

1. **Lemma 3.7 and Example 3.9**: require non-degeneracy
   `a < b` (singletons `Set.Icc a a` admit no ALR-map and degenerate `b - a = 0`).
2. **Lemma 3.10**: infinite families without closedness / local finiteness can
   yield discontinuous glued maps (`exists_gluedMap_not_continuous_on_Icc` on `[0, 3]`).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped OnePoint Topology

namespace Papers.arxiv_2206_03244

/-! ### Section 3: Local repellors, attracting maps, and ALR-maps -/

section CoreDefinitions

variable {X : Type*} [TopologicalSpace X]

/-- In a Hausdorff space, the fixed-point set of a continuous self-map is closed. -/
theorem isClosed_fixedPoints_of_continuous [T2Space X] {φ : X → X} (hφ : Continuous φ) :
    IsClosed (fixedPoints φ) :=
  isClosed_fixedPoints hφ

/-- A sequence `(x n)` is a witnessing sequence for a local repellor `a` of `φ` when
`a ∈ fixedPoints φ`, `x n → a`, `x 0 ∉ fixedPoints φ`, and `φ (x (n + 1)) = x n` for all `n`. -/
def IsWitnessingSeq (φ : X → X) (a : X) (x : ℕ → X) : Prop :=
  a ∈ fixedPoints φ ∧ Tendsto x atTop (𝓝 a) ∧ x 0 ∉ fixedPoints φ ∧ ∀ n : ℕ, φ (x (n + 1)) = x n

lemma isWitnessingSeq_def (φ : X → X) (a : X) (x : ℕ → X) :
    IsWitnessingSeq φ a x ↔
      a ∈ fixedPoints φ ∧ Tendsto x atTop (𝓝 a) ∧ x 0 ∉ fixedPoints φ ∧
        ∀ n : ℕ, φ (x (n + 1)) = x n :=
  Iff.rfl

@[simp, grind =]
lemma isWitnessingSeq_iff {φ : X → X} {a : X} {x : ℕ → X} :
    IsWitnessingSeq φ a x ↔
      a ∈ fixedPoints φ ∧ Tendsto x atTop (𝓝 a) ∧ x 0 ∉ fixedPoints φ ∧
        ∀ n : ℕ, φ (x (n + 1)) = x n :=
  Iff.rfl

namespace IsWitnessingSeq

/-- Every backward step along a witnessing sequence lands back at `x 0` after `n` iterates. -/
theorem iterate_apply_eq_zero {φ : X → X} {a : X} {x : ℕ → X}
    (hx : IsWitnessingSeq φ a x) (n : ℕ) : φ^[n] (x n) = x 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, hx.2.2.2 n, ih]

/-- No point in a witnessing sequence is a fixed point of `φ`. -/
theorem notMem_fixedPoints {φ : X → X} {a : X} {x : ℕ → X}
    (hx : IsWitnessingSeq φ a x) (n : ℕ) : x n ∉ fixedPoints φ := by
  intro hfix
  have h0 : x 0 = x n := by
    rw [← hx.iterate_apply_eq_zero n]
    exact (IsFixedPt.iterate hfix n).eq
  exact hx.2.2.1 (h0 ▸ hfix)

/-- Every point of a witnessing sequence differs from the local repellor `a`. -/
theorem ne_repellor {φ : X → X} {a : X} {x : ℕ → X}
    (hx : IsWitnessingSeq φ a x) (n : ℕ) : x n ≠ a := fun h ↦
  hx.notMem_fixedPoints n (h ▸ hx.1)

end IsWitnessingSeq

/-- A point `a` is a local repellor of `φ` if there exists a witnessing sequence converging to `a`.
-/
def IsLocalRepellor (φ : X → X) (a : X) : Prop :=
  ∃ x : ℕ → X, IsWitnessingSeq φ a x

lemma isLocalRepellor_def (φ : X → X) (a : X) :
    IsLocalRepellor φ a ↔ ∃ x : ℕ → X, IsWitnessingSeq φ a x :=
  Iff.rfl

@[simp, grind =]
lemma isLocalRepellor_iff {φ : X → X} {a : X} :
    IsLocalRepellor φ a ↔ ∃ x : ℕ → X, IsWitnessingSeq φ a x :=
  Iff.rfl

theorem IsLocalRepellor.isFixedPt {φ : X → X} {a : X} (ha : IsLocalRepellor φ a) :
    IsFixedPt φ a := by
  obtain ⟨_, hx⟩ := ha
  exact hx.1

/-- `φ` has a local repellor if some `a : X` satisfies `IsLocalRepellor φ a`. -/
def HasLocalRepellor (φ : X → X) : Prop :=
  ∃ a : X, IsLocalRepellor φ a

lemma hasLocalRepellor_def (φ : X → X) :
    HasLocalRepellor φ ↔ ∃ a : X, IsLocalRepellor φ a :=
  Iff.rfl

@[simp, grind =]
lemma hasLocalRepellor_iff {φ : X → X} :
    HasLocalRepellor φ ↔ ∃ a : X, IsLocalRepellor φ a :=
  Iff.rfl

/-- A map `φ : X → X` is an attracting map if it is continuous and for every `x : X`, the forward
orbit `n ↦ φ^[n] x` converges to some fixed point of `φ`. -/
def IsAttractingMap (φ : X → X) : Prop :=
  Continuous φ ∧ ∀ x : X, ∃ g ∈ fixedPoints φ, Tendsto (fun n ↦ φ^[n] x) atTop (𝓝 g)

lemma isAttractingMap_def (φ : X → X) :
    IsAttractingMap φ ↔
      Continuous φ ∧ ∀ x : X, ∃ g ∈ fixedPoints φ, Tendsto (fun n ↦ φ^[n] x) atTop (𝓝 g) :=
  Iff.rfl

@[simp, grind =]
lemma isAttractingMap_iff {φ : X → X} :
    IsAttractingMap φ ↔
      Continuous φ ∧ ∀ x : X, ∃ g ∈ fixedPoints φ, Tendsto (fun n ↦ φ^[n] x) atTop (𝓝 g) :=
  Iff.rfl

theorem IsAttractingMap.continuous {φ : X → X} (hφ : IsAttractingMap φ) : Continuous φ :=
  hφ.1

/-- In a Hausdorff space, a continuous self-map is an attracting map if and only if every point's
forward orbit converges to some point in `X` (which is automatically a fixed point). -/
theorem isAttractingMap_iff_of_t2Space [T2Space X] {φ : X → X} :
    IsAttractingMap φ ↔
      Continuous φ ∧ ∀ x : X, ∃ g : X, Tendsto (fun n ↦ φ^[n] x) atTop (𝓝 g) := by
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun x ↦ let ⟨g, _, hg⟩ := h x; ⟨g, hg⟩⟩, fun ⟨hc, h⟩ ↦ ⟨hc, ?_⟩⟩
  intro x
  obtain ⟨g, hg⟩ := h x
  exact ⟨g, isFixedPt_of_tendsto_iterate hg hc.continuousAt, hg⟩

/-- The identity map on any topological space is an attracting map. -/
theorem isAttractingMap_id : IsAttractingMap (id : X → X) := by
  refine ⟨continuous_id, fun x ↦ ⟨x, rfl, ?_⟩⟩
  simpa only [iterate_id, id_eq] using tendsto_const_nhds

/-- An ALR-map is an attracting map that has at least one local repellor. -/
def IsALRMap (φ : X → X) : Prop :=
  IsAttractingMap φ ∧ HasLocalRepellor φ

lemma isALRMap_def (φ : X → X) :
    IsALRMap φ ↔ IsAttractingMap φ ∧ HasLocalRepellor φ :=
  Iff.rfl

@[simp, grind =]
lemma isALRMap_iff {φ : X → X} :
    IsALRMap φ ↔ IsAttractingMap φ ∧ HasLocalRepellor φ :=
  Iff.rfl

theorem IsALRMap.isAttractingMap {φ : X → X} (hφ : IsALRMap φ) : IsAttractingMap φ :=
  hφ.1

theorem IsALRMap.continuous {φ : X → X} (hφ : IsALRMap φ) : Continuous φ :=
  hφ.1.continuous

theorem IsALRMap.hasLocalRepellor {φ : X → X} (hφ : IsALRMap φ) : HasLocalRepellor φ :=
  hφ.2

theorem isAttractingMap_continuousMap_iff (φ : C(X, X)) :
    IsAttractingMap (φ : X → X) ↔
      ∀ x : X, ∃ g ∈ fixedPoints φ, Tendsto (fun n ↦ (⇑φ)^[n] x) atTop (𝓝 g) := by
  simp [IsAttractingMap, φ.continuous]

theorem isALRMap_continuousMap_iff (φ : C(X, X)) :
    IsALRMap (φ : X → X) ↔
      (∀ x : X, ∃ g ∈ fixedPoints φ, Tendsto (fun n ↦ (⇑φ)^[n] x) atTop (𝓝 g)) ∧
        HasLocalRepellor (φ : X → X) := by
  rw [isALRMap_def, isAttractingMap_continuousMap_iff]

end CoreDefinitions

/-! ### Kwietniak's map on `OnePoint ℝ` as an ALR-map -/

section KwietniakRealALR

/-- Kwietniak's continuous translation map on `OnePoint ℝ`, sending `x ∈ ℝ` to `x + 1` and `∞` to
`∞`. -/
def kwietniakRealMap : C(OnePoint ℝ, OnePoint ℝ) :=
  ((Homeomorph.addRight (1 : ℝ)).onePointCongr : C(OnePoint ℝ, OnePoint ℝ))

@[simp, grind =]
lemma kwietniakRealMap_infty : kwietniakRealMap (∞ : OnePoint ℝ) = ∞ :=
  rfl

@[simp, grind =]
lemma kwietniakRealMap_coe (x : ℝ) :
    kwietniakRealMap (x : OnePoint ℝ) = ((x + 1 : ℝ) : OnePoint ℝ) :=
  rfl

@[simp]
lemma kwietniakRealMap_iterate_infty (n : ℕ) :
    (⇑kwietniakRealMap)^[n] (∞ : OnePoint ℝ) = ∞ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, kwietniakRealMap_infty]

@[simp]
lemma kwietniakRealMap_iterate_coe (x : ℝ) (n : ℕ) :
    (⇑kwietniakRealMap)^[n] (x : OnePoint ℝ) = ((x + n : ℝ) : OnePoint ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, kwietniakRealMap_coe]
    congr 1; push_cast; ring

private lemma tendsto_coe_add_nat_atTop_infty (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((c + n : ℝ) : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro s ⟨_, hs_compact⟩
  obtain ⟨M, hM⟩ := hs_compact.isBounded.bddAbove
  refine eventually_atTop.mpr ⟨⌈M - c⌉₊ + 1, fun n hn ↦ Or.inl ⟨c + n, fun hmem ↦ ?_, rfl⟩⟩
  have hle : c + (n : ℝ) ≤ M := hM hmem
  have hgt : M - c < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (M - c)) (by exact_mod_cast hn)
  linarith

private lemma tendsto_coe_neg_nat_atTop_infty :
    Tendsto (fun n : ℕ ↦ ((- (n : ℝ) : ℝ) : OnePoint ℝ)) atTop (𝓝 (∞ : OnePoint ℝ)) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro s ⟨_, hs_compact⟩
  obtain ⟨m, hm⟩ := hs_compact.isBounded.bddBelow
  refine eventually_atTop.mpr ⟨⌈-m⌉₊ + 1, fun n hn ↦ Or.inl ⟨-(n : ℝ), fun hmem ↦ ?_, rfl⟩⟩
  have hle : m ≤ -(n : ℝ) := hm hmem
  have hgt : -m < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (-m)) (by exact_mod_cast hn)
  linarith

/-- The fixed-point set of `kwietniakRealMap` is `{∞}`. -/
theorem fixedPoints_kwietniakRealMap :
    fixedPoints (⇑kwietniakRealMap) = {(∞ : OnePoint ℝ)} := by
  ext z
  induction z using OnePoint.rec with
  | infty =>
    simp only [mem_fixedPoints_iff, mem_singleton_iff, iff_true]
    exact kwietniakRealMap_infty
  | coe x =>
    simp only [mem_fixedPoints_iff, kwietniakRealMap_coe, OnePoint.coe_eq_coe,
      mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
    intro h; linarith

/-- Kwietniak's map on `OnePoint ℝ` is an `IsALRMap`, with local repellor `∞` witnessed by
`n ↦ ((-n : ℝ) : OnePoint ℝ)`. -/
theorem isALRMap_kwietniakRealMap : IsALRMap (⇑kwietniakRealMap) := by
  refine ⟨⟨kwietniakRealMap.continuous, fun z ↦ ⟨∞, ?_, ?_⟩⟩,
    ⟨∞, fun n ↦ ((-n : ℝ) : OnePoint ℝ), ⟨?_, tendsto_coe_neg_nat_atTop_infty, ?_, ?_⟩⟩⟩
  · exact kwietniakRealMap_infty
  · induction z using OnePoint.rec with
    | infty =>
      simp_rw [kwietniakRealMap_iterate_infty]
      exact tendsto_const_nhds
    | coe x =>
      simp_rw [kwietniakRealMap_iterate_coe]
      exact tendsto_coe_add_nat_atTop_infty x
  · exact kwietniakRealMap_infty
  · intro h
    have h0 : (0 : ℝ) + 1 = 0 := by
      simp [IsFixedPt] at h
    linarith
  · intro n
    rw [kwietniakRealMap_coe]
    congr 1; push_cast; ring

end KwietniakRealALR

/-! ### Subsection 3.1: Interval Lemma, Examples, Gluing, and Homeomorphism Conjugacy -/

section IntervalALR

/-- No self-map of a `Subsingleton` topological space can be an ALR-map, since every point is a
fixed point and hence no witnessing sequence can begin outside `fixedPoints`. -/
theorem not_isALRMap_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X]
    (φ : X → X) : ¬ IsALRMap φ := by
  rintro ⟨_, a, x, hx⟩
  exact hx.2.2.1 (Subsingleton.elim (φ (x 0)) (x 0))

/-- Any closed interval `[a, a]` admits no ALR-map. -/
theorem not_exists_isALRMap_Icc_self (a : ℝ) :
    ¬ ∃ φ : Icc a a → Icc a a, IsALRMap φ := by
  rintro ⟨φ, hφ⟩
  exact not_isALRMap_subsingleton φ hφ

private lemma strict_dichotomy_of_fixedPoints_endpoints {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hfix : fixedPoints φ = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩}) :
    (∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, (φ ⟨x, hx⟩ : ℝ) < x) ∨
      (∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, x < (φ ⟨x, hx⟩ : ℝ)) := by
  let x₀ : ℝ := (a + b) / 2
  have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hx₀_Icc : x₀ ∈ Icc a b := Ioo_subset_Icc_self hx₀_Ioo
  have hne₀ : (φ ⟨x₀, hx₀_Icc⟩ : ℝ) ≠ x₀ := by
    intro h
    have hmem : (⟨x₀, hx₀_Icc⟩ : Icc a b) ∈ fixedPoints φ := Subtype.ext h
    rw [hfix] at hmem
    rcases hmem with hmem | hmem
    · linarith [hx₀_Ioo.1, congrArg Subtype.val hmem]
    · linarith [hx₀_Ioo.2, congrArg Subtype.val hmem]
  let g : ℝ → ℝ := fun t ↦
    (φ ⟨max a (min b t), ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩ : ℝ) - t
  have hg_cont : Continuous g :=
    (continuous_subtype_val.comp (hφ.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))).sub continuous_id
  have hg_eq : ∀ {t : ℝ} (ht : t ∈ Icc a b), g t = (φ ⟨t, ht⟩ : ℝ) - t := by
    intro t ht
    dsimp only [g]
    have heq : (⟨max a (min b t), ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩ : Icc a b) =
        ⟨t, ht⟩ := by
      apply Subtype.ext; dsimp
      rw [min_eq_right ht.2, max_eq_right ht.1]
    rw [heq]
  have hzero_Ioo : ∀ x ∈ Ioo a b, g x ≠ 0 := by
    intro x hx h
    have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    rw [hg_eq hx_Icc] at h
    have hmem : (⟨x, hx_Icc⟩ : Icc a b) ∈ fixedPoints φ := Subtype.ext (sub_eq_zero.mp h)
    rw [hfix] at hmem
    rcases hmem with hmem | hmem <;> [linarith [hx.1, congrArg Subtype.val hmem];
      linarith [hx.2, congrArg Subtype.val hmem]]
  rcases hne₀.lt_or_gt with hlt₀ | hgt₀
  · left
    intro x hx hx_Icc
    by_contra hnot
    push Not at hnot
    have hex : ∃ c ∈ Icc (min x x₀) (max x x₀), g c = 0 := by
      rcases le_total x x₀ with hxx₀ | hx₀x
      · refine intermediate_value_Icc' min_le_max hg_cont.continuousOn ?_
        rw [min_eq_left hxx₀, max_eq_right hxx₀, hg_eq hx₀_Icc, hg_eq hx_Icc]
        exact ⟨by linarith, by linarith⟩
      · refine intermediate_value_Icc min_le_max hg_cont.continuousOn ?_
        rw [min_eq_right hx₀x, max_eq_left hx₀x, hg_eq hx₀_Icc, hg_eq hx_Icc]
        exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc_mem, hc0⟩ := hex
    have hc_Ioo : c ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (lt_min hx.1 hx₀_Ioo.1) hc_mem.1,
        lt_of_le_of_lt hc_mem.2 (max_lt hx.2 hx₀_Ioo.2)⟩
    exact hzero_Ioo c hc_Ioo hc0
  · right
    intro x hx hx_Icc
    by_contra hnot
    push Not at hnot
    have hex : ∃ c ∈ Icc (min x x₀) (max x x₀), g c = 0 := by
      rcases le_total x x₀ with hxx₀ | hx₀x
      · refine intermediate_value_Icc min_le_max hg_cont.continuousOn ?_
        rw [min_eq_left hxx₀, max_eq_right hxx₀, hg_eq hx₀_Icc, hg_eq hx_Icc]
        exact ⟨by linarith, by linarith⟩
      · refine intermediate_value_Icc' min_le_max hg_cont.continuousOn ?_
        rw [min_eq_right hx₀x, max_eq_left hx₀x, hg_eq hx₀_Icc, hg_eq hx_Icc]
        exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc_mem, hc0⟩ := hex
    have hc_Ioo : c ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (lt_min hx.1 hx₀_Ioo.1) hc_mem.1,
        lt_of_le_of_lt hc_mem.2 (max_lt hx.2 hx₀_Ioo.2)⟩
    exact hzero_Ioo c hc_Ioo hc0

private lemma isAttractingMap_of_antitone_orbit_Icc {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hlt : ∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, (φ ⟨x, hx⟩ : ℝ) < x)
    (ha_fix : φ ⟨a, left_mem_Icc.mpr hab.le⟩ = ⟨a, left_mem_Icc.mpr hab.le⟩)
    (hb_fix : φ ⟨b, right_mem_Icc.mpr hab.le⟩ = ⟨b, right_mem_Icc.mpr hab.le⟩) :
    IsAttractingMap φ := by
  rw [isAttractingMap_iff_of_t2Space]
  refine ⟨hφ, fun z ↦ ?_⟩
  have hmono : ∀ n : ℕ, (φ^[n + 1] z : ℝ) ≤ (φ^[n] z : ℝ) := by
    intro n
    set w := φ^[n] z
    rw [iterate_succ_apply']
    rcases eq_or_lt_of_le w.2.1 with hwa | hwa
    · have hw_eq : w = ⟨a, left_mem_Icc.mpr hab.le⟩ := Subtype.ext hwa.symm
      rw [show φ (φ^[n] z) = φ w from rfl, hw_eq, ha_fix]
    · rcases eq_or_lt_of_le w.2.2 with hwb | hwb
      · have hw_eq : w = ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext hwb
        rw [show φ (φ^[n] z) = φ w from rfl, hw_eq, hb_fix]
      · exact (hlt w.1 ⟨hwa, hwb⟩ w.2).le
  have hanti : Antitone (fun n : ℕ ↦ (φ^[n] z : ℝ)) := antitone_nat_of_succ_le hmono
  have hbdd : BddBelow (range fun n : ℕ ↦ (φ^[n] z : ℝ)) :=
    ⟨a, by rintro _ ⟨n, rfl⟩; exact (φ^[n] z).2.1⟩
  have htend : Tendsto (fun n : ℕ ↦ (φ^[n] z : ℝ)) atTop (𝓝 (⨅ n, (φ^[n] z : ℝ))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hmem_Icc : (⨅ n, (φ^[n] z : ℝ)) ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n ↦ (φ^[n] z).2)
  exact ⟨⟨⨅ n, (φ^[n] z : ℝ), hmem_Icc⟩, tendsto_subtype_rng.mpr htend⟩

private lemma isAttractingMap_of_monotone_orbit_Icc {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hgt : ∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, x < (φ ⟨x, hx⟩ : ℝ))
    (ha_fix : φ ⟨a, left_mem_Icc.mpr hab.le⟩ = ⟨a, left_mem_Icc.mpr hab.le⟩)
    (hb_fix : φ ⟨b, right_mem_Icc.mpr hab.le⟩ = ⟨b, right_mem_Icc.mpr hab.le⟩) :
    IsAttractingMap φ := by
  rw [isAttractingMap_iff_of_t2Space]
  refine ⟨hφ, fun z ↦ ?_⟩
  have hmono : ∀ n : ℕ, (φ^[n] z : ℝ) ≤ (φ^[n + 1] z : ℝ) := by
    intro n
    set w := φ^[n] z
    rw [iterate_succ_apply']
    rcases eq_or_lt_of_le w.2.1 with hwa | hwa
    · have hw_eq : w = ⟨a, left_mem_Icc.mpr hab.le⟩ := Subtype.ext hwa.symm
      rw [show φ (φ^[n] z) = φ w from rfl, hw_eq, ha_fix]
    · rcases eq_or_lt_of_le w.2.2 with hwb | hwb
      · have hw_eq : w = ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext hwb
        rw [show φ (φ^[n] z) = φ w from rfl, hw_eq, hb_fix]
      · exact (hgt w.1 ⟨hwa, hwb⟩ w.2).le
  have hmon : Monotone (fun n : ℕ ↦ (φ^[n] z : ℝ)) := monotone_nat_of_le_succ hmono
  have hbdd : BddAbove (range fun n : ℕ ↦ (φ^[n] z : ℝ)) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (φ^[n] z).2.2⟩
  have htend : Tendsto (fun n : ℕ ↦ (φ^[n] z : ℝ)) atTop (𝓝 (⨆ n, (φ^[n] z : ℝ))) :=
    tendsto_atTop_ciSup hmon hbdd
  have hmem_Icc : (⨆ n, (φ^[n] z : ℝ)) ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n ↦ (φ^[n] z).2)
  exact ⟨⟨⨆ n, (φ^[n] z : ℝ), hmem_Icc⟩, tendsto_subtype_rng.mpr htend⟩

private lemma isLocalRepellor_right_of_lt {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hfix : fixedPoints φ = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩})
    (hlt : ∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, (φ ⟨x, hx⟩ : ℝ) < x) :
    IsLocalRepellor φ ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  let b' : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have hb_fix : b' ∈ fixedPoints φ := by rw [hfix]; exact Or.inr rfl
  let x₀ : Icc a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  have hx₀_Ioo : (x₀ : ℝ) ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hstep : ∀ z : Icc a b, (z : ℝ) ∈ Ioo a b →
      ∃ w : Icc a b, (w : ℝ) ∈ Ioo a b ∧ (z : ℝ) < (w : ℝ) ∧ φ w = z := by
    intro z hz
    let g : ℝ → ℝ := fun t ↦ (φ ⟨max a (min b t), ⟨le_max_left _ _,
      max_le hab.le (min_le_left _ _)⟩⟩ : ℝ)
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (hφ.comp
        ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
    have hg_eq : ∀ {t : ℝ} (ht : t ∈ Icc a b), g t = (φ ⟨t, ht⟩ : ℝ) := by
      intro t ht
      dsimp only [g]
      have heq : (⟨max a (min b t), ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩ :
          Icc a b) = ⟨t, ht⟩ := by
        apply Subtype.ext; dsimp
        rw [min_eq_right ht.2, max_eq_right ht.1]
      rw [heq]
    have hmem_range : (z : ℝ) ∈ Icc (g (z : ℝ)) (g b) := by
      rw [hg_eq z.2, hg_eq (right_mem_Icc.mpr hab.le)]
      refine ⟨(hlt z.1 hz z.2).le, ?_⟩
      change (z : ℝ) ≤ (φ b' : ℝ)
      rw [hb_fix.eq]
      exact z.2.2
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc z.2.2 hg_cont.continuousOn hmem_range
    have ht_Icc : t ∈ Icc a b := ⟨le_trans z.2.1 ht_mem.1, ht_mem.2⟩
    let w : Icc a b := ⟨t, ht_Icc⟩
    have hw_eq : (φ w : ℝ) = z := by rw [← hg_eq ht_Icc, ht_eq]
    have hw_ne_b : w ≠ b' := by
      intro hwb
      rw [hwb, hb_fix.eq] at hw_eq
      exact hz.2.ne hw_eq.symm
    have hw_Ioo : (w : ℝ) ∈ Ioo a b :=
      ⟨lt_of_lt_of_le hz.1 ht_mem.1, lt_of_le_of_ne ht_mem.2 (fun h ↦ hw_ne_b (Subtype.ext h))⟩
    have hw_gt : (z : ℝ) < (w : ℝ) := by
      rw [← hw_eq]
      exact hlt w.1 hw_Ioo w.2
    exact ⟨w, hw_Ioo, hw_gt, Subtype.ext hw_eq⟩
  let seq : ℕ → {w : Icc a b // (w : ℝ) ∈ Ioo a b} :=
    Nat.rec ⟨x₀, hx₀_Ioo⟩ fun _ cur ↦
      ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.1⟩
  refine ⟨fun n ↦ (seq n).1, hb_fix, ?_, ?_, ?_⟩
  · have hmono : ∀ n : ℕ, ((seq n).1 : ℝ) ≤ ((seq (n + 1)).1 : ℝ) := fun n ↦
      (hstep (seq n).1 (seq n).2).choose_spec.2.1.le
    have hmon : Monotone (fun n : ℕ ↦ ((seq n).1 : ℝ)) := monotone_nat_of_le_succ hmono
    have hbdd : BddAbove (range fun n : ℕ ↦ ((seq n).1 : ℝ)) :=
      ⟨b, by rintro _ ⟨n, rfl⟩; exact (seq n).1.2.2⟩
    set L : ℝ := ⨆ n : ℕ, ((seq n).1 : ℝ)
    have htend : Tendsto (fun n : ℕ ↦ ((seq n).1 : ℝ)) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hmon hbdd
    have hL_Icc : L ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n ↦ (seq n).1.2)
    have htend_sub : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝 (⟨L, hL_Icc⟩ : Icc a b)) :=
      tendsto_subtype_rng.mpr htend
    have hfix_L : (⟨L, hL_Icc⟩ : Icc a b) ∈ fixedPoints φ := by
      refine tendsto_nhds_unique ?_ htend_sub
      have htend_succ : Tendsto (fun n : ℕ ↦ (seq (n + 1)).1) atTop
          (𝓝 (⟨L, hL_Icc⟩ : Icc a b)) :=
        (tendsto_add_atTop_iff_nat 1).mpr htend_sub
      have hcomp := (hφ.tendsto _).comp htend_succ
      have hstep_eq : (fun n : ℕ ↦ φ (seq (n + 1)).1) = (fun n : ℕ ↦ (seq n).1) :=
        funext fun n ↦ (hstep (seq n).1 (seq n).2).choose_spec.2.2
      exact hcomp.congr' (Eventually.of_forall fun n ↦ congrFun hstep_eq n)
    rw [hfix] at hfix_L
    have hL_ge : (x₀ : ℝ) ≤ L := le_ciSup hbdd 0
    rcases hfix_L with hLa | hLb
    · linarith [hx₀_Ioo.1, congrArg Subtype.val hLa]
    · rw [← hLb]; exact htend_sub
  · intro hx0_fix
    rw [hfix] at hx0_fix
    have hseq0 : ((seq 0).1 : ℝ) = (x₀ : ℝ) := rfl
    rcases hx0_fix with hx0a | hx0b
    · linarith [hx₀_Ioo.1, hseq0, congrArg Subtype.val hx0a]
    · linarith [hx₀_Ioo.2, hseq0, congrArg Subtype.val (mem_singleton_iff.mp hx0b)]
  · intro n; exact (hstep (seq n).1 (seq n).2).choose_spec.2.2

private lemma isLocalRepellor_left_of_gt {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hfix : fixedPoints φ = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩})
    (hgt : ∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, x < (φ ⟨x, hx⟩ : ℝ)) :
    IsLocalRepellor φ ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  let a' : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  have ha_fix : a' ∈ fixedPoints φ := by rw [hfix]; exact Or.inl rfl
  let x₀ : Icc a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  have hx₀_Ioo : (x₀ : ℝ) ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hstep : ∀ z : Icc a b, (z : ℝ) ∈ Ioo a b →
      ∃ w : Icc a b, (w : ℝ) ∈ Ioo a b ∧ (w : ℝ) < (z : ℝ) ∧ φ w = z := by
    intro z hz
    let g : ℝ → ℝ := fun t ↦ (φ ⟨max a (min b t), ⟨le_max_left _ _,
      max_le hab.le (min_le_left _ _)⟩⟩ : ℝ)
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (hφ.comp
        ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
    have hg_eq : ∀ {t : ℝ} (ht : t ∈ Icc a b), g t = (φ ⟨t, ht⟩ : ℝ) := by
      intro t ht
      dsimp only [g]
      have heq : (⟨max a (min b t), ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩ :
          Icc a b) = ⟨t, ht⟩ := by
        apply Subtype.ext; dsimp
        rw [min_eq_right ht.2, max_eq_right ht.1]
      rw [heq]
    have hmem_range : (z : ℝ) ∈ Icc (g a) (g (z : ℝ)) := by
      rw [hg_eq (left_mem_Icc.mpr hab.le), hg_eq z.2]
      refine ⟨?_, (hgt z.1 hz z.2).le⟩
      change (φ a' : ℝ) ≤ (z : ℝ)
      rw [ha_fix.eq]
      exact z.2.1
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc z.2.1 hg_cont.continuousOn hmem_range
    have ht_Icc : t ∈ Icc a b := ⟨ht_mem.1, le_trans ht_mem.2 z.2.2⟩
    let w : Icc a b := ⟨t, ht_Icc⟩
    have hw_eq : (φ w : ℝ) = z := by rw [← hg_eq ht_Icc, ht_eq]
    have hw_ne_a : w ≠ a' := by
      intro hwa
      rw [hwa, ha_fix.eq] at hw_eq
      exact hz.1.ne' hw_eq.symm
    have hw_Ioo : (w : ℝ) ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht_mem.1 (fun h ↦ hw_ne_a (Subtype.ext h.symm)),
        lt_of_le_of_lt ht_mem.2 hz.2⟩
    have hw_lt : (w : ℝ) < (z : ℝ) := by
      rw [← hw_eq]
      exact hgt w.1 hw_Ioo w.2
    exact ⟨w, hw_Ioo, hw_lt, Subtype.ext hw_eq⟩
  let seq : ℕ → {w : Icc a b // (w : ℝ) ∈ Ioo a b} :=
    Nat.rec ⟨x₀, hx₀_Ioo⟩ fun _ cur ↦
      ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.1⟩
  refine ⟨fun n ↦ (seq n).1, ha_fix, ?_, ?_, ?_⟩
  · have hmono : ∀ n : ℕ, ((seq (n + 1)).1 : ℝ) ≤ ((seq n).1 : ℝ) := fun n ↦
      (hstep (seq n).1 (seq n).2).choose_spec.2.1.le
    have hanti : Antitone (fun n : ℕ ↦ ((seq n).1 : ℝ)) := antitone_nat_of_succ_le hmono
    have hbdd : BddBelow (range fun n : ℕ ↦ ((seq n).1 : ℝ)) :=
      ⟨a, by rintro _ ⟨n, rfl⟩; exact (seq n).1.2.1⟩
    set L : ℝ := ⨅ n : ℕ, ((seq n).1 : ℝ)
    have htend : Tendsto (fun n : ℕ ↦ ((seq n).1 : ℝ)) atTop (𝓝 L) :=
      tendsto_atTop_ciInf hanti hbdd
    have hL_Icc : L ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun n ↦ (seq n).1.2)
    have htend_sub : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝 (⟨L, hL_Icc⟩ : Icc a b)) :=
      tendsto_subtype_rng.mpr htend
    have hfix_L : (⟨L, hL_Icc⟩ : Icc a b) ∈ fixedPoints φ := by
      refine tendsto_nhds_unique ?_ htend_sub
      have htend_succ : Tendsto (fun n : ℕ ↦ (seq (n + 1)).1) atTop
          (𝓝 (⟨L, hL_Icc⟩ : Icc a b)) :=
        (tendsto_add_atTop_iff_nat 1).mpr htend_sub
      have hcomp := (hφ.tendsto _).comp htend_succ
      have hstep_eq : (fun n : ℕ ↦ φ (seq (n + 1)).1) = (fun n : ℕ ↦ (seq n).1) :=
        funext fun n ↦ (hstep (seq n).1 (seq n).2).choose_spec.2.2
      exact hcomp.congr' (Eventually.of_forall fun n ↦ congrFun hstep_eq n)
    rw [hfix] at hfix_L
    have hL_le : L ≤ (x₀ : ℝ) := ciInf_le hbdd 0
    rcases hfix_L with hLa | hLb
    · rw [← hLa]; exact htend_sub
    · linarith [hx₀_Ioo.2, congrArg Subtype.val hLb]
  · intro hx0_fix
    rw [hfix] at hx0_fix
    have hseq0 : ((seq 0).1 : ℝ) = (x₀ : ℝ) := rfl
    rcases hx0_fix with hx0a | hx0b
    · linarith [hx₀_Ioo.1, hseq0, congrArg Subtype.val hx0a]
    · linarith [hx₀_Ioo.2, hseq0, congrArg Subtype.val (mem_singleton_iff.mp hx0b)]
  · intro n; exact (hstep (seq n).1 (seq n).2).choose_spec.2.2

/-- On a non-degenerate closed real interval `Set.Icc a b` (`a < b`), every continuous self-map
whose fixed-point set consists solely of the two endpoints `a` and `b` is an ALR-map. -/
theorem isALRMap_of_fixedPoints_endpoints {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hfix : fixedPoints φ = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩}) :
    IsALRMap φ := by
  let a' : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let b' : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have ha_fix : φ a' = a' := by
    have : a' ∈ fixedPoints φ := by rw [hfix]; exact Or.inl rfl
    exact this.eq
  have hb_fix : φ b' = b' := by
    have : b' ∈ fixedPoints φ := by rw [hfix]; exact Or.inr rfl
    exact this.eq
  rcases strict_dichotomy_of_fixedPoints_endpoints hab hφ hfix with hlt | hgt
  · exact ⟨isAttractingMap_of_antitone_orbit_Icc hab hφ hlt ha_fix hb_fix,
      ⟨b', isLocalRepellor_right_of_lt hab hφ hfix hlt⟩⟩
  · exact ⟨isAttractingMap_of_monotone_orbit_Icc hab hφ hgt ha_fix hb_fix,
      ⟨a', isLocalRepellor_left_of_gt hab hφ hfix hgt⟩⟩

/-- When a continuous map `φ : Icc a b → Icc a b` (`a < b`) has fixed-point set `{a, b}` and
satisfies `φ x < x` on `(a, b)`, its right endpoint `b` is a local repellor. -/
theorem isLocalRepellor_right_of_fixedPoints_endpoints {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hfix : fixedPoints φ = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩})
    (hlt : ∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, (φ ⟨x, hx⟩ : ℝ) < x) :
    IsLocalRepellor φ ⟨b, right_mem_Icc.mpr hab.le⟩ :=
  isLocalRepellor_right_of_lt hab hφ hfix hlt

/-- When a continuous map `φ : Icc a b → Icc a b` (`a < b`) has fixed-point set `{a, b}` and
satisfies `x < φ x` on `(a, b)`, its left endpoint `a` is a local repellor. -/
theorem isLocalRepellor_left_of_fixedPoints_endpoints {a b : ℝ} (hab : a < b)
    {φ : Icc a b → Icc a b} (hφ : Continuous φ)
    (hfix : fixedPoints φ = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩})
    (hgt : ∀ x ∈ Ioo a b, ∀ hx : x ∈ Icc a b, x < (φ ⟨x, hx⟩ : ℝ)) :
    IsLocalRepellor φ ⟨a, left_mem_Icc.mpr hab.le⟩ :=
  isLocalRepellor_left_of_gt hab hφ hfix hgt

/-- The quadratic self-map `x ↦ (x - a)^2 / (b - a) + a` on `Set.Icc a b` (`a < b`). -/
noncomputable def intervalQuadALR (a b : ℝ) (hab : a < b) : C(Icc a b, Icc a b) where
  toFun z := ⟨(z.1 - a) ^ 2 / (b - a) + a, by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hza : 0 ≤ z.1 - a := sub_nonneg.mpr z.2.1
    have hzb : z.1 - a ≤ b - a := sub_le_sub_right z.2.2 a
    have hsq_le : (z.1 - a) ^ 2 ≤ (b - a) ^ 2 := by nlinarith
    have hdiv_le : (z.1 - a) ^ 2 / (b - a) ≤ b - a := by
      rw [div_le_iff₀ hba]
      linarith [sq (b - a)]
    exact ⟨le_add_of_nonneg_of_le (div_nonneg (sq_nonneg _) hba.le) le_rfl, by linarith⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

@[simp, grind =]
lemma intervalQuadALR_apply_coe (a b : ℝ) (hab : a < b) (z : Icc a b) :
    (intervalQuadALR a b hab z : ℝ) = (z.1 - a) ^ 2 / (b - a) + a :=
  rfl

/-- The fixed-point set of `intervalQuadALR a b hab` is `{a, b}`. -/
theorem fixedPoints_intervalQuadALR (a b : ℝ) (hab : a < b) :
    fixedPoints (⇑(intervalQuadALR a b hab)) =
      {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩} := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  ext z
  simp only [mem_fixedPoints_iff, Subtype.ext_iff, intervalQuadALR_apply_coe,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hz
    have hmul : (z.1 - a) ^ 2 = (z.1 - a) * (b - a) := (div_eq_iff hba).mp (by linarith)
    have hfac : (z.1 - a) * (z.1 - b) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
  · rintro (h | h) <;> rw [h]
    · simp
    · rw [sq, mul_div_cancel_right₀ _ hba]; ring

/-- `intervalQuadALR a b hab` is an ALR-map with local repellor `b`. -/
theorem isALRMap_intervalQuadALR (a b : ℝ) (hab : a < b) :
    IsALRMap (⇑(intervalQuadALR a b hab)) :=
  isALRMap_of_fixedPoints_endpoints hab (intervalQuadALR a b hab).continuous
    (fixedPoints_intervalQuadALR a b hab)

theorem isLocalRepellor_right_intervalQuadALR (a b : ℝ) (hab : a < b) :
    IsLocalRepellor (⇑(intervalQuadALR a b hab)) ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  refine isLocalRepellor_right_of_fixedPoints_endpoints hab (intervalQuadALR a b hab).continuous
    (fixedPoints_intervalQuadALR a b hab) fun x hx _ ↦ ?_
  rw [intervalQuadALR_apply_coe]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 < x - a := sub_pos.mpr hx.1
  have h2 : x - a < b - a := sub_lt_sub_right hx.2 a
  have hsq : (x - a) ^ 2 < (x - a) * (b - a) := by nlinarith
  have hdiv : (x - a) ^ 2 / (b - a) < x - a := (div_lt_iff₀ hba).mpr hsq
  linarith

/-- The square-root self-map `x ↦ √((x - a)(b - a)) + a` on `Set.Icc a b` (`a < b`). -/
noncomputable def intervalSqrtALR (a b : ℝ) (hab : a < b) : C(Icc a b, Icc a b) where
  toFun z := ⟨Real.sqrt ((z.1 - a) * (b - a)) + a, by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have hza : 0 ≤ z.1 - a := sub_nonneg.mpr z.2.1
    have hzb : z.1 - a ≤ b - a := sub_le_sub_right z.2.2 a
    have hprod_le : (z.1 - a) * (b - a) ≤ (b - a) ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt ((z.1 - a) * (b - a)) ≤ b - a :=
      (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq hba)
    exact ⟨le_add_of_nonneg_of_le (Real.sqrt_nonneg _) le_rfl, by linarith⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

@[simp, grind =]
lemma intervalSqrtALR_apply_coe (a b : ℝ) (hab : a < b) (z : Icc a b) :
    (intervalSqrtALR a b hab z : ℝ) = Real.sqrt ((z.1 - a) * (b - a)) + a :=
  rfl

/-- The fixed-point set of `intervalSqrtALR a b hab` is `{a, b}`. -/
theorem fixedPoints_intervalSqrtALR (a b : ℝ) (hab : a < b) :
    fixedPoints (⇑(intervalSqrtALR a b hab)) =
      {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩} := by
  ext z
  simp only [mem_fixedPoints_iff, Subtype.ext_iff, intervalSqrtALR_apply_coe,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hz
    have hsq : Real.sqrt ((z.1 - a) * (b - a)) = z.1 - a := by linarith
    have hsq' : (z.1 - a) * (b - a) = (z.1 - a) ^ 2 := by
      have hnn : 0 ≤ (z.1 - a) * (b - a) :=
        mul_nonneg (sub_nonneg.mpr z.2.1) (sub_nonneg.mpr hab.le)
      calc
        (z.1 - a) * (b - a) = (Real.sqrt ((z.1 - a) * (b - a))) ^ 2 :=
          (Real.sq_sqrt hnn).symm
        _ = (z.1 - a) ^ 2 := by rw [hsq]
    have hfac : (z.1 - a) * (z.1 - b) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
  · rintro (h | h) <;> rw [h]
    · simp
    · rw [← sq, Real.sqrt_sq (sub_nonneg.mpr hab.le)]; ring

/-- `intervalSqrtALR a b hab` is an ALR-map with local repellor `a`. -/
theorem isALRMap_intervalSqrtALR (a b : ℝ) (hab : a < b) :
    IsALRMap (⇑(intervalSqrtALR a b hab)) :=
  isALRMap_of_fixedPoints_endpoints hab (intervalSqrtALR a b hab).continuous
    (fixedPoints_intervalSqrtALR a b hab)

theorem isLocalRepellor_left_intervalSqrtALR (a b : ℝ) (hab : a < b) :
    IsLocalRepellor (⇑(intervalSqrtALR a b hab)) ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  refine isLocalRepellor_left_of_fixedPoints_endpoints hab (intervalSqrtALR a b hab).continuous
    (fixedPoints_intervalSqrtALR a b hab) fun x hx _ ↦ ?_
  rw [intervalSqrtALR_apply_coe]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 < x - a := sub_pos.mpr hx.1
  have h2 : x - a < b - a := sub_lt_sub_right hx.2 a
  have hsq : (x - a) ^ 2 < (x - a) * (b - a) := by nlinarith
  have hsqrt : Real.sqrt ((x - a) ^ 2) < Real.sqrt ((x - a) * (b - a)) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [Real.sqrt_sq h1.le] at hsqrt
  linarith

/-- The unit-interval squaring map `x ↦ x^2` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIntervalSqMap : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  intervalQuadALR 0 1 zero_lt_one

@[simp, grind =]
lemma unitIntervalSqMap_apply_coe (z : Icc (0 : ℝ) 1) :
    (unitIntervalSqMap z : ℝ) = z.1 ^ 2 := by
  simp [unitIntervalSqMap]

/-- `x ↦ x^2` is an ALR-map on `Set.Icc (0 : ℝ) 1`. -/
theorem isALRMap_unitIntervalSqMap : IsALRMap (⇑unitIntervalSqMap) :=
  isALRMap_intervalQuadALR 0 1 zero_lt_one

/-- The unit-interval square-root map `x ↦ √x` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIntervalSqrtMap : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  intervalSqrtALR 0 1 zero_lt_one

@[simp, grind =]
lemma unitIntervalSqrtMap_apply_coe (z : Icc (0 : ℝ) 1) :
    (unitIntervalSqrtMap z : ℝ) = Real.sqrt z.1 := by
  simp [unitIntervalSqrtMap]

/-- `x ↦ √x` is an ALR-map on `Set.Icc (0 : ℝ) 1`. -/
theorem isALRMap_unitIntervalSqrtMap : IsALRMap (⇑unitIntervalSqrtMap) :=
  isALRMap_intervalSqrtALR 0 1 zero_lt_one

end IntervalALR

/-! ### Lemma 3.10 (Gluing) and Counterexample on Infinite Families -/

section GluingALR

section GluingGeneral

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
  (X_fam : ι → Set X) (φ_fam : ∀ i : ι, X_fam i → X_fam i)

/-- The glued map `⋃ i, φ_i` on the subtype `⋃ i, X_fam i`, agreeing with `φ_fam i` on each
piece `X_fam i` whenever pairwise intersections lie inside the fixed-point sets. -/
noncomputable def gluedMap (x : ⋃ i, X_fam i) : ⋃ i, X_fam i :=
  let i := (mem_iUnion.mp x.2).choose
  let hi : x.1 ∈ X_fam i := (mem_iUnion.mp x.2).choose_spec
  ⟨(φ_fam i ⟨x.1, hi⟩ : X), mem_iUnion.mpr ⟨i, (φ_fam i ⟨x.1, hi⟩).2⟩⟩

omit [TopologicalSpace X] in
/-- On any piece `X_fam i`, `gluedMap` evaluates via `φ_fam i` provided pairwise intersections are
fixed by every participating map. -/
theorem gluedMap_apply_of_mem
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j))
    {i : ι} {x : ⋃ k, X_fam k} (hxi : x.1 ∈ X_fam i) :
    (gluedMap X_fam φ_fam x : X) = (φ_fam i ⟨x.1, hxi⟩ : X) := by
  classical
  let j := (mem_iUnion.mp x.2).choose
  have hxj : x.1 ∈ X_fam j := (mem_iUnion.mp x.2).choose_spec
  change (φ_fam j ⟨x.1, hxj⟩ : X) = (φ_fam i ⟨x.1, hxi⟩ : X)
  rcases eq_or_ne j i with rfl | hji
  · rfl
  · obtain ⟨hfix_j, hfix_i⟩ := hinter j i hji x.1 hxj hxi
    rw [congrArg Subtype.val hfix_j.eq, congrArg Subtype.val hfix_i.eq]

omit [TopologicalSpace X] in
theorem gluedMap_iterate_apply_of_mem
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j))
    {i : ι} (n : ℕ) (z : X_fam i) :
    (gluedMap X_fam φ_fam)^[n] ⟨z.1, mem_iUnion.mpr ⟨i, z.2⟩⟩ =
      ⟨((φ_fam i)^[n] z : X), mem_iUnion.mpr ⟨i, ((φ_fam i)^[n] z).2⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    exact Subtype.ext (gluedMap_apply_of_mem X_fam φ_fam hinter ((φ_fam i)^[n] z).2)

omit [TopologicalSpace X] in
/-- The fixed-point set of `gluedMap` is the union of the images of `fixedPoints (φ_fam i)` in
`⋃ i, X_fam i`. -/
theorem gluedMap_fixedPoints
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j)) :
    fixedPoints (gluedMap X_fam φ_fam) =
      ⋃ i : ι, {z : ⋃ k, X_fam k | ∃ hi : z.1 ∈ X_fam i, ⟨z.1, hi⟩ ∈ fixedPoints (φ_fam i)} := by
  ext z
  simp only [mem_fixedPoints_iff, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.2
    refine ⟨i, hi, Subtype.ext ?_⟩
    have hval := congrArg Subtype.val hz
    rwa [gluedMap_apply_of_mem X_fam φ_fam hinter hi] at hval
  · rintro ⟨i, hi, hfix⟩
    apply Subtype.ext
    rw [gluedMap_apply_of_mem X_fam φ_fam hinter hi]
    exact congrArg Subtype.val hfix

/-- Every local repellor of a constituent map `φ_fam i₀` remains a local repellor of `gluedMap`.
-/
theorem hasLocalRepellor_gluedMap
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j))
    {i₀ : ι} (hrep : HasLocalRepellor (φ_fam i₀)) :
    HasLocalRepellor (gluedMap X_fam φ_fam) := by
  obtain ⟨a, x, ha_fix, hx_tend, hx0_nfix, hx_step⟩ := hrep
  let a' : ⋃ i, X_fam i := ⟨a.1, mem_iUnion.mpr ⟨i₀, a.2⟩⟩
  let x' : ℕ → ⋃ i, X_fam i := fun n ↦ ⟨(x n).1, mem_iUnion.mpr ⟨i₀, (x n).2⟩⟩
  refine ⟨a', x', ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [gluedMap_apply_of_mem X_fam φ_fam hinter a.2]
    exact congrArg Subtype.val ha_fix.eq
  · exact tendsto_subtype_rng.mpr (continuous_subtype_val.tendsto a |>.comp hx_tend)
  · intro hx0_fix
    have hval : (gluedMap X_fam φ_fam (x' 0) : X) = (x' 0 : X) := congrArg Subtype.val hx0_fix.eq
    rw [gluedMap_apply_of_mem X_fam φ_fam hinter (x 0).2] at hval
    exact hx0_nfix (Subtype.ext hval)
  · intro n
    apply Subtype.ext
    rw [gluedMap_apply_of_mem X_fam φ_fam hinter (x (n + 1)).2]
    exact congrArg Subtype.val (hx_step n)

/-- Repaired gluing lemma: when `gluedMap` is continuous (for instance under a finite or locally
finite closed cover), gluing attracting maps with pairwise intersections inside fixed-point sets
yields an `IsALRMap` whenever one constituent has a local repellor. -/
theorem isALRMap_gluedMap
    (hcont : Continuous (gluedMap X_fam φ_fam))
    (hatt : ∀ i : ι, IsAttractingMap (φ_fam i))
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j))
    {i₀ : ι} (hrep : HasLocalRepellor (φ_fam i₀)) :
    IsALRMap (gluedMap X_fam φ_fam) := by
  refine ⟨⟨hcont, fun z ↦ ?_⟩, hasLocalRepellor_gluedMap X_fam φ_fam hinter hrep⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp z.2
  obtain ⟨g, hg_fix, hg_tend⟩ := (hatt i).2 ⟨z.1, hi⟩
  refine ⟨⟨g.1, mem_iUnion.mpr ⟨i, g.2⟩⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [gluedMap_apply_of_mem X_fam φ_fam hinter g.2]
    exact congrArg Subtype.val hg_fix.eq
  · have heq : (fun n ↦ (gluedMap X_fam φ_fam)^[n] z) =
        fun n ↦ ⟨((φ_fam i)^[n] ⟨z.1, hi⟩ : X),
          mem_iUnion.mpr ⟨i, ((φ_fam i)^[n] ⟨z.1, hi⟩).2⟩⟩ :=
      funext fun n ↦ gluedMap_iterate_apply_of_mem X_fam φ_fam hinter n ⟨z.1, hi⟩
    rw [heq]
    exact tendsto_subtype_rng.mpr (continuous_subtype_val.tendsto g |>.comp hg_tend)

/-- Automatic continuity of `gluedMap` when `X_fam` is a locally finite family of sets closed in
`⋃ i, X_fam i`. -/
theorem continuous_gluedMap_of_locallyFinite_isClosed
    (hlf : LocallyFinite (fun i : ι ↦ ((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i))
    (hcl : ∀ i : ι, IsClosed (((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i))
    (hcont : ∀ i : ι, Continuous (φ_fam i))
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j)) :
    Continuous (gluedMap X_fam φ_fam) := by
  classical
  have hcov : (⋃ i : ι, ((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i) = univ := by
    ext z
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp z.2
  refine hlf.continuous hcov hcl fun i ↦ ?_
  have hcong : EqOn (gluedMap X_fam φ_fam)
      (fun z ↦ if hz : z.1 ∈ X_fam i then ⟨(φ_fam i ⟨z.1, hz⟩ : X),
        mem_iUnion.mpr ⟨i, (φ_fam i ⟨z.1, hz⟩).2⟩⟩ else z)
      (((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i) := by
    intro z hz
    simp only [mem_preimage] at hz
    dsimp only
    split_ifs
    exact Subtype.ext (gluedMap_apply_of_mem X_fam φ_fam hinter hz)
  refine ContinuousOn.congr ?_ hcong
  rw [continuousOn_iff_continuous_domRestrict]
  let e : (((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i) ≃ₜ X_fam i :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun y ↦ ⟨⟨y.1, mem_iUnion.mpr ⟨i, y.2⟩⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hfac : (((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i).domRestrict
      (fun z ↦ if hz : z.1 ∈ X_fam i then ⟨(φ_fam i ⟨z.1, hz⟩ : X),
        mem_iUnion.mpr ⟨i, (φ_fam i ⟨z.1, hz⟩).2⟩⟩ else z) =
      fun z ↦ ⟨(φ_fam i (e z) : X), mem_iUnion.mpr ⟨i, (φ_fam i (e z)).2⟩⟩ := by
    ext1 z
    simp only [domRestrict_apply, e]
    split_ifs with hz
    · rfl
    · exact False.elim (hz z.2)
  rw [hfac]
  exact ((continuous_subtype_val.comp (hcont i)).comp e.continuous).subtype_mk _

/-- Gluing attracting maps over a locally finite cover of closed subsets of `⋃ i, X_fam i`
automatically produces an `IsALRMap`. -/
theorem isALRMap_gluedMap_of_locallyFinite_isClosed
    (hlf : LocallyFinite (fun i : ι ↦ ((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i))
    (hcl : ∀ i : ι, IsClosed (((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i))
    (hatt : ∀ i : ι, IsAttractingMap (φ_fam i))
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j))
    {i₀ : ι} (hrep : HasLocalRepellor (φ_fam i₀)) :
    IsALRMap (gluedMap X_fam φ_fam) :=
  isALRMap_gluedMap X_fam φ_fam
    (continuous_gluedMap_of_locallyFinite_isClosed X_fam φ_fam hlf hcl
      (fun i ↦ (hatt i).continuous) hinter)
    hatt hinter hrep

/-- Gluing attracting maps over a finite cover of closed subsets of `⋃ i, X_fam i` automatically
produces an `IsALRMap`. -/
theorem isALRMap_gluedMap_of_finite_isClosed [Finite ι]
    (hcl : ∀ i : ι, IsClosed (((↑) : ⋃ k, X_fam k → X) ⁻¹' X_fam i))
    (hatt : ∀ i : ι, IsAttractingMap (φ_fam i))
    (hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j))
    {i₀ : ι} (hrep : HasLocalRepellor (φ_fam i₀)) :
    IsALRMap (gluedMap X_fam φ_fam) :=
  isALRMap_gluedMap_of_locallyFinite_isClosed X_fam φ_fam (locallyFinite_of_finite _) hcl hatt
    hinter hrep

end GluingGeneral

/-- Counterexample showing that for an infinite index family without a closedness / local
finiteness hypothesis, the glued map `Φ = ⋃ i, φ_i` can fail to be continuous even when every `X_i`
is compact, every `φ_i` is an attracting map, `φ_{i₀}` is an ALR-map, pairwise intersections lie
inside `fixedPoints`, and `⋃ i, X_i = Set.Icc (0 : ℝ) 3`. -/
theorem exists_gluedMap_not_continuous_on_Icc :
    ∃ (ι : Type) (X_fam : ι → Set ℝ) (φ_fam : ∀ i : ι, X_fam i → X_fam i),
      (⋃ i, X_fam i) = Icc (0 : ℝ) 3 ∧
      (∀ i, IsCompact (X_fam i)) ∧
      (∀ i, IsAttractingMap (φ_fam i)) ∧
      (∃ i₀, HasLocalRepellor (φ_fam i₀)) ∧
      (∀ i j, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
        (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
          (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j)) ∧
      ¬ Continuous (gluedMap X_fam φ_fam) := by
  let ι : Type := Option (Option {y : ℝ // y ∈ Ioo (0 : ℝ) 1})
  let X_fam : ι → Set ℝ := fun
    | none => Icc 2 3
    | some none => {0} ∪ Icc 1 2
    | some (some y) => {y.1, 1 + y.1}
  let φ_base : X_fam none → X_fam none := intervalQuadALR 2 3 (by norm_num)
  let φ_pair (y : {y : ℝ // y ∈ Ioo (0 : ℝ) 1}) :
      X_fam (some (some y)) → X_fam (some (some y)) :=
    fun _ ↦ ⟨1 + y.1, Or.inr rfl⟩
  let φ_fam : ∀ i : ι, X_fam i → X_fam i := fun
    | none => φ_base
    | some none => id
    | some (some y) => φ_pair y
  have hcov : (⋃ i, X_fam i) = Icc (0 : ℝ) 3 := by
    ext x
    simp only [mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨i, hi⟩
      rcases i with _ | _ | y
      · exact ⟨by linarith [hi.1], hi.2⟩
      · rcases hi with rfl | ⟨h1, h2⟩ <;> constructor <;> linarith
      · rcases hi with rfl | rfl <;> constructor <;> linarith [y.2.1, y.2.2]
    · rintro ⟨hx0, hx3⟩
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · exact ⟨some none, Or.inl rfl⟩
      · rcases lt_or_ge x 1 with hx1 | hx1
        · exact ⟨some (some ⟨x, hx_pos, hx1⟩), Or.inl rfl⟩
        · rcases le_or_gt x 2 with hx2 | hx2
          · exact ⟨some none, Or.inr ⟨hx1, hx2⟩⟩
          · exact ⟨none, ⟨hx2.le, hx3⟩⟩
  have hcomp : ∀ i, IsCompact (X_fam i) := by
    intro i
    rcases i with _ | _ | y
    · exact isCompact_Icc
    · exact isCompact_singleton.union isCompact_Icc
    · exact isCompact_singleton.union isCompact_singleton
  have hatt : ∀ i, IsAttractingMap (φ_fam i) := by
    intro i
    rcases i with _ | _ | y
    · exact (isALRMap_intervalQuadALR 2 3 (by norm_num)).isAttractingMap
    · exact isAttractingMap_id
    · refine ⟨continuous_const, fun z ↦ ⟨⟨1 + y.1, Or.inr rfl⟩, rfl, ?_⟩⟩
      have hev : ∀ n ≥ 1, (φ_pair y)^[n] z = ⟨1 + y.1, Or.inr rfl⟩ := by
        intro n hn
        cases n with
        | zero => omega
        | succ k => rw [iterate_succ_apply']
      exact tendsto_atTop_of_eventually_const hev
  have hrep : ∃ i₀, HasLocalRepellor (φ_fam i₀) :=
    ⟨none, (isALRMap_intervalQuadALR 2 3 (by norm_num)).hasLocalRepellor⟩
  have hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := by
    have haux : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
        (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) := by
      intro i j hij x hi hj
      rcases i with _ | _ | y <;> rcases j with _ | _ | y'
      · exact False.elim (hij rfl)
      · rcases hj with rfl | ⟨h1, h2⟩
        · linarith [hi.1]
        · have hx2 : x = 2 := le_antisymm h2 hi.1
          apply Subtype.ext
          change (φ_base ⟨x, hi⟩ : ℝ) = x
          simp only [φ_base, intervalQuadALR_apply_coe, hx2]
          norm_num
      · rcases hj with rfl | rfl <;> linarith [hi.1, y'.2.1, y'.2.2]
      · rfl
      · exact False.elim (hij rfl)
      · rfl
      · rcases hi with rfl | rfl <;> linarith [hj.1, y.2.1, y.2.2]
      · rcases hi with h0 | h1
        · exfalso
          have h0' : x = y.1 := h0
          rcases hj with hj0 | ⟨h1, _⟩
          · have hj0' : x = 0 := hj0
            linarith [y.2.1, h0', hj0']
          · linarith [y.2.2, h0', h1]
        · exact Subtype.ext (congrArg (fun t ↦ (t : ℝ)) (id (by
            have h1' : x = 1 + y.1 := h1
            dsimp only [φ_fam, φ_pair]
            exact h1'.symm)))
      · have hne : y ≠ y' := fun h ↦ hij (congrArg (some ∘ some) h)
        rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
        · have h_eq : y.1 = y'.1 := by
            have h1 : x = y.1 := hi0
            have h2 : x = y'.1 := hj0
            linarith
          exact False.elim (hne (Subtype.ext h_eq))
        · have h1 : x = y.1 := hi0
          have h2 : x = 1 + y'.1 := hj1
          exact False.elim (by linarith [y.2.2, y'.2.1, h1, h2])
        · have h1 : x = 1 + y.1 := hi1
          have h2 : x = y'.1 := hj0
          exact False.elim (by linarith [y.2.1, y'.2.2, h1, h2])
        · have h1 : x = 1 + y.1 := hi1
          have h2 : x = 1 + y'.1 := hj1
          exact False.elim (hne (Subtype.ext (by linarith [h1, h2])))
    exact fun i j hij x hi hj ↦ ⟨haux i j hij x hi hj, haux j i hij.symm x hj hi⟩
  refine ⟨ι, X_fam, φ_fam, hcov, hcomp, hatt, hrep, hinter, fun hcont ↦ ?_⟩
  let z0 : ⋃ i, X_fam i := ⟨0, hcov ▸ ⟨le_rfl, by norm_num⟩⟩
  have hval0 : (gluedMap X_fam φ_fam z0 : ℝ) = 0 :=
    gluedMap_apply_of_mem X_fam φ_fam hinter (i := some none) (Or.inl (rfl : (0 : ℝ) ∈ {(0 : ℝ)}))
  let seq : ℕ → ⋃ i, X_fam i := fun n ↦
    ⟨(1 : ℝ) / (n + 2), hcov ▸ ⟨by positivity, by
      have : (1 : ℝ) / (n + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith⟩⟩
  have hseq_tend : Tendsto seq atTop (𝓝 z0) := by
    refine tendsto_subtype_rng.mpr ?_
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp; push_cast; ring_nf
    exact h0.congr' (Eventually.of_forall fun n ↦ rfl)
  have hmap_tend : Tendsto (fun n ↦ (gluedMap X_fam φ_fam (seq n) : ℝ)) atTop (𝓝 0) := by
    have h1 := (continuous_subtype_val.comp hcont).tendsto z0 |>.comp hseq_tend
    change Tendsto (fun n ↦ (gluedMap X_fam φ_fam (seq n) : ℝ)) atTop
      (𝓝 (gluedMap X_fam φ_fam z0 : ℝ)) at h1
    rwa [hval0] at h1
  have hseq_val : ∀ n : ℕ, (gluedMap X_fam φ_fam (seq n) : ℝ) = 1 + (1 : ℝ) / (n + 2) := by
    intro n
    have hy_mem : (1 : ℝ) / (n + 2) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith
    exact gluedMap_apply_of_mem X_fam φ_fam hinter
      (i := some (some ⟨(1 : ℝ) / (n + 2), hy_mem⟩)) (Or.inl rfl)
  have hmap_tend1 : Tendsto (fun n ↦ (gluedMap X_fam φ_fam (seq n) : ℝ)) atTop (𝓝 1) := by
    simp_rw [hseq_val]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp; push_cast; ring_nf
    simpa using tendsto_const_nhds.add h0
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hmap_tend hmap_tend1
  norm_num at h01

/-- Every subset `S ⊆ ℝ` containing a non-degenerate closed interval `[a, b]` (`a < b`) admits an
ALR-map constructed by gluing an ALR-map on `[a, b]` with the identity on `S \ (a, b)`. -/
theorem exists_isALRMap_of_Icc_subset {S : Set ℝ} {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ S) :
    ∃ φ : S → S, IsALRMap φ := by
  let ι : Type := Fin 2
  let X_fam : ι → Set ℝ := ![Icc a b, S \ Ioo a b]
  let φ₀ := intervalQuadALR a b hab
  let φ_fam : ∀ i : ι, X_fam i → X_fam i := fun
    | 0 => φ₀
    | 1 => id
  have hcov : (⋃ i, X_fam i) = S := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact hsub hi
      · exact hi.1
    · intro hxS
      by_cases hx_Icc : x ∈ Icc a b
      · exact ⟨0, hx_Icc⟩
      · exact ⟨1, hxS, fun hx_Ioo ↦ hx_Icc (Ioo_subset_Icc_self hx_Ioo)⟩
  have hcl : ∀ i : ι, IsClosed (((↑) : ⋃ k, X_fam k → ℝ) ⁻¹' X_fam i) := by
    intro i
    fin_cases i
    · exact isClosed_Icc.preimage continuous_subtype_val
    · have : ((↑) : ⋃ k, X_fam k → ℝ) ⁻¹' (S \ Ioo a b) =
          ((↑) : ⋃ k, X_fam k → ℝ) ⁻¹' (Ioo a b)ᶜ := by
        ext z
        have hzS : z.1 ∈ S := hcov ▸ z.2
        simp [hzS]
      change IsClosed (((↑) : ⋃ k, X_fam k → ℝ) ⁻¹' (S \ Ioo a b))
      rw [this]
      exact isOpen_Ioo.isClosed_compl.preimage continuous_subtype_val
  have hatt : ∀ i : ι, IsAttractingMap (φ_fam i) := by
    intro i
    fin_cases i
    · exact (isALRMap_intervalQuadALR a b hab).isAttractingMap
    · exact isAttractingMap_id
  have hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := by
    intro i j hij x hi hj
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · have hxa_or_b : x = a ∨ x = b := by
        rcases eq_or_lt_of_le hi.1 with rfl | hxa
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hi.2 with rfl | hxb
          · exact Or.inr rfl
          · exact False.elim (hj.2 ⟨hxa, hxb⟩)
      refine ⟨?_, rfl⟩
      change (⟨x, hi⟩ : Icc a b) ∈ fixedPoints (⇑φ₀)
      rcases hxa_or_b with hxa | hxb
      · rw [fixedPoints_intervalQuadALR a b hab]; exact Or.inl (Subtype.ext hxa)
      · rw [fixedPoints_intervalQuadALR a b hab]; exact Or.inr (Subtype.ext hxb)
    · have hxa_or_b : x = a ∨ x = b := by
        rcases eq_or_lt_of_le hj.1 with rfl | hxa
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hj.2 with rfl | hxb
          · exact Or.inr rfl
          · exact False.elim (hi.2 ⟨hxa, hxb⟩)
      refine ⟨rfl, ?_⟩
      change (⟨x, hj⟩ : Icc a b) ∈ fixedPoints (⇑φ₀)
      rcases hxa_or_b with hxa | hxb
      · rw [fixedPoints_intervalQuadALR a b hab]; exact Or.inl (Subtype.ext hxa)
      · rw [fixedPoints_intervalQuadALR a b hab]; exact Or.inr (Subtype.ext hxb)
    · exact False.elim (hij rfl)
  have halr := isALRMap_gluedMap_of_finite_isClosed X_fam φ_fam hcl hatt hinter (i₀ := 0)
    (isALRMap_intervalQuadALR a b hab).hasLocalRepellor
  let e : (⋃ i, X_fam i) ≃ₜ S := Homeomorph.setCongr hcov
  refine ⟨e ∘ gluedMap X_fam φ_fam ∘ e.symm, ?_⟩
  have hcont_conj : Continuous (e ∘ gluedMap X_fam φ_fam ∘ e.symm) :=
    e.continuous.comp (halr.continuous.comp e.symm.continuous)
  refine ⟨⟨hcont_conj, fun y ↦ ?_⟩, ?_⟩
  · obtain ⟨g, hg_fix, hg_tend⟩ := halr.isAttractingMap.2 (e.symm y)
    refine ⟨e g, ?_, ?_⟩
    · simp only [mem_fixedPoints_iff, comp_apply, Homeomorph.symm_apply_apply]
      exact congrArg e hg_fix.eq
    · have heq : (fun n ↦ (e ∘ gluedMap X_fam φ_fam ∘ e.symm)^[n] y) =
          fun n ↦ e ((gluedMap X_fam φ_fam)^[n] (e.symm y)) := by
        ext1 n
        induction n with
        | zero => simp
        | succ n ih => simp [iterate_succ_apply', ih]
      rw [heq]
      exact (e.continuous.tendsto g).comp hg_tend
  · obtain ⟨a', x', ha'_fix, hx'_tend, hx'0_nfix, hx'_step⟩ := halr.hasLocalRepellor
    refine ⟨e a', fun n ↦ e (x' n), ?_, ?_, ?_, ?_⟩
    · simp only [mem_fixedPoints_iff, comp_apply, Homeomorph.symm_apply_apply]
      exact congrArg e ha'_fix.eq
    · exact (e.continuous.tendsto a').comp hx'_tend
    · intro hfix
      simp only [mem_fixedPoints_iff, comp_apply, Homeomorph.symm_apply_apply] at hfix
      exact hx'0_nfix (e.injective hfix)
    · intro n
      simp only [comp_apply, Homeomorph.symm_apply_apply]
      exact congrArg e (hx'_step n)

end GluingALR

section HomeomorphismConjugacy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugating a self-map `φ : X → X` by a homeomorphism `h : X ≃ₜ Y` sends `fixedPoints φ` to
`h '' fixedPoints φ`. -/
theorem fixedPoints_conj (h : X ≃ₜ Y) (φ : X → X) :
    fixedPoints (h ∘ φ ∘ h.symm) = h '' fixedPoints φ := by
  ext y
  simp only [mem_fixedPoints_iff, comp_apply, mem_image]
  constructor
  · intro hy
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    exact h.injective (hy.trans (h.apply_symm_apply y).symm)
  · rintro ⟨x, hx, rfl⟩
    rw [h.symm_apply_apply, hx]

private lemma iterate_conj_apply (h : X ≃ₜ Y) (φ : X → X) (n : ℕ) (y : Y) :
    (h ∘ φ ∘ h.symm)^[n] y = h (φ^[n] (h.symm y)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [iterate_succ_apply', comp_apply, ih, h.symm_apply_apply]

/-- Homeomorphic invariance of attracting maps (Lemma 3.11 part 1). -/
theorem isAttractingMap_conj_iff (h : X ≃ₜ Y) {φ : X → X} :
    IsAttractingMap (h ∘ φ ∘ h.symm) ↔ IsAttractingMap φ := by
  constructor
  · rintro ⟨hc, hatt⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · have hcomp : φ = h.symm ∘ (h ∘ φ ∘ h.symm) ∘ h := by ext x; simp
      rw [hcomp]
      exact h.symm.continuous.comp (hc.comp h.continuous)
    · obtain ⟨g, hg_fix, hg_tend⟩ := hatt (h x)
      refine ⟨h.symm g, ?_, ?_⟩
      · simpa [mem_fixedPoints_iff, IsFixedPt, comp_apply] using congrArg h.symm hg_fix.eq
      · have heq : (fun n ↦ φ^[n] x) = fun n ↦ h.symm ((h ∘ φ ∘ h.symm)^[n] (h x)) := by
          ext1 n; rw [iterate_conj_apply, h.symm_apply_apply, h.symm_apply_apply]
        rw [heq]
        exact (h.symm.continuous.tendsto g).comp hg_tend
  · rintro ⟨hc, hatt⟩
    refine ⟨h.continuous.comp (hc.comp h.symm.continuous), fun y ↦ ?_⟩
    obtain ⟨g, hg_fix, hg_tend⟩ := hatt (h.symm y)
    refine ⟨h g, ?_, ?_⟩
    · simp only [mem_fixedPoints_iff, comp_apply, h.symm_apply_apply]
      exact congrArg h hg_fix
    · simp_rw [iterate_conj_apply]
      exact (h.continuous.tendsto g).comp hg_tend

/-- Homeomorphic invariance of local repellors (Lemma 3.11 part 2). -/
theorem hasLocalRepellor_conj_iff (h : X ≃ₜ Y) {φ : X → X} :
    HasLocalRepellor (h ∘ φ ∘ h.symm) ↔ HasLocalRepellor φ := by
  constructor
  · rintro ⟨b, y, hb_fix, hy_tend, hy0_nfix, hy_step⟩
    refine ⟨h.symm b, fun n ↦ h.symm (y n), ?_, ?_, ?_, ?_⟩
    · simpa [mem_fixedPoints_iff, IsFixedPt, comp_apply] using congrArg h.symm hb_fix.eq
    · exact (h.symm.continuous.tendsto b).comp hy_tend
    · intro hfix
      apply hy0_nfix
      simp only [mem_fixedPoints_iff, comp_apply]
      rw [show φ (h.symm (y 0)) = h.symm (y 0) from hfix, h.apply_symm_apply]
    · intro n
      have heq := congrArg h.symm (hy_step n)
      simpa [comp_apply] using heq
  · rintro ⟨a, x, ha_fix, hx_tend, hx0_nfix, hx_step⟩
    refine ⟨h a, fun n ↦ h (x n), ?_, ?_, ?_, ?_⟩
    · simp only [mem_fixedPoints_iff, comp_apply, h.symm_apply_apply]
      exact congrArg h ha_fix
    · exact (h.continuous.tendsto a).comp hx_tend
    · intro hfix
      apply hx0_nfix
      simp only [mem_fixedPoints_iff, comp_apply, h.symm_apply_apply] at hfix
      exact h.injective hfix
    · intro n
      simp only [comp_apply, h.symm_apply_apply]
      exact congrArg h (hx_step n)

/-- Homeomorphic invariance of ALR-maps (Lemma 3.11). -/
theorem isALRMap_conj_iff (h : X ≃ₜ Y) {φ : X → X} :
    IsALRMap (h ∘ φ ∘ h.symm) ↔ IsALRMap φ := by
  rw [isALRMap_def, isALRMap_def, isAttractingMap_conj_iff, hasLocalRepellor_conj_iff]

end HomeomorphismConjugacy

end Papers.arxiv_2206_03244

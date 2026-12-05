module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Measurable Bratteli diagrams and Simmons disintegration

This module formalizes Section 4.1 and the disintegration preliminaries of Section 4.2 of
Sergey Bezuglyi and Palle E. T. Jorgensen, *"IFS measures on generalized Bratteli diagrams"*
(`arXiv:2210.14059`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.14059».MeasurableBratteli`: general (non-stationary) measurable Bratteli
  diagram over level-indexed standard Borel vertex spaces `X n` and Borel edge sets
  `E n ⊆ X n × X (n + 1)` with surjective source and range projections, together with its
  standard Borel path space `MeasurableBratteli.PathSpace`, vertex fibers
  `MeasurableBratteli.fiber`, cylinder sets `MeasurableBratteli.measurableCylinder`, generating
  `π`-system `MeasurableBratteli.cylinders`, and cylinder uniqueness theorems
  `MeasurableBratteli.measure_eq_of_cylinders` and
  `MeasurableBratteli.measure_eq_of_cylinders_of_spanning`.
* `Papers.«arxiv-2210.14059».StationaryMeasurableBratteli`: stationary measurable Bratteli diagram
  over a standard Borel vertex space `X` with Borel edge relation `E ⊆ X × X`, equipped with its
  standard Borel path space `MPathSpace`, vertex fibers `fiber`, inverse-branch domains `domEdge`
  and ranges `rangeEdge`, the edge-cylinder partition properties `pairwise_disjoint_rangeEdge`,
  `iUnion_rangeEdge_eq_univ`, and `domEdge_eq_biUnion_rangeEdge`, contractive inverse branches
  `tau`, left shift `shift`, cylinder `π`-system, and `2^(-N)` ultrametric `pathDist`.
* `Papers.«arxiv-2210.14059».simmonsFiniteKernel`,
  `Papers.«arxiv-2210.14059».simmonsDisintegration_of_isFiniteMeasure`,
  `Papers.«arxiv-2210.14059».simmonsDisintegrationKernel`,
  `Papers.«arxiv-2210.14059».simmonsDisintegration`,
  `Papers.«arxiv-2210.14059».simmonsDisintegration_unique`: Simmons disintegration of finite and
  `σ`-finite Borel measures on standard Borel spaces into `ν`-almost-everywhere uniquely determined
  conditional measure kernels when `μ.map π ≪ ν`.
* `Papers.«arxiv-2210.14059».remark_edge_disintegration` and
  `Papers.«arxiv-2210.14059».pathSpace_xi_disintegration`: edge-measure vertical disintegration on
  `B.X × B.X` and path-space `ξ`-partition disintegration `m = ∫_E m_e dp(e)` for `σ`-finite
  measures `m` and `p` with `m.map B.firstEdge ≪ p`.

## Source correspondence

* Section 4.1 (`\label{def meas BD}`): `MeasurableBratteli` and `StationaryMeasurableBratteli`.
* Section 4.1 (`\label{rem MBD}`, `\label{eq_paths from w}`): `MeasurableBratteli.PathSpace`,
  `MeasurableBratteli.fiber`, `MeasurableBratteli.pairwise_disjoint_fiber`,
  `MeasurableBratteli.iUnion_fiber_eq_univ`, `StationaryMeasurableBratteli.MPathSpace`, and
  `StationaryMeasurableBratteli.fiber`.
* Section 4.1 (`\label{eq xi}` and cylinder observation, lines 1427–1482): `domEdge`, `rangeEdge`,
  `pairwise_disjoint_rangeEdge`, `iUnion_rangeEdge_eq_univ`, `domEdge_eq_biUnion_rangeEdge`, `tau`,
  `shift`, `pathDist`, `pathDist_tau`, `isPiSystem_cylinders`, `generateFrom_cylinders_eq`,
  `measure_eq_of_cylinders`, and `measure_eq_of_cylinders_of_spanning`.
* Section 4.2 (`\label{def cond meas}`, `\label{thm Simmons}`): `simmonsDisintegrationKernel`,
  `simmonsDisintegration`, and `simmonsDisintegration_unique` for `σ`-finite standard Borel
  measure spaces.
* Section 4.2 (`\label{rem meas p}`, `\label{eq:dis}`): `remark_edge_disintegration` and
  `pathSpace_xi_disintegration`.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Preorder
open scoped ENNReal

public section

namespace Papers.arxiv_2210_14059

private def prependFun {α : Type*} (w : α) (f : ℕ → α) : ℕ → α
  | 0 => w
  | n + 1 => f n

private lemma measurable_prependFun {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × (ℕ → α) => prependFun p.1 p.2) :=
  Measurable.of_eval fun n => by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

/-! ### Section 1: Non-stationary measurable Bratteli diagrams and path spaces -/

/-- A general (level-indexed) measurable Bratteli diagram over standard Borel vertex spaces `X n`
with Borel edge sets `E n ⊆ X n × X (n + 1)` whose source and range projections are surjective. -/
structure MeasurableBratteli where
  /-- Vertex space at level `n`. -/
  X : ℕ → Type*
  /-- Measurable space structure on `X n`. -/
  instMeasurable : ∀ n, MeasurableSpace (X n)
  /-- Standard Borel property on `X n`. -/
  instStandardBorel : ∀ n, StandardBorelSpace (X n)
  /-- Nonemptiness of each vertex level `X n`. -/
  instNonempty : ∀ n, Nonempty (X n)
  /-- Borel edge relation `E n ⊆ X n × X (n + 1)` at level `n`. -/
  E : ∀ n, Set (X n × X (n + 1))
  /-- Measurability of each edge set `E n`. -/
  measurableSet_E : ∀ n, MeasurableSet (E n)
  /-- Every vertex at level `n` has at least one outgoing edge. -/
  surjective_s : ∀ n (x : X n), ∃ y, (x, y) ∈ E n
  /-- Every vertex at level `n + 1` has at least one incoming edge. -/
  surjective_r : ∀ n (y : X (n + 1)), ∃ x, (x, y) ∈ E n

instance (B : MeasurableBratteli) (n : ℕ) : MeasurableSpace (B.X n) := B.instMeasurable n
instance (B : MeasurableBratteli) (n : ℕ) : StandardBorelSpace (B.X n) := B.instStandardBorel n
instance (B : MeasurableBratteli) (n : ℕ) : Nonempty (B.X n) := B.instNonempty n

namespace MeasurableBratteli

/-- Set of infinite sequences in `Π n : ℕ, B.X n` forming admissible paths in `B`. -/
@[expose] def pathSet (B : MeasurableBratteli) : Set (Π n : ℕ, B.X n) :=
  {x | ∀ n, (x n, x (n + 1)) ∈ B.E n}

/-- Membership in `B.pathSet` holds iff every consecutive pair `(x n, x (n + 1))` belongs to
`B.E n`. -/
@[simp, grind =] theorem mem_pathSet (B : MeasurableBratteli) (x : Π n : ℕ, B.X n) :
    x ∈ B.pathSet ↔ ∀ n, (x n, x (n + 1)) ∈ B.E n := Iff.rfl

/-- The admissible path set `B.pathSet` is a Borel subset of `Π n : ℕ, B.X n`. -/
@[measurability]
theorem measurableSet_pathSet (B : MeasurableBratteli) : MeasurableSet B.pathSet := by
  rw [show B.pathSet = ⋂ n : ℕ, (fun x : Π k : ℕ, B.X k => (x n, x (n + 1))) ⁻¹' B.E n by
    ext; simp [pathSet]]
  exact MeasurableSet.iInter fun n =>
    (B.measurableSet_E n).preimage ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))

/-- Path space `X_B` of infinite admissible paths `(x₀, x₁, ...)` in a measurable Bratteli
diagram `B`. -/
abbrev PathSpace (B : MeasurableBratteli) : Type _ := B.pathSet

instance instStandardBorelSpacePathSpace (B : MeasurableBratteli) :
    StandardBorelSpace B.PathSpace := B.measurableSet_pathSet.standardBorel

/-- Inclusion of `B.PathSpace` into `Π n : ℕ, B.X n` is a measurable embedding. -/
theorem measurableEmbedding_val (B : MeasurableBratteli) :
    MeasurableEmbedding (Subtype.val : B.PathSpace → Π n : ℕ, B.X n) :=
  MeasurableEmbedding.subtype_coe B.measurableSet_pathSet

/-- Coercion from `B.PathSpace` to `Π n : ℕ, B.X n` is measurable. -/
@[fun_prop] theorem measurable_val (B : MeasurableBratteli) :
    Measurable (Subtype.val : B.PathSpace → Π n : ℕ, B.X n) := measurable_subtype_coe

/-- Evaluation at level `n` on `B.PathSpace` is measurable. -/
@[fun_prop] theorem measurable_eval (B : MeasurableBratteli) (n : ℕ) :
    Measurable (fun x : B.PathSpace => x.val n) := (measurable_pi_apply n).comp B.measurable_val

/-- Two paths in `B.PathSpace` are equal iff they agree at every level `n`. -/
@[ext] theorem PathSpace.ext {B : MeasurableBratteli} {x y : B.PathSpace}
    (h : ∀ n, x.val n = y.val n) : x = y := Subtype.ext (funext h)

/-- Every root vertex `w : B.X 0` initiates at least one infinite path in `B.PathSpace`. -/
theorem exists_path_from (B : MeasurableBratteli) (w : B.X 0) :
    ∃ x : B.PathSpace, x.val 0 = w := by
  classical
  choose next hnext using B.surjective_s
  exact ⟨⟨Nat.rec (motive := B.X) w (fun n v => next n v), fun n => hnext n _⟩, rfl⟩

instance instNonemptyPathSpace (B : MeasurableBratteli) : Nonempty B.PathSpace :=
  ⟨(B.exists_path_from (Classical.arbitrary (B.X 0))).choose⟩

/-- Root-vertex fiber `X_B(w)` of infinite paths in `B.PathSpace` starting at `w : B.X 0`. -/
@[expose] def fiber (B : MeasurableBratteli) (w : B.X 0) : Set B.PathSpace :=
  {x | x.val 0 = w}

/-- A path lies in `B.fiber w` iff its level-`0` coordinate equals `w`. -/
@[simp, grind =] theorem mem_fiber (B : MeasurableBratteli) (w : B.X 0) (x : B.PathSpace) :
    x ∈ B.fiber w ↔ x.val 0 = w := Iff.rfl

/-- Every vertex fiber `B.fiber w` is a Borel subset of `B.PathSpace`. -/
@[measurability] theorem measurableSet_fiber (B : MeasurableBratteli) (w : B.X 0) :
    MeasurableSet (B.fiber w) := (B.measurable_eval 0) (measurableSet_singleton w)

/-- Distinct vertices in `B.X 0` have disjoint path-space fibers. -/
theorem fiber_disjoint (B : MeasurableBratteli) {v w : B.X 0} (hvw : v ≠ w) :
    Disjoint (B.fiber v) (B.fiber w) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 => hvw (hx1.symm.trans hx2)

/-- The family of root fibers `w ↦ B.fiber w` is pairwise disjoint. -/
theorem pairwise_disjoint_fiber (B : MeasurableBratteli) :
    Pairwise (Function.onFun Disjoint B.fiber) := fun _ _ hvw => B.fiber_disjoint hvw

/-- The root fibers `B.fiber w` partition `B.PathSpace`. -/
theorem iUnion_fiber_eq_univ (B : MeasurableBratteli) :
    (⋃ w : B.X 0, B.fiber w) = Set.univ := by
  ext x; simp

/-- Cylinder subset `[C₀, ..., C_N]` of `B.PathSpace` associated with level sets
`C i ⊆ B.X i.val`. -/
@[expose] def measurableCylinder (B : MeasurableBratteli) (N : ℕ)
    (C : ∀ i : Fin (N + 1), Set (B.X i.val)) : Set B.PathSpace :=
  {x | ∀ i : Fin (N + 1), x.val i.val ∈ C i}

/-- Membership in `B.measurableCylinder N C` holds iff `x.val i ∈ C i` for all `i ≤ N`. -/
@[simp, grind =] theorem mem_measurableCylinder (B : MeasurableBratteli) (N : ℕ)
    (C : ∀ i : Fin (N + 1), Set (B.X i.val)) (x : B.PathSpace) :
    x ∈ B.measurableCylinder N C ↔ ∀ i : Fin (N + 1), x.val i.val ∈ C i := Iff.rfl

/-- A cylinder set with Borel base sets `C i` is a Borel subset of `B.PathSpace`. -/
@[measurability] theorem measurableSet_measurableCylinder (B : MeasurableBratteli) (N : ℕ)
    {C : ∀ i : Fin (N + 1), Set (B.X i.val)} (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (B.measurableCylinder N C) := by
  rw [show B.measurableCylinder N C = ⋂ i : Fin (N + 1),
    (fun x : B.PathSpace => x.val i.val) ⁻¹' C i by ext x; simp [measurableCylinder]]
  exact MeasurableSet.iInter fun i => (B.measurable_eval i.val) (hC i)

/-- Collection of all Borel cylinder sets of finite length in `B.PathSpace`. -/
@[expose] def cylinders (B : MeasurableBratteli) : Set (Set B.PathSpace) :=
  {S | ∃ (N : ℕ) (C : ∀ i : Fin (N + 1), Set (B.X i.val)),
    (∀ i, MeasurableSet (C i)) ∧ S = B.measurableCylinder N C}

private def padDepCyl (B : MeasurableBratteli) (N M : ℕ)
    (C : ∀ i : Fin (N + 1), Set (B.X i.val)) (i : Fin (M + 1)) : Set (B.X i.val) :=
  if h : i.val ≤ N then C ⟨i.val, Nat.lt_succ_of_le h⟩ else Set.univ

/-- The Borel cylinder sets of `B.PathSpace` form a `π`-system. -/
theorem isPiSystem_cylinders (B : MeasurableBratteli) : IsPiSystem B.cylinders := by
  rintro S₁ ⟨N₁, C₁, hC₁, rfl⟩ S₂ ⟨N₂, C₂, hC₂, rfl⟩ _
  refine ⟨max N₁ N₂, fun i => padDepCyl B N₁ _ C₁ i ∩ padDepCyl B N₂ _ C₂ i, fun i => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_ <;> [by_cases h : i.val ≤ N₁; by_cases h : i.val ≤ N₂]
    · simp [padDepCyl, h, hC₁]
    · simp [padDepCyl, h]
    · simp [padDepCyl, h, hC₂]
    · simp [padDepCyl, h]
  · ext x; simp only [mem_inter_iff, mem_measurableCylinder, padDepCyl]
    refine ⟨fun ⟨hx₁, hx₂⟩ i => ⟨?_, ?_⟩, fun hx => ⟨fun i => ?_, fun i => ?_⟩⟩
    · by_cases h : i.val ≤ N₁ <;> simp [h, hx₁]
    · by_cases h : i.val ≤ N₂ <;> simp [h, hx₂]
    · have hi : i.val ≤ N₁ := Nat.le_of_lt_succ i.isLt
      simpa [hi] using (hx ⟨i.val, Nat.lt_succ_of_le (hi.trans (le_max_left N₁ N₂))⟩).1
    · have hi : i.val ≤ N₂ := Nat.le_of_lt_succ i.isLt
      simpa [hi] using (hx ⟨i.val, Nat.lt_succ_of_le (hi.trans (le_max_right N₁ N₂))⟩).2

/-- Finite-length Borel cylinder sets generate the Borel `σ`-algebra of `B.PathSpace`. -/
theorem generateFrom_cylinders_eq (B : MeasurableBratteli) :
    MeasurableSpace.generateFrom B.cylinders = Subtype.instMeasurableSpace := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun S ⟨N, C, hC, hS⟩ =>
    hS ▸ B.measurableSet_measurableCylinder N hC) ?_
  change MeasurableSpace.comap (Subtype.val : B.PathSpace → Π n : ℕ, B.X n) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; refine iSup_le fun n => ?_
  rw [MeasurableSpace.comap_comp]; rintro S ⟨U, hU, rfl⟩
  let C : ∀ i : Fin (n + 1), Set (B.X i.val) := fun i =>
    if h : i.val = n then (congrArg (fun m => Set (B.X m)) h.symm).mp U else Set.univ
  refine MeasurableSpace.measurableSet_generateFrom ⟨n, C, fun i => ?_, ?_⟩
  · rcases i with ⟨m, hm⟩; dsimp only [C]; split_ifs with h
    · subst h; exact hU
    · exact MeasurableSet.univ
  · ext x; simp only [mem_preimage, Function.comp_apply, mem_measurableCylinder]
    refine ⟨fun hx i => ?_, fun hx => ?_⟩
    · rcases i with ⟨m, hm⟩; dsimp only [C]; split_ifs with h
      · subst h; exact hx
      · trivial
    · have h := hx ⟨n, Nat.lt_succ_self n⟩
      dsimp only [C] at h; rwa [dite_eq_left rfl] at h

/-- A finite Borel measure on `B.PathSpace` is uniquely determined by its values on Borel
cylinder sets. -/
theorem measure_eq_of_cylinders (B : MeasurableBratteli)
    {μ ν : Measure B.PathSpace} [IsFiniteMeasure μ]
    (h_eq : ∀ (N : ℕ) (C : ∀ i : Fin (N + 1), Set (B.X i.val)),
      (∀ i, MeasurableSet (C i)) → μ (B.measurableCylinder N C) = ν (B.measurableCylinder N C)) :
    μ = ν := by
  refine ext_of_generate_finite B.cylinders B.generateFrom_cylinders_eq.symm
    B.isPiSystem_cylinders (fun S ⟨N, C, hC, hS⟩ => hS ▸ h_eq N C hC) ?_
  rw [show (Set.univ : Set B.PathSpace) = B.measurableCylinder 0 (fun _ => Set.univ) by ext; simp]
  exact h_eq 0 (fun _ => Set.univ) (fun _ => MeasurableSet.univ)

private def cyl0Fam (B : MeasurableBratteli) (S : Set (B.X 0)) : ∀ i : Fin 1, Set (B.X i.val)
  | ⟨0, _⟩ => S

/-- Two `σ`-finite Borel measures on `B.PathSpace` that agree on all Borel cylinder sets and admit
a countable measurable cover `S` of `B.X 0` whose level-`0` cylinders have finite `μ`-measure are
equal. -/
theorem measure_eq_of_cylinders_of_spanning (B : MeasurableBratteli)
    {μ ν : Measure B.PathSpace} (S : ℕ → Set (B.X 0))
    (hS_meas : ∀ k, MeasurableSet (S k)) (hS_cov : (⋃ k, S k) = Set.univ)
    (hS_fin : ∀ k, μ {x : B.PathSpace | x.val 0 ∈ S k} < ⊤)
    (h_eq : ∀ (N : ℕ) (C : ∀ i : Fin (N + 1), Set (B.X i.val)),
      (∀ i, MeasurableSet (C i)) → μ (B.measurableCylinder N C) = ν (B.measurableCylinder N C)) :
    μ = ν := by
  let B₀ : ℕ → Set B.PathSpace := fun k => B.measurableCylinder 0 (cyl0Fam B (S k))
  have hB₀_eq : ∀ k, B₀ k = {x : B.PathSpace | x.val 0 ∈ S k} := fun k => by
    ext x; simp only [B₀, mem_measurableCylinder, mem_ofPred_eq]
    exact ⟨fun hx => hx ⟨0, Nat.zero_lt_one⟩, fun hx ⟨m, hm⟩ => by
      have hm0 : m = 0 := Nat.lt_one_iff.1 hm
      subst hm0; exact hx⟩
  refine Measure.ext_of_generateFrom_of_iUnion B.cylinders B₀ B.generateFrom_cylinders_eq.symm
    B.isPiSystem_cylinders ?_ ?_ (fun k => by rw [hB₀_eq k]; exact (hS_fin k).ne)
    (fun T ⟨N, C, hC, hT⟩ => hT ▸ h_eq N C hC)
  · ext x; simp only [mem_iUnion, hB₀_eq, mem_ofPred_eq, mem_univ, iff_true]
    exact Set.mem_iUnion.1 (hS_cov ▸ Set.mem_univ (x.val 0))
  · intro k; refine ⟨0, cyl0Fam B (S k), fun ⟨m, hm⟩ => ?_, rfl⟩
    have hm0 : m = 0 := Nat.lt_one_iff.1 hm
    subst hm0; exact hS_meas k

end MeasurableBratteli

/-! ### Section 2: Stationary measurable Bratteli diagrams, partitions, branches, and shift -/

/-- A stationary measurable Bratteli diagram over a standard Borel vertex space `X` with Borel
edge set `E ⊆ X × X` having surjective source and range projections. -/
structure StationaryMeasurableBratteli where
  /-- Common vertex space across all levels. -/
  X : Type*
  /-- Measurable space structure on `X`. -/
  instMeasurable : MeasurableSpace X
  /-- Standard Borel property on `X`. -/
  instStandardBorel : StandardBorelSpace X
  /-- Nonemptiness of the vertex space `X`. -/
  instNonempty : Nonempty X
  /-- Stationary Borel edge relation `E ⊆ X × X`. -/
  E : Set (X × X)
  /-- Measurability of the edge set `E`. -/
  measurableSet_E : MeasurableSet E
  /-- Every vertex `x : X` has at least one outgoing edge in `E`. -/
  surjective_s : ∀ x : X, ∃ y : X, (x, y) ∈ E
  /-- Every vertex `y : X` has at least one incoming edge in `E`. -/
  surjective_r : ∀ y : X, ∃ x : X, (x, y) ∈ E

instance (B : StationaryMeasurableBratteli) : MeasurableSpace B.X := B.instMeasurable
instance (B : StationaryMeasurableBratteli) : StandardBorelSpace B.X := B.instStandardBorel
instance (B : StationaryMeasurableBratteli) : Nonempty B.X := B.instNonempty

namespace StationaryMeasurableBratteli

/-- View a stationary measurable Bratteli diagram as a level-indexed `MeasurableBratteli`. -/
@[expose] def toMeasurableBratteli (B : StationaryMeasurableBratteli) : MeasurableBratteli :=
  ⟨fun _ => B.X, fun _ => B.instMeasurable, fun _ => B.instStandardBorel, fun _ => B.instNonempty,
    fun _ => B.E, fun _ => B.measurableSet_E, fun _ => B.surjective_s, fun _ => B.surjective_r⟩

/-- Subset of `ℕ → B.X` consisting of infinite admissible paths in `B`. -/
@[expose] def pathSet (B : StationaryMeasurableBratteli) : Set (ℕ → B.X) :=
  {x | ∀ n, (x n, x (n + 1)) ∈ B.E}

/-- Membership in `B.pathSet` holds iff every consecutive pair `(x n, x (n + 1))` lies in `B.E`. -/
@[simp, grind =] theorem mem_pathSet (B : StationaryMeasurableBratteli) (x : ℕ → B.X) :
    x ∈ B.pathSet ↔ ∀ n, (x n, x (n + 1)) ∈ B.E := Iff.rfl

/-- The admissible path set `B.pathSet` is a Borel subset of `ℕ → B.X`. -/
@[measurability]
theorem measurableSet_pathSet (B : StationaryMeasurableBratteli) : MeasurableSet B.pathSet := by
  rw [show B.pathSet = ⋂ n : ℕ, (fun x : ℕ → B.X => (x n, x (n + 1))) ⁻¹' B.E by
    ext; simp [pathSet]]
  exact MeasurableSet.iInter fun n =>
    B.measurableSet_E.preimage ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))

/-- Path space `X_B` of infinite admissible paths `(x₀, x₁, ...)` in `B`. -/
abbrev MPathSpace (B : StationaryMeasurableBratteli) : Type _ := B.pathSet

instance instStandardBorelSpaceMPathSpace (B : StationaryMeasurableBratteli) :
    StandardBorelSpace B.MPathSpace := B.measurableSet_pathSet.standardBorel

/-- Inclusion of `B.MPathSpace` into `ℕ → B.X` is a measurable embedding. -/
theorem measurableEmbedding_val (B : StationaryMeasurableBratteli) :
    MeasurableEmbedding (Subtype.val : B.MPathSpace → ℕ → B.X) :=
  MeasurableEmbedding.subtype_coe B.measurableSet_pathSet

/-- Coercion from `B.MPathSpace` to `ℕ → B.X` is measurable. -/
@[fun_prop] theorem measurable_val (B : StationaryMeasurableBratteli) :
    Measurable (Subtype.val : B.MPathSpace → ℕ → B.X) := measurable_subtype_coe

/-- Coordinate evaluation `x ↦ x.val n` on `B.MPathSpace` is measurable. -/
@[fun_prop] theorem measurable_eval (B : StationaryMeasurableBratteli) (n : ℕ) :
    Measurable (fun x : B.MPathSpace => x.val n) := (measurable_pi_apply n).comp B.measurable_val

/-- Two paths in `B.MPathSpace` are equal iff all coordinates agree. -/
@[ext] theorem MPathSpace.ext {B : StationaryMeasurableBratteli} {x y : B.MPathSpace}
    (h : ∀ n, x.val n = y.val n) : x = y := Subtype.ext (funext h)

/-- Every vertex `w : B.X` initiates at least one infinite path in `B.MPathSpace`. -/
theorem exists_path_from (B : StationaryMeasurableBratteli) (w : B.X) :
    ∃ x : B.MPathSpace, x.val 0 = w := by
  classical
  choose next hnext using B.surjective_s; exact ⟨⟨Nat.rec w (fun _ => next), fun n => hnext _⟩, rfl⟩

instance instNonemptyMPathSpace (B : StationaryMeasurableBratteli) : Nonempty B.MPathSpace :=
  ⟨(B.exists_path_from (Classical.arbitrary B.X)).choose⟩

/-- First-edge projection `x ↦ (x₀, x₁)` from `B.MPathSpace` to `B.X × B.X`. -/
@[expose] def firstEdge (B : StationaryMeasurableBratteli) (x : B.MPathSpace) : B.X × B.X :=
  (x.val 0, x.val 1)

/-- Applying `B.firstEdge` returns `(x.val 0, x.val 1)`. -/
@[simp, grind =] theorem firstEdge_apply (B : StationaryMeasurableBratteli) (x : B.MPathSpace) :
    B.firstEdge x = (x.val 0, x.val 1) := rfl

/-- The first-edge projection `B.firstEdge` is measurable. -/
@[fun_prop] theorem measurable_firstEdge (B : StationaryMeasurableBratteli) :
    Measurable B.firstEdge := (B.measurable_eval 0).prodMk (B.measurable_eval 1)

/-- For every path `x : B.MPathSpace`, `B.firstEdge x` belongs to `B.E`. -/
theorem firstEdge_mem_E (B : StationaryMeasurableBratteli) (x : B.MPathSpace) :
    B.firstEdge x ∈ B.E := x.prop 0

/-- Fiber `X_B(w)` of infinite paths starting at vertex `w : B.X`. -/
@[expose] def fiber (B : StationaryMeasurableBratteli) (w : B.X) : Set B.MPathSpace :=
  {x | x.val 0 = w}

/-- A path lies in `B.fiber w` iff its initial coordinate equals `w`. -/
@[simp, grind =] theorem mem_fiber (B : StationaryMeasurableBratteli) (w : B.X) (x : B.MPathSpace) :
    x ∈ B.fiber w ↔ x.val 0 = w := Iff.rfl

/-- Every vertex fiber `B.fiber w` is a Borel subset of `B.MPathSpace`. -/
@[measurability] theorem measurableSet_fiber (B : StationaryMeasurableBratteli) (w : B.X) :
    MeasurableSet (B.fiber w) := (B.measurable_eval 0) (measurableSet_singleton w)

/-- Distinct vertices in `B.X` have disjoint path-space fibers. -/
theorem fiber_disjoint (B : StationaryMeasurableBratteli) {v w : B.X} (hvw : v ≠ w) :
    Disjoint (B.fiber v) (B.fiber w) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 => hvw (hx1.symm.trans hx2)

/-- Domain `D_e = X_B(e.2)` of the inverse branch associated with `e : B.X × B.X`. -/
@[expose] def domEdge (B : StationaryMeasurableBratteli) (e : B.X × B.X) : Set B.MPathSpace :=
  B.fiber e.2

/-- The inverse-branch domain `B.domEdge e` equals the range-vertex fiber `B.fiber e.2`. -/
@[grind =] theorem domEdge_eq_fiber (B : StationaryMeasurableBratteli) (e : B.X × B.X) :
    B.domEdge e = B.fiber e.2 := rfl

/-- Range `R_e = [e] = {x | (x 0, x 1) = e}` of the inverse branch for `e : B.X × B.X`. -/
@[expose] def rangeEdge (B : StationaryMeasurableBratteli) (e : B.X × B.X) : Set B.MPathSpace :=
  {x | (x.val 0, x.val 1) = e}

/-- Membership in `B.domEdge e` holds iff `x.val 0 = e.2`. -/
@[simp, grind =] theorem mem_domEdge (B : StationaryMeasurableBratteli) (e : B.X × B.X)
    (x : B.MPathSpace) : x ∈ B.domEdge e ↔ x.val 0 = e.2 := Iff.rfl

/-- Membership in `B.rangeEdge e` holds iff `(x.val 0, x.val 1) = e`. -/
@[simp, grind =] theorem mem_rangeEdge (B : StationaryMeasurableBratteli) (e : B.X × B.X)
    (x : B.MPathSpace) : x ∈ B.rangeEdge e ↔ (x.val 0, x.val 1) = e := Iff.rfl

/-- The preimage of `{e}` under `B.firstEdge` is `B.rangeEdge e`. -/
@[simp] theorem preimage_firstEdge_singleton (B : StationaryMeasurableBratteli) (e : B.X × B.X) :
    B.firstEdge ⁻¹' {e} = B.rangeEdge e := by
  ext x; simp

/-- Every domain `B.domEdge e` is a Borel subset of `B.MPathSpace`. -/
@[measurability] theorem measurableSet_domEdge (B : StationaryMeasurableBratteli)
    (e : B.X × B.X) : MeasurableSet (B.domEdge e) := B.measurableSet_fiber e.2

/-- Every edge cylinder `B.rangeEdge e` is a Borel subset of `B.MPathSpace`. -/
@[measurability] theorem measurableSet_rangeEdge (B : StationaryMeasurableBratteli)
    (e : B.X × B.X) : MeasurableSet (B.rangeEdge e) :=
  B.measurable_firstEdge (measurableSet_singleton e)

/-- Distinct edge pairs determine disjoint edge cylinders `B.rangeEdge e`. -/
theorem pairwise_disjoint_rangeEdge (B : StationaryMeasurableBratteli) :
    Pairwise (Function.onFun Disjoint B.rangeEdge) :=
  fun _ _ hne => Set.disjoint_left.mpr fun _ hx₁ hx₂ => hne (hx₁.symm.trans hx₂)

/-- The edge cylinders `{B.rangeEdge e | e ∈ B.E}` form the partition `ξ` of `B.MPathSpace`. -/
theorem iUnion_rangeEdge_eq_univ (B : StationaryMeasurableBratteli) :
    (⋃ e ∈ B.E, B.rangeEdge e) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_rangeEdge, mem_univ, iff_true]
  exact ⟨(x.val 0, x.val 1), x.prop 0, rfl⟩

/-- Enlargement identity `D_e = ⋃_{f ∈ E, s(f) = r(e)} [f]` relating the vertex-fiber partition
`η` and the edge-cylinder partition `ξ`. -/
theorem domEdge_eq_biUnion_rangeEdge (B : StationaryMeasurableBratteli) (e : B.X × B.X) :
    B.domEdge e = ⋃ f ∈ {f ∈ B.E | f.1 = e.2}, B.rangeEdge f := by
  ext x; simp only [domEdge_eq_fiber, mem_fiber, mem_iUnion, mem_ofPred_eq, mem_rangeEdge]
  exact ⟨fun hx => ⟨(x.val 0, x.val 1), ⟨x.prop 0, hx⟩, rfl⟩,
    fun ⟨f, ⟨_, hf1⟩, hxf⟩ => (congrArg Prod.fst hxf).trans hf1⟩

/-- Joint measurability of the incidence set `{(e, x) | x ∈ B.domEdge e}`. -/
theorem measurableSet_mem_domEdge_prod (B : StationaryMeasurableBratteli) :
    MeasurableSet {p : (B.X × B.X) × B.MPathSpace | p.2 ∈ B.domEdge p.1} :=
  measurableSet_eq_fun ((B.measurable_eval 0).comp measurable_snd)
    (measurable_snd.comp measurable_fst)

/-- Inverse branch map `τ_e` prepending `e.1` to paths in `D_e` when `e ∈ B.E` (and acting as
the identity outside `D_e` for totalization). -/
noncomputable def tau (B : StationaryMeasurableBratteli) (e : B.X × B.X)
    (x : B.MPathSpace) : B.MPathSpace := by
  classical
  exact if h : e ∈ B.E ∧ x ∈ B.domEdge e then
    ⟨prependFun e.1 x.val, fun n => by
      cases n with
      | zero => rw [prependFun, prependFun, show x.val 0 = e.2 from h.2]; exact h.1
      | succ k => exact x.prop k⟩
  else x

private lemma tau_of_mem (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E)
    {x : B.MPathSpace} (hx : x ∈ B.domEdge e) : (B.tau e x).val = prependFun e.1 x.val := by
  classical
  rw [tau, dite_eq_left ⟨he, hx⟩]

/-- Level-`0` coordinate of `B.tau e x` for `e ∈ B.E` and `x ∈ B.domEdge e`. -/
@[simp] theorem tau_val_zero (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E)
    {x : B.MPathSpace} (hx : x ∈ B.domEdge e) : (B.tau e x).val 0 = e.1 := by
  rw [B.tau_of_mem he hx]; rfl

/-- Level-`(n + 1)` coordinate of `B.tau e x` for `e ∈ B.E` and `x ∈ B.domEdge e`. -/
@[simp] theorem tau_val_succ (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E)
    {x : B.MPathSpace} (hx : x ∈ B.domEdge e) (n : ℕ) : (B.tau e x).val (n + 1) = x.val n := by
  rw [B.tau_of_mem he hx]; rfl

/-- For `e ∈ B.E` and `x ∈ B.domEdge e`, `B.tau e x` lands in `B.rangeEdge e`. -/
theorem tau_mem_rangeEdge (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E)
    {x : B.MPathSpace} (hx : x ∈ B.domEdge e) : B.tau e x ∈ B.rangeEdge e :=
  Prod.ext (B.tau_val_zero he hx) ((B.tau_val_succ he hx 0).trans hx)

/-- Uncurried measurability of `(e, x) ↦ B.tau e x`. -/
@[fun_prop] theorem measurable_tau_uncurry (B : StationaryMeasurableBratteli) :
    Measurable (fun p : (B.X × B.X) × B.MPathSpace => B.tau p.1 p.2) := by
  classical
  let s : Set ((B.X × B.X) × B.MPathSpace) := {p | p.1 ∈ B.E ∧ p.2 ∈ B.domEdge p.1}
  have hs : MeasurableSet s :=
    (B.measurableSet_E.preimage measurable_fst).inter B.measurableSet_mem_domEdge_prod
  have h1 : Measurable (fun p : (B.X × B.X) × B.MPathSpace => prependFun p.1.1 p.2.val) :=
    measurable_prependFun.comp
      ((measurable_fst.comp measurable_fst).prodMk (B.measurable_val.comp measurable_snd))
  have h_eq : (fun p : (B.X × B.X) × B.MPathSpace => (B.tau p.1 p.2).val) =
      s.piecewise (fun p : (B.X × B.X) × B.MPathSpace => prependFun p.1.1 p.2.val)
        (fun p => p.2.val) := by
    funext ⟨e, x⟩; by_cases h : e ∈ B.E ∧ x ∈ B.domEdge e
    · rw [Set.piecewise_eq_of_mem _ _ _ h, B.tau_of_mem h.1 h.2]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h, tau, dite_eq_right h]
  exact (h_eq ▸ h1.piecewise hs (B.measurable_val.comp measurable_snd)).subtype_mk

/-- Measurability of `B.tau e` for each `e : B.X × B.X`. -/
@[fun_prop] theorem measurable_tau (B : StationaryMeasurableBratteli) (e : B.X × B.X) :
    Measurable (B.tau e) := B.measurable_tau_uncurry.comp measurable_prodMk_left

/-- Left shift endomorphism `σ` on `B.MPathSpace`. -/
@[expose] def shift (B : StationaryMeasurableBratteli) (x : B.MPathSpace) : B.MPathSpace :=
  ⟨fun n => x.val (n + 1), fun n => x.prop (n + 1)⟩

/-- Coordinate formula `(B.shift x).val n = x.val (n + 1)`. -/
@[simp, grind =] theorem shift_val (B : StationaryMeasurableBratteli) (x : B.MPathSpace) (n : ℕ) :
    (B.shift x).val n = x.val (n + 1) := rfl

/-- The left shift `B.shift` is Borel measurable. -/
@[fun_prop] theorem measurable_shift (B : StationaryMeasurableBratteli) : Measurable B.shift :=
  (Measurable.of_eval fun n => B.measurable_eval (n + 1)).subtype_mk

/-- Left-inverse identity `σ(τ_e(x)) = x` on `B.domEdge e` for `e ∈ B.E`. -/
theorem shift_tau (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E)
    {x : B.MPathSpace} (hx : x ∈ B.domEdge e) : B.shift (B.tau e x) = x := by
  ext n; simp [B.tau_val_succ he hx n]

/-- Reconstruction identity `τ_{(x₀, x₁)}(σ(x)) = x` for every path `x : B.MPathSpace`. -/
theorem tau_shift (B : StationaryMeasurableBratteli) (x : B.MPathSpace) :
    B.tau (x.val 0, x.val 1) (B.shift x) = x := by
  ext n; rcases n with _ | k
  · exact B.tau_val_zero (x.prop 0) rfl
  · exact B.tau_val_succ (x.prop 0) rfl k

/-- Each inverse branch `B.tau e` (`e ∈ B.E`) is injective on `B.domEdge e`. -/
theorem tau_injOn (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E) :
    Set.InjOn (B.tau e) (B.domEdge e) := fun x hx y hy hxy => by
  have h := congrArg B.shift hxy; rwa [B.shift_tau he hx, B.shift_tau he hy] at h

/-- Image of `B.domEdge e` under `B.tau e` (`e ∈ B.E`) equals `B.rangeEdge e`. -/
theorem tau_image_domEdge (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E) :
    B.tau e '' B.domEdge e = B.rangeEdge e := by
  ext y; refine ⟨fun ⟨x, hx, hy⟩ => hy ▸ B.tau_mem_rangeEdge he hx, fun hy =>
    ⟨B.shift y, (congrArg Prod.snd hy).trans rfl,
      (show (y.val 0, y.val 1) = e from hy) ▸ B.tau_shift y⟩⟩

/-- Preimage identity `τ_e⁻¹(σ⁻¹(A)) ∩ D_e = A ∩ D_e` for `e ∈ B.E`. -/
theorem tau_preimage_shift_inter (B : StationaryMeasurableBratteli) {e : B.X × B.X}
    (he : e ∈ B.E) (A : Set B.MPathSpace) :
    B.tau e ⁻¹' (B.shift ⁻¹' A) ∩ B.domEdge e = A ∩ B.domEdge e := by
  ext x; simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by rwa [B.shift_tau he h2] at h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨by rwa [B.shift_tau he h2], h2⟩⟩

/-- Cylinder subset `[C₀, ..., C_N]` of `B.MPathSpace` of length `N + 1`. -/
@[expose] def measurableCylinder (B : StationaryMeasurableBratteli) (N : ℕ)
    (C : Fin (N + 1) → Set B.X) : Set B.MPathSpace :=
  {x | ∀ i : Fin (N + 1), x.val i.val ∈ C i}

/-- Membership in `B.measurableCylinder N C` holds iff `x.val i ∈ C i` for all `i ≤ N`. -/
@[simp, grind =] theorem mem_measurableCylinder (B : StationaryMeasurableBratteli) (N : ℕ)
    (C : Fin (N + 1) → Set B.X) (x : B.MPathSpace) :
    x ∈ B.measurableCylinder N C ↔ ∀ i : Fin (N + 1), x.val i.val ∈ C i := Iff.rfl

/-- Cylinder sets with Borel base sets are Borel subsets of `B.MPathSpace`. -/
@[measurability] theorem measurableSet_measurableCylinder (B : StationaryMeasurableBratteli) (N : ℕ)
    {C : Fin (N + 1) → Set B.X} (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (B.measurableCylinder N C) := by
  rw [show B.measurableCylinder N C = ⋂ i : Fin (N + 1),
    (fun x : B.MPathSpace => x.val i.val) ⁻¹' C i by ext x; simp [measurableCylinder]]
  exact MeasurableSet.iInter fun i => (B.measurable_eval i.val) (hC i)

/-- Collection of all Borel cylinder sets of `B.MPathSpace`. -/
@[expose] def cylinders (B : StationaryMeasurableBratteli) : Set (Set B.MPathSpace) :=
  {S | ∃ (N : ℕ) (C : Fin (N + 1) → Set B.X),
    (∀ i, MeasurableSet (C i)) ∧ S = B.measurableCylinder N C}

private def padCyl {α : Type*} (N M : ℕ) (C : Fin (N + 1) → Set α) (i : Fin (M + 1)) : Set α :=
  if h : i.val ≤ N then C ⟨i.val, Nat.lt_succ_of_le h⟩ else Set.univ

/-- The Borel cylinder sets of `B.MPathSpace` form a `π`-system. -/
theorem isPiSystem_cylinders (B : StationaryMeasurableBratteli) : IsPiSystem B.cylinders := by
  rintro S₁ ⟨N₁, C₁, hC₁, rfl⟩ S₂ ⟨N₂, C₂, hC₂, rfl⟩ _
  refine ⟨max N₁ N₂, fun i => padCyl N₁ _ C₁ i ∩ padCyl N₂ _ C₂ i, fun i => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_ <;> [by_cases h : i.val ≤ N₁; by_cases h : i.val ≤ N₂]
    · simp [padCyl, h, hC₁]
    · simp [padCyl, h]
    · simp [padCyl, h, hC₂]
    · simp [padCyl, h]
  · ext x; simp only [mem_inter_iff, mem_measurableCylinder, padCyl]
    refine ⟨fun ⟨hx₁, hx₂⟩ i => ⟨?_, ?_⟩, fun hx => ⟨fun i => ?_, fun i => ?_⟩⟩
    · by_cases h : i.val ≤ N₁ <;> simp [h, hx₁]
    · by_cases h : i.val ≤ N₂ <;> simp [h, hx₂]
    · have hi : i.val ≤ N₁ := Nat.le_of_lt_succ i.isLt
      simpa [hi] using (hx ⟨i.val, Nat.lt_succ_of_le (hi.trans (le_max_left N₁ N₂))⟩).1
    · have hi : i.val ≤ N₂ := Nat.le_of_lt_succ i.isLt
      simpa [hi] using (hx ⟨i.val, Nat.lt_succ_of_le (hi.trans (le_max_right N₁ N₂))⟩).2

/-- Finite-length Borel cylinder sets generate the Borel `σ`-algebra on `B.MPathSpace`. -/
theorem generateFrom_cylinders_eq (B : StationaryMeasurableBratteli) :
    MeasurableSpace.generateFrom B.cylinders = Subtype.instMeasurableSpace := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun S ⟨N, C, hC, hS⟩ =>
    hS ▸ B.measurableSet_measurableCylinder N hC) ?_
  change MeasurableSpace.comap (Subtype.val : B.MPathSpace → ℕ → B.X) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; refine iSup_le fun n => ?_
  rw [MeasurableSpace.comap_comp]; rintro S ⟨U, hU, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨n, fun i => if i.val = n then U else Set.univ, fun i => ?_, ?_⟩
  · by_cases h : i.val = n <;> simp [h, hU]
  · ext x; simp only [mem_preimage, Function.comp_apply]
    refine ⟨fun hx i => ?_, fun hx => by simpa using hx ⟨n, Nat.lt_succ_self n⟩⟩
    by_cases h : i.val = n <;> simp [h, hx]

/-- A finite Borel measure on `B.MPathSpace` is uniquely determined by its cylinder values. -/
theorem measure_eq_of_cylinders (B : StationaryMeasurableBratteli)
    {μ ν : Measure B.MPathSpace} [IsFiniteMeasure μ]
    (h_eq : ∀ (N : ℕ) (C : Fin (N + 1) → Set B.X),
      (∀ i, MeasurableSet (C i)) → μ (B.measurableCylinder N C) = ν (B.measurableCylinder N C)) :
    μ = ν := by
  refine ext_of_generate_finite B.cylinders B.generateFrom_cylinders_eq.symm
    B.isPiSystem_cylinders (fun S ⟨N, C, hC, hS⟩ => hS ▸ h_eq N C hC) ?_
  rw [show (Set.univ : Set B.MPathSpace) = B.measurableCylinder 0 (fun _ => Set.univ) by ext; simp]
  exact h_eq 0 (fun _ => Set.univ) (fun _ => MeasurableSet.univ)

/-- Two `σ`-finite Borel measures on `B.MPathSpace` that agree on all Borel cylinder sets and admit
a countable measurable cover `S` of `B.X` whose level-`0` cylinders have finite `μ`-measure are
equal. -/
theorem measure_eq_of_cylinders_of_spanning (B : StationaryMeasurableBratteli)
    {μ ν : Measure B.MPathSpace} (S : ℕ → Set B.X)
    (hS_meas : ∀ k, MeasurableSet (S k)) (hS_cov : (⋃ k, S k) = Set.univ)
    (hS_fin : ∀ k, μ {x : B.MPathSpace | x.val 0 ∈ S k} < ⊤)
    (h_eq : ∀ (N : ℕ) (C : Fin (N + 1) → Set B.X),
      (∀ i, MeasurableSet (C i)) → μ (B.measurableCylinder N C) = ν (B.measurableCylinder N C)) :
    μ = ν := by
  let B₀ : ℕ → Set B.MPathSpace := fun k => B.measurableCylinder 0 (fun _ => S k)
  have hB₀_eq : ∀ k, B₀ k = {x : B.MPathSpace | x.val 0 ∈ S k} := fun k => by
    ext x; simp [B₀]
  refine Measure.ext_of_generateFrom_of_iUnion B.cylinders B₀ B.generateFrom_cylinders_eq.symm
    B.isPiSystem_cylinders ?_ (fun k => ⟨0, fun _ => S k, fun _ => hS_meas k, rfl⟩)
    (fun k => by rw [hB₀_eq k]; exact (hS_fin k).ne)
    (fun T ⟨N, C, hC, hT⟩ => hT ▸ h_eq N C hC)
  ext x; simp only [mem_iUnion, hB₀_eq, mem_ofPred_eq, mem_univ, iff_true]
  exact Set.mem_iUnion.1 (hS_cov ▸ Set.mem_univ (x.val 0))

private lemma exists_ne_of_ne {B : StationaryMeasurableBratteli} {x y : B.MPathSpace}
    (h : x ≠ y) : ∃ n : ℕ, x.val n ≠ y.val n :=
  by_contra fun hall => h (MPathSpace.ext (by push Not at hall; exact hall))

/-- Standard `2^(-N)` ultrametric on `B.MPathSpace`. -/
noncomputable def pathDist (B : StationaryMeasurableBratteli) (x y : B.MPathSpace) : ℝ := by
  classical
  exact if h : x = y then 0 else (2 : ℝ)⁻¹ ^ Nat.find (exists_ne_of_ne h)

/-- Distance from any path to itself under `B.pathDist` is `0`. -/
@[simp] theorem pathDist_self (B : StationaryMeasurableBratteli) (x : B.MPathSpace) :
    B.pathDist x x = 0 := by
  classical
  simp [pathDist]

/-- Nonnegativity of `B.pathDist`. -/
theorem pathDist_nonneg (B : StationaryMeasurableBratteli) (x y : B.MPathSpace) :
    0 ≤ B.pathDist x y := by
  classical
  unfold pathDist
  split_ifs <;> positivity

/-- Strong triangle (ultrametric) inequality for `B.pathDist`. -/
theorem pathDist_ultrametric (B : StationaryMeasurableBratteli) (x y z : B.MPathSpace) :
    B.pathDist x z ≤ max (B.pathDist x y) (B.pathDist y z) := by
  classical
  by_cases hxz : x = z
  · subst hxz; simpa [pathDist_self] using le_max_of_le_left (B.pathDist_nonneg x y)
  · set N := Nat.find (exists_ne_of_ne hxz)
    have hN : x.val N ≠ z.val N := Nat.find_spec (exists_ne_of_ne hxz)
    have hpow : ∀ n m : ℕ, n ≤ m → ((2 : ℝ)⁻¹ ^ m) ≤ (2 : ℝ)⁻¹ ^ n :=
      fun _ _ hnm => pow_le_pow_of_le_one (by positivity) (by norm_num) hnm
    by_cases hxyN : x.val N = y.val N
    · have hyz : y ≠ z := fun h => (hxyN ▸ hN) (by rw [h])
      exact le_trans (by simpa [pathDist, hxz, hyz, N] using hpow _ _ (Nat.find_le (hxyN ▸ hN)))
        (le_max_right _ _)
    · have hxy : x ≠ y := fun h => hxyN (by rw [h])
      exact le_trans (by simpa [pathDist, hxz, hxy, N] using hpow _ _ (Nat.find_le hxyN))
        (le_max_left _ _)

/-- Exact `(1 / 2)`-contractivity of each inverse branch `B.tau e` (`e ∈ B.E`) on `B.domEdge e`
with respect to `B.pathDist`. -/
theorem pathDist_tau (B : StationaryMeasurableBratteli) {e : B.X × B.X} (he : e ∈ B.E)
    {x y : B.MPathSpace} (hx : x ∈ B.domEdge e) (hy : y ∈ B.domEdge e) :
    B.pathDist (B.tau e x) (B.tau e y) = (1 / 2 : ℝ) * B.pathDist x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · have htxy : B.tau e x ≠ B.tau e y := fun h => hxy (B.tau_injOn he hx hy h)
    set N := Nat.find (exists_ne_of_ne hxy)
    have hfind : Nat.find (exists_ne_of_ne htxy) = N + 1 := by
      refine le_antisymm (Nat.find_le (by
        rw [B.tau_val_succ he hx N, B.tau_val_succ he hy N]
        exact Nat.find_spec (exists_ne_of_ne hxy)))
        ((Nat.le_find_iff (exists_ne_of_ne htxy) (N + 1)).2 fun k hk => by
          cases k with
          | zero => simp [B.tau_val_zero he hx, B.tau_val_zero he hy]
          | succ m =>
            have heq : x.val m = y.val m :=
              not_not.1 (Nat.find_min (exists_ne_of_ne hxy) (Nat.lt_of_succ_lt_succ hk))
            simp [B.tau_val_succ he hx m, B.tau_val_succ he hy m, heq])
    simp only [pathDist, htxy, hxy, ↓reduceDIte, N] at *; rw [hfind, pow_succ', one_div]

end StationaryMeasurableBratteli

/-! ### Section 3: Conditional measures and σ-finite Simmons disintegration -/

/-- Finite-measure Simmons conditional measure kernel
`y ↦ ((μ.map π).rnDeriv ν y) • ((μ.map (π, id)).condKernel y)`. -/
noncomputable def simmonsFiniteKernel {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y]
    (π : Z → Y) (μ : Measure Z) (ν : Measure Y) [IsFiniteMeasure μ] : Kernel Y Z where
  toFun y := ((μ.map π).rnDeriv ν y) • ((μ.map (fun z => (π z, z))).condKernel y)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [smul_apply, smul_eq_mul]
    exact (Measure.measurable_rnDeriv _ _).mul
      ((μ.map (fun z => (π z, z))).condKernel.measurable_coe hs)

/-- Evaluation formula for `simmonsFiniteKernel`. -/
theorem simmonsFiniteKernel_apply {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y]
    (π : Z → Y) (μ : Measure Z) (ν : Measure Y) [IsFiniteMeasure μ] (y : Y) :
    simmonsFiniteKernel π μ ν y =
      ((μ.map π).rnDeriv ν y) • ((μ.map (fun z => (π z, z))).condKernel y) := by
  rw [simmonsFiniteKernel]; rfl

/-- Simmons disintegration for a finite Borel measure `μ` on standard Borel `Z` and `σ`-finite
`ν` on `Y` with `μ.map π ≪ ν`. -/
theorem simmonsDisintegration_of_isFiniteMeasure {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y] [MeasurableEq Y]
    {π : Z → Y} (hπ : Measurable π) (μ : Measure Z) (ν : Measure Y)
    [IsFiniteMeasure μ] [SigmaFinite ν] (hπ_ac : μ.map π ≪ ν) :
    (∀ᵐ y ∂ν, simmonsFiniteKernel π μ ν y (π ⁻¹' {y})ᶜ = 0) ∧
      (∀ B : Set Z, MeasurableSet B →
        μ B = ∫⁻ y, simmonsFiniteKernel π μ ν y B ∂ν) := by
  let g : Z → Y × Z := fun z => (π z, z); have hg : Measurable g := hπ.prodMk measurable_id
  set ρ : Measure (Y × Z) := μ.map g
  have hρ_fst : ρ.fst = μ.map π := by rw [Measure.fst, Measure.map_map measurable_fst hg]; rfl
  refine ⟨?_, fun B hB => ?_⟩
  · let S : Set (Y × Z) := {p | π p.2 ≠ p.1}
    have hS : MeasurableSet S :=
      (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).compl
    have h_ae_fst : ∀ᵐ y ∂(μ.map π), ρ.condKernel y (π ⁻¹' {y})ᶜ = 0 := by
      rw [← hρ_fst]
      filter_upwards [(lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).1
        ((Measure.lintegral_condKernel_mem hS).trans (by
          rw [Measure.map_apply hg hS, show g ⁻¹' S = ∅ by ext z; simp [g, S], measure_empty]))]
        with y hy
      rwa [show (π ⁻¹' {y})ᶜ = {z | (y, z) ∈ S} by ext z; simp [S]]
    rw [← Measure.withDensity_rnDeriv_eq _ _ hπ_ac] at h_ae_fst
    have h_set_meas : MeasurableSet {y | ρ.condKernel y (π ⁻¹' {y})ᶜ ≠ 0} := by
      rw [show {y | ρ.condKernel y (π ⁻¹' {y})ᶜ ≠ 0} = {y | ρ.condKernel y {z | (y, z) ∈ S} ≠ 0} by
        ext y; simp [S, show (π ⁻¹' {y})ᶜ = {z | π z ≠ y} from rfl]]
      exact ((Kernel.measurable_kernel_prodMk_left hS) (measurableSet_singleton 0)).compl
    have h_null := ae_iff.1 h_ae_fst; rw [withDensity_apply _ h_set_meas] at h_null
    filter_upwards [(setLIntegral_eq_zero_iff' h_set_meas
      (Measure.measurable_rnDeriv _ _).aemeasurable).1 h_null] with y hy
    rw [simmonsFiniteKernel_apply, smul_apply, smul_eq_mul]
    change (∂Measure.map π μ/∂ν) y * (ρ.condKernel y) (π ⁻¹' {y})ᶜ = 0
    by_cases hzero : ρ.condKernel y (π ⁻¹' {y})ᶜ = 0
    · rw [hzero, mul_zero]
    · rw [hy hzero, zero_mul]
  · rw [show μ B = ρ (Set.univ ×ˢ B) by
        rw [Measure.map_apply hg (MeasurableSet.univ.prod hB)]; congr 1; ext z; simp [g],
      ← Measure.setLIntegral_condKernel_eq_measure_prod MeasurableSet.univ hB,
      Measure.restrict_univ, hρ_fst, ← Measure.withDensity_rnDeriv_eq _ _ hπ_ac,
      lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
        (ρ.condKernel.measurable_coe hB)]
    exact lintegral_congr fun y => by simp [simmonsFiniteKernel_apply, smul_eq_mul, ρ, g]

/-- `ν`-a.e. uniqueness of `simmonsFiniteKernel` for finite `μ` and `σ`-finite `ν`. -/
theorem simmonsDisintegration_unique_of_isFiniteMeasure {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y] [MeasurableEq Y]
    {π : Z → Y} (hπ : Measurable π) (μ : Measure Z) (ν : Measure Y)
    [IsFiniteMeasure μ] [SigmaFinite ν] (hπ_ac : μ.map π ≪ ν) (κ' : Kernel Y Z)
    (hκ'_supp : ∀ᵐ y ∂ν, κ' y (π ⁻¹' {y})ᶜ = 0)
    (hκ'_dis : ∀ B : Set Z, MeasurableSet B → μ B = ∫⁻ y, κ' y B ∂ν) :
    κ' =ᵐ[ν] simmonsFiniteKernel π μ ν := by
  let κ := simmonsFiniteKernel π μ ν
  obtain ⟨hκ_supp, hκ_dis⟩ := simmonsDisintegration_of_isFiniteMeasure hπ μ ν hπ_ac
  have h_set_eq : ∀ B : Set Z, MeasurableSet B → ∀ᵐ y ∂ν, κ' y B = κ y B := fun B hB => by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (κ'.measurable_coe hB) (κ.measurable_coe hB) fun s hs _ => ?_
    have lhs_eq : ∀ (η : Kernel Y Z), (∀ᵐ y ∂ν, η y (π ⁻¹' {y})ᶜ = 0) →
        (∀ E : Set Z, MeasurableSet E → μ E = ∫⁻ y, η y E ∂ν) →
        ∫⁻ y in s, η y B ∂ν = μ (B ∩ π ⁻¹' s) := fun η hsupp hdis => by
      have h_ind : ∀ᵐ y ∂ν, s.indicator (fun y => η y B) y = η y (B ∩ π ⁻¹' s) := by
        filter_upwards [hsupp] with y hy; classical
        by_cases hys : y ∈ s
        · rw [Set.indicator_of_mem hys]
          have hsub : B ⊆ (B ∩ π ⁻¹' s) ∪ (π ⁻¹' {y})ᶜ := fun z hz =>
            if hzy : π z = y then Or.inl ⟨hz, by rw [Set.mem_preimage, hzy]; exact hys⟩
            else Or.inr hzy
          exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
            (by rw [hy, add_zero]))) (measure_mono Set.inter_subset_left)
        · rw [Set.indicator_of_notMem hys]
          have hsub : B ∩ π ⁻¹' s ⊆ (π ⁻¹' {y})ᶜ := fun z hz hzy => hys (by rw [← hzy]; exact hz.2)
          exact le_antisymm bot_le ((measure_mono hsub).trans hy.le)
      rw [← lintegral_indicator hs, lintegral_congr_ae h_ind,
        ← hdis (B ∩ π ⁻¹' s) (hB.inter (hπ hs))]
    rw [lhs_eq κ' hκ'_supp hκ'_dis, lhs_eq κ hκ_supp hκ_dis]
  let e := embeddingReal Z; have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Z
  have h_rat : ∀ᵐ y ∂ν, ∀ q : ℚ, κ' y (e ⁻¹' Set.Iic (q : ℝ)) = κ y (e ⁻¹' Set.Iic (q : ℝ)) :=
    ae_all_iff.2 fun q => h_set_eq _ (he.measurable measurableSet_Iic)
  have hκ'_univ : ∀ᵐ y ∂ν, κ' y Set.univ < ⊤ := ae_lt_top (κ'.measurable_coe MeasurableSet.univ)
    (by rw [← hκ'_dis Set.univ MeasurableSet.univ]; exact measure_ne_top μ Set.univ)
  filter_upwards [h_rat, hκ'_univ, h_set_eq Set.univ MeasurableSet.univ] with y hq htop' huniv
  have : IsFiniteMeasure (κ' y) := ⟨htop'⟩
  have h_map_eq : (κ' y).map e = (κ y).map e := by
    refine ext_of_generate_finite (⋃ q : ℚ, {Set.Iic (q : ℝ)})
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat
      (fun u hu => by
        simp only [mem_iUnion, mem_singleton_iff] at hu; rcases hu with ⟨q, rfl⟩
        rw [Measure.map_apply he.measurable measurableSet_Iic,
          Measure.map_apply he.measurable measurableSet_Iic]; exact hq q)
      (by rw [Measure.map_apply he.measurable MeasurableSet.univ,
        Measure.map_apply he.measurable MeasurableSet.univ]; exact huniv)
  ext s hs
  rw [← Set.preimage_image_eq s he.injective,
    ← Measure.map_apply he.measurable (he.measurableSet_image.2 hs),
    ← Measure.map_apply he.measurable (he.measurableSet_image.2 hs), h_map_eq]

private noncomputable def kernelWithDensityRight {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z]
    (η : Kernel Y Z) (f : Z → ℝ≥0∞) (hf : Measurable f) : Kernel Y Z where
  toFun y := (η y).withDensity f
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    exact (hf.indicator hs).lintegral_kernel

private lemma kernelWithDensityRight_apply {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z]
    (η : Kernel Y Z) (f : Z → ℝ≥0∞) (hf : Measurable f) (y : Y) :
    kernelWithDensityRight η f hf y = (η y).withDensity f := rfl

private noncomputable def sigmaFiniteWeightCoeff {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] (n : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ n * (μ (disjointed (spanningSets μ) n) + 1))⁻¹

private noncomputable def sigmaFiniteWeight {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] (z : Z) : ℝ≥0∞ :=
  sigmaFiniteWeightCoeff μ (spanningSetsIndex μ z)

private lemma measurable_sigmaFiniteWeight {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] : Measurable (sigmaFiniteWeight μ) :=
  measurable_from_nat.comp (measurableSet_spanningSetsIndex μ)

private lemma sigmaFiniteWeight_ne_zero {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] (z : Z) : sigmaFiniteWeight μ z ≠ 0 := by
  dsimp only [sigmaFiniteWeight, sigmaFiniteWeightCoeff]
  refine ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ?_)
  exact ENNReal.add_ne_top.2 ⟨((measure_mono (disjointed_subset _ _)).trans_lt
    (measure_spanningSets_lt_top μ _)).ne, ENNReal.one_ne_top⟩

private lemma sigmaFiniteWeight_ne_top {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] (z : Z) : sigmaFiniteWeight μ z ≠ ⊤ := by
  dsimp only [sigmaFiniteWeight, sigmaFiniteWeightCoeff]
  exact ENNReal.inv_ne_top.2 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simp))

private lemma isFiniteMeasure_withDensity_sigmaFiniteWeight {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SigmaFinite μ] :
    IsFiniteMeasure (μ.withDensity (sigmaFiniteWeight μ)) := by
  refine ⟨?_⟩
  let w := sigmaFiniteWeight μ
  change (μ.withDensity w) Set.univ < ⊤
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← sum_restrict_disjointed_spanningSets μ μ, lintegral_sum_measure]
  have h_term : ∀ n : ℕ,
      ∫⁻ z in disjointed (spanningSets μ) n, w z ∂μ ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
    intro n
    let D := disjointed (spanningSets μ) n
    have hD_meas : MeasurableSet D := MeasurableSet.disjointed (measurableSet_spanningSets μ) n
    have hD_fin : μ D < ⊤ :=
      (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
    have h_eq : ∫⁻ z in D, w z ∂μ = ∫⁻ _ in D, sigmaFiniteWeightCoeff μ n ∂μ :=
      setLIntegral_congr_fun hD_meas fun z hz => by
        dsimp only [w, sigmaFiniteWeight]; rw [(spanningSetsIndex_eq_iff μ).2 hz]
    rw [h_eq, setLIntegral_const]
    dsimp only [sigmaFiniteWeightCoeff]
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero n (by norm_num)))
        (Or.inl (ENNReal.pow_ne_top (by norm_num))),
      mul_assoc, ← ENNReal.inv_pow]
    have h_le_one : (μ D + 1)⁻¹ * μ D ≤ 1 := by
      calc (μ D + 1)⁻¹ * μ D
        _ ≤ (μ D + 1)⁻¹ * (μ D + 1) := mul_le_mul_of_nonneg_left le_self_add zero_le
        _ = 1 := ENNReal.inv_mul_cancel (by simp)
          (ENNReal.add_ne_top.2 ⟨hD_fin.ne, ENNReal.one_ne_top⟩)
    exact (mul_le_mul_of_nonneg_left h_le_one zero_le).trans_eq (mul_one _)
  refine (tsum_le_tsum h_term).trans_lt ?_
  rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
  norm_num

private lemma map_withDensity_ac {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {π : Z → Y} (hπ : Measurable π) {μ : Measure Z} {ν : Measure Y}
    (w : Z → ℝ≥0∞) (hπ_ac : μ.map π ≪ ν) : (μ.withDensity w).map π ≪ ν := fun s hs => by
  obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null (hπ_ac hs)
  rw [Measure.map_apply hπ ht_meas] at ht_null
  have h_wd_null : (μ.withDensity w).map π t = 0 := by
    rw [Measure.map_apply hπ ht_meas]
    exact withDensity_absolutelyContinuous μ w ht_null
  exact le_antisymm ((measure_mono hst).trans_eq h_wd_null) bot_le

/-- Simmons conditional measure kernel for `σ`-finite Borel measures `μ` on standard Borel `Z`
and `ν` on `Y`, obtained by weighting `μ` into a finite measure with `sigmaFiniteWeight μ` and
unweighting `simmonsFiniteKernel` by `(sigmaFiniteWeight μ)⁻¹`. -/
noncomputable def simmonsDisintegrationKernel {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y]
    (π : Z → Y) (μ : Measure Z) (ν : Measure Y) [SigmaFinite μ] : Kernel Y Z :=
  have _ : IsFiniteMeasure (μ.withDensity (sigmaFiniteWeight μ)) :=
    isFiniteMeasure_withDensity_sigmaFiniteWeight μ
  kernelWithDensityRight (simmonsFiniteKernel π (μ.withDensity (sigmaFiniteWeight μ)) ν)
    (fun z => (sigmaFiniteWeight μ z)⁻¹) (measurable_sigmaFiniteWeight μ).inv

/-- Full `σ`-finite Simmons disintegration theorem: given measurable `π : Z → Y` from a nonempty
standard Borel space `Z` to a measurable space `Y` with measurable singletons, `σ`-finite `μ` on
`Z`, and `σ`-finite `ν` on `Y` with `μ.map π ≪ ν`, `simmonsDisintegrationKernel π μ ν` is
supported `ν`-almost-everywhere on fibers `π ⁻¹' {y}` and disintegrates `μ` against `ν`. -/
theorem simmonsDisintegration {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y] [MeasurableEq Y]
    {π : Z → Y} (hπ : Measurable π) (μ : Measure Z) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (hπ_ac : μ.map π ≪ ν) :
    (∀ᵐ y ∂ν, simmonsDisintegrationKernel π μ ν y (π ⁻¹' {y})ᶜ = 0) ∧
      (∀ B : Set Z, MeasurableSet B →
        μ B = ∫⁻ y, simmonsDisintegrationKernel π μ ν y B ∂ν) := by
  let w := sigmaFiniteWeight μ
  have hw_meas : Measurable w := measurable_sigmaFiniteWeight μ
  let _ : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity_sigmaFiniteWeight μ
  let μ₀ := μ.withDensity w
  let κ₀ := simmonsFiniteKernel π μ₀ ν
  obtain ⟨hκ₀_supp, hκ₀_dis⟩ :=
    simmonsDisintegration_of_isFiniteMeasure hπ μ₀ ν (map_withDensity_ac hπ w hπ_ac)
  have h_bind₀ : ν.bind κ₀ = μ₀ := by
    ext E hE; rw [Measure.bind_apply hE κ₀.measurable.aemeasurable, hκ₀_dis E hE]
  refine ⟨?_, fun B hB => ?_⟩
  · filter_upwards [hκ₀_supp] with y hy
    change ((κ₀ y).withDensity (fun z => (w z)⁻¹)) (π ⁻¹' {y})ᶜ = 0
    exact withDensity_absolutelyContinuous (κ₀ y) _ hy
  · have h_rhs : ∫⁻ y, simmonsDisintegrationKernel π μ ν y B ∂ν =
        ∫⁻ z, B.indicator (fun z => (w z)⁻¹) z ∂μ₀ := by
      calc ∫⁻ y, simmonsDisintegrationKernel π μ ν y B ∂ν
        _ = ∫⁻ y, ∫⁻ z, B.indicator (fun z => (w z)⁻¹) z ∂(κ₀ y) ∂ν := by
          refine lintegral_congr fun y => ?_
          change ((κ₀ y).withDensity (fun z => (w z)⁻¹)) B = _
          rw [withDensity_apply _ hB, lintegral_indicator hB]
        _ = ∫⁻ z, B.indicator (fun z => (w z)⁻¹) z ∂(ν.bind κ₀) :=
          (Measure.lintegral_bind κ₀.measurable.aemeasurable
            (hw_meas.inv.indicator hB).aemeasurable).symm
        _ = ∫⁻ z, B.indicator (fun z => (w z)⁻¹) z ∂μ₀ := by rw [h_bind₀]
    rw [h_rhs, lintegral_indicator hB, ← withDensity_apply _ hB,
      withDensity_inv_same hw_meas (ae_of_all _ (sigmaFiniteWeight_ne_zero μ))
        (ae_of_all _ (sigmaFiniteWeight_ne_top μ))]

/-- `ν`-almost-everywhere uniqueness in the `σ`-finite Simmons disintegration theorem: any kernel
`κ' : Kernel Y Z` supported `ν`-a.e. on `π ⁻¹' {y}` that disintegrates `μ` against `ν` agrees
`ν`-a.e. with `simmonsDisintegrationKernel π μ ν`. -/
theorem simmonsDisintegration_unique {Z Y : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y] [MeasurableEq Y]
    {π : Z → Y} (hπ : Measurable π) (μ : Measure Z) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (hπ_ac : μ.map π ≪ ν) (κ' : Kernel Y Z)
    (hκ'_supp : ∀ᵐ y ∂ν, κ' y (π ⁻¹' {y})ᶜ = 0)
    (hκ'_dis : ∀ B : Set Z, MeasurableSet B → μ B = ∫⁻ y, κ' y B ∂ν) :
    κ' =ᵐ[ν] simmonsDisintegrationKernel π μ ν := by
  let w := sigmaFiniteWeight μ
  have hw_meas : Measurable w := measurable_sigmaFiniteWeight μ
  let _ : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity_sigmaFiniteWeight μ
  let μ₀ := μ.withDensity w
  let κ₀ := simmonsFiniteKernel π μ₀ ν
  let κ'₀ := kernelWithDensityRight κ' w hw_meas
  have h_bind' : ν.bind κ' = μ := by
    ext E hE; rw [Measure.bind_apply hE κ'.measurable.aemeasurable, hκ'_dis E hE]
  have hκ'₀_supp : ∀ᵐ y ∂ν, κ'₀ y (π ⁻¹' {y})ᶜ = 0 := by
    filter_upwards [hκ'_supp] with y hy
    exact withDensity_absolutelyContinuous (κ' y) w hy
  have hκ'₀_dis : ∀ B : Set Z, MeasurableSet B → μ₀ B = ∫⁻ y, κ'₀ y B ∂ν := fun B hB => by
    calc μ₀ B
      _ = ∫⁻ z, B.indicator w z ∂μ := by rw [withDensity_apply _ hB, lintegral_indicator hB]
      _ = ∫⁻ z, B.indicator w z ∂(ν.bind κ') := by rw [h_bind']
      _ = ∫⁻ y, ∫⁻ z, B.indicator w z ∂(κ' y) ∂ν :=
        Measure.lintegral_bind κ'.measurable.aemeasurable (hw_meas.indicator hB).aemeasurable
      _ = ∫⁻ y, κ'₀ y B ∂ν := by
        refine lintegral_congr fun y => ?_
        rw [kernelWithDensityRight_apply, withDensity_apply _ hB, lintegral_indicator hB]
  filter_upwards [simmonsDisintegration_unique_of_isFiniteMeasure hπ μ₀ ν
    (map_withDensity_ac hπ w hπ_ac) κ'₀ hκ'₀_supp hκ'₀_dis] with y hy
  have h_inv : ((κ' y).withDensity w).withDensity (fun z => (w z)⁻¹) = κ' y :=
    withDensity_inv_same hw_meas (ae_of_all _ (sigmaFiniteWeight_ne_zero μ))
      (ae_of_all _ (sigmaFiniteWeight_ne_top μ))
  change κ' y = (κ₀ y).withDensity (fun z => (w z)⁻¹)
  rw [← h_inv]; exact congrArg (fun η : Measure Z => η.withDensity (fun z => (w z)⁻¹)) hy

/-- Disintegration of a finite Borel measure `p` on `B.X × B.X` supported on `B.E` into its
first-coordinate projection `p.fst` and vertical conditional kernel `p.condKernel`. -/
theorem remark_edge_disintegration (B : StationaryMeasurableBratteli)
    (p : Measure (B.X × B.X)) [IsFiniteMeasure p] (hpE : p B.Eᶜ = 0) :
    p.fst ⊗ₘ p.condKernel = p ∧ ∀ᵐ x ∂p.fst, p.condKernel x {y | (x, y) ∉ B.E} = 0 := by
  refine ⟨p.disintegrate p.condKernel, ?_⟩
  have h_ae : ∀ᵐ e ∂(p.fst ⊗ₘ p.condKernel), e ∈ B.E := by
    rw [p.disintegrate p.condKernel, ae_iff]; simpa [Set.compl_def] using hpE
  filter_upwards [(Measure.ae_compProd_iff B.measurableSet_E).1 h_ae] with x hx; exact ae_iff.1 hx

/-- Disintegration of any `σ`-finite path-space measure `m` on `B.MPathSpace` with respect to the
edge-cylinder partition `ξ = {B.rangeEdge e | e ∈ B.E}` and a `σ`-finite measure `p` on
`B.X × B.X` satisfying `m.map B.firstEdge ≪ p`, together with `p`-a.e. uniqueness. -/
theorem pathSpace_xi_disintegration (B : StationaryMeasurableBratteli)
    (m : Measure B.MPathSpace) (p : Measure (B.X × B.X))
    [SigmaFinite m] [SigmaFinite p] (hm_ac : m.map B.firstEdge ≪ p) :
    let mEdge := simmonsDisintegrationKernel B.firstEdge m p
    (∀ᵐ e ∂p, mEdge e (B.rangeEdge e)ᶜ = 0) ∧
      (∀ A : Set B.MPathSpace, MeasurableSet A → m A = ∫⁻ e, mEdge e A ∂p) ∧
      (∀ κ' : Kernel (B.X × B.X) B.MPathSpace,
        (∀ᵐ e ∂p, κ' e (B.rangeEdge e)ᶜ = 0) →
        (∀ A : Set B.MPathSpace, MeasurableSet A → m A = ∫⁻ e, κ' e A ∂p) →
        κ' =ᵐ[p] mEdge) := by
  intro mEdge
  obtain ⟨hsupp, hdis⟩ := simmonsDisintegration B.measurable_firstEdge m p hm_ac
  simp_rw [B.preimage_firstEdge_singleton] at hsupp
  refine ⟨hsupp, hdis, fun κ' hκ'_supp hκ'_dis => ?_⟩
  refine simmonsDisintegration_unique B.measurable_firstEdge m p hm_ac κ' ?_ hκ'_dis
  simpa only [B.preimage_firstEdge_singleton] using hκ'_supp

end Papers.arxiv_2210_14059

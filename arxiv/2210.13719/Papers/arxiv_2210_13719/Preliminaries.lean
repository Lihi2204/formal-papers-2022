module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, Nan Wang,
   "Devaney Chaos on a Set-valued Map and Its Inverse Limit", arXiv:2210.13719,
   https://arxiv.org/abs/2210.13719, DOI: https://doi.org/10.1016/j.chaos.2023.113454. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.Topological.SetValued.Chaos
public import PaperLib.Dynamics.Topological.SetValued.Defs
public import PaperLib.Dynamics.Topological.SetValued.InverseLimit
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Preliminaries on Set-Valued Dynamical Systems and Generalized Inverse Limits

This module formalizes Section 2 of *Devaney Chaos on a Set-valued Map and Its
Inverse Limit* (`arXiv:2210.13719v1`) by Yingcui Zhao, Lidong Wang, and Nan Wang:

1. **Single-valued preliminaries**: positive topological transitivity
   (`Dynamics.IsPositivelyTransitive`), positive topological exactness
   (`Papers.arxiv_2210_13719.IsPositivelyExact`, bridged to `Dynamics.IsTopologicallyExact` on
   nontrivial $T_1$ spaces), periodic points (`Function.periodicPts`), minimal period
   (`Function.minimalPeriod`), sensitivity (`Dynamics.IsSensitive`), positive
   Devaney chaos (`Dynamics.IsPositivelyDevaneyChaotic`), and Banks's redundancy theorem
   (`Papers.arxiv_2210_13719.isDevaneyChaotic_iff_of_continuous`).
2. **Hyperspace $2^X$ and set-valued dynamical systems**: Mathlib's Hausdorff-metric hyperspace
   `TopologicalSpace.Closeds X` / `TopologicalSpace.NonemptyCompacts X`, upper and lower
   hemicontinuity (`UpperHemicontinuous`, `UpperHemicontinuousAt`, `LowerHemicontinuous`,
   `LowerHemicontinuousAt`), set-valued dynamical systems on compact metric spaces
   (`Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem`), iterated maps $F^k$
   (`SetValuedMap.iterate`), set-valued inverses $F^{-1}$ (`SetValuedMap.inv`, Definition 2.1),
   and the open-preimage characterization of lower semicontinuity (Proposition 2.2).
3. **Generalized inverse limits and orbits**: Mahavier's inverse limit space $\varprojlim F$
   (`SetValuedMap.InverseLimit`), shift map $\sigma$ (`SetValuedMap.shift`), discounted metric
   $\rho(x, y) = \sum_{i=0}^\infty d(x_i, y_i) / 2^i$ (`SetValuedMap.discountedDist`,
   `SetValuedMap.instMetricSpaceInverseLimit`), and forward orbits (`SetValuedMap.IsOrbit`,
   Definition 2.3).

## Main declarations

- `Papers.arxiv_2210_13719.IsPositivelyExact`,
  `Papers.arxiv_2210_13719.IsPositivelyExact.isPositivelyTransitive`,
  `Papers.arxiv_2210_13719.isPositivelyExact_iff_isTopologicallyExact`,
  `Papers.arxiv_2210_13719.isDevaneyChaotic_iff_of_continuous`: single-valued exactness and
  Devaney/Banks bridges.
- `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem`,
  `Papers.arxiv_2210_13719.isSetValuedDynamicalSystem_def`,
  `Papers.arxiv_2210_13719.isSetValuedDynamicalSystem_iff`,
  `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.isCompact_apply`,
  `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.toNonemptyCompacts`,
  `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.isClosed_graph`,
  `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.compactSpace_inverseLimit`: standing
  compact-metric set-valued dynamical system predicate and hyperspace/inverse-limit properties.
- `Papers.arxiv_2210_13719.prop1_isLowerSemicontinuous_iff_isOpen_preimage`: Proposition 2.2.

## Source correspondence

- `bjourdoc.tex` (`\label{sec2}`, lines 154–203):
  - Single-valued transitivity, exactness, periodic points, sensitivity, Devaney chaos, and Banks
    note (lines 157–173): `Dynamics.IsPositivelyTransitive`,
    `Papers.arxiv_2210_13719.IsPositivelyExact`,
    `Papers.arxiv_2210_13719.IsPositivelyExact.isPositivelyTransitive`,
    `Papers.arxiv_2210_13719.isPositivelyExact_iff_isTopologicallyExact`, `Function.periodicPts`,
    `Function.minimalPeriod`, `Dynamics.IsSensitive`,
    `Dynamics.IsPositivelyDevaneyChaotic`,
    `Papers.arxiv_2210_13719.isDevaneyChaotic_iff_of_continuous`.
  - Set-valued maps, semicontinuity, and $F^k$ (lines 175–182):
    `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem`,
    `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.toNonemptyCompacts`,
    `SetValuedMap.iterate`,
    `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.iterate_succ_eq_biUnion`.
  - `\label{defin1}` (lines 183–186): `SetValuedMap.inv`,
    `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.inv_of_surjective`.
  - `\label{prop1}` (lines 187–194):
    `Papers.arxiv_2210_13719.prop1_isLowerSemicontinuous_iff_isOpen_preimage`.
  - Generalized inverse limit, shift map, and metric $\rho$ (lines 196–198):
    `SetValuedMap.InverseLimit`, `SetValuedMap.shift`, `SetValuedMap.discountedDist`,
    `SetValuedMap.instMetricSpaceInverseLimit`,
    `Papers.arxiv_2210_13719.discountedDist_le_two_of_diam_le_one`.
  - `\label{defin2}` (lines 200–203): `SetValuedMap.IsOrbit`,
    `Papers.arxiv_2210_13719.exists_multiple_orbits`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13719

open Filter Set Topology

/-! ### Single-valued exactness and Banks equivalence -/

section SingleValuedPreliminaries

open Dynamics

/-- A map `f : X → X` on a topological space is positively exact (`n ∈ ℤ⁺`, line 162) if every
nonempty open subset `U ⊆ X` satisfies `f^[n] '' U = Set.univ` for some `n ≥ 1`. -/
def IsPositivelyExact {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ f^[n] '' U = Set.univ

/-- Definitional unfolding of `Papers.arxiv_2210_13719.IsPositivelyExact`. -/
lemma isPositivelyExact_def {X : Type*} [TopologicalSpace X] (f : X → X) :
    IsPositivelyExact f =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ f^[n] '' U = Set.univ) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2210_13719.IsPositivelyExact`. -/
@[simp, grind =]
lemma isPositivelyExact_iff {X : Type*} [TopologicalSpace X] {f : X → X} :
    IsPositivelyExact f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ f^[n] '' U = Set.univ :=
  Iff.rfl

/-- Every positively exact map is positively topologically transitive. -/
theorem IsPositivelyExact.isPositivelyTransitive {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : IsPositivelyExact f) : IsPositivelyTransitive f := by
  intro U V hU hUne _ hVne
  obtain ⟨n, hn, huniv⟩ := hf U hU hUne
  refine ⟨n, hn, ?_⟩
  rw [huniv, Set.univ_inter]
  exact hVne

/-- On a nontrivial $T_1$ space, positive exactness (`n ≥ 1`) coincides with
`Dynamics.IsTopologicallyExact` (`n : ℕ`). -/
theorem isPositivelyExact_iff_isTopologicallyExact {X : Type*} [TopologicalSpace X] [T1Space X]
    [Nontrivial X] {f : X → X} :
    IsPositivelyExact f ↔ IsTopologicallyExact f := by
  constructor
  · intro hf U hU hUne
    obtain ⟨n, _, huniv⟩ := hf U hU hUne
    exact ⟨n, huniv⟩
  · intro hf U hU ⟨u, hu⟩
    by_cases hUu : U = Set.univ
    · subst hUu
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      obtain ⟨m, hm⟩ := hf ({x}ᶜ) isClosed_singleton.isOpen_compl ⟨y, hxy.symm⟩
      have hm1 : 1 ≤ m := by
        rcases m with _ | m
        · exfalso
          simp only [Function.iterate_zero, Set.image_id] at hm
          have hx : x ∈ ({x}ᶜ : Set X) := hm ▸ Set.mem_univ x
          exact hx rfl
        · exact Nat.succ_pos m
      refine ⟨m, hm1, Set.Subset.antisymm (Set.subset_univ _) ?_⟩
      conv_lhs => rw [← hm]
      exact Set.image_mono (Set.subset_univ _)
    · obtain ⟨n, hn⟩ := hf U hU ⟨u, hu⟩
      have hn1 : 1 ≤ n := by
        rcases n with _ | n
        · simp only [Function.iterate_zero, Set.image_id] at hn
          exact absurd hn hUu
        · exact Nat.succ_pos n
      exact ⟨n, hn1, hn⟩

/-- **Banks's characterization of Devaney chaos** (line 173): on an infinite metric space `X`, a
continuous map `f : X → X` is positively Devaney chaotic if and only if it is positively
topologically transitive and has dense periodic points. -/
theorem isDevaneyChaotic_iff_of_continuous {X : Type*} [MetricSpace X] [Infinite X] {f : X → X}
    (hf : Continuous f) :
    IsPositivelyDevaneyChaotic f ↔ IsPositivelyTransitive f ∧ Dense (Function.periodicPts f) :=
  ⟨fun h ↦ ⟨h.isPositivelyTransitive, h.dense_periodicPts⟩,
    fun ⟨htr, hdense⟩ ↦ ⟨htr, hdense, isSensitive_of_isPositivelyTransitive hf htr hdense⟩⟩

end SingleValuedPreliminaries

/-! ### Standing set-valued dynamical system predicate, Proposition 2.2, and inverse-limit bounds -/

section StandingSetValuedSystem

open SetValuedMap

/-- Standing set-valued dynamical system structure of `arXiv:2210.13719v1` (lines 175–182): on a
compact metric space `X`, a map `F : X → Set X` has nonempty closed values ($F : X \to 2^X$) and is
upper hemicontinuous everywhere. -/
structure IsSetValuedDynamicalSystem {X : Type*} [TopologicalSpace X] (F : X → Set X) : Prop where
  /-- Every value `F x` is nonempty ($F(x) \in 2^X$). -/
  nonempty_apply : ∀ x : X, (F x).Nonempty
  /-- Every value `F x` is closed ($F(x) \in 2^X$). -/
  isClosed_apply : ∀ x : X, IsClosed (F x)
  /-- `F` is upper hemicontinuous at every point of `X`. -/
  upperSemicontinuous : UpperHemicontinuous F

/-- Logical characterization of `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem`. -/
lemma isSetValuedDynamicalSystem_iff {X : Type*} [TopologicalSpace X] {F : X → Set X} :
    IsSetValuedDynamicalSystem F ↔
      (∀ x : X, (F x).Nonempty) ∧ (∀ x : X, IsClosed (F x)) ∧ UpperHemicontinuous F :=
  ⟨fun h ↦ ⟨h.nonempty_apply, h.isClosed_apply, h.upperSemicontinuous⟩,
    fun ⟨hne, hcl, husc⟩ ↦ ⟨hne, hcl, husc⟩⟩

/-- Equality characterization of `Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem`. -/
lemma isSetValuedDynamicalSystem_def {X : Type*} [TopologicalSpace X] (F : X → Set X) :
    IsSetValuedDynamicalSystem F =
      ((∀ x : X, (F x).Nonempty) ∧ (∀ x : X, IsClosed (F x)) ∧ UpperHemicontinuous F) :=
  propext isSetValuedDynamicalSystem_iff

/-- On a compact space, every fiber of a set-valued dynamical system is compact. -/
lemma IsSetValuedDynamicalSystem.isCompact_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → Set X} (hF : IsSetValuedDynamicalSystem F) (x : X) :
    IsCompact (F x) :=
  (hF.isClosed_apply x).isCompact

/-- Canonical hyperspace map `X → TopologicalSpace.NonemptyCompacts X` ($F : X \to 2^X$, equipped
with Mathlib's Hausdorff metric on compact metric spaces) associated to a set-valued dynamical
system on a compact space. -/
def IsSetValuedDynamicalSystem.toNonemptyCompacts {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → Set X} (hF : IsSetValuedDynamicalSystem F) (x : X) :
    TopologicalSpace.NonemptyCompacts X :=
  ⟨⟨F x, hF.isCompact_apply x⟩, hF.nonempty_apply x⟩

/-- Carrier evaluation of
`Papers.arxiv_2210_13719.IsSetValuedDynamicalSystem.toNonemptyCompacts`. -/
@[simp]
lemma IsSetValuedDynamicalSystem.coe_toNonemptyCompacts {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {F : X → Set X} (hF : IsSetValuedDynamicalSystem F) (x : X) :
    (hF.toNonemptyCompacts x : Set X) = F x :=
  rfl

/-- On a compact Hausdorff space, the graph of a set-valued dynamical system is closed. -/
theorem IsSetValuedDynamicalSystem.isClosed_graph {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {F : X → Set X} (hF : IsSetValuedDynamicalSystem F) :
    IsClosed (graph F) :=
  isClosed_graph_of_upperHemicontinuous hF.upperSemicontinuous hF.isCompact_apply

/-- On a compact Hausdorff space, the generalized inverse limit `SetValuedMap.InverseLimit F` of a
set-valued dynamical system is compact. -/
theorem IsSetValuedDynamicalSystem.compactSpace_inverseLimit {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : X → Set X} (hF : IsSetValuedDynamicalSystem F) :
    CompactSpace (InverseLimit F) :=
  compactSpace_inverseLimit_of_upperHemicontinuous hF.upperSemicontinuous hF.isClosed_apply

/-- Recursive biUnion formula $F^k(x) = \bigcup_{y \in F^{k-1}(x)} F(y)$ for $k \ge 1$ (line 182)
together with nonemptiness and closedness of every iterate $F^k(x) \in 2^X$. -/
theorem IsSetValuedDynamicalSystem.iterate_succ_eq_biUnion {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : X → Set X} (hF : IsSetValuedDynamicalSystem F)
    (k : ℕ) (x : X) :
    iterate F (k + 1) x = (⋃ y ∈ iterate F k x, F y) ∧
      (iterate F (k + 1) x).Nonempty ∧
      IsClosed (iterate F (k + 1) x) :=
  ⟨rfl, nonempty_iterate hF.nonempty_apply (k + 1) x,
    isClosed_iterate_of_upperHemicontinuous hF.upperSemicontinuous hF.isCompact_apply (k + 1) x⟩

/-- When $F(X) = X$ on a compact Hausdorff space, the inverse map $F^{-1}$ is itself a set-valued
dynamical system ($F^{-1} : X \to 2^X$ with upper hemicontinuity). -/
theorem IsSetValuedDynamicalSystem.inv_of_surjective {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : X → Set X} (hF : IsSetValuedDynamicalSystem F)
    (hsurj : SetValuedMap.image F Set.univ = Set.univ) :
    IsSetValuedDynamicalSystem (inv F) := by
  obtain ⟨husc_inv, hcomp_inv⟩ := upperHemicontinuous_inv_of_isClosed_graph hF.isClosed_graph
  refine ⟨fun y ↦ ?_, fun y ↦ (hcomp_inv y).isClosed, husc_inv⟩
  have hy : y ∈ SetValuedMap.image F Set.univ := by rw [hsurj]; exact Set.mem_univ y
  obtain ⟨x, _, hyx⟩ := mem_image_iff.mp hy
  exact ⟨x, hyx⟩

/-- Every continuous single-valued map `f : X → X` on a $T_1$ space induces a set-valued
dynamical system `x ↦ {f x}`. -/
theorem isSetValuedDynamicalSystem_singleton {X : Type*} [TopologicalSpace X] [T1Space X]
    {f : X → X} (hf : Continuous f) :
    IsSetValuedDynamicalSystem (fun x ↦ {f x}) :=
  ⟨fun x ↦ ⟨f x, rfl⟩, fun _ ↦ isClosed_singleton, hf.upperHemicontinuous⟩

/-- For any set-valued map $F : X \to \mathcal{P}(Y)$ between topological spaces, lower
hemicontinuity of $F$ is equivalent to $F^{-1}(U) = \bigcup_{y \in U} F^{-1}(y) =
\{x \in X \mid F(x) \cap U \neq \emptyset\}$ being open for every open subset $U \subseteq Y$. -/
theorem prop1_isLowerSemicontinuous_iff_isOpen_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (F : X → Set Y) :
    LowerHemicontinuous F ↔
      ∀ ⦃U : Set Y⦄, IsOpen U → IsOpen (SetValuedMap.image (inv F) U) :=
  lowerHemicontinuous_iff_isOpen_image_inv

/-- Under the normalization $\mathrm{diam}(X) \le 1$ (line 197), the discounted distance on
`ℕ → X` and `SetValuedMap.InverseLimit F` is bounded above by $2$. -/
theorem discountedDist_le_two_of_diam_le_one {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1) (x y : ℕ → X) :
    discountedDist x y ≤ 2 := by
  have hdom : ∀ i : ℕ, dist (x i) (y i) / (2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ i := fun i ↦ by
    rw [one_div_pow]
    gcongr
    exact (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _)).trans hdiam
  calc
    discountedDist x y ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
      (summable_discountedDist x y).tsum_le_tsum hdom summable_geometric_two
    _ = 2 := tsum_geometric_two

/-- Non-uniqueness of set-valued orbits (Section 2, lines 199–203): on `Set.Icc (0 : ℝ) 1`, there
exists a set-valued dynamical system `F` and an initial point admitting distinct forward orbits. -/
theorem exists_multiple_orbits :
    ∃ (F : Icc (0 : ℝ) 1 → Set (Icc (0 : ℝ) 1)) (x : Icc (0 : ℝ) 1) (s₁ s₂ : ℕ → Icc (0 : ℝ) 1),
      IsSetValuedDynamicalSystem F ∧ IsOrbit F x s₁ ∧ IsOrbit F x s₂ ∧ s₁ ≠ s₂ := by
  let p₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let p₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let F : Icc (0 : ℝ) 1 → Set (Icc (0 : ℝ) 1) := fun _ ↦ Set.univ
  refine ⟨F, p₀, fun _ ↦ p₀, fun n ↦ if n = 0 then p₀ else p₁,
    ⟨fun _ ↦ ⟨p₀, Set.mem_univ _⟩, fun _ ↦ isClosed_univ, upperHemicontinuous_const Set.univ⟩,
    ⟨rfl, fun _ ↦ Set.mem_univ _⟩,
    ⟨rfl, fun _ ↦ Set.mem_univ _⟩,
    fun h ↦ ?_⟩
  have h1 : p₀ = p₁ := by simpa using congrFun h 1
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h1
  norm_num at h01

end StandingSetValuedSystem

end Papers.arxiv_2210_13719

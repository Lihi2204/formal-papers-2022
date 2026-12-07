module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Ferber, Taoan Huang, Daochen Zha,
   Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian, "SurCo: Learning Linear
   Surrogates For Combinatorial Nonlinear Optimization Problems", arXiv:2210.12547 (v2),
   https://arxiv.org/abs/2210.12547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Connected Components and Infinite Lipschitz Constants

This module formalizes Section 4.2 (, the integer-programming
specialization, and the concrete 2D example) and the third proof of Appendix A in Ferber et al.,
*SurCo: Learning Linear Surrogates For Combinatorial Nonlinear Optimization Problems*
(`arXiv:2210.12547v2`).

## Main declarations

- `numConnectedComponents`: number of connected components
  `κ(S) = ENat.card (ConnectedComponents S)`.
- `componentInterDist`: minimal distance `d_min` between distinct connected components of `S`,
  guarded by `bddBelow_componentInterDistSet` and
  `nonempty_componentInterDistSet_of_one_lt_numConnectedComponents`.
- `HasInfiniteLipschitzOn`: predicate stating that `φ` has no finite Lipschitz constant on `Y`,
  with equivalences `hasInfiniteLipschitzOn_iff_forall_real` and
  `hasInfiniteLipschitzOn_iff_sInf_eq_top`.
- `numConnectedComponents_image_le_of_continuousOn`: continuous maps do not increase the number
  of connected components (`κ(φ(Y)) ≤ κ(Y)`).
- `infiniteLipschitz_of_lt_numConnectedComponents`,
  `infiniteLipschitz_of_lt_numConnectedComponentsNat`: Theorem
  (generalized to drop `d_min > 0` qualitatively), showing that `κ(φ(Y)) > κ(Y)` implies `φ` has
  infinite Lipschitz constant on `Y`.
- `exists_pair_dist_ge_componentInterDist_of_lipschitz_curve`,
  `infiniteLipschitz_of_componentInterDist_pos_of_convex`: repaired quantitative Appendix A
  supremum-dichotomy jump bound using `d_min > 0` along Lipschitz paths and convex domains.
- `one_le_componentInterDist_of_subset_intPoints`,
  `infiniteLipschitz_of_intPoints_of_isConnected`: integer-programming specialization
  (`04_theoretical_understandings.tex:102-103`), proving `d_min ≥ 1` and infinite Lipschitz
  constant for non-constant integer-valued solution mappings on connected domains.
- `twoDimExampleDomain`, `twoDimExampleFeasible`, `twoDimExampleObj`, `twoDimExampleSurrogate`,
  `lipschitzWith_twoDimExampleSurrogate`, `twoDimExample_unique_opt_left`,
  `twoDimExample_unique_opt_right`, `twoDimExample_infiniteLipschitz`: the concrete 2D example on
  `Y = [0, π / 2]` and `Ω = conv{(0, 0), (1, 0), (0, 1)}`.

## Source correspondence

- Section 4.2 Theorem & Appendix A (`04_theoretical_understandings.tex:96-99`,
  `00_main.tex:317-340`, ): `numConnectedComponents`,
  `componentInterDist`, `HasInfiniteLipschitzOn`,
  `numConnectedComponents_image_le_of_continuousOn`,
  `infiniteLipschitz_of_lt_numConnectedComponents`,
  `infiniteLipschitz_of_lt_numConnectedComponentsNat`,
  `exists_pair_dist_ge_componentInterDist_of_lipschitz_curve`,
  `infiniteLipschitz_of_componentInterDist_pos_of_convex`.
- Section 4.2 Integer Programming Application (`04_theoretical_understandings.tex:102-103`):
  `one_le_componentInterDist_of_subset_intPoints`,
  `infiniteLipschitz_of_intPoints_of_isConnected`.
- Section 4.2 Concrete 2D Example (`04_theoretical_understandings.tex:106`):
  `twoDimExampleDomain`, `twoDimExampleFeasible`, `mem_twoDimExampleFeasible_iff`,
  `twoDimExampleObj`, `twoDimExampleSurrogate`, `lipschitzWith_twoDimExampleSurrogate`,
  `twoDimExample_unique_opt_left`, `twoDimExample_unique_opt_right`,
  `twoDimExample_infiniteLipschitz`.

## Formalization Notes

See `README.md#formalization-notes` and `Counterexamples.lean`:
1. In `04_theoretical_understandings.tex:106`, the concrete 2D example is stated under the
   paper's minimization convention (`02_problem.tex:22`), under which `(0, 0)` minimizes
   `f(x; y) ≥ 0`; here we formalize the intended maximization problem `max_{x ∈ Ω} f(x; y)`
   (equivalently minimizing `-f(x; y)` with surrogate cost `-(cos y, sin y)`).
2. In `00_main.tex:330-338`, the Appendix A proof of  invokes path
   connectivity of general connected components, strict inequality `t₀ < 1` for the exit supremum,
   and local Lipschitz continuity of arbitrary continuous curves; here we prove both the general
   topological statement unconditionally (`infiniteLipschitz_of_lt_numConnectedComponents`) and
   the repaired `t₀ = 1` vs. `t₀ < 1` quantitative supremum dichotomy along Lipschitz curves
   (`exists_pair_dist_ge_componentInterDist_of_lipschitz_curve`).
-/

public section

namespace Papers.arxiv_2210_12547

open Set Topology
open scoped NNReal ENNReal InnerProductSpace

section ConnectedComponentsTheorem

/-- Number of connected components `κ(S)` of a subset `S` of a topological space, measured in
`ℕ∞`. -/
noncomputable def numConnectedComponents {X : Type*} [TopologicalSpace X] (S : Set X) : ℕ∞ :=
  ENat.card (ConnectedComponents S)

/-- Unfolding lemma for `numConnectedComponents`. -/
lemma numConnectedComponents_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    numConnectedComponents S = ENat.card (ConnectedComponents S) := by
  unfold numConnectedComponents; rfl

/-- Finite natural-number count of connected components when `ConnectedComponents S` is finite. -/
noncomputable def numConnectedComponentsNat {X : Type*} [TopologicalSpace X] (S : Set X) : ℕ :=
  Nat.card (ConnectedComponents S)

/-- Unfolding lemma for `numConnectedComponentsNat`. -/
lemma numConnectedComponentsNat_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    numConnectedComponentsNat S = Nat.card (ConnectedComponents S) := by
  unfold numConnectedComponentsNat; rfl

/-- Set of pairwise distances between points belonging to distinct connected components of `S`. -/
def componentInterDistSet {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) : Set ℝ :=
  {d : ℝ | ∃ u v : S,
    (ConnectedComponents.mk u : ConnectedComponents S) ≠ ConnectedComponents.mk v ∧
      d = dist u.1 v.1}

/-- Unfolding lemma for `componentInterDistSet`. -/
lemma componentInterDistSet_def {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) :
    componentInterDistSet S =
      {d : ℝ | ∃ u v : S,
        (ConnectedComponents.mk u : ConnectedComponents S) ≠ ConnectedComponents.mk v ∧
          d = dist u.1 v.1} := by
  unfold componentInterDistSet; rfl

@[simp]
lemma mem_componentInterDistSet_iff {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) (d : ℝ) :
    d ∈ componentInterDistSet S ↔
      ∃ u v : S,
        (ConnectedComponents.mk u : ConnectedComponents S) ≠ ConnectedComponents.mk v ∧
          d = dist u.1 v.1 :=
  Iff.rfl

/-- Minimal distance `d_min` between distinct connected components of `S` in a pseudo-metric
space: `sInf (componentInterDistSet S)`. -/
noncomputable def componentInterDist {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) : ℝ :=
  sInf (componentInterDistSet S)

/-- Unfolding lemma for `componentInterDist`. -/
lemma componentInterDist_def {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) :
    componentInterDist S = sInf (componentInterDistSet S) := by
  unfold componentInterDist; rfl

/-- `componentInterDistSet S` is bounded below by `0`. -/
lemma bddBelow_componentInterDistSet {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) :
    BddBelow (componentInterDistSet S) := by
  refine ⟨0, ?_⟩
  rintro d ⟨u, v, _, rfl⟩
  exact dist_nonneg

/-- Whenever `S` has more than one connected component (`1 < numConnectedComponents S`),
`componentInterDistSet S` is nonempty, guarding `sInf` against empty-set defaults. -/
lemma nonempty_componentInterDistSet_of_one_lt_numConnectedComponents
    {Z : Type*} [PseudoMetricSpace Z] {S : Set Z}
    (h : 1 < numConnectedComponents S) :
    (componentInterDistSet S).Nonempty := by
  have hnt : Nontrivial (ConnectedComponents S) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hle : numConnectedComponents S ≤ 1 := by
      unfold numConnectedComponents
      exact (ENat.card_le_one_iff_subsingleton _).mpr hsub
    exact (not_lt_of_ge hle) h
  obtain ⟨c₁, c₂, hc⟩ := hnt
  obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe c₁
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c₂
  exact ⟨dist u.1 v.1, u, v, hc, rfl⟩

/-- `componentInterDist S` is always nonnegative. -/
lemma componentInterDist_nonneg {Z : Type*} [PseudoMetricSpace Z] (S : Set Z) :
    0 ≤ componentInterDist S := by
  unfold componentInterDist
  by_cases hne : (componentInterDistSet S).Nonempty
  · exact le_csInf hne fun d ⟨_, _, _, hd⟩ ↦ hd ▸ dist_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- When `u, v ∈ S` lie in distinct connected components of `S`, `componentInterDist S`
lower-bounds `dist u v`. -/
theorem componentInterDist_le_dist {Z : Type*} [PseudoMetricSpace Z] {S : Set Z} {u v : S}
    (huv : (ConnectedComponents.mk u : ConnectedComponents S) ≠ ConnectedComponents.mk v) :
    componentInterDist S ≤ dist u.1 v.1 :=
  csInf_le (bddBelow_componentInterDistSet S) ⟨u, v, huv, rfl⟩

/-- Predicate stating that `φ : X → Z` has infinite Lipschitz constant on `Y ⊆ X`: there is no
finite `L : ℝ≥0` for which `φ` is `L`-Lipschitz on `Y`. -/
def HasInfiniteLipschitzOn {X Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Z]
    (φ : X → Z) (Y : Set X) : Prop :=
  ∀ L : ℝ≥0, ¬ LipschitzOnWith L φ Y

/-- Characterization of `HasInfiniteLipschitzOn` over real Lipschitz bounds `L : ℝ`. -/
theorem hasInfiniteLipschitzOn_iff_forall_real {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] (φ : X → Z) (Y : Set X) :
    HasInfiniteLipschitzOn φ Y ↔
      ∀ L : ℝ, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, L * dist y₁ y₂ < dist (φ y₁) (φ y₂) := by
  constructor
  · intro hinf L
    let K : ℝ≥0 := Real.toNNReal (max L 0)
    have hnot : ¬ LipschitzOnWith K φ Y := hinf K
    rw [lipschitzOnWith_iff_dist_le_mul] at hnot
    push Not at hnot
    obtain ⟨y₁, hy₁, y₂, hy₂, hlt⟩ := hnot
    refine ⟨y₁, hy₁, y₂, hy₂, ?_⟩
    have hLK : L ≤ (K : ℝ) := by
      rw [Real.coe_toNNReal _ (le_max_right L 0)]
      exact le_max_left L 0
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLK dist_nonneg) hlt
  · intro hreal L hLip
    obtain ⟨y₁, hy₁, y₂, hy₂, hlt⟩ := hreal (L : ℝ)
    exact (not_lt_of_ge (hLip.dist_le_mul y₁ hy₁ y₂ hy₂)) hlt

/-- Characterization of `HasInfiniteLipschitzOn` as
`sInf {L : ℝ≥0∞ | ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, edist (φ y₁) (φ y₂) ≤ L * edist y₁ y₂} = ⊤`. -/
theorem hasInfiniteLipschitzOn_iff_sInf_eq_top {X Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Z] (φ : X → Z) (Y : Set X) :
    HasInfiniteLipschitzOn φ Y ↔
      sInf {L : ℝ≥0∞ | ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, edist (φ y₁) (φ y₂) ≤ L * edist y₁ y₂} = ⊤ := by
  let S : Set ℝ≥0∞ := {L : ℝ≥0∞ | ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, edist (φ y₁) (φ y₂) ≤ L * edist y₁ y₂}
  constructor
  · intro hinf
    have hS_sub : S ⊆ {⊤} := by
      intro L hL
      rw [Set.mem_singleton_iff]
      by_contra hne
      obtain ⟨K, rfl⟩ : ∃ K : ℝ≥0, L = (K : ℝ≥0∞) :=
        ⟨L.toNNReal, (ENNReal.coe_toNNReal hne).symm⟩
      exact hinf K (fun y₁ hy₁ y₂ hy₂ ↦ hL y₁ hy₁ y₂ hy₂)
    exact top_unique (le_sInf fun L hL ↦ (Set.mem_singleton_iff.mp (hS_sub hL)).ge)
  · intro hsInf K hLip
    have hmem : (K : ℝ≥0∞) ∈ S := fun y₁ hy₁ y₂ hy₂ ↦ hLip hy₁ hy₂
    have hle : sInf S ≤ (K : ℝ≥0∞) := sInf_le hmem
    rw [hsInf] at hle
    exact ENNReal.coe_ne_top (top_le_iff.mp hle)

/-- Continuous maps do not increase the number of connected components: if `φ` is continuous
on `Y`, then `κ(φ(Y)) ≤ κ(Y)`. -/
theorem numConnectedComponents_image_le_of_continuousOn {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {φ : X → Z} {Y : Set X}
    (hφ : ContinuousOn φ Y) :
    numConnectedComponents (φ '' Y) ≤ numConnectedComponents Y := by
  let f : Y → (φ '' Y) := (Set.mapsTo_image φ Y).restrict φ Y (φ '' Y)
  have hf_cont : Continuous f := hφ.mapsToRestrict (Set.mapsTo_image φ Y)
  have hf_surj : Function.Surjective f := Set.surjective_mapsTo_image_restrict φ Y
  have hmap_surj : Function.Surjective hf_cont.connectedComponentsMap := by
    intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := hf_surj z
    exact ⟨ConnectedComponents.mk y, rfl⟩
  exact ENat.card_le_card_of_injective (Function.injective_surjInv hmap_surj)

/-- If `φ '' Y` has strictly more connected components than `Y` (`κ(φ(Y)) > κ(Y)`), then `φ` has
infinite Lipschitz constant on `Y` (even without requiring `d_min > 0`). -/
theorem infiniteLipschitz_of_lt_numConnectedComponents {X Z : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {φ : X → Z} {Y : Set X}
    (hcc : numConnectedComponents Y < numConnectedComponents (φ '' Y)) :
    HasInfiniteLipschitzOn φ Y := by
  intro L hLip
  have hle := numConnectedComponents_image_le_of_continuousOn hLip.continuousOn
  exact not_lt_of_ge hle hcc

/-- Natural-number cardinality criterion for an infinite Lipschitz constant when both `Y` and
`φ '' Y` have finitely many connected components (guarding `Nat.card` against infinite-card
`0`). -/
theorem infiniteLipschitz_of_lt_numConnectedComponentsNat
    {d m : ℕ} {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    [Finite (ConnectedComponents Y)] [Finite (ConnectedComponents (φ '' Y))]
    (hcc : numConnectedComponentsNat Y < numConnectedComponentsNat (φ '' Y)) :
    HasInfiniteLipschitzOn φ Y := by
  have hcc_enat : numConnectedComponents Y < numConnectedComponents (φ '' Y) := by
    rw [numConnectedComponents, numConnectedComponents, ENat.card_eq_coe_natCard,
      ENat.card_eq_coe_natCard]
    exact Nat.cast_lt.mpr hcc
  exact infiniteLipschitz_of_lt_numConnectedComponents hcc_enat

/-- Supremum-dichotomy jump bound along any `C`-Lipschitz curve `γ : ℝ → X` mapping `[0, 1]` into
`Y` such that `φ(γ(0))` and `φ(γ(1))` lie in distinct connected components of `φ '' Y`: for every
`ε > 0`, there exist `y₁, y₂ ∈ Y` satisfying `dist y₁ y₂ ≤ 2 * C * ε` and
`componentInterDist (φ '' Y) ≤ dist (φ y₁) (φ y₂)`. -/
theorem exists_pair_dist_ge_componentInterDist_of_lipschitz_curve
    {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    {φ : X → Z} {Y : Set X} {γ : ℝ → X} {C : ℝ≥0}
    (hγY : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Y)
    (hγLip : LipschitzOnWith C γ (Set.Icc (0 : ℝ) 1))
    (hcomp :
      (ConnectedComponents.mk ⟨φ (γ 0), ⟨γ 0, hγY 0 ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ :
        ConnectedComponents (φ '' Y)) ≠
      ConnectedComponents.mk ⟨φ (γ 1), ⟨γ 1, hγY 1 ⟨zero_le_one, le_rfl⟩, rfl⟩⟩)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y,
      dist y₁ y₂ ≤ 2 * (C : ℝ) * ε ∧
      componentInterDist (φ '' Y) ≤ dist (φ y₁) (φ y₂) := by
  let c₀ : ConnectedComponents (φ '' Y) :=
    ConnectedComponents.mk ⟨φ (γ 0), ⟨γ 0, hγY 0 ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  let A : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1,
    (ConnectedComponents.mk ⟨φ (γ t), ⟨γ t, hγY t ht, rfl⟩⟩ :
      ConnectedComponents (φ '' Y)) = c₀}
  have h0_mem : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have hA_ne : A.Nonempty := ⟨0, h0_mem⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ⟨ht, _⟩ ↦ ht.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_ge : 0 ≤ t₀ := le_csSup hA_bdd h0_mem
  have ht₀_le : t₀ ≤ 1 := csSup_le hA_ne fun _ ⟨ht, _⟩ ↦ ht.2
  by_cases ht₀_eq : t₀ = 1
  · obtain ⟨t', ⟨ht'Icc, ht'c₀⟩, ht'gt⟩ := exists_lt_of_lt_csSup hA_ne (by linarith : 1 - ε < t₀)
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hne_c :
        (ConnectedComponents.mk ⟨φ (γ t'), ⟨γ t', hγY t' ht'Icc, rfl⟩⟩ :
          ConnectedComponents (φ '' Y)) ≠
        ConnectedComponents.mk ⟨φ (γ 1), ⟨γ 1, hγY 1 h1_Icc, rfl⟩⟩ := by
      rw [ht'c₀]
      exact hcomp
    refine ⟨γ t', hγY t' ht'Icc, γ 1, hγY 1 h1_Icc, ?_, componentInterDist_le_dist hne_c⟩
    have hdt : dist t' 1 ≤ 2 * ε := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht'Icc.2])]
      linarith
    calc dist (γ t') (γ 1)
        ≤ (C : ℝ) * dist t' 1 := hγLip.dist_le_mul t' ht'Icc 1 h1_Icc
      _ ≤ (C : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hdt C.2
      _ = 2 * (C : ℝ) * ε := by ring
  · have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le ht₀_eq
    let η : ℝ := min ε ((1 - t₀) / 2)
    have hη_pos : 0 < η := lt_min hε_pos (by linarith)
    have hη_le_ε : η ≤ ε := min_le_left _ _
    have hη_le_half : η ≤ (1 - t₀) / 2 := min_le_right _ _
    obtain ⟨t', ⟨ht'Icc, ht'c₀⟩, ht'gt⟩ := exists_lt_of_lt_csSup hA_ne (by linarith : t₀ - η < t₀)
    have ht'le : t' ≤ t₀ := le_csSup hA_bdd ⟨ht'Icc, ht'c₀⟩
    let t'' : ℝ := t₀ + η
    have ht''Icc : t'' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht''_notA : t'' ∉ A := fun hmem ↦ (not_lt_of_ge (le_csSup hA_bdd hmem)) (by linarith)
    have hne_c :
        (ConnectedComponents.mk ⟨φ (γ t'), ⟨γ t', hγY t' ht'Icc, rfl⟩⟩ :
          ConnectedComponents (φ '' Y)) ≠
        ConnectedComponents.mk ⟨φ (γ t''), ⟨γ t'', hγY t'' ht''Icc, rfl⟩⟩ := by
      intro heq
      apply ht''_notA
      refine ⟨ht''Icc, ?_⟩
      rw [← ht'c₀]
      exact heq.symm
    refine ⟨γ t', hγY t' ht'Icc, γ t'', hγY t'' ht''Icc, ?_, componentInterDist_le_dist hne_c⟩
    have hdt : dist t' t'' ≤ 2 * ε := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith : t' - (t₀ + η) ≤ 0)]
      linarith
    calc dist (γ t') (γ t'')
        ≤ (C : ℝ) * dist t' t'' := hγLip.dist_le_mul t' ht'Icc t'' ht''Icc
      _ ≤ (C : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hdt C.2
      _ = 2 * (C : ℝ) * ε := by ring

/-- Quantitative infinite-Lipschitz criterion on convex domains `Y ⊆ ℝᵈ`: if `d_min > 0` and
`1 < κ(φ(Y))`, line segments in `Y` witness arbitrarily large difference quotients
`dist (φ y₁) (φ y₂) / dist y₁ y₂ ≥ d_min / (2 C ε) → +∞`. -/
theorem infiniteLipschitz_of_componentInterDist_pos_of_convex
    {d m : ℕ} {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Y)
    (hdmin : 0 < componentInterDist (φ '' Y))
    (hcc : 1 < numConnectedComponents (φ '' Y)) :
    HasInfiniteLipschitzOn φ Y := by
  obtain ⟨_, ⟨_, y₀, hy₀, rfl⟩, ⟨_, y₁, hy₁, rfl⟩, hne_comp, _⟩ :=
    nonempty_componentInterDistSet_of_one_lt_numConnectedComponents hcc
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • y₀ + t • y₁
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγ1 : γ 1 = y₁ := by simp [γ]
  have hγY : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Y := fun t ht ↦
    hconv hy₀ hy₁ (by linarith [ht.2]) ht.1 (by ring)
  let C : ℝ≥0 := ⟨‖y₁ - y₀‖, norm_nonneg _⟩
  have hγLip : LipschitzOnWith C γ (Set.Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s _ t _
    have hdiff : γ s - γ t = (s - t) • (y₁ - y₀) := by
      simp only [γ]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]
    rfl
  have hcomp' :
      (ConnectedComponents.mk ⟨φ (γ 0), ⟨γ 0, hγY 0 ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ :
        ConnectedComponents (φ '' Y)) ≠
      ConnectedComponents.mk ⟨φ (γ 1), ⟨γ 1, hγY 1 ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ := by
    intro heq
    apply hne_comp
    have h0 : (⟨φ (γ 0), ⟨γ 0, hγY 0 ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ : (φ '' Y)) =
        ⟨φ y₀, ⟨y₀, hy₀, rfl⟩⟩ := Subtype.ext (congrArg φ hγ0)
    have h1 : (⟨φ (γ 1), ⟨γ 1, hγY 1 ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ : (φ '' Y)) =
        ⟨φ y₁, ⟨y₁, hy₁, rfl⟩⟩ := Subtype.ext (congrArg φ hγ1)
    rwa [h0, h1] at heq
  rw [hasInfiniteLipschitzOn_iff_forall_real]
  intro L
  let M : ℝ := max L 0 + 1
  let denom : ℝ := 4 * ((C : ℝ) + 1) * M
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := componentInterDist (φ '' Y) / denom
  have hε_pos : 0 < ε := div_pos hdmin hdenom_pos
  obtain ⟨z₁, hz₁, z₂, hz₂, hdist_z, hdist_φ⟩ :=
    exists_pair_dist_ge_componentInterDist_of_lipschitz_curve hγY hγLip hcomp' hε_pos
  refine ⟨z₁, hz₁, z₂, hz₂, ?_⟩
  have hL_le : L ≤ M := by linarith [le_max_left L 0]
  have h1 : L * dist z₁ z₂ ≤ M * (2 * (C : ℝ) * ε) := by
    calc L * dist z₁ z₂
        ≤ M * dist z₁ z₂ := mul_le_mul_of_nonneg_right hL_le dist_nonneg
      _ ≤ M * (2 * (C : ℝ) * ε) := mul_le_mul_of_nonneg_left hdist_z (by positivity)
  have h2 : M * (2 * (C : ℝ) * ε) < componentInterDist (φ '' Y) := by
    have hC_lt : 2 * (C : ℝ) * M < denom := by
      unfold denom
      have hM_pos : 0 < M := by positivity
      have hC_nonneg : 0 ≤ (C : ℝ) := C.2
      nlinarith
    calc M * (2 * (C : ℝ) * ε)
        = (2 * (C : ℝ) * M) * (componentInterDist (φ '' Y) / denom) := by ring
      _ < denom * (componentInterDist (φ '' Y) / denom) :=
          mul_lt_mul_of_pos_right hC_lt hε_pos
      _ = componentInterDist (φ '' Y) := mul_div_cancel₀ _ hdenom_pos.ne'
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hdist_φ)

/-- Every subset `S` of the integer lattice in `EuclideanSpace ℝ (Fin n)` with at least two
points has pairwise distance at least `1`, hence `1 ≤ componentInterDist S` (and each point is
its own connected component). -/
theorem one_le_componentInterDist_of_subset_intPoints {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hint : S ⊆ WithLp.ofLp ⁻¹' intPoints (Fin n))
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    1 ≤ componentInterDist S ∧ 1 < numConnectedComponents S := by
  have hdist_ge_one : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v := by
    intro u hu v hv huv
    have hex : ∃ j : Fin n, u j ≠ v j := by
      by_contra hall
      push Not at hall
      exact huv (PiLp.ext hall)
    obtain ⟨j, hj⟩ := hex
    obtain ⟨zu, hzu⟩ := mem_intPoints_iff.mp (hint hu) j
    obtain ⟨zv, hzv⟩ := mem_intPoints_iff.mp (hint hv) j
    have hzne : zu ≠ zv := by
      intro hzeq
      apply hj
      rw [← hzu, ← hzv, hzeq]
    have hzabs : (1 : ℝ) ≤ |(zu : ℝ) - (zv : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |zu - zv| := Int.one_le_abs (sub_ne_zero.mpr hzne)
      exact_mod_cast h1
    have hcoord_le : |u j - v j| ≤ dist u v := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (u - v) j
    calc (1 : ℝ)
        ≤ |(zu : ℝ) - (zv : ℝ)| := hzabs
      _ = |u j - v j| := by rw [hzu, hzv]
      _ ≤ dist u v := hcoord_le
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨u, hu⟩
    rw [Metric.isOpen_singleton_iff]
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro ⟨v, hv⟩ hvu
    by_contra hne
    have huv : v ≠ u := fun h ↦ hne (Subtype.ext h)
    have h1 : 1 ≤ dist v u := hdist_ge_one v hv u hu huv
    have hlt : dist v u < 1 / 2 := hvu
    linarith
  have hinj_cc : Function.Injective (ConnectedComponents.mk : S → ConnectedComponents S) := by
    intro p q hpq
    have hmem : p ∈ connectedComponent q := ConnectedComponents.coe_eq_coe'.mp hpq
    rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at hmem
  have hne_cc :
      (ConnectedComponents.mk ⟨a, ha⟩ : ConnectedComponents S) ≠
        ConnectedComponents.mk ⟨b, hb⟩ :=
    fun h ↦ hab (congrArg Subtype.val (hinj_cc h))
  have h1_lt : 1 < numConnectedComponents S := by
    unfold numConnectedComponents
    rw [ENat.one_lt_card_iff_nontrivial]
    exact ⟨⟨ConnectedComponents.mk ⟨a, ha⟩, ConnectedComponents.mk ⟨b, hb⟩, hne_cc⟩⟩
  refine ⟨?_, h1_lt⟩
  refine le_csInf ⟨dist a b, ⟨a, ha⟩, ⟨b, hb⟩, hne_cc, rfl⟩ ?_
  rintro d ⟨u, v, huv_cc, hd⟩
  rw [hd]
  refine hdist_ge_one u.1 u.2 v.1 v.2 fun heq ↦ ?_
  exact huv_cc (congrArg ConnectedComponents.mk (Subtype.ext heq))

/-- Integer-programming infinite-Lipschitz criterion: if `Y ⊆ ℝᵈ` is connected and
`xStar : ℝᵈ → ℝⁿ` takes integer values on `Y` (`xStar(Y) ⊆ ℤⁿ`) while assuming at least two
distinct values on `Y`, then `xStar` has infinite Lipschitz constant on `Y`. -/
theorem infiniteLipschitz_of_intPoints_of_isConnected
    {d n : ℕ} {xStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsConnected Y)
    (hint : ∀ y ∈ Y, xStar y ∈ WithLp.ofLp ⁻¹' intPoints (Fin n))
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hne : xStar y₁ ≠ xStar y₂) :
    HasInfiniteLipschitzOn xStar Y := by
  have himg_int : xStar '' Y ⊆ WithLp.ofLp ⁻¹' intPoints (Fin n) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hint y hy
  have h1 := one_le_componentInterDist_of_subset_intPoints himg_int
    ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ hne
  have hY_cc : numConnectedComponents Y ≤ 1 := by
    have : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY
    unfold numConnectedComponents
    exact ENat.card_le_one
  exact infiniteLipschitz_of_lt_numConnectedComponents (lt_of_le_of_lt hY_cc h1.2)

end ConnectedComponentsTheorem

section TwoDimExample

/-- Instance parameter domain `Y = [0, π / 2]` for the concrete 2D example. -/
noncomputable def twoDimExampleDomain : Set ℝ := Set.Icc 0 (Real.pi / 2)

/-- Unfolding lemma for `twoDimExampleDomain`. -/
lemma twoDimExampleDomain_def : twoDimExampleDomain = Set.Icc 0 (Real.pi / 2) := by
  unfold twoDimExampleDomain; rfl

@[simp]
lemma mem_twoDimExampleDomain_iff (y : ℝ) :
    y ∈ twoDimExampleDomain ↔ 0 ≤ y ∧ y ≤ Real.pi / 2 := Iff.rfl

/-- First standard basis vertex `e₁ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def twoDimExampleE1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Second standard basis vertex `e₂ = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def twoDimExampleE2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

@[simp]
lemma twoDimExampleE1_apply_zero : twoDimExampleE1 0 = 1 := by
  unfold twoDimExampleE1
  rfl

@[simp]
lemma twoDimExampleE1_apply_one : twoDimExampleE1 1 = 0 := by
  unfold twoDimExampleE1
  rfl

@[simp]
lemma twoDimExampleE2_apply_zero : twoDimExampleE2 0 = 0 := by
  unfold twoDimExampleE2
  rfl

@[simp]
lemma twoDimExampleE2_apply_one : twoDimExampleE2 1 = 1 := by
  unfold twoDimExampleE2
  rfl

/-- Feasible region `Ω = conv{(0, 0), (1, 0), (0, 1)}` for the concrete 2D example. -/
noncomputable def twoDimExampleFeasible : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({0, twoDimExampleE1, twoDimExampleE2} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Coordinate characterization of `twoDimExampleFeasible`:
`x ∈ conv{(0, 0), (1, 0), (0, 1)} ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1`. -/
theorem mem_twoDimExampleFeasible_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ twoDimExampleFeasible ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  unfold twoDimExampleFeasible
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}
  have hS_conv : Convex ℝ S := by
    intro a ha b hb s t hs ht hst
    refine ⟨by simp; nlinarith [ha.1, hb.1], by simp; nlinarith [ha.2.1, hb.2.1], ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [ha.2.2, hb.2.2]
  constructor
  · intro hx
    refine convexHull_min ?_ hS_conv hx
    intro z hz
    rcases hz with rfl | rfl | rfl
    · norm_num [S]
    · norm_num [S]
    · norm_num [S]
  · rintro ⟨hx0, hx1, hxsum⟩
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      convexHull ℝ ({0, twoDimExampleE1, twoDimExampleE2} : Set (EuclideanSpace ℝ (Fin 2)))
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K :=
      subset_convexHull ℝ _ (by simp)
    have h1 : twoDimExampleE1 ∈ K :=
      subset_convexHull ℝ _ (by simp)
    have h2 : twoDimExampleE2 ∈ K :=
      subset_convexHull ℝ _ (by simp)
    have hcomb12 : (x 0 • twoDimExampleE1 + x 1 • twoDimExampleE2) ∈ K := by
      by_cases hs : x 0 + x 1 = 0
      · have hx0' : x 0 = 0 := by linarith
        have hx1' : x 1 = 0 := by linarith
        simpa [hx0', hx1'] using h0
      · have hs_pos : 0 < x 0 + x 1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
        let u : EuclideanSpace ℝ (Fin 2) :=
          (x 0 / (x 0 + x 1)) • twoDimExampleE1 + (x 1 / (x 0 + x 1)) • twoDimExampleE2
        have hu_mem : u ∈ K :=
          (convex_convexHull ℝ _) h1 h2 (div_nonneg hx0 hs_pos.le) (div_nonneg hx1 hs_pos.le)
            (by rw [← add_div, div_self hs_pos.ne'])
        have hcomb_full :
            ((1 - (x 0 + x 1)) • (0 : EuclideanSpace ℝ (Fin 2)) + (x 0 + x 1) • u) ∈ K :=
          (convex_convexHull ℝ _) h0 hu_mem (by linarith) hs_pos.le (by ring)
        have heq :
            (1 - (x 0 + x 1)) • (0 : EuclideanSpace ℝ (Fin 2)) + (x 0 + x 1) • u =
              x 0 • twoDimExampleE1 + x 1 • twoDimExampleE2 := by
          simp only [u, smul_zero, zero_add, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
        rwa [heq] at hcomb_full
    have hx_eq : x = x 0 • twoDimExampleE1 + x 1 • twoDimExampleE2 := by
      ext i
      fin_cases i <;> simp
    rwa [hx_eq]

/-- Nonlinear objective `f(x; y) := (x₀ cos y + x₁ sin y)²` for the 2D example. -/
noncomputable def twoDimExampleObj (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : ℝ :=
  (x 0 * Real.cos y + x 1 * Real.sin y) ^ 2

@[simp]
lemma twoDimExampleObj_apply (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    twoDimExampleObj x y = (x 0 * Real.cos y + x 1 * Real.sin y) ^ 2 := by
  unfold twoDimExampleObj; rfl

/-- Surrogate cost vector `c(y) = (cos y, sin y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoDimExampleSurrogate (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos y, Real.sin y]

@[simp]
lemma twoDimExampleSurrogate_apply_zero (y : ℝ) :
    twoDimExampleSurrogate y 0 = Real.cos y := by
  unfold twoDimExampleSurrogate
  rfl

@[simp]
lemma twoDimExampleSurrogate_apply_one (y : ℝ) :
    twoDimExampleSurrogate y 1 = Real.sin y := by
  unfold twoDimExampleSurrogate
  rfl

/-- The surrogate cost mapping `y ↦ (cos y, sin y)` has Lipschitz constant at most `1`
(`LipschitzWith 1 twoDimExampleSurrogate`). -/
theorem lipschitzWith_twoDimExampleSurrogate : LipschitzWith 1 twoDimExampleSurrogate := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
    ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)]
  have hnorm_sq :
      ‖twoDimExampleSurrogate y₁ - twoDimExampleSurrogate y₂‖ ^ 2 =
        (Real.cos y₁ - Real.cos y₂) ^ 2 + (Real.sin y₁ - Real.sin y₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have htrig :
      (Real.cos y₁ - Real.cos y₂) ^ 2 + (Real.sin y₁ - Real.sin y₂) ^ 2 =
        4 * Real.sin ((y₁ - y₂) / 2) ^ 2 := by
    have hcos_diff :
        Real.cos y₁ - Real.cos y₂ =
          -2 * Real.sin ((y₁ + y₂) / 2) * Real.sin ((y₁ - y₂) / 2) := by
      have h1 := Real.cos_add ((y₁ + y₂) / 2) ((y₁ - y₂) / 2)
      have h2 := Real.cos_sub ((y₁ + y₂) / 2) ((y₁ - y₂) / 2)
      have ha : (y₁ + y₂) / 2 + (y₁ - y₂) / 2 = y₁ := by ring
      have hb : (y₁ + y₂) / 2 - (y₁ - y₂) / 2 = y₂ := by ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    have hsin_diff :
        Real.sin y₁ - Real.sin y₂ =
          2 * Real.cos ((y₁ + y₂) / 2) * Real.sin ((y₁ - y₂) / 2) := by
      have h1 := Real.sin_add ((y₁ + y₂) / 2) ((y₁ - y₂) / 2)
      have h2 := Real.sin_sub ((y₁ + y₂) / 2) ((y₁ - y₂) / 2)
      have ha : (y₁ + y₂) / 2 + (y₁ - y₂) / 2 = y₁ := by ring
      have hb : (y₁ + y₂) / 2 - (y₁ - y₂) / 2 = y₂ := by ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    rw [hcos_diff, hsin_diff]
    have hpyth := Real.sin_sq_add_cos_sq ((y₁ + y₂) / 2)
    calc (-2 * Real.sin ((y₁ + y₂) / 2) * Real.sin ((y₁ - y₂) / 2)) ^ 2 +
          (2 * Real.cos ((y₁ + y₂) / 2) * Real.sin ((y₁ - y₂) / 2)) ^ 2
        = 4 * (Real.sin ((y₁ + y₂) / 2) ^ 2 + Real.cos ((y₁ + y₂) / 2) ^ 2) *
            Real.sin ((y₁ - y₂) / 2) ^ 2 := by ring
      _ = 4 * Real.sin ((y₁ - y₂) / 2) ^ 2 := by rw [hpyth, mul_one]
  have habs_sin : |Real.sin ((y₁ - y₂) / 2)| ≤ |(y₁ - y₂) / 2| :=
    Real.abs_sin_le_abs
  have hsq_sin : Real.sin ((y₁ - y₂) / 2) ^ 2 ≤ ((y₁ - y₂) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((y₁ - y₂) / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin ((y₁ - y₂) / 2))]) habs_sin
  rw [hnorm_sq, htrig, sq_abs]
  linarith

private lemma sin_lt_cos_of_mem_Ico {y : ℝ} (hy : y ∈ Set.Ico 0 (Real.pi / 4)) :
    Real.sin y < Real.cos y := by
  rw [← Real.sin_pi_div_two_sub]
  refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
  · linarith [hy.1, Real.pi_pos]
  · linarith [hy.1]
  · linarith [hy.2]

private lemma cos_lt_sin_of_mem_Ioc {y : ℝ} (hy : y ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2)) :
    Real.cos y < Real.sin y := by
  rw [← Real.sin_pi_div_two_sub]
  refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
  · linarith [hy.2, Real.pi_pos]
  · exact hy.2
  · linarith [hy.1]

/-- For `y ∈ [0, π / 4)`, `e₁ = (1, 0)` is the unique maximizer of `twoDimExampleObj · y`
on `twoDimExampleFeasible` and the unique minimizer of the negated surrogate
`-twoDimExampleSurrogate y`. -/
theorem twoDimExample_unique_opt_left {y : ℝ} (hy : y ∈ Set.Ico 0 (Real.pi / 4)) :
    (∀ x ∈ twoDimExampleFeasible,
      twoDimExampleObj x y ≤ twoDimExampleObj twoDimExampleE1 y ∧
      (twoDimExampleObj x y = twoDimExampleObj twoDimExampleE1 y → x = twoDimExampleE1)) ∧
    (∀ x ∈ twoDimExampleFeasible,
      ⟪-twoDimExampleSurrogate y, twoDimExampleE1⟫_ℝ ≤ ⟪-twoDimExampleSurrogate y, x⟫_ℝ ∧
      (⟪-twoDimExampleSurrogate y, twoDimExampleE1⟫_ℝ = ⟪-twoDimExampleSurrogate y, x⟫_ℝ →
        x = twoDimExampleE1)) := by
  have hsin_nonneg : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_mem_Icc ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
  have hsin_lt_cos : Real.sin y < Real.cos y := sin_lt_cos_of_mem_Ico hy
  have hcos_pos : 0 < Real.cos y := lt_of_le_of_lt hsin_nonneg hsin_lt_cos
  have hlin : ∀ x ∈ twoDimExampleFeasible,
      x 0 * Real.cos y + x 1 * Real.sin y ≤ Real.cos y ∧
      (x 0 * Real.cos y + x 1 * Real.sin y = Real.cos y → x = twoDimExampleE1) := by
    intro x hx
    rw [mem_twoDimExampleFeasible_iff] at hx
    rcases hx with ⟨hx0, hx1, hxsum⟩
    have hdiff :
        Real.cos y - (x 0 * Real.cos y + x 1 * Real.sin y) =
          (1 - (x 0 + x 1)) * Real.cos y + x 1 * (Real.cos y - Real.sin y) := by ring
    have hterm1 : 0 ≤ (1 - (x 0 + x 1)) * Real.cos y :=
      mul_nonneg (by linarith) hcos_pos.le
    have hterm2 : 0 ≤ x 1 * (Real.cos y - Real.sin y) :=
      mul_nonneg hx1 (by linarith)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have h1_zero : (1 - (x 0 + x 1)) * Real.cos y = 0 := by linarith
    have h2_zero : x 1 * (Real.cos y - Real.sin y) = 0 := by linarith
    have hx1_zero : x 1 = 0 :=
      (mul_eq_zero.mp h2_zero).resolve_right (sub_ne_zero.mpr hsin_lt_cos.ne')
    have hsum_one : 1 - (x 0 + x 1) = 0 :=
      (mul_eq_zero.mp h1_zero).resolve_right hcos_pos.ne'
    have hx0_one : x 0 = 1 := by linarith
    ext i
    fin_cases i <;> simp [hx0_one, hx1_zero]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hle, heq⟩ := hlin x hx
    have hx_nonneg : 0 ≤ x 0 * Real.cos y + x 1 * Real.sin y :=
      add_nonneg (mul_nonneg ((mem_twoDimExampleFeasible_iff x).mp hx).1 hcos_pos.le)
        (mul_nonneg ((mem_twoDimExampleFeasible_iff x).mp hx).2.1 hsin_nonneg)
    have he1_val : twoDimExampleObj twoDimExampleE1 y = Real.cos y ^ 2 := by
      simp
    rw [twoDimExampleObj_apply, he1_val]
    refine ⟨sq_le_sq' (by linarith) hle, fun hsq ↦ heq ?_⟩
    exact (sq_eq_sq₀ hx_nonneg hcos_pos.le).mp hsq
  · obtain ⟨hle, heq⟩ := hlin x hx
    have hinner_x :
        ⟪-twoDimExampleSurrogate y, x⟫_ℝ = -(x 0 * Real.cos y + x 1 * Real.sin y) := by
      rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [mul_comm]
    have hinner_e1 : ⟪-twoDimExampleSurrogate y, twoDimExampleE1⟫_ℝ = -Real.cos y := by
      rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [hinner_x, hinner_e1]
    exact ⟨by linarith, fun h ↦ heq (by linarith)⟩

/-- For `y ∈ (π / 4, π / 2]`, `e₂ = (0, 1)` is the unique maximizer of `twoDimExampleObj · y`
on `twoDimExampleFeasible` and the unique minimizer of the negated surrogate
`-twoDimExampleSurrogate y`. -/
theorem twoDimExample_unique_opt_right {y : ℝ} (hy : y ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2)) :
    (∀ x ∈ twoDimExampleFeasible,
      twoDimExampleObj x y ≤ twoDimExampleObj twoDimExampleE2 y ∧
      (twoDimExampleObj x y = twoDimExampleObj twoDimExampleE2 y → x = twoDimExampleE2)) ∧
    (∀ x ∈ twoDimExampleFeasible,
      ⟪-twoDimExampleSurrogate y, twoDimExampleE2⟫_ℝ ≤ ⟪-twoDimExampleSurrogate y, x⟫_ℝ ∧
      (⟪-twoDimExampleSurrogate y, twoDimExampleE2⟫_ℝ = ⟪-twoDimExampleSurrogate y, x⟫_ℝ →
        x = twoDimExampleE2)) := by
  have hcos_nonneg : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hcos_lt_sin : Real.cos y < Real.sin y := cos_lt_sin_of_mem_Ioc hy
  have hsin_pos : 0 < Real.sin y := lt_of_le_of_lt hcos_nonneg hcos_lt_sin
  have hlin : ∀ x ∈ twoDimExampleFeasible,
      x 0 * Real.cos y + x 1 * Real.sin y ≤ Real.sin y ∧
      (x 0 * Real.cos y + x 1 * Real.sin y = Real.sin y → x = twoDimExampleE2) := by
    intro x hx
    rw [mem_twoDimExampleFeasible_iff] at hx
    rcases hx with ⟨hx0, hx1, hxsum⟩
    have hdiff :
        Real.sin y - (x 0 * Real.cos y + x 1 * Real.sin y) =
          (1 - (x 0 + x 1)) * Real.sin y + x 0 * (Real.sin y - Real.cos y) := by ring
    have hterm1 : 0 ≤ (1 - (x 0 + x 1)) * Real.sin y :=
      mul_nonneg (by linarith) hsin_pos.le
    have hterm2 : 0 ≤ x 0 * (Real.sin y - Real.cos y) :=
      mul_nonneg hx0 (by linarith)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have h1_zero : (1 - (x 0 + x 1)) * Real.sin y = 0 := by linarith
    have h2_zero : x 0 * (Real.sin y - Real.cos y) = 0 := by linarith
    have hx0_zero : x 0 = 0 :=
      (mul_eq_zero.mp h2_zero).resolve_right (sub_ne_zero.mpr hcos_lt_sin.ne')
    have hsum_one : 1 - (x 0 + x 1) = 0 :=
      (mul_eq_zero.mp h1_zero).resolve_right hsin_pos.ne'
    have hx1_one : x 1 = 1 := by linarith
    ext i
    fin_cases i <;> simp [hx0_zero, hx1_one]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hle, heq⟩ := hlin x hx
    have hx_nonneg : 0 ≤ x 0 * Real.cos y + x 1 * Real.sin y :=
      add_nonneg (mul_nonneg ((mem_twoDimExampleFeasible_iff x).mp hx).1 hcos_nonneg)
        (mul_nonneg ((mem_twoDimExampleFeasible_iff x).mp hx).2.1 hsin_pos.le)
    have he2_val : twoDimExampleObj twoDimExampleE2 y = Real.sin y ^ 2 := by
      simp
    rw [twoDimExampleObj_apply, he2_val]
    refine ⟨sq_le_sq' (by linarith) hle, fun hsq ↦ heq ?_⟩
    exact (sq_eq_sq₀ hx_nonneg hsin_pos.le).mp hsq
  · obtain ⟨hle, heq⟩ := hlin x hx
    have hinner_x :
        ⟪-twoDimExampleSurrogate y, x⟫_ℝ = -(x 0 * Real.cos y + x 1 * Real.sin y) := by
      rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [mul_comm]
    have hinner_e2 : ⟪-twoDimExampleSurrogate y, twoDimExampleE2⟫_ℝ = -Real.sin y := by
      rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [hinner_x, hinner_e2]
    exact ⟨by linarith, fun h ↦ heq (by linarith)⟩

/-- Any optimal solution mapping `xStar : ℝ → EuclideanSpace ℝ (Fin 2)` selecting a maximizer
of `twoDimExampleObj · y` on `twoDimExampleFeasible` for every `y ∈ [0, π / 2]` has infinite
Lipschitz constant on `twoDimExampleDomain`. -/
theorem twoDimExample_infiniteLipschitz
    (xStar : ℝ → EuclideanSpace ℝ (Fin 2))
    (hopt : ∀ y ∈ twoDimExampleDomain,
      xStar y ∈ twoDimExampleFeasible ∧
      ∀ x ∈ twoDimExampleFeasible, twoDimExampleObj x y ≤ twoDimExampleObj (xStar y) y) :
    HasInfiniteLipschitzOn xStar twoDimExampleDomain := by
  have he1_mem : twoDimExampleE1 ∈ twoDimExampleFeasible := by
    unfold twoDimExampleFeasible
    exact subset_convexHull ℝ _ (by simp)
  have he2_mem : twoDimExampleE2 ∈ twoDimExampleFeasible := by
    unfold twoDimExampleFeasible
    exact subset_convexHull ℝ _ (by simp)
  have hleft : ∀ y ∈ Set.Ico 0 (Real.pi / 4), xStar y = twoDimExampleE1 := by
    intro y hy
    have hy_dom : y ∈ twoDimExampleDomain := ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
    obtain ⟨hx_mem, hx_max⟩ := hopt y hy_dom
    obtain ⟨hle, heq⟩ := (twoDimExample_unique_opt_left hy).1 (xStar y) hx_mem
    exact heq (le_antisymm hle (hx_max twoDimExampleE1 he1_mem))
  have hright : ∀ y ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2), xStar y = twoDimExampleE2 := by
    intro y hy
    have hy_dom : y ∈ twoDimExampleDomain := ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    obtain ⟨hx_mem, hx_max⟩ := hopt y hy_dom
    obtain ⟨hle, heq⟩ := (twoDimExample_unique_opt_right hy).1 (xStar y) hx_mem
    exact heq (le_antisymm hle (hx_max twoDimExampleE2 he2_mem))
  have hdist_e12 : dist twoDimExampleE1 twoDimExampleE2 = √2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  rw [hasInfiniteLipschitzOn_iff_forall_real]
  intro L
  let M : ℝ := max L 0 + 1
  let δ : ℝ := min (Real.pi / 8) (1 / (2 * M))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_pi8 : δ ≤ Real.pi / 8 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / (2 * M) := min_le_right _ _
  have hy1_mem : Real.pi / 4 - δ ∈ Set.Ico 0 (Real.pi / 4) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hy2_mem : Real.pi / 4 + δ ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2) :=
    ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hy1_dom : Real.pi / 4 - δ ∈ twoDimExampleDomain :=
    ⟨hy1_mem.1, by linarith [hy1_mem.2, Real.pi_pos]⟩
  have hy2_dom : Real.pi / 4 + δ ∈ twoDimExampleDomain :=
    ⟨by linarith [hy2_mem.1, Real.pi_pos], hy2_mem.2⟩
  refine ⟨Real.pi / 4 - δ, hy1_dom, Real.pi / 4 + δ, hy2_dom, ?_⟩
  rw [hleft _ hy1_mem, hright _ hy2_mem, hdist_e12]
  have hdist_y : dist (Real.pi / 4 - δ) (Real.pi / 4 + δ) = 2 * δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    ring
  rw [hdist_y]
  have h2δ_pos : 0 < 2 * δ := by linarith
  have hM_bound : L * (2 * δ) ≤ 1 := by
    have hL_lt_M : L < M := by linarith [le_max_left L 0]
    have h1 : L * (2 * δ) ≤ M * (2 * δ) := mul_le_mul_of_nonneg_right hL_lt_M.le h2δ_pos.le
    have h2 : M * (2 * δ) ≤ M * (2 * (1 / (2 * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le_inv zero_le_two) (by positivity)
    have h3 : M * (2 * (1 / (2 * M))) = 1 := by
      have hM_ne : M ≠ 0 := by positivity
      field_simp
    linarith
  have hsqrt2_gt_one : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

end TwoDimExample

end Papers.arxiv_2210_12547

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Edmonds, Angeliki
   Koutsoukou-Argyraki, Lawrence C. Paulson, "Formalising Szemerédi's Regularity Lemma and
   Roth's Theorem on Arithmetic Progressions in Isabelle/HOL", arXiv:2207.07499,
   https://arxiv.org/abs/2207.07499. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.Regularity.Partition.Energy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Core Definitions for Szemerédi's Regularity Lemma and Roth's Theorem

This module formalizes the foundational definitions from Edmonds, Koutsoukou-Argyraki, and Paulson,
*Formalising Szemerédi's Regularity Lemma and Roth's Theorem on Arithmetic Progressions in
Isabelle/HOL* (`arXiv:2207.07499`), built on canonical Mathlib (`SimpleGraph`,
`SimpleGraph.edgeDensity`, `SimpleGraph.LocallyLinear`, `Finpartition`, `ThreeAPFree`) and TauCeti
(`SimpleGraph.weightedEnergy`) carriers.

## Main definitions

* `upperAsymptoticDensity` (`main.tex:96-98`), `upperAsymptoticDensityNat` (`main.tex:868`):
  upper asymptotic density of subsets of `ℤ` and `ℕ`.
* `progression3` (`main.tex:737-738`): polymorphic 3-term arithmetic progression
  `{k, k + d, k + d + d}`.
* `IsRegularPair` (`main.tex:127-130, 197-200`), `irregularPairs` (`main.tex:208-210`),
  `IsRegularPartition` (`main.tex:138-142, 216-219`): non-strict `ε`-regular pairs and
  size-weighted `ε`-regular partitions including diagonal pairs `(R, R)`.
* `subsetEnergy` (`main.tex:227-229`), `partitionPairEnergy` (`main.tex:236-238`),
  `meanSquareDensity` (`main.tex:243-245`): size-weighted energies matching
  `SimpleGraph.weightedEnergy`.
* `binaryPartition` (`P2`, `main.tex:331`), `binaryFinpartition`: degenerate-safe 2-part split.
* `IsTriangle` (`main.tex:518-520`), `triangleTriples` (`main.tex:524-526`): ordered triangle
  predicates and triple finsets.
* `IsRegularGraph`, `IsEdgeDense`, `IsDenseGraph`, `IsDecentPair`, `IsDecentGraph`
  (`main.tex:631-647`): cleaned-graph predicates for the Triangle Removal Lemma.

## Main results

* `threeAPFree_nat_iff_not_exists_progression3`, `threeAPFree_int_iff_not_exists_progression3`:
  equivalence between `ThreeAPFree` and absence of nontrivial `progression3`.
* `meanSquareDensity_eq_weightedEnergy`: identification with `TauCeti`'s
  `SimpleGraph.weightedEnergy`.
* `locallyLinear_iff_unique_triangle`: equivalence between `SimpleGraph.LocallyLinear` and the
  paper's `unique_triangles` predicate (`main.tex:692-695`).
-/

public section

namespace Papers.arxiv_2207_07499

open Finset Filter SimpleGraph

/-! ### Upper asymptotic density -/

/-- The **upper asymptotic density** of a set of integers `A ⊆ ℤ` (`main.tex:96-98`):
`limsup_{N → ∞} |A ∩ [1, N]| / N`. -/
noncomputable def upperAsymptoticDensity (A : Set ℤ) : ℝ :=
  limsup (fun N : ℕ ↦ ((A ∩ Set.Icc (1 : ℤ) N).ncard : ℝ) / (N : ℝ)) atTop

/-- The **upper asymptotic density** of a set of natural numbers `A ⊆ ℕ` (`main.tex:868`):
`limsup_{N → ∞} |A ∩ {0, ..., N - 1}| / N`. -/
noncomputable def upperAsymptoticDensityNat (A : Set ℕ) : ℝ :=
  limsup (fun N : ℕ ↦ ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ)) atTop

/-- The finite prefix density `|A ∩ [1, N]| / N` lies in `[0, 1]`. -/
lemma prefixDensityInt_le_one (A : Set ℤ) (N : ℕ) :
    ((A ∩ Set.Icc (1 : ℤ) N).ncard : ℝ) / (N : ℝ) ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [div_le_one hNpos]
  have hfin : (Set.Icc (1 : ℤ) N).Finite := Set.finite_Icc (1 : ℤ) N
  have hle : (A ∩ Set.Icc (1 : ℤ) N).ncard ≤ (Set.Icc (1 : ℤ) N).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hfin
  have hIcc : (Set.Icc (1 : ℤ) N).ncard = N := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  exact_mod_cast hle.trans_eq hIcc

/-- The finite prefix density `|A ∩ {0, ..., N - 1}| / N` lies in `[0, 1]`. -/
lemma prefixDensityNat_le_one (A : Set ℕ) (N : ℕ) :
    ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [div_le_one hNpos]
  have hfin : (Set.Iio N).Finite := Set.finite_lt_nat N
  have hle : (A ∩ Set.Iio N).ncard ≤ (Set.Iio N).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hfin
  have hIio : (Set.Iio N).ncard = N := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  exact_mod_cast hle.trans_eq hIio

/-- If `|A ∩ [1, N]| / N ≤ c` for all sufficiently large `N`, then `upperAsymptoticDensity A ≤ c`.
-/
theorem upperAsymptoticDensity_le_of_eventually {A : Set ℤ} {c : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      ((A ∩ Set.Icc (1 : ℤ) N).ncard : ℝ) / (N : ℝ) ≤ c) :
    upperAsymptoticDensity A ≤ c := by
  refine limsup_le_of_le ?_ h
  exact isCoboundedUnder_le_of_le atTop (fun N ↦ by positivity)

/-- If `|A ∩ {0, ..., N - 1}| / N ≤ c` for all sufficiently large `N`, then
`upperAsymptoticDensityNat A ≤ c`. -/
theorem upperAsymptoticDensityNat_le_of_eventually {A : Set ℕ} {c : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ c) :
    upperAsymptoticDensityNat A ≤ c := by
  refine limsup_le_of_le ?_ h
  exact isCoboundedUnder_le_of_le atTop (fun N ↦ by positivity)

/-- If `c ≤ |A ∩ [1, N]| / N` for all sufficiently large `N`, then `c ≤ upperAsymptoticDensity A`.
-/
theorem le_upperAsymptoticDensity_of_eventually {A : Set ℤ} {c : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      c ≤ ((A ∩ Set.Icc (1 : ℤ) N).ncard : ℝ) / (N : ℝ)) :
    c ≤ upperAsymptoticDensity A := by
  refine le_limsup_of_le ?_ ?_
  · exact isBoundedUnder_of ⟨1, fun N ↦ prefixDensityInt_le_one A N⟩
  · intro b hb
    obtain ⟨N, hN₁, hN₂⟩ := (h.and hb).exists
    exact hN₁.trans hN₂

/-- If `c ≤ |A ∩ {0, ..., N - 1}| / N` for all sufficiently large `N`, then
`c ≤ upperAsymptoticDensityNat A`. -/
theorem le_upperAsymptoticDensityNat_of_eventually {A : Set ℕ} {c : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      c ≤ ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ)) :
    c ≤ upperAsymptoticDensityNat A := by
  refine le_limsup_of_le ?_ ?_
  · exact isBoundedUnder_of ⟨1, fun N ↦ prefixDensityNat_le_one A N⟩
  · intro b hb
    obtain ⟨N, hN₁, hN₂⟩ := (h.and hb).exists
    exact hN₁.trans hN₂

/-- Upper asymptotic density of any `A ⊆ ℤ` is nonnegative. -/
theorem upperAsymptoticDensity_nonneg (A : Set ℤ) : 0 ≤ upperAsymptoticDensity A :=
  le_upperAsymptoticDensity_of_eventually (Eventually.of_forall fun _ ↦ by positivity)

/-- Upper asymptotic density of any `A ⊆ ℤ` is at most `1`. -/
theorem upperAsymptoticDensity_le_one (A : Set ℤ) : upperAsymptoticDensity A ≤ 1 :=
  upperAsymptoticDensity_le_of_eventually (Eventually.of_forall fun N ↦ prefixDensityInt_le_one A N)

/-- Upper asymptotic density of any `A ⊆ ℕ` is nonnegative. -/
theorem upperAsymptoticDensityNat_nonneg (A : Set ℕ) : 0 ≤ upperAsymptoticDensityNat A :=
  le_upperAsymptoticDensityNat_of_eventually (Eventually.of_forall fun _ ↦ by positivity)

/-- Upper asymptotic density of any `A ⊆ ℕ` is at most `1`. -/
theorem upperAsymptoticDensityNat_le_one (A : Set ℕ) : upperAsymptoticDensityNat A ≤ 1 :=
  upperAsymptoticDensityNat_le_of_eventually
    (Eventually.of_forall fun N ↦ prefixDensityNat_le_one A N)

/-! ### Three-term arithmetic progressions -/

/-- A 3-term arithmetic progression with start `k` and common difference `d` (`main.tex:737-738`):
`{k, k + d, k + d + d}`. -/
def progression3 {α : Type*} [AddCommMonoid α] (k d : α) : Set α :=
  {k, k + d, k + d + d}

/-- Membership characterization for `progression3`. -/
lemma mem_progression3_iff {α : Type*} [AddCommMonoid α] {k d x : α} :
    x ∈ progression3 k d ↔ x = k ∨ x = k + d ∨ x = k + d + d :=
  Iff.rfl

/-- Subset characterization for `progression3`. -/
lemma progression3_subset_iff {α : Type*} [AddCommMonoid α] {k d : α} {A : Set α} :
    progression3 k d ⊆ A ↔ k ∈ A ∧ k + d ∈ A ∧ k + d + d ∈ A := by
  simp only [progression3, Set.insert_subset_iff, Set.singleton_subset_iff]

/-- On `ℕ`, Mathlib's `ThreeAPFree` is equivalent to containing no `progression3 k d` with `0 < d`.
-/
theorem threeAPFree_nat_iff_not_exists_progression3 {A : Set ℕ} :
    ThreeAPFree A ↔ ¬ ∃ k d : ℕ, 0 < d ∧ progression3 k d ⊆ A := by
  constructor
  · rintro hA ⟨k, d, hd, hsub⟩
    rw [progression3_subset_iff] at hsub
    have heq := hA hsub.1 hsub.2.1 hsub.2.2 (by omega)
    omega
  · intro hA a ha b hb c hc habc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine hA ⟨a, b - a, by omega, progression3_subset_iff.mpr ⟨ha, ?_, ?_⟩⟩
      · convert hb using 1; omega
      · convert hc using 1; omega
    · refine hA ⟨c, b - c, by omega, progression3_subset_iff.mpr ⟨hc, ?_, ?_⟩⟩
      · convert hb using 1; omega
      · convert ha using 1; omega

/-- On `ℤ`, Mathlib's `ThreeAPFree` is equivalent to containing no `progression3 k d` with `0 < d`.
-/
theorem threeAPFree_int_iff_not_exists_progression3 {A : Set ℤ} :
    ThreeAPFree A ↔ ¬ ∃ k d : ℤ, 0 < d ∧ progression3 k d ⊆ A := by
  constructor
  · rintro hA ⟨k, d, hd, hsub⟩
    rw [progression3_subset_iff] at hsub
    have heq := hA hsub.1 hsub.2.1 hsub.2.2 (by omega)
    omega
  · intro hA a ha b hb c hc habc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine hA ⟨a, b - a, by omega, progression3_subset_iff.mpr ⟨ha, ?_, ?_⟩⟩
      · convert hb using 1; omega
      · convert hc using 1; omega
    · refine hA ⟨c, b - c, by omega, progression3_subset_iff.mpr ⟨hc, ?_, ?_⟩⟩
      · convert hb using 1; omega
      · convert ha using 1; omega

/-! ### Regular pairs, regular partitions, and energy -/

section RegularityDefs

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An **`ε`-regular pair** `(X, Y)` in `G` (`main.tex:127-130, 197-200`): for all subsets
`A ⊆ X` and `B ⊆ Y` with `|A| ≥ ε |X|` and `|B| ≥ ε |Y|`, one has
`|d(A, B) - d(X, Y)| ≤ ε`. Note the non-strict subset and inequality conventions used in
`arXiv:2207.07499` (compared to Mathlib's strict `< ε` in `SimpleGraph.IsUniform`). -/
def IsRegularPair (ε : ℝ) (X Y : Finset V) : Prop :=
  ∀ ⦃A : Finset V⦄, A ⊆ X → ∀ ⦃B : Finset V⦄, B ⊆ Y →
    ε * (#X : ℝ) ≤ (#A : ℝ) → ε * (#Y : ℝ) ≤ (#B : ℝ) →
      |(G.edgeDensity A B : ℝ) - (G.edgeDensity X Y : ℝ)| ≤ ε

/-- Characterization of `IsRegularPair`. -/
lemma isRegularPair_iff {ε : ℝ} {X Y : Finset V} :
    IsRegularPair G ε X Y ↔
      ∀ ⦃A : Finset V⦄, A ⊆ X → ∀ ⦃B : Finset V⦄, B ⊆ Y →
        ε * (#X : ℝ) ≤ (#A : ℝ) → ε * (#Y : ℝ) ≤ (#B : ℝ) →
          |(G.edgeDensity A B : ℝ) - (G.edgeDensity X Y : ℝ)| ≤ ε :=
  Iff.rfl

/-- `IsRegularPair` is symmetric in `X` and `Y`. -/
theorem isRegularPair_comm {ε : ℝ} {X Y : Finset V} :
    IsRegularPair G ε X Y ↔ IsRegularPair G ε Y X := by
  constructor <;> intro h A hA B hB hAcard hBcard
  · rw [edgeDensity_comm G A B, edgeDensity_comm G Y X]
    exact h hB hA hBcard hAcard
  · rw [edgeDensity_comm G A B, edgeDensity_comm G X Y]
    exact h hB hA hBcard hAcard

/-- Monotonicity of `IsRegularPair` in `ε`. -/
theorem IsRegularPair.mono {ε₁ ε₂ : ℝ} {X Y : Finset V} (h : ε₁ ≤ ε₂)
    (hreg : IsRegularPair G ε₁ X Y) : IsRegularPair G ε₂ X Y :=
  fun _ hA _ hB hAc hBc ↦
    (hreg hA hB (le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hAc)
      (le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hBc)).trans h

/-- Mathlib's strict `SimpleGraph.IsUniform` implies the paper's non-strict `IsRegularPair`. -/
theorem isRegularPair_of_isUniform {ε : ℝ} {X Y : Finset V} (h : G.IsUniform ε X Y) :
    IsRegularPair G ε X Y :=
  fun _ hA _ hB hAc hBc ↦
    (h hA hB (by linarith) (by linarith)).le

/-- Any pair of singleton sets is `ε`-regular for `0 < ε`. -/
theorem isRegularPair_singleton {ε : ℝ} (hε : 0 < ε) (a b : V) :
    IsRegularPair G ε {a} {b} :=
  isRegularPair_of_isUniform G ((SimpleGraph.isUniform_singleton (G := G)).mpr hε)

/-- Negation characterization of `IsRegularPair` (`main.tex:131-135`). -/
theorem not_isRegularPair_iff {ε : ℝ} {X Y : Finset V} :
    ¬ IsRegularPair G ε X Y ↔
      ∃ A ⊆ X, ∃ B ⊆ Y, ε * (#X : ℝ) ≤ (#A : ℝ) ∧ ε * (#Y : ℝ) ≤ (#B : ℝ) ∧
        ε < |(G.edgeDensity A B : ℝ) - (G.edgeDensity X Y : ℝ)| := by
  simp only [IsRegularPair, not_forall, not_le, exists_prop]

/-- A pair with no edges between `X` and `Y` is `ε`-regular for any `0 ≤ ε`. -/
theorem isRegularPair_of_interedges_empty {ε : ℝ} {X Y : Finset V} (hε : 0 ≤ ε)
    (hempty : G.interedges X Y = ∅) : IsRegularPair G ε X Y := by
  intro A hA B hB _ _
  have hAB : G.interedges A B = ∅ :=
    Finset.subset_empty.mp ((G.interedges_mono hA hB).trans hempty.subset)
  simp only [SimpleGraph.edgeDensity_def, hAB, hempty, Finset.card_empty, Nat.cast_zero,
    zero_div, Rat.cast_zero, sub_self, abs_zero, hε]

/-- The finset of all ordered `ε`-irregular pairs of parts of a partition `P` of `V`
(`main.tex:208-210`), including diagonal pairs `(R, R)`. -/
noncomputable def irregularPairs [Fintype V] [DecidableEq V] (ε : ℝ)
    (P : Finpartition (univ : Finset V)) : Finset (Finset V × Finset V) := by
  classical
  exact (P.parts ×ˢ P.parts).filter fun p ↦ ¬ IsRegularPair G ε p.1 p.2

/-- Membership characterization for `irregularPairs`. -/
lemma mem_irregularPairs_iff [Fintype V] [DecidableEq V] {ε : ℝ}
    {P : Finpartition (univ : Finset V)} {R S : Finset V} :
    (R, S) ∈ irregularPairs G ε P ↔ R ∈ P.parts ∧ S ∈ P.parts ∧ ¬ IsRegularPair G ε R S := by
  classical
  simp only [irregularPairs, mem_filter, mem_product, and_assoc]

/-- An **`ε`-regular partition** of `V(G)` (`main.tex:138-142, 216-219`): the size-weighted sum
of `|R| * |S|` over all `ε`-irregular pairs `(R, S) ∈ P × P` (diagonal included) is at most
`ε * |V|^2`. -/
def IsRegularPartition [Fintype V] [DecidableEq V] (ε : ℝ)
    (P : Finpartition (univ : Finset V)) : Prop :=
  (∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2

/-- Characterization of `IsRegularPartition`. -/
lemma isRegularPartition_iff [Fintype V] [DecidableEq V] {ε : ℝ}
    {P : Finpartition (univ : Finset V)} :
    IsRegularPartition G ε P ↔
      (∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
  Iff.rfl

/-- The singleton partition `⊥` is `ε`-regular for every `0 < ε`. -/
theorem isRegularPartition_bot [Fintype V] [DecidableEq V] {ε : ℝ} (hε : 0 < ε) :
    IsRegularPartition G ε (⊥ : Finpartition (univ : Finset V)) := by
  have hempty : irregularPairs G ε (⊥ : Finpartition (univ : Finset V)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨R, S⟩ hRS
    rw [mem_irregularPairs_iff] at hRS
    obtain ⟨hR, hS, hnot⟩ := hRS
    simp only [Finpartition.parts_bot, Finset.mem_map, mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hR hS
    obtain ⟨a, rfl⟩ := hR
    obtain ⟨b, rfl⟩ := hS
    exact hnot (isRegularPair_singleton G hε a b)
  rw [IsRegularPartition, hempty, sum_empty]
  positivity

/-- The energy of a pair of vertex subsets `(U, W)` (`main.tex:227-229`):
`|U| * |W| * d(U, W)^2 / |V|^2`. -/
noncomputable def subsetEnergy [Fintype V] (U W : Finset V) : ℝ :=
  (#U : ℝ) * (#W : ℝ) * (G.edgeDensity U W : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2

/-- Formula for `subsetEnergy`. -/
lemma subsetEnergy_eq [Fintype V] (U W : Finset V) :
    subsetEnergy G U W =
      (#U : ℝ) * (#W : ℝ) * (G.edgeDensity U W : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  rfl

/-- The energy of a pair of partitions `(P, Q)` of subsets `U, W ⊆ V` (`main.tex:236-238`). -/
noncomputable def partitionPairEnergy [Fintype V] [DecidableEq V] {U W : Finset V}
    (P : Finpartition U) (Q : Finpartition W) : ℝ :=
  ∑ R ∈ P.parts, ∑ S ∈ Q.parts, subsetEnergy G R S

/-- Sum formula for `partitionPairEnergy`. -/
lemma partitionPairEnergy_eq_sum [Fintype V] [DecidableEq V] {U W : Finset V}
    (P : Finpartition U) (Q : Finpartition W) :
    partitionPairEnergy G P Q = ∑ R ∈ P.parts, ∑ S ∈ Q.parts, subsetEnergy G R S := by
  rfl

/-- The **mean square density** (energy) of a partition `P` of `V(G)` (`main.tex:243-245`). -/
noncomputable def meanSquareDensity [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) : ℝ :=
  partitionPairEnergy G P P

/-- `meanSquareDensity` equals `partitionPairEnergy G P P`. -/
lemma meanSquareDensity_eq_partitionPairEnergy [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) :
    meanSquareDensity G P = partitionPairEnergy G P P := by
  rfl

/-- `meanSquareDensity` coincides with TauCeti's `SimpleGraph.weightedEnergy`. -/
theorem meanSquareDensity_eq_weightedEnergy [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) :
    meanSquareDensity G P = G.weightedEnergy P := by
  rw [meanSquareDensity, partitionPairEnergy, SimpleGraph.weightedEnergy_def]
  refine sum_congr rfl fun R _ ↦ sum_congr rfl fun S _ ↦ ?_
  rw [subsetEnergy]
  ring

/-- The degenerate-safe binary partition `P2 X Y` (`main.tex:331`): `{X, Y \ X}` if `X ⊂ Y`,
and `{Y}` otherwise. -/
def binaryPartition [DecidableEq V] (X Y : Finset V) : Finset (Finset V) :=
  if X ⊂ Y then {X, Y \ X} else {Y}

/-- `binaryPartition X Y` equals `{X, Y \ X}` when `X ⊂ Y`. -/
lemma binaryPartition_of_ssubset [DecidableEq V] {X Y : Finset V} (h : X ⊂ Y) :
    binaryPartition X Y = {X, Y \ X} := by
  simp [binaryPartition, h]

/-- `binaryPartition X Y` equals `{Y}` when `¬ X ⊂ Y`. -/
lemma binaryPartition_of_not_ssubset [DecidableEq V] {X Y : Finset V} (h : ¬ X ⊂ Y) :
    binaryPartition X Y = {Y} := by
  simp [binaryPartition, h]

/-- `binaryPartition X Y` packaged as a `Finpartition Y` when `X ⊆ Y` and `X.Nonempty`. -/
noncomputable def binaryFinpartition [DecidableEq V] (X Y : Finset V) (hX : X.Nonempty)
    (hXY : X ⊆ Y) : Finpartition Y :=
  if X ⊂ Y then
    Finpartition.splitPartition Y X hX hXY
  else
    Finpartition.indiscrete (hX.mono hXY).ne_empty

/-- The parts of `binaryFinpartition X Y` equal `binaryPartition X Y`. -/
theorem parts_binaryFinpartition [DecidableEq V] {X Y : Finset V} (hX : X.Nonempty)
    (hXY : X ⊆ Y) :
    (binaryFinpartition X Y hX hXY).parts = binaryPartition X Y := by
  rw [binaryFinpartition, binaryPartition]
  split_ifs with hss
  · have hdiff : (Y \ X).Nonempty := sdiff_nonempty.mpr hss.not_subset
    exact Finpartition.parts_splitPartition hdiff
  · exact Finpartition.indiscrete_parts (hX.mono hXY).ne_empty

/-- `X` is always a part of `binaryFinpartition X Y` when `X ⊆ Y` and `X.Nonempty`. -/
theorem mem_parts_binaryFinpartition [DecidableEq V] {X Y : Finset V} (hX : X.Nonempty)
    (hXY : X ⊆ Y) :
    X ∈ (binaryFinpartition X Y hX hXY).parts := by
  rw [parts_binaryFinpartition hX hXY, binaryPartition]
  split_ifs with hss
  · simp
  · have heq : X = Y := subset_antisymm hXY (by
      by_contra hnot
      exact hss ⟨hXY, hnot⟩)
    simp [heq]

end RegularityDefs

/-! ### Triangle definitions and cleaned-graph predicates -/

section TriangleDefs

variable {V : Type*} (G : SimpleGraph V)

/-- Three vertices `x, y, z` form a **triangle** in `G` (`main.tex:518-520`). -/
def IsTriangle (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

/-- Characterization of `IsTriangle`. -/
lemma isTriangle_iff {x y z : V} :
    IsTriangle G x y z ↔ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z :=
  Iff.rfl

/-- `SimpleGraph.CliqueFree 3` is equivalent to having no triangle `IsTriangle G x y z`
(`main.tex:522`). -/
theorem cliqueFree_three_iff_not_isTriangle :
    G.CliqueFree 3 ↔ ∀ x y z : V, ¬ IsTriangle G x y z := by
  classical
  constructor
  · rintro hfree x y z ⟨hxy, hyz, hxz⟩
    exact hfree {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · intro hno t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact hno x y z ⟨hxy, hyz, hxz⟩

/-- Ordered triples `(x, y, z) ∈ X × Y × Z` forming a triangle in `G` (`main.tex:524-526`). -/
def triangleTriples [DecidableRel G.Adj] (X Y Z : Finset V) : Finset (V × V × V) :=
  (X ×ˢ Y ×ˢ Z).filter fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2

/-- Membership characterization for `triangleTriples`. -/
lemma mem_triangleTriples_iff [DecidableRel G.Adj] {X Y Z : Finset V} {x y z : V} :
    (x, y, z) ∈ triangleTriples G X Y Z ↔
      x ∈ X ∧ y ∈ Y ∧ z ∈ Z ∧ IsTriangle G x y z := by
  simp only [triangleTriples, IsTriangle, mem_filter, mem_product, and_assoc]

/-- A partition `P` makes `G` an **`ε`-regular graph** (`main.tex:631-633`) if every pair of parts
`(R, S) ∈ P × P` is `ε`-regular. -/
def IsRegularGraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (ε : ℝ) : Prop :=
  ∀ R ∈ P.parts, ∀ S ∈ P.parts, IsRegularPair G ε R S

/-- Characterization of `IsRegularGraph`. -/
lemma isRegularGraph_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} {ε : ℝ} :
    IsRegularGraph G P ε ↔ ∀ R ∈ P.parts, ∀ S ∈ P.parts, IsRegularPair G ε R S :=
  Iff.rfl

/-- A pair `(X, Y)` is **`ε`-edge-dense** (`main.tex:637-638`) if either there are no edges between
`X` and `Y` or `d(X, Y) ≥ ε`. -/
def IsEdgeDense [DecidableRel G.Adj] (X Y : Finset V) (ε : ℝ) : Prop :=
  G.interedges X Y = ∅ ∨ ε ≤ (G.edgeDensity X Y : ℝ)

/-- Characterization of `IsEdgeDense`. -/
lemma isEdgeDense_iff [DecidableRel G.Adj] {X Y : Finset V} {ε : ℝ} :
    IsEdgeDense G X Y ε ↔ G.interedges X Y = ∅ ∨ ε ≤ (G.edgeDensity X Y : ℝ) :=
  Iff.rfl

/-- A partition `P` makes `G` an **`ε`-dense graph** (`main.tex:639`) if every pair of parts is
`ε`-edge-dense. -/
def IsDenseGraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (ε : ℝ) : Prop :=
  ∀ R ∈ P.parts, ∀ S ∈ P.parts, IsEdgeDense G R S ε

/-- Characterization of `IsDenseGraph`. -/
lemma isDenseGraph_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} {ε : ℝ} :
    IsDenseGraph G P ε ↔ ∀ R ∈ P.parts, ∀ S ∈ P.parts, IsEdgeDense G R S ε :=
  Iff.rfl

/-- A pair `(X, Y)` is **`η`-decent** (`main.tex:644-645`) if either there are no edges between
`X` and `Y` or both `|X| ≥ η` and `|Y| ≥ η`. -/
def IsDecentPair [DecidableRel G.Adj] (X Y : Finset V) (η : ℝ) : Prop :=
  G.interedges X Y = ∅ ∨ (η ≤ (#X : ℝ) ∧ η ≤ (#Y : ℝ))

/-- Characterization of `IsDecentPair`. -/
lemma isDecentPair_iff [DecidableRel G.Adj] {X Y : Finset V} {η : ℝ} :
    IsDecentPair G X Y η ↔ G.interedges X Y = ∅ ∨ (η ≤ (#X : ℝ) ∧ η ≤ (#Y : ℝ)) :=
  Iff.rfl

/-- A partition `P` makes `G` an **`η`-decent graph** (`main.tex:646`) if every pair of parts is
`η`-decent. -/
def IsDecentGraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (η : ℝ) : Prop :=
  ∀ R ∈ P.parts, ∀ S ∈ P.parts, IsDecentPair G R S η

/-- Characterization of `IsDecentGraph`. -/
lemma isDecentGraph_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset V)} {η : ℝ} :
    IsDecentGraph G P η ↔ ∀ R ∈ P.parts, ∀ S ∈ P.parts, IsDecentPair G R S η :=
  Iff.rfl

/-- Mathlib's `SimpleGraph.LocallyLinear` is equivalent to the paper's `unique_triangles` predicate
(`main.tex:692-695`): every edge `e ∈ E(G)` lies in a unique unordered triangle `{x, y, z}` of `G`.
-/
theorem locallyLinear_iff_unique_triangle [DecidableEq V] :
    G.LocallyLinear ↔
      ∀ e ∈ G.edgeSet, ∃! T : Finset V,
        (∃ x y z : V, T = {x, y, z} ∧ IsTriangle G x y z) ∧ ∀ v ∈ e, v ∈ T := by
  constructor
  · intro hLL e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      obtain ⟨T, hT, ha, hb⟩ := hLL.2 hab
      refine ⟨T, ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT
        exact ⟨x, y, z, rfl, hxy, hyz, hxz⟩
      · intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · rintro T' ⟨⟨x, y, z, rfl, hxy, hyz, hxz⟩, hsub⟩
        have hT' : G.IsNClique 3 {x, y, z} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩
        have hmemT : s(a, b) ∈ T.sym2 :=
          Finset.mem_sym2_iff.mpr (fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption)
        have hmemT' : s(a, b) ∈ ({x, y, z} : Finset V).sym2 :=
          Finset.mem_sym2_iff.mpr hsub
        exact hLL.edgeDisjointTriangles.mem_sym2_subsingleton
          (G.not_isDiag_of_mem_edgeSet he) ⟨hT', hmemT'⟩ ⟨hT, hmemT⟩
  · intro huniq
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.edgeDisjointTriangles_iff_mem_sym2_subsingleton]
      intro e hndiag T₁ hT₁ T₂ hT₂
      induction e using Sym2.ind with
      | _ a b =>
        have hab_ne : a ≠ b := by
          intro h; exact hndiag (by simp [h])
        have ha₁ : a ∈ T₁ := Finset.mem_sym2_iff.mp hT₁.2 a (Sym2.mem_mk_left a b)
        have hb₁ : b ∈ T₁ := Finset.mem_sym2_iff.mp hT₁.2 b (Sym2.mem_mk_right a b)
        have hadj : G.Adj a b := hT₁.1.1 ha₁ hb₁ hab_ne
        obtain ⟨T, -, hTuniq⟩ := huniq s(a, b) hadj
        have h1 : T₁ = T := hTuniq T₁ ⟨by
          obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT₁.1
          exact ⟨x, y, z, rfl, hxy, hyz, hxz⟩, Finset.mem_sym2_iff.mp hT₁.2⟩
        have h2 : T₂ = T := hTuniq T₂ ⟨by
          obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT₂.1
          exact ⟨x, y, z, rfl, hxy, hyz, hxz⟩, Finset.mem_sym2_iff.mp hT₂.2⟩
        exact h1.trans h2.symm
    · intro a b hab
      obtain ⟨T, ⟨⟨x, y, z, rfl, hxy, hyz, hxz⟩, hsub⟩, -⟩ := huniq s(a, b) hab
      exact ⟨{x, y, z}, SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩,
        hsub a (Sym2.mem_mk_left a b), hsub b (Sym2.mem_mk_right a b)⟩

end TriangleDefs

end Papers.arxiv_2207_07499

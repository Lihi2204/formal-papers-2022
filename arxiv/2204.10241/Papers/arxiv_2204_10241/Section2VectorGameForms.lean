module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10241.Section1TightGameForms
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Section 2: Zero-Sum-Solvability of Tight Vector Game Forms

This module formalizes Section 2 (Subsections 2.1 and 2.2, together with simplex-valued vector
game forms from Subsection 2.3) of Vladimir Gurvich and Mariya Naumova, *On Nash-Solvability of
Finite Two-Person Tight Vector Game Forms* (`arXiv:2204.10241v1`), under standard Lean axioms:

- **Subsection 2.1 (Vector game forms, tightness, unit-vector embedding, Theorem 1, and
  Remark 4)**:
  vector game forms (`v`-forms) `g_v : X → Y → EuclideanSpace ℝ ι`, linear utility rewards
  `vecReward`, zero-sum solvability `IsZeroSumSolvableVec`, Nash-solvability `IsNashSolvableVec`,
  convex-hull tightness `IsTightVec`, the unit-vector embedding `unitVecGameForm` with
  `isTight_iff_isTightVec_unitVecGameForm`, Gurvich's equivalence
  `isTightVec_iff_isZeroSumSolvableVec` (Theorem 1), injective tight `v`-forms of arbitrary size
  `injectiveTightVecForm` (Remark 4, Part 2), and an explicit `2 × 2` tight `v`-form without pure
  Nash equilibria `exists_isTightVec_not_isNashSolvableVec` (Remark 4, Part 3).
- **Subsection 2.2 (Mean payoff games as `v`-forms)**:
  closed-cycle arc lists `cycleArcList`, arc indicator vectors `cycleArcIndicator` in the standard
  simplex `Convexity.StdSimplex`, finite sink-free two-player mean payoff games `MeanPayoffGame`,
  eventual lasso dicycles `eventualCycle` with periodicity lemmas (`eventualCycle_iterate_periodic`
  and `eventualCycle_mem_cycleArcList_iff`), the induced mean-payoff `v`-form `meanPayoffVecForm`,
  and an explicit `3 × 3` complete bipartite mean-payoff game without Nash equilibria
  `exists_meanPayoff_not_isNashSolvableVec`.
- **Subsection 2.3 (Simplex-valued `v`-forms)**:
  simplex-valued `v`-forms `IsSimplexValuedVecForm` and `isSimplexValuedVecForm_meanPayoffVecForm`
  (BWR stochastic games and unconditional zero-sum-solvability and tightness are formalized in
  `Papers.«arxiv-2204.10241».Section2StochasticGames`).

## Main declarations

- `Papers.«arxiv-2204.10241».vecReward`, `Papers.«arxiv-2204.10241».IsZeroSumSolvableVec`,
  `Papers.«arxiv-2204.10241».IsNashSolvableVec`, `Papers.«arxiv-2204.10241».IsTightVec`
- `Papers.«arxiv-2204.10241».unitVecGameForm`,
  `Papers.«arxiv-2204.10241».isTight_iff_isTightVec_unitVecGameForm`,
  `Papers.«arxiv-2204.10241».isTightVec_iff_isZeroSumSolvableVec`
- `Papers.«arxiv-2204.10241».injectiveTightVecForm`,
  `Papers.«arxiv-2204.10241».injective_uncurry_injectiveTightVecForm`,
  `Papers.«arxiv-2204.10241».isTightVec_injectiveTightVecForm`,
  `Papers.«arxiv-2204.10241».exists_isTightVec_not_isNashSolvableVec`
- `Papers.«arxiv-2204.10241».cycleArcIndicator`, `Papers.«arxiv-2204.10241».MeanPayoffGame`,
  `Papers.«arxiv-2204.10241».eventualCycle`,
  `Papers.«arxiv-2204.10241».eventualCycle_iterate_periodic`,
  `Papers.«arxiv-2204.10241».eventualCycle_mem_cycleArcList_iff`,
  `Papers.«arxiv-2204.10241».meanPayoffVecForm`,
  `Papers.«arxiv-2204.10241».exists_meanPayoff_not_isNashSolvableVec`
- `Papers.«arxiv-2204.10241».IsSimplexValuedVecForm`,
  `Papers.«arxiv-2204.10241».isSimplexValuedVecForm_meanPayoffVecForm`
-/

@[expose] public section

namespace Papers.arxiv_2204_10241

open Finset Function

/-! ### Subsection 2.1: Vector Game Forms, Tightness, and Theorem 1 -/

section VectorGameForms

variable {X Y O ι : Type*}

/-- Linear reward `(u, w) = ∑ i, u i * w i` assigned by utility vector `u` to outcome vector `w`
(Section 2.1). -/
noncomputable def vecReward [Fintype ι] (u w : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ u w

/-- Definitional unfolding of `vecReward`. -/
theorem vecReward_def [Fintype ι] (u w : EuclideanSpace ℝ ι) :
    vecReward u w = inner ℝ u w :=
  rfl

/-- Coordinate expansion `vecReward u w = ∑ i, u i * w i` in `EuclideanSpace ℝ ι`. -/
@[simp, grind =]
theorem vecReward_apply [Fintype ι] (u w : EuclideanSpace ℝ ι) :
    vecReward u w = ∑ i : ι, u i * w i := by
  rw [vecReward_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- A vector game form (`v`-form) `g_v : X → Y → EuclideanSpace ℝ ι` is **zero-sum-solvable** if
for every utility vector `u : EuclideanSpace ℝ ι`, the zero-sum game `(g_v, vecReward u)` has a
saddle point (Section 2.1). -/
def IsZeroSumSolvableVec [Fintype ι] (g_v : X → Y → EuclideanSpace ℝ ι) : Prop :=
  ∀ u : EuclideanSpace ℝ ι, ∃ (x : X) (y : Y), IsZeroSumSaddlePoint g_v (vecReward u) x y

/-- Definitional unfolding of `IsZeroSumSolvableVec`. -/
theorem isZeroSumSolvableVec_def [Fintype ι] (g_v : X → Y → EuclideanSpace ℝ ι) :
    IsZeroSumSolvableVec g_v =
      ∀ u : EuclideanSpace ℝ ι, ∃ (x : X) (y : Y), IsZeroSumSaddlePoint g_v (vecReward u) x y :=
  rfl

/-- Characterization of `IsZeroSumSolvableVec`. -/
@[simp, grind =]
theorem isZeroSumSolvableVec_iff [Fintype ι] {g_v : X → Y → EuclideanSpace ℝ ι} :
    IsZeroSumSolvableVec g_v ↔
      ∀ u : EuclideanSpace ℝ ι, ∃ (x : X) (y : Y), IsZeroSumSaddlePoint g_v (vecReward u) x y :=
  Iff.rfl

/-- A vector game form (`v`-form) `g_v : X → Y → EuclideanSpace ℝ ι` is **Nash-solvable** if for
every pair of utility vectors `uA uB : EuclideanSpace ℝ ι`, the game `(g_v, vecReward uA,
vecReward uB)` has a pure-strategy Nash equilibrium (Section 2.1). -/
def IsNashSolvableVec [Fintype ι] (g_v : X → Y → EuclideanSpace ℝ ι) : Prop :=
  ∀ uA uB : EuclideanSpace ℝ ι,
    ∃ (x : X) (y : Y), IsNashEquilibrium g_v (vecReward uA) (vecReward uB) x y

/-- Definitional unfolding of `IsNashSolvableVec`. -/
theorem isNashSolvableVec_def [Fintype ι] (g_v : X → Y → EuclideanSpace ℝ ι) :
    IsNashSolvableVec g_v =
      ∀ uA uB : EuclideanSpace ℝ ι,
        ∃ (x : X) (y : Y), IsNashEquilibrium g_v (vecReward uA) (vecReward uB) x y :=
  rfl

/-- Characterization of `IsNashSolvableVec`. -/
@[simp, grind =]
theorem isNashSolvableVec_iff [Fintype ι] {g_v : X → Y → EuclideanSpace ℝ ι} :
    IsNashSolvableVec g_v ↔
      ∀ uA uB : EuclideanSpace ℝ ι,
        ∃ (x : X) (y : Y), IsNashEquilibrium g_v (vecReward uA) (vecReward uB) x y :=
  Iff.rfl

/-- Every Nash-solvable `v`-form is zero-sum-solvable (taking `uB = -uA`). -/
theorem IsNashSolvableVec.isZeroSumSolvableVec [Fintype ι]
    {g_v : X → Y → EuclideanSpace ℝ ι} (h : IsNashSolvableVec g_v) :
    IsZeroSumSolvableVec g_v := fun u ↦ by
  obtain ⟨x, y, hNE⟩ := h u (-u)
  refine ⟨x, y, ?_⟩
  rw [isZeroSumSaddlePoint_iff_isNashEquilibrium]
  have hneg : (fun w ↦ -vecReward u w) = vecReward (-u) := by
    ext w
    rw [vecReward_def, vecReward_def, inner_neg_left]
  rwa [hneg]

/-- A vector game form `g_v : X → Y → EuclideanSpace ℝ ι` is **tight** if for every pair of
response strategies `φ : X → Y` and `ψ : Y → X`, the convex hulls of `g_v(gr(φ))` and
`g_v(gr(ψ))` intersect (Section 2.1). -/
def IsTightVec (g_v : X → Y → EuclideanSpace ℝ ι) : Prop :=
  ∀ (φ : X → Y) (ψ : Y → X),
    (convexHull ℝ (bobGraphImg g_v φ) ∩ convexHull ℝ (aliceGraphImg g_v ψ)).Nonempty

/-- Definitional unfolding of `IsTightVec`. -/
theorem isTightVec_def (g_v : X → Y → EuclideanSpace ℝ ι) :
    IsTightVec g_v =
      ∀ (φ : X → Y) (ψ : Y → X),
        (convexHull ℝ (bobGraphImg g_v φ) ∩ convexHull ℝ (aliceGraphImg g_v ψ)).Nonempty :=
  rfl

/-- Characterization of `IsTightVec`. -/
@[simp, grind =]
theorem isTightVec_iff {g_v : X → Y → EuclideanSpace ℝ ι} :
    IsTightVec g_v ↔
      ∀ (φ : X → Y) (ψ : Y → X),
        (convexHull ℝ (bobGraphImg g_v φ) ∩ convexHull ℝ (aliceGraphImg g_v ψ)).Nonempty :=
  Iff.rfl

/-- Every tight map `g_v` into `EuclideanSpace ℝ ι` is also tight as a `v`-form. -/
theorem IsTight.isTightVec {g_v : X → Y → EuclideanSpace ℝ ι} (h : IsTight g_v) :
    IsTightVec g_v := fun φ ψ ↦ by
  obtain ⟨w, hwφ, hwψ⟩ := h φ ψ
  exact ⟨w, subset_convexHull ℝ _ hwφ, subset_convexHull ℝ _ hwψ⟩

/-- The unit-vector `v`-form associated with a discrete game form `g : X → Y → O`, sending
`(x, y)` to the standard basis vector `EuclideanSpace.single (g x y) 1` (Section 2.1). -/
noncomputable def unitVecGameForm [DecidableEq O] (g : X → Y → O) (x : X) (y : Y) :
    EuclideanSpace ℝ O :=
  EuclideanSpace.single (g x y) 1

/-- Definitional unfolding of `unitVecGameForm`. -/
theorem unitVecGameForm_def [DecidableEq O] (g : X → Y → O) :
    unitVecGameForm g = fun x y ↦ EuclideanSpace.single (g x y) 1 :=
  rfl

/-- Evaluation of `unitVecGameForm g` on a strategy pair `(x, y)`. -/
@[simp, grind =]
theorem unitVecGameForm_apply [DecidableEq O] (g : X → Y → O) (x : X) (y : Y) :
    unitVecGameForm g x y = EuclideanSpace.single (g x y) 1 :=
  rfl

private lemma convexHull_single_subset_support [Fintype O] [DecidableEq O] (S : Set O) :
    convexHull ℝ
        ((fun o : O ↦ (EuclideanSpace.single o (1 : ℝ) : EuclideanSpace ℝ O)) '' S) ⊆
      {w : EuclideanSpace ℝ O | (∀ o, 0 ≤ w o) ∧ (∑ o, w o = 1) ∧ ∀ o ∉ S, w o = 0} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨o, ho, rfl⟩
    refine ⟨fun o' ↦ ?_, ?_, fun o' ho' ↦ ?_⟩
    · change 0 ≤ (Pi.single o (1 : ℝ) : O → ℝ) o'
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · change ∑ o' : O, (Pi.single o (1 : ℝ) : O → ℝ) o' = 1
      simp
    · have hne : o' ≠ o := fun h ↦ ho' (h ▸ ho)
      change (Pi.single o (1 : ℝ) : O → ℝ) o' = 0
      simp [hne]
  · rintro w₁ ⟨hw₁_nn, hw₁_sum, hw₁_supp⟩ w₂ ⟨hw₂_nn, hw₂_sum, hw₂_supp⟩ a b ha hb hab
    refine ⟨fun o ↦ ?_, ?_, fun o ho ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw₁_nn o)) (mul_nonneg hb (hw₂_nn o))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one]
      exact hab
    · simp [PiLp.add_apply, PiLp.smul_apply, hw₁_supp o ho, hw₂_supp o ho]

/-- **Agreement of tightness for game forms and unit-vector `v`-forms** (Section 2.1): a game form
`g : X → Y → O` is tight if and only if its unit-vector embedding `unitVecGameForm g` is tight as
a `v`-form. -/
theorem isTight_iff_isTightVec_unitVecGameForm [Finite O] [DecidableEq O] {g : X → Y → O} :
    IsTight g ↔ IsTightVec (unitVecGameForm g) := by
  let _ : Fintype O := Fintype.ofFinite O
  constructor
  · intro htight φ ψ
    obtain ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩ := htight φ ψ
    refine ⟨EuclideanSpace.single o 1, subset_convexHull ℝ _ ⟨x, ?_⟩, subset_convexHull ℝ _ ⟨y, ?_⟩⟩
    · simp [unitVecGameForm_apply, hx]
    · simp [unitVecGameForm_apply, hy]
  · intro htight φ ψ
    obtain ⟨w, hwφ, hwψ⟩ := htight φ ψ
    have himgφ : bobGraphImg (unitVecGameForm g) φ =
        (fun o : O ↦ (EuclideanSpace.single o (1 : ℝ) : EuclideanSpace ℝ O)) ''
          bobGraphImg g φ := by
      ext v; simp [bobGraphImg_def, unitVecGameForm_apply]
    have himgψ : aliceGraphImg (unitVecGameForm g) ψ =
        (fun o : O ↦ (EuclideanSpace.single o (1 : ℝ) : EuclideanSpace ℝ O)) ''
          aliceGraphImg g ψ := by
      ext v; simp [aliceGraphImg_def, unitVecGameForm_apply]
    rw [himgφ] at hwφ
    rw [himgψ] at hwψ
    obtain ⟨_, hw_sum, hw_suppφ⟩ := convexHull_single_subset_support (bobGraphImg g φ) hwφ
    obtain ⟨_, _, hw_suppψ⟩ := convexHull_single_subset_support (aliceGraphImg g ψ) hwψ
    have hex : ∃ o : O, w o ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ o : O, w o = 0 := Finset.sum_eq_zero fun o _ ↦ hall o
      linarith
    obtain ⟨o, ho⟩ := hex
    exact ⟨o, by_contra fun hnot ↦ ho (hw_suppφ o hnot), by_contra fun hnot ↦ ho (hw_suppψ o hnot)⟩

/-- **Theorem 1** (Gurvich 1990; Section 2.1): on finite nonempty strategy sets `X, Y`, tightness
and zero-sum-solvability of a vector game form `g_v : X → Y → EuclideanSpace ℝ ι` are
equivalent. -/
theorem isTightVec_iff_isZeroSumSolvableVec
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype ι]
    {g_v : X → Y → EuclideanSpace ℝ ι} :
    IsTightVec g_v ↔ IsZeroSumSolvableVec g_v := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  constructor
  · intro htight u
    have hφ_ex : ∀ x : X, ∃ y : Y, ∀ y' : Y, vecReward u (g_v x y) ≤ vecReward u (g_v x y') :=
      fun x ↦ by
        obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ (fun y ↦ vecReward u (g_v x y))
          Finset.univ_nonempty
        exact ⟨y, fun y' ↦ hy y' (Finset.mem_univ y')⟩
    choose φ hφ using hφ_ex
    have hψ_ex : ∀ y : Y, ∃ x : X, ∀ x' : X, vecReward u (g_v x' y) ≤ vecReward u (g_v x y) :=
      fun y ↦ by
        obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x ↦ vecReward u (g_v x y))
          Finset.univ_nonempty
        exact ⟨x, fun x' ↦ hx x' (Finset.mem_univ x')⟩
    choose ψ hψ using hψ_ex
    obtain ⟨xstar, _, hxstar⟩ :=
      Finset.exists_max_image Finset.univ (fun x ↦ vecReward u (g_v x (φ x))) Finset.univ_nonempty
    obtain ⟨ystar, _, hystar⟩ :=
      Finset.exists_min_image Finset.univ (fun y ↦ vecReward u (g_v (ψ y) y)) Finset.univ_nonempty
    obtain ⟨w₀, hw₀φ, hw₀ψ⟩ := htight φ ψ
    set vA : ℝ := vecReward u (g_v xstar (φ xstar))
    set vB : ℝ := vecReward u (g_v (ψ ystar) ystar)
    have hw₀_le : vecReward u w₀ ≤ vA := by
      refine convexHull_min (t := {w | vecReward u w ≤ vA})
        (by rintro _ ⟨x, rfl⟩; exact hxstar x (Finset.mem_univ x))
        (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_) hw₀φ
      change vecReward u (a • w₁ + b • w₂) ≤ vA
      calc
        vecReward u (a • w₁ + b • w₂) = a * vecReward u w₁ + b * vecReward u w₂ := by
          rw [vecReward_def, vecReward_def, vecReward_def, inner_add_right,
            inner_smul_right, inner_smul_right]
        _ ≤ a * vA + b * vA :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
        _ = (a + b) * vA := by ring
        _ = vA := by rw [hab, one_mul]
    have hw₀_ge : vB ≤ vecReward u w₀ := by
      refine convexHull_min (t := {w | vB ≤ vecReward u w})
        (by rintro _ ⟨y, rfl⟩; exact hystar y (Finset.mem_univ y))
        (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_) hw₀ψ
      change vB ≤ vecReward u (a • w₁ + b • w₂)
      calc
        vB = (a + b) * vB := by rw [hab, one_mul]
        _ = a * vB + b * vB := by ring
        _ ≤ a * vecReward u w₁ + b * vecReward u w₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
        _ = vecReward u (a • w₁ + b • w₂) := by
          rw [vecReward_def, vecReward_def, vecReward_def, inner_add_right,
            inner_smul_right, inner_smul_right]
    have hval_le : vB ≤ vA := hw₀_ge.trans hw₀_le
    refine ⟨xstar, ystar, fun x' ↦ ?_, fun y' ↦ ?_⟩
    · exact (hψ ystar x').trans (hval_le.trans (hφ xstar ystar))
    · exact (hψ ystar xstar).trans (hval_le.trans (hφ xstar y'))
  · intro hzs
    by_contra hnot
    rw [isTightVec_iff] at hnot
    push Not at hnot
    obtain ⟨φ, ψ, hempty⟩ := hnot
    have hdisj :
        Disjoint (convexHull ℝ (bobGraphImg g_v φ)) (convexHull ℝ (aliceGraphImg g_v ψ)) :=
      Set.disjoint_iff_inter_eq_empty.mpr hempty
    obtain ⟨f, a, b, hfa, hab, hfb⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ))
      (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed hdisj
    let u : EuclideanSpace ℝ ι := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm f
    have hu_apply : ∀ w : EuclideanSpace ℝ ι, vecReward u w = f w := fun w ↦ by
      rw [vecReward_def]
      exact InnerProductSpace.toDual_symm_apply
    obtain ⟨x₀, y₀, hA, hB⟩ := hzs u
    have hltA : vecReward u (g_v x₀ (φ x₀)) < a := by
      rw [hu_apply]; exact hfa _ (subset_convexHull ℝ _ ⟨x₀, rfl⟩)
    have hgtB : b < vecReward u (g_v (ψ y₀) y₀) := by
      rw [hu_apply]; exact hfb _ (subset_convexHull ℝ _ ⟨y₀, rfl⟩)
    have hle₁ : vecReward u (g_v (ψ y₀) y₀) ≤ vecReward u (g_v x₀ y₀) := hA (ψ y₀)
    have hle₂ : vecReward u (g_v x₀ y₀) ≤ vecReward u (g_v x₀ (φ x₀)) := hB (φ x₀)
    linarith

/-- Explicit injective `a × b` vector game form into `EuclideanSpace ℝ (Fin 2)` sending `(i, j)`
to `((i : ℝ), (j : ℝ))` (Section 2.1, Remark 4, Part 2). -/
noncomputable def injectiveTightVecForm (a b : ℕ) (i : Fin a) (j : Fin b) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), (j : ℝ)]

/-- Definitional unfolding of `injectiveTightVecForm`. -/
theorem injectiveTightVecForm_def (a b : ℕ) :
    injectiveTightVecForm a b =
      fun (i : Fin a) (j : Fin b) ↦ WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] :=
  rfl

/-- First coordinate of `injectiveTightVecForm a b i j`. -/
@[simp, grind =]
theorem injectiveTightVecForm_apply_zero (a b : ℕ) (i : Fin a) (j : Fin b) :
    injectiveTightVecForm a b i j 0 = (i : ℝ) :=
  rfl

/-- Second coordinate of `injectiveTightVecForm a b i j`. -/
@[simp, grind =]
theorem injectiveTightVecForm_apply_one (a b : ℕ) (i : Fin a) (j : Fin b) :
    injectiveTightVecForm a b i j 1 = (j : ℝ) :=
  rfl

/-- **Remark 4, Part 2 (injectivity)**: `injectiveTightVecForm a b` is injective on `Fin a × Fin b`
for all `a, b : ℕ`. -/
theorem injective_uncurry_injectiveTightVecForm (a b : ℕ) :
    Function.Injective (Function.uncurry (injectiveTightVecForm a b)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  have h0 : (i₁ : ℝ) = (i₂ : ℝ) := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hEq
  have h1 : (j₁ : ℝ) = (j₂ : ℝ) := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hEq
  exact Prod.ext (Fin.ext (Nat.cast_injective h0)) (Fin.ext (Nat.cast_injective h1))

/-- **Remark 4, Part 2 (tightness)**: for every positive `a : ℕ` and every `b : ℕ`, the injective
`v`-form `injectiveTightVecForm a b` is tight. -/
theorem isTightVec_injectiveTightVecForm {a b : ℕ} (ha : 0 < a) :
    IsTightVec (injectiveTightVecForm a b) := by
  intro φ ψ
  let f : Fin a → Fin a := fun i ↦ ψ (φ i)
  let x₀ : Fin a := ⟨0, ha⟩
  have hnotinj : ¬ Function.Injective (fun k : Fin (a + 1) ↦ f^[k.1] x₀) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  obtain ⟨r, s, hrs_eq, hrs_ne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hlt : r.1 < s.1 generalizing r s
  · exact this s r hrs_eq.symm hrs_ne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hrs_ne.symm))
  let d : ℕ := s.1 - r.1
  have hd : 0 < d := by omega
  let z₀ : Fin a := f^[r.1] x₀
  have hperiod : f^[d] z₀ = z₀ := by
    dsimp only [z₀, d]
    rw [← Function.iterate_add_apply, show s.1 - r.1 + r.1 = s.1 by omega]
    exact hrs_eq.symm
  let w : EuclideanSpace ℝ (Fin 2) :=
    (d : ℝ)⁻¹ • ∑ k : Fin d, injectiveTightVecForm a b (f^[k.1] z₀) (φ (f^[k.1] z₀))
  have hwφ : w ∈ convexHull ℝ (bobGraphImg (injectiveTightVecForm a b) φ) := by
    refine mem_convexHull_of_exists_fintype (fun _ : Fin d ↦ (d : ℝ)⁻¹)
      (fun k : Fin d ↦ injectiveTightVecForm a b (f^[k.1] z₀) (φ (f^[k.1] z₀)))
      (fun _ ↦ by positivity) ?_ (fun k ↦ ⟨f^[k.1] z₀, rfl⟩) ?_
    · simp [ne_of_gt (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
    · rw [← Finset.smul_sum]
  have hwψ : w ∈ convexHull ℝ (aliceGraphImg (injectiveTightVecForm a b) ψ) := by
    refine mem_convexHull_of_exists_fintype (fun _ : Fin d ↦ (d : ℝ)⁻¹)
      (fun k : Fin d ↦ injectiveTightVecForm a b (ψ (φ (f^[k.1] z₀))) (φ (f^[k.1] z₀)))
      (fun _ ↦ by positivity) ?_ (fun k ↦ ⟨φ (f^[k.1] z₀), rfl⟩) ?_
    · simp [ne_of_gt (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
    · rw [← Finset.smul_sum]
      ext idx
      fin_cases idx
      · simp only [w, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
          injectiveTightVecForm, Fin.zero_eta, Matrix.cons_val_zero]
        congr 1
        have hstep :
            ∀ k : ℕ, ((ψ (φ (f^[k] z₀)) : Fin a) : ℝ) = ((f^[k + 1] z₀ : Fin a) : ℝ) :=
          fun k ↦ by
            change ((f (f^[k] z₀) : Fin a) : ℝ) = _
            rw [← Function.iterate_succ_apply' f k z₀]
        simp_rw [hstep]
        rcases hd_eq : d with _ | d'
        · omega
        · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_castSucc, Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
            Fin.val_last]
          have hlast : f^[d' + 1] z₀ = z₀ := hd_eq ▸ hperiod
          rw [hlast]
          ring
      · simp only [w, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
          injectiveTightVecForm, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact ⟨w, hwφ, hwψ⟩

private def cell2x2Nat (i j : Fin 2) : ℕ × ℕ :=
  match i, j with
  | 0, 0 => (0, 0)
  | 0, 1 => (2, 0)
  | 1, 0 => (0, 2)
  | 1, 1 => (1, 1)

private noncomputable def counterexampleVecForm2x2 (i j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(cell2x2Nat i j).1 / (2 : ℝ), (cell2x2Nat i j).2 / (2 : ℝ)]

private lemma tight_2x2_dec :
    ∀ (φ ψ : Fin 2 → Fin 2), ∃ (a b : Fin 3),
      a.1 * (cell2x2Nat 0 (φ 0)).1 + (2 - a.1) * (cell2x2Nat 1 (φ 1)).1 =
        b.1 * (cell2x2Nat (ψ 0) 0).1 + (2 - b.1) * (cell2x2Nat (ψ 1) 1).1 ∧
      a.1 * (cell2x2Nat 0 (φ 0)).2 + (2 - a.1) * (cell2x2Nat 1 (φ 1)).2 =
        b.1 * (cell2x2Nat (ψ 0) 0).2 + (2 - b.1) * (cell2x2Nat (ψ 1) 1).2 := by
  decide

/-- **Remark 4, Part 3**: there exists a finite `2 × 2` tight (hence zero-sum-solvable) vector
game form that is **not** Nash-solvable. -/
theorem exists_isTightVec_not_isNashSolvableVec :
    ∃ g_v : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsTightVec g_v ∧ ¬ IsNashSolvableVec g_v := by
  refine ⟨counterexampleVecForm2x2, ?_, ?_⟩
  · intro φ ψ
    obtain ⟨a, b, h0, h1⟩ := tight_2x2_dec φ ψ
    let w : EuclideanSpace ℝ (Fin 2) :=
      ((a.1 : ℝ) / 2) • counterexampleVecForm2x2 0 (φ 0) +
        (((2 - a.1 : ℕ) : ℝ) / 2) • counterexampleVecForm2x2 1 (φ 1)
    have hwφ : w ∈ convexHull ℝ (bobGraphImg counterexampleVecForm2x2 φ) :=
      convex_convexHull ℝ _
        (subset_convexHull ℝ (bobGraphImg counterexampleVecForm2x2 φ) ⟨0, rfl⟩)
        (subset_convexHull ℝ (bobGraphImg counterexampleVecForm2x2 φ) ⟨1, rfl⟩)
        (by positivity) (by positivity) (by
          have : (a.1 : ℝ) + ((2 - a.1 : ℕ) : ℝ) = 2 := by
            exact_mod_cast Nat.add_sub_of_le (by omega)
          linarith)
    have hwψ : w ∈ convexHull ℝ (aliceGraphImg counterexampleVecForm2x2 ψ) := by
      have heq : w = ((b.1 : ℝ) / 2) • counterexampleVecForm2x2 (ψ 0) 0 +
          (((2 - b.1 : ℕ) : ℝ) / 2) • counterexampleVecForm2x2 (ψ 1) 1 := by
        have h0' : ((a.1 * (cell2x2Nat 0 (φ 0)).1 + (2 - a.1) * (cell2x2Nat 1 (φ 1)).1 : ℕ) : ℝ) =
            ((b.1 * (cell2x2Nat (ψ 0) 0).1 + (2 - b.1) * (cell2x2Nat (ψ 1) 1).1 : ℕ) : ℝ) :=
          congrArg Nat.cast h0
        have h1' : ((a.1 * (cell2x2Nat 0 (φ 0)).2 + (2 - a.1) * (cell2x2Nat 1 (φ 1)).2 : ℕ) : ℝ) =
            ((b.1 * (cell2x2Nat (ψ 0) 0).2 + (2 - b.1) * (cell2x2Nat (ψ 1) 1).2 : ℕ) : ℝ) :=
          congrArg Nat.cast h1
        push_cast at h0' h1'
        ext k
        rcases k with ⟨_ | _ | k, hk⟩
        · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
          rw [hk0]
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterexampleVecForm2x2,
            Matrix.cons_val_zero]
          linarith
        · have hk1 : (⟨0 + 1, hk⟩ : Fin 2) = 1 := rfl
          rw [hk1]
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterexampleVecForm2x2,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith
        · omega
      rw [heq]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ (aliceGraphImg counterexampleVecForm2x2 ψ) ⟨0, rfl⟩)
        (subset_convexHull ℝ (aliceGraphImg counterexampleVecForm2x2 ψ) ⟨1, rfl⟩)
        (by positivity) (by positivity) (by
          have : (b.1 : ℝ) + ((2 - b.1 : ℕ) : ℝ) = 2 := by
            exact_mod_cast Nat.add_sub_of_le (by omega)
          linarith)
    exact ⟨w, hwφ, hwψ⟩
  · intro hns
    obtain ⟨x, y, hA, hB⟩ := hns (WithLp.toLp 2 ![-2, -1]) (WithLp.toLp 2 ![1, 2])
    fin_cases x <;> fin_cases y
    · have h := hB 1
      simp [vecReward_apply, Fin.sum_univ_two, counterexampleVecForm2x2, cell2x2Nat] at h
      linarith
    · have h := hA 1
      simp [vecReward_apply, Fin.sum_univ_two, counterexampleVecForm2x2, cell2x2Nat] at h
      linarith
    · have h := hA 0
      simp [vecReward_apply, Fin.sum_univ_two, counterexampleVecForm2x2, cell2x2Nat] at h
      linarith
    · have h := hB 0
      simp [vecReward_apply, Fin.sum_univ_two, counterexampleVecForm2x2, cell2x2Nat] at h
      linarith

end VectorGameForms

/-! ### Subsection 2.2: Mean Payoff Games -/

section MeanPayoffGames

variable {V : Type*}

/-- The list of directed arcs `(v₀, v₁), ..., (v_{k-1}, v₀)` traversed by a closed vertex list
`C = [v₀, ..., v_{k-1}]` (Section 2.2). -/
def cycleArcList : List V → List (V × V)
  | [] => []
  | v :: vs => (v :: vs).zip (vs ++ [v])

/-- Definitional unfolding of `cycleArcList`. -/
theorem cycleArcList_def :
    (cycleArcList : List V → List (V × V)) = fun
      | [] => []
      | v :: vs => (v :: vs).zip (vs ++ [v]) :=
  rfl

/-- `cycleArcList [] = []`. -/
@[simp, grind =]
theorem cycleArcList_nil : cycleArcList ([] : List V) = [] :=
  rfl

/-- `cycleArcList (v :: vs) = (v :: vs).zip (vs ++ [v])`. -/
@[simp, grind =]
theorem cycleArcList_cons (v : V) (vs : List V) :
    cycleArcList (v :: vs) = (v :: vs).zip (vs ++ [v]) :=
  rfl

/-- The number of arcs in `cycleArcList C` equals `C.length`. -/
@[simp]
theorem length_cycleArcList (C : List V) : (cycleArcList C).length = C.length := by
  cases C with
  | nil => rfl
  | cons v vs => simp

private lemma cycleArcList_nodup {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    (cycleArcList C).Nodup := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons v vs =>
    refine List.Nodup.of_map Prod.fst ?_
    have hlen : (v :: vs).length ≤ (vs ++ [v]).length := by simp
    rw [cycleArcList_cons, List.map_fst_zip hlen]
    exact hC.nodup

private lemma mem_zip_tail_append_adj {D : Digraph V} (u : V) :
    ∀ {L : List V} (hne : L ≠ []),
      L.IsChain D.Adj → D.Adj (L.getLast hne) u →
      ∀ {p : V × V}, p ∈ L.zip (L.tail ++ [u]) → D.Adj p.1 p.2
  | [], hne, _, _, _, _ => absurd rfl hne
  | [a], _, _, hlast, p, hp => by
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.mem_singleton] at hp
    rw [hp]; simpa using hlast
  | a :: b :: bs, _, hchain, hlast, p, hp => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
    rcases List.isChain_cons_cons.mp hchain with ⟨hab, hrest⟩
    rcases hp with rfl | hp'
    · exact hab
    · exact mem_zip_tail_append_adj u (List.cons_ne_nil b bs) hrest
        (by simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hlast) hp'

private lemma mem_cycleArcList_adj {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {p : V × V} (hp : p ∈ cycleArcList C) : D.Adj p.1 p.2 := by
  cases C with
  | nil => simp at hp
  | cons v vs =>
    exact mem_zip_tail_append_adj v (List.cons_ne_nil v vs) hC.isChain hC.adj_getLast_head hp

/-- The finite set of directed arcs traversed by a closed vertex list `C` (Section 2.2). -/
def cycleArcFinset [DecidableEq V] (C : List V) : Finset (V × V) :=
  (cycleArcList C).toFinset

/-- Definitional unfolding of `cycleArcFinset`. -/
theorem cycleArcFinset_def [DecidableEq V] (C : List V) :
    cycleArcFinset C = (cycleArcList C).toFinset :=
  rfl

/-- Membership in `cycleArcFinset C` is membership in `cycleArcList C`. -/
@[simp, grind =]
theorem mem_cycleArcFinset_iff [DecidableEq V] {C : List V} {p : V × V} :
    p ∈ cycleArcFinset C ↔ p ∈ cycleArcList C :=
  List.mem_toFinset

/-- For a directed cycle `C`, `(cycleArcFinset C).card = C.length`. -/
theorem card_cycleArcFinset [DecidableEq V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    (cycleArcFinset C).card = C.length := by
  rw [cycleArcFinset_def, List.toFinset_card_of_nodup (cycleArcList_nodup hC), length_cycleArcList]

/-- Normalized arc-occupation indicator `w(C) ∈ EuclideanSpace ℝ (D.arcSet)` of a closed cycle
`C`, taking value `(C.length : ℝ)⁻¹` on arcs of `C` and `0` elsewhere (Section 2.2). -/
noncomputable def cycleArcIndicator [DecidableEq V] (D : Digraph V) (C : List V) :
    EuclideanSpace ℝ (D.arcSet) := by
  classical
  exact WithLp.toLp 2 fun e : D.arcSet ↦
    if e.1 ∈ cycleArcFinset C then (C.length : ℝ)⁻¹ else 0

/-- Definitional unfolding of `cycleArcIndicator`. -/
theorem cycleArcIndicator_def [DecidableEq V] (D : Digraph V) (C : List V) :
    cycleArcIndicator D C =
      WithLp.toLp 2 (fun e : D.arcSet ↦
        if e.1 ∈ cycleArcFinset C then (C.length : ℝ)⁻¹ else 0) := by
  unfold cycleArcIndicator
  congr

/-- Coordinate evaluation of `cycleArcIndicator D C`. -/
@[simp, grind =]
theorem cycleArcIndicator_apply [DecidableEq V] (D : Digraph V) (C : List V)
    (e : D.arcSet) :
    cycleArcIndicator D C e = if e.1 ∈ cycleArcFinset C then (C.length : ℝ)⁻¹ else 0 := by
  rw [cycleArcIndicator_def]

/-- Every coordinate of `cycleArcIndicator D C` is nonnegative. -/
theorem cycleArcIndicator_nonneg [DecidableEq V] (D : Digraph V) (C : List V)
    (e : D.arcSet) :
    0 ≤ cycleArcIndicator D C e := by
  rw [cycleArcIndicator_apply]
  split_ifs <;> positivity

/-- For any directed cycle `C` in `D`, the entries of `cycleArcIndicator D C` sum to `1`
(Section 2.2). -/
theorem sum_cycleArcIndicator_eq_one [DecidableEq V] (D : Digraph V) [Fintype ↥D.arcSet]
    {C : List V} (hC : D.IsDirectedCycle C) :
    ∑ e : D.arcSet, cycleArcIndicator D C e = 1 := by
  classical
  simp_rw [cycleArcIndicator_apply]
  rw [← Finset.sum_filter]
  have hcard :
      (Finset.univ.filter (fun e : D.arcSet ↦ e.1 ∈ cycleArcFinset C)).card =
        (cycleArcFinset C).card := by
    refine Finset.card_bij (fun (e : D.arcSet) _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun e₁ _ e₂ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
    have hadj : p ∈ D.arcSet := mem_cycleArcList_adj hC (mem_cycleArcFinset_iff.mp hp)
    exact ⟨⟨p, hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  rw [Finset.sum_const, hcard, card_cycleArcFinset hC, nsmul_eq_mul]
  exact mul_inv_cancel₀ ((Nat.cast_pos.mpr hC.isDirectedPath.length_pos : (0 : ℝ) < C.length)).ne'

/-- Mean-payoff reward identity `vecReward u (cycleArcIndicator D C) = |C|⁻¹ ∑_{e ∈ C} u_e`
(Section 2.2). -/
theorem vecReward_cycleArcIndicator [DecidableEq V] (D : Digraph V) [Fintype ↥D.arcSet]
    (u : EuclideanSpace ℝ (D.arcSet)) (C : List V) :
    vecReward u (cycleArcIndicator D C) =
      (C.length : ℝ)⁻¹ * ∑ e : D.arcSet with e.1 ∈ cycleArcFinset C, u e := by
  rw [vecReward_apply]
  simp_rw [cycleArcIndicator_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]

/-- A finite sink-free deterministic graphical game structure `Γ = (V, E)` with partition
`V = V_A ∪ V_B` for mean payoff games (Section 2.2). -/
structure MeanPayoffGame (V : Type*) where
  /-- Underlying directed graph of positions and moves. -/
  digraph : Digraph V
  /-- Position ownership predicate (`true` for Alice `V_A`, `false` for Bob `V_B`). -/
  isAlice : V → Bool
  /-- Absence of terminal positions (`V_T = ∅`): every vertex has at least one outgoing move. -/
  no_sink : ∀ v : V, (digraph.outNeighborSet v).Nonempty

/-- Stationary strategies of Alice in `G`, choosing an outgoing move from each `v ∈ V_A`. -/
abbrev AliceStrategy (G : MeanPayoffGame V) :=
  ∀ v : {v : V // G.isAlice v = true}, G.digraph.outNeighborSet v.1

/-- Stationary strategies of Bob in `G`, choosing an outgoing move from each `v ∈ V_B`. -/
abbrev BobStrategy (G : MeanPayoffGame V) :=
  ∀ v : {v : V // G.isAlice v = false}, G.digraph.outNeighborSet v.1

/-- One-step deterministic transition `V → V` induced by stationary strategies `(x, y)`. -/
def MeanPayoffGame.step (G : MeanPayoffGame V) (x : AliceStrategy G) (y : BobStrategy G)
    (v : V) : V :=
  if h : G.isAlice v = true then (x ⟨v, h⟩).1
  else (y ⟨v, Bool.eq_false_iff.mpr h⟩).1

/-- Definitional unfolding of `MeanPayoffGame.step`. -/
theorem MeanPayoffGame.step_def (G : MeanPayoffGame V) (x : AliceStrategy G) (y : BobStrategy G)
    (v : V) :
    G.step x y v = if h : G.isAlice v = true then (x ⟨v, h⟩).1
      else (y ⟨v, Bool.eq_false_iff.mpr h⟩).1 :=
  rfl

/-- Every step `(v, G.step x y v)` is a directed arc of `G.digraph`. -/
theorem MeanPayoffGame.adj_step (G : MeanPayoffGame V) (x : AliceStrategy G) (y : BobStrategy G)
    (v : V) :
    G.digraph.Adj v (G.step x y v) := by
  dsimp only [MeanPayoffGame.step]
  split_ifs with h
  · exact (x ⟨v, h⟩).2
  · exact (y ⟨v, Bool.eq_false_iff.mpr h⟩).2

/-- Every discrete transition map `f : V → V` on a finite type `V` enters a directed cycle of its
functional digraph starting from any initial vertex `v₀`. -/
theorem exists_functional_cycle [Finite V] (f : V → V) (v₀ : V) :
    ∃ C : List V, (⟨fun u v ↦ v = f u⟩ : Digraph V).IsDirectedCycle C ∧ ∃ s : ℕ, f^[s] v₀ ∈ C := by
  classical
  have hrep : ∃ t : ℕ, 0 < t ∧ ∃ s < t, f^[s] v₀ = f^[t] v₀ := by
    let _ : Fintype V := Fintype.ofFinite V
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card V + 1) ↦ f^[k.1] v₀) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    obtain ⟨r, s, hrs_eq, hrs_ne⟩ := Function.not_injective_iff.mp hnotinj
    rcases lt_trichotomy r.1 s.1 with hlt | heq | hgt
    · exact ⟨s.1, by omega, r.1, hlt, hrs_eq⟩
    · exact (hrs_ne (Fin.ext heq)).elim
    · exact ⟨r.1, by omega, s.1, hgt, hrs_eq.symm⟩
  set t : ℕ := Nat.find hrep
  have ht_spec : 0 < t ∧ ∃ s < t, f^[s] v₀ = f^[t] v₀ := Nat.find_spec hrep
  set s : ℕ := Classical.choose ht_spec.2
  have hs_spec : s < t ∧ f^[s] v₀ = f^[t] v₀ := Classical.choose_spec ht_spec.2
  set d : ℕ := t - s
  have hd : 0 < d := by omega
  set C : List V := (List.range d).map (fun i ↦ f^[s + i] v₀)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, s, List.mem_map.mpr ⟨0, List.mem_range.mpr hd, by simp⟩⟩
  · intro hnil
    have hlen : C.length = 0 := by simp [hnil]
    simp only [C, List.length_map, List.length_range] at hlen
    omega
  · refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hij ↦ ?_
    rw [List.mem_range] at hi hj
    by_contra hne
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Nat.find_min hrep (m := s + j) (by omega) ⟨by omega, s + i, by omega, hij⟩
    · exact hne rfl
    · exact Nat.find_min hrep (m := s + i) (by omega) ⟨by omega, s + j, by omega, hij.symm⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [C, List.length_map, List.length_range] at hi
    simp only [C, List.getElem_map, List.getElem_range]
    rw [show s + (i + 1) = (s + i) + 1 by omega, Function.iterate_succ_apply']
  · have hCne : C ≠ [] := by
      intro hnil
      have hlen : C.length = 0 := by simp [hnil]
      simp only [C, List.length_map, List.length_range] at hlen
      omega
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [C, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      add_zero]
    have hlast_eq : s + (d - 1) + 1 = t := by omega
    rw [← Function.iterate_succ_apply' f (s + (d - 1)) v₀, Nat.succ_eq_add_one, hlast_eq,
      ← hs_spec.2]

/-- The eventual directed cycle `C(x, y)` of the lasso play starting at `v₀` under stationary
strategies `(x, y)` in a finite sink-free mean payoff game `G` (Section 2.2). -/
noncomputable def eventualCycle [Finite V] (G : MeanPayoffGame V)
    (x : AliceStrategy G) (y : BobStrategy G) (v₀ : V) : List V :=
  Classical.choose (exists_functional_cycle (G.step x y) v₀)

/-- `eventualCycle G x y v₀` is a directed cycle in `G.digraph`. -/
theorem eventualCycle_isDirectedCycle [Finite V] (G : MeanPayoffGame V)
    (x : AliceStrategy G) (y : BobStrategy G) (v₀ : V) :
    G.digraph.IsDirectedCycle (eventualCycle G x y v₀) :=
  (Classical.choose_spec (exists_functional_cycle (G.step x y) v₀)).1.mono
    fun u _ h ↦ h ▸ G.adj_step x y u

/-- `eventualCycle G x y v₀` has positive length. -/
theorem eventualCycle_length_pos [Finite V] (G : MeanPayoffGame V)
    (x : AliceStrategy G) (y : BobStrategy G) (v₀ : V) :
    0 < (eventualCycle G x y v₀).length :=
  (eventualCycle_isDirectedCycle G x y v₀).isDirectedPath.length_pos

/-- `eventualCycle G x y v₀` has no duplicate vertices. -/
theorem eventualCycle_nodup [Finite V] (G : MeanPayoffGame V)
    (x : AliceStrategy G) (y : BobStrategy G) (v₀ : V) :
    (eventualCycle G x y v₀).Nodup :=
  (eventualCycle_isDirectedCycle G x y v₀).nodup

/-- An ordered pair `p` lies in `cycleArcList (eventualCycle G x y v₀)` if and only if `p.1` lies
on `eventualCycle G x y v₀` and `p.2 = G.step x y p.1`. -/
theorem eventualCycle_mem_cycleArcList_iff [Finite V] (G : MeanPayoffGame V)
    (x : AliceStrategy G) (y : BobStrategy G) (v₀ : V) (p : V × V) :
    p ∈ cycleArcList (eventualCycle G x y v₀) ↔
      p.1 ∈ eventualCycle G x y v₀ ∧ p.2 = G.step x y p.1 := by
  have hspec := (Classical.choose_spec (exists_functional_cycle (G.step x y) v₀)).1
  constructor
  · intro hp
    refine ⟨?_, mem_cycleArcList_adj hspec hp⟩
    cases hC : eventualCycle G x y v₀ with
    | nil => simp [hC] at hp
    | cons v vs =>
      rw [hC, cycleArcList_cons] at hp
      exact (List.of_mem_zip hp).1
  · rintro ⟨hp1, hp2⟩
    cases hC : eventualCycle G x y v₀ with
    | nil => simp [hC] at hp1
    | cons v vs =>
      rw [hC] at hp1
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hp1
      have hi' : i < ((v :: vs).zip (vs ++ [v])).length := by
        simp only [List.length_cons] at hi
        simp; omega
      have hmem : ((v :: vs).zip (vs ++ [v]))[i]'hi' ∈ cycleArcList (eventualCycle G x y v₀) := by
        rw [hC, cycleArcList_cons]
        exact List.getElem_mem hi'
      have hstep : (((v :: vs).zip (vs ++ [v]))[i]'hi').2 =
          G.step x y (((v :: vs).zip (vs ++ [v]))[i]'hi').1 :=
        mem_cycleArcList_adj hspec hmem
      have hpair : ((v :: vs).zip (vs ++ [v]))[i]'hi' = p := by
        apply Prod.ext
        · simpa [List.getElem_zip] using hi_eq
        · rw [hstep]
          simpa [List.getElem_zip, hi_eq] using hp2.symm
      rw [← hC, ← hpair]
      exact hmem

/-- Eventual periodicity of the lasso orbit `(G.step x y)^[t] v₀` along `eventualCycle G x y v₀`. -/
theorem eventualCycle_iterate_periodic [Finite V] (G : MeanPayoffGame V)
    (x : AliceStrategy G) (y : BobStrategy G) (v₀ : V) :
    ∃ t₀ : ℕ, ∀ k : ℕ,
      (G.step x y)^[t₀ + k] v₀ =
        (eventualCycle G x y v₀)[k % (eventualCycle G x y v₀).length]'(Nat.mod_lt _
          (eventualCycle_length_pos G x y v₀)) := by
  have hspec := Classical.choose_spec (exists_functional_cycle (G.step x y) v₀)
  set C : List V := eventualCycle G x y v₀
  have hC : (⟨fun u v ↦ v = G.step x y u⟩ : Digraph V).IsDirectedCycle C := hspec.1
  have hpos : 0 < C.length := eventualCycle_length_pos G x y v₀
  have hstep_mod : ∀ (i : ℕ) (hi : i < C.length),
      G.step x y (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) := by
    intro i hi
    by_cases hlt : i + 1 < C.length
    · have hchain := List.isChain_iff_getElem.mp hC.isChain i hlt
      have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
      simpa only [hmod] using hchain.symm
    · have hieq : i = C.length - 1 := by omega
      have hlast : C[i]'hi = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]
        congr 1
      have hmod : (i + 1) % C.length = 0 := by
        rw [show i + 1 = C.length by omega, Nat.mod_self]
      have hhead : C[0]'hpos = C.head hC.ne_nil := (List.head_eq_getElem_zero hC.ne_nil).symm
      simp only [hmod, hlast, hhead]
      exact hC.adj_getLast_head.symm
  have hiter_mod : ∀ (m i : ℕ) (hi : i < C.length),
      (G.step x y)^[m] (C[i]'hi) = C[(i + m) % C.length]'(Nat.mod_lt _ hpos) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, add_zero]
      congr 1
      exact (Nat.mod_eq_of_lt hi).symm
    | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply', ih i hi, hstep_mod]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  obtain ⟨s, hs⟩ := hspec.2
  have hs' : (G.step x y)^[s] v₀ ∈ C := hs
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hs'
  refine ⟨s + (C.length - i), fun k ↦ ?_⟩
  rw [show s + (C.length - i) + k = (C.length - i + k) + s by omega, Function.iterate_add_apply,
    ← hi_eq, hiter_mod]
  congr 1
  rw [show i + (C.length - i + k) = C.length + k by omega, Nat.add_mod_left]

/-- Vector game form (`v`-form) induced by a finite sink-free mean payoff game `G` with initial
position `v₀` (Section 2.2). -/
noncomputable def meanPayoffVecForm [Fintype V] [DecidableEq V]
    (G : MeanPayoffGame V) (v₀ : V) (x : AliceStrategy G) (y : BobStrategy G) :
    EuclideanSpace ℝ (G.digraph.arcSet) :=
  cycleArcIndicator G.digraph (eventualCycle G x y v₀)

/-- Definitional unfolding of `meanPayoffVecForm`. -/
theorem meanPayoffVecForm_def [Fintype V] [DecidableEq V] (G : MeanPayoffGame V) (v₀ : V) :
    meanPayoffVecForm G v₀ =
      fun x y ↦ cycleArcIndicator G.digraph (eventualCycle G x y v₀) :=
  rfl

/-- Evaluation of `meanPayoffVecForm G v₀`. -/
@[simp, grind =]
theorem meanPayoffVecForm_apply [Fintype V] [DecidableEq V] (G : MeanPayoffGame V) (v₀ : V)
    (x : AliceStrategy G) (y : BobStrategy G) :
    meanPayoffVecForm G v₀ x y = cycleArcIndicator G.digraph (eventualCycle G x y v₀) :=
  rfl

private def sparseBipartite6Adj (u v : Fin 6) : Bool :=
  (u == 0 && (v == 3 || v == 4)) ||
  (u == 1 && (v == 4 || v == 5)) ||
  (u == 2 && v == 3) ||
  (u == 3 && (v == 0 || v == 1)) ||
  (u == 4 && (v == 1 || v == 2)) ||
  (u == 5 && v == 0)

private def bipartite6Digraph : Digraph (Fin 6) where
  Adj u v := sparseBipartite6Adj u v = true

private instance : DecidableRel bipartite6Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sparseBipartite6Adj u v = true))

private def bipartite6MeanPayoff : MeanPayoffGame (Fin 6) where
  digraph := bipartite6Digraph
  isAlice v := decide (v.1 < 3)
  no_sink v := by
    fin_cases v
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

private def arcWeightNatA (u v : Fin 6) : ℕ :=
  if u == 0 && v == 3 then 3
  else if u == 0 && v == 4 then 4
  else if u == 1 && v == 4 then 1
  else if u == 1 && v == 5 then 1
  else if u == 2 && v == 3 then 1
  else if u == 3 && v == 0 then 3
  else if u == 3 && v == 1 then 2
  else if u == 4 && v == 1 then 2
  else if u == 4 && v == 2 then 3
  else if u == 5 && v == 0 then 1
  else 0

private def arcWeightNatB (u v : Fin 6) : ℕ :=
  if u == 0 && v == 4 then 1
  else if u == 1 && v == 4 then 2
  else if u == 3 && v == 0 then 1
  else if u == 3 && v == 1 then 3
  else if u == 4 && v == 1 then 2
  else if u == 4 && v == 2 then 3
  else 0

private def step6 (pa pb : Fin 2 × Fin 2) (v : Fin 6) : Fin 6 :=
  if v == 0 then (if pa.1 == 0 then 3 else 4)
  else if v == 1 then (if pa.2 == 0 then 4 else 5)
  else if v == 2 then 3
  else if v == 3 then (if pb.1 == 0 then 0 else 1)
  else if v == 4 then (if pb.2 == 0 then 1 else 2)
  else 0

private def alice6 (pa : Fin 2 × Fin 2) : AliceStrategy bipartite6MeanPayoff :=
  fun v ↦ ⟨step6 pa (0, 0) v.1, by
    change sparseBipartite6Adj v.1 (step6 pa (0, 0) v.1) = true
    rcases v with ⟨v, _⟩
    revert pa v; decide⟩

private def bob6 (pb : Fin 2 × Fin 2) : BobStrategy bipartite6MeanPayoff :=
  fun v ↦ ⟨step6 (0, 0) pb v.1, by
    change sparseBipartite6Adj v.1 (step6 (0, 0) pb v.1) = true
    rcases v with ⟨v, _⟩
    revert pb v; decide⟩

private lemma step_alice6_bob6 (pa pb : Fin 2 × Fin 2) :
    bipartite6MeanPayoff.step (alice6 pa) (bob6 pb) = step6 pa pb := by
  ext v
  dsimp only [MeanPayoffGame.step]
  by_cases ha : bipartite6MeanPayoff.isAlice v = true
  · simp only [ha, ↓reduceDIte, alice6, step6]
    fin_cases v <;> simp [bipartite6MeanPayoff] at ha ⊢
  · simp only [ha, bob6, step6]
    fin_cases v <;> simp [bipartite6MeanPayoff] at ha ⊢

private def extractCycleAux (f : Fin 6 → Fin 6) :
    ℕ → Fin 6 → List (Fin 6) → List (Fin 6)
  | 0, _, seen => seen.reverse
  | n + 1, cur, seen =>
    if cur ∈ seen then
      (seen.takeWhile (· ≠ cur)).reverse ++ [cur]
    else
      extractCycleAux f n (f cur) (cur :: seen)

private def cycle6 (pa pb : Fin 2 × Fin 2) : List (Fin 6) :=
  extractCycleAux (step6 pa pb) 7 0 []

private def totalPayoff6Nat (w : Fin 6 → Fin 6 → ℕ) (pa pb : Fin 2 × Fin 2) : ℕ :=
  ((cycleArcList (cycle6 pa pb)).map (fun p ↦ w p.1 p.2)).sum

private lemma no_ne_6_dec :
    ∀ (pa pb : Fin 2 × Fin 2),
      (∃ pa' : Fin 2 × Fin 2,
        totalPayoff6Nat arcWeightNatA pa pb * (cycle6 pa' pb).length <
          totalPayoff6Nat arcWeightNatA pa' pb * (cycle6 pa pb).length) ∨
      (∃ pb' : Fin 2 × Fin 2,
        totalPayoff6Nat arcWeightNatB pa pb * (cycle6 pa pb').length <
          totalPayoff6Nat arcWeightNatB pa pb' * (cycle6 pa pb).length) := by
  decide

private def checkCycle6 (pa pb : Fin 2 × Fin 2) : Bool :=
  let C := cycle6 pa pb
  C.Nodup &&
    (cycleArcList C).all (fun p ↦ decide (p.2 = step6 pa pb p.1)) &&
    (List.range 7).any (fun k ↦ decide ((step6 pa pb)^[k] 0 ∈ C))

private lemma checkCycle6_dec : ∀ (pa pb : Fin 2 × Fin 2), checkCycle6 pa pb = true := by
  decide

private lemma getElem_tail_append_singleton (v : V) (vs : List V) (i : ℕ)
    (hi : i < (v :: vs).length) :
    (vs ++ [v])[i]'(by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢; omega) =
      (v :: vs)[(i + 1) % (v :: vs).length]'(Nat.mod_lt _ (by simp)) := by
  simp only [List.length_cons] at hi ⊢
  by_cases hlast : i + 1 < vs.length + 1
  · have hmod : (i + 1) % (vs.length + 1) = i + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    cases i with
    | zero =>
      have hvs0 : 0 < vs.length := by omega
      exact List.getElem_append_left hvs0
    | succ i' =>
      have hi'' : i' + 1 < vs.length := by omega
      simp [List.getElem_append_left hi'']
  · have hieq : i = vs.length := by omega
    simp [hieq]

private lemma cycle6_props (pa pb : Fin 2 × Fin 2) :
    (cycle6 pa pb).Nodup ∧
    (∀ p ∈ cycleArcList (cycle6 pa pb), p.2 = step6 pa pb p.1) ∧
    ∃ k : ℕ, (step6 pa pb)^[k] 0 ∈ cycle6 pa pb := by
  have h := checkCycle6_dec pa pb
  simp only [checkCycle6, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hnd, hall⟩, ⟨k, _, hk⟩⟩ := h
  exact ⟨hnd, hall, k, hk⟩

private lemma cycle6_isDirectedCycle (pa pb : Fin 2 × Fin 2) :
    bipartite6Digraph.IsDirectedCycle (cycle6 pa pb) := by
  obtain ⟨hnd, hstep, _, hk⟩ := cycle6_props pa pb
  have hne : cycle6 pa pb ≠ [] := List.ne_nil_of_mem hk
  cases hC : cycle6 pa pb with
  | nil => exact absurd hC hne
  | cons v vs =>
    have hnd' : (v :: vs).Nodup := hC ▸ hnd
    have hstep' : ∀ p ∈ cycleArcList (v :: vs), p.2 = step6 pa pb p.1 := fun p hp ↦
      hstep p (hC ▸ hp)
    have hadj_all : ∀ p ∈ (v :: vs).zip (vs ++ [v]), bipartite6Digraph.Adj p.1 p.2 := by
      intro p hp
      rw [hstep' p hp]
      have h1 : ∀ (pa' pb' : Fin 2 × Fin 2) (u : Fin 6),
          sparseBipartite6Adj u (step6 pa' pb' u) = true := by decide
      exact h1 pa pb p.1
    refine ⟨List.cons_ne_nil v vs, hnd', ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_cons] at hi
      have hi' : i < ((v :: vs).zip (vs ++ [v])).length := by simp; omega
      have hmem := hadj_all _ (List.getElem_mem hi')
      rw [List.getElem_zip, getElem_tail_append_singleton v vs i (by simp; omega)] at hmem
      have hmod : (i + 1) % (vs.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, hmod] at hmem
      exact hmem
    · have hi' : vs.length < ((v :: vs).zip (vs ++ [v])).length := by simp
      have hmem := hadj_all _ (List.getElem_mem hi')
      rw [List.getElem_zip, getElem_tail_append_singleton v vs vs.length (by simp)] at hmem
      have hmod : (vs.length + 1) % (vs.length + 1) = 0 := Nat.mod_self _
      have h1 : (v :: vs)[vs.length]'(by simp) = (v :: vs).getLast (List.cons_ne_nil v vs) := by
        rw [List.getLast_eq_getElem]; congr 1
      have h2 : (v :: vs)[0]'(by simp) = (v :: vs).head (List.cons_ne_nil v vs) := rfl
      simp only [List.length_cons, hmod] at hmem
      rwa [h1, h2] at hmem

private lemma cycleArcList_mem_of_mem {D : Digraph V} {f : V → V} {C : List V}
    (hC : D.IsDirectedCycle C) (hf : ∀ p ∈ cycleArcList C, p.2 = f p.1) {u : V}
    (hu : u ∈ C) :
    (u, f u) ∈ cycleArcList C := by
  cases C with
  | nil => simp at hu
  | cons v vs =>
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_cons] at hidx
    have hidx' : idx < ((v :: vs).zip (vs ++ [v])).length := by simp; omega
    have hmem : ((v :: vs).zip (vs ++ [v]))[idx]'hidx' ∈ cycleArcList (v :: vs) :=
      List.getElem_mem hidx'
    have hstep := hf _ hmem
    rw [List.getElem_zip] at hmem hstep
    rw [← hstep]
    exact hmem

private lemma cycle_mem_iterate_of_mem {D : Digraph V} {f : V → V} {C : List V}
    (hC : D.IsDirectedCycle C) (hf : ∀ p ∈ cycleArcList C, p.2 = f p.1) {u : V}
    (hu : u ∈ C) (m : ℕ) :
    f^[m] u ∈ C := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have harc := cycleArcList_mem_of_mem hC hf ih
    cases C with
    | nil => simp at harc
    | cons v vs =>
      rw [cycleArcList_cons] at harc
      have hmem : f (f^[m] u) ∈ vs ++ [v] := (List.of_mem_zip harc).2
      rcases List.mem_append.mp hmem with hvs | hv
      · exact List.mem_cons_of_mem v hvs
      · rw [List.mem_singleton.mp hv]; exact List.mem_cons_self

private lemma functional_cycles_same_arcFinset [DecidableEq V] {D : Digraph V} {f : V → V}
    {C₁ C₂ : List V} (hC₁ : D.IsDirectedCycle C₁) (hC₂ : D.IsDirectedCycle C₂)
    (hf₁ : ∀ p ∈ cycleArcList C₁, p.2 = f p.1) (hf₂ : ∀ p ∈ cycleArcList C₂, p.2 = f p.1)
    {v₀ : V} {k₁ k₂ : ℕ} (hk₁ : f^[k₁] v₀ ∈ C₁) (hk₂ : f^[k₂] v₀ ∈ C₂) :
    cycleArcFinset C₁ = cycleArcFinset C₂ := by
  let k := max k₁ k₂
  have hw₁ : f^[k] v₀ ∈ C₁ := by
    rw [show k = (k - k₁) + k₁ by omega, Function.iterate_add_apply]
    exact cycle_mem_iterate_of_mem hC₁ hf₁ hk₁ (k - k₁)
  have hw₂ : f^[k] v₀ ∈ C₂ := by
    rw [show k = (k - k₂) + k₂ by omega, Function.iterate_add_apply]
    exact cycle_mem_iterate_of_mem hC₂ hf₂ hk₂ (k - k₂)
  suffices hsub : ∀ {A B : List V}, D.IsDirectedCycle A → D.IsDirectedCycle B →
      (∀ p ∈ cycleArcList A, p.2 = f p.1) → (∀ p ∈ cycleArcList B, p.2 = f p.1) →
      (∃ w, w ∈ A ∧ w ∈ B) → cycleArcFinset A ⊆ cycleArcFinset B from
    Finset.Subset.antisymm (hsub hC₁ hC₂ hf₁ hf₂ ⟨f^[k] v₀, hw₁, hw₂⟩)
      (hsub hC₂ hC₁ hf₂ hf₁ ⟨f^[k] v₀, hw₂, hw₁⟩)
  intro A B _ hB hfA hfB ⟨w, hwA, hwB⟩ p hp
  rw [mem_cycleArcFinset_iff] at hp ⊢
  have hp2 : p.2 = f p.1 := hfA p hp
  have hp1_mem : p.1 ∈ A := by
    cases A with
    | nil => simp at hp
    | cons a as =>
      rw [cycleArcList_cons] at hp
      exact (List.of_mem_zip hp).1
  have hreachA : ∀ u ∈ A, ∃ m : ℕ, f^[m] w = u := by
    cases A with
    | nil => simp at hwA
    | cons a as =>
      have hstep_mod : ∀ (i : ℕ) (hi : i < (a :: as).length),
          f ((a :: as)[i]'hi) =
            (a :: as)[(i + 1) % (a :: as).length]'(Nat.mod_lt _ (by simp)) := by
        intro i hi
        have hi' : i < ((a :: as).zip (as ++ [a])).length := by
          simp only [List.length_cons] at hi
          simp; omega
        have hmem : ((a :: as).zip (as ++ [a]))[i]'hi' ∈ cycleArcList (a :: as) :=
          List.getElem_mem hi'
        have hstep := hfA _ hmem
        rw [List.getElem_zip, getElem_tail_append_singleton a as i hi] at hstep
        exact hstep.symm
      have hiter_mod : ∀ (m i : ℕ) (hi : i < (a :: as).length),
          f^[m] ((a :: as)[i]'hi) =
            (a :: as)[(i + m) % (a :: as).length]'(Nat.mod_lt _ (by simp)) := by
        intro m
        induction m with
        | zero =>
          intro i hi
          simp only [Function.iterate_zero_apply, add_zero]
          congr 1
          exact (Nat.mod_eq_of_lt hi).symm
        | succ m ih =>
          intro i hi
          rw [Function.iterate_succ_apply', ih i hi, hstep_mod]
          congr 1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      intro u hu
      obtain ⟨iw, hiw, rfl⟩ := List.getElem_of_mem hwA
      obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
      let L := (a :: as).length
      let m := (iu + L - iw) % L
      refine ⟨m, ?_⟩
      rw [hiter_mod]
      congr 1
      have hmod_eq : (iw + (iu + L - iw) % L) % L = iu % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show iw + (iu + L - iw) = iu + L by omega,
          Nat.add_mod_right]
      rw [hmod_eq, Nat.mod_eq_of_lt hiu]
  cases p with
  | mk p1 p2 =>
    dsimp only at hp2 hp1_mem
    rcases hreachA p1 hp1_mem with ⟨m, hm⟩
    rw [hp2, ← hm]
    exact cycleArcList_mem_of_mem hB hfB (cycle_mem_iterate_of_mem hB hfB hwB m)

private lemma sparseBipartite6_alice_eq (x : AliceStrategy bipartite6MeanPayoff) :
    let pa : Fin 2 × Fin 2 :=
      (if (x ⟨0, by decide⟩).1 == 3 then 0 else 1, if (x ⟨1, by decide⟩).1 == 4 then 0 else 1)
    x = alice6 pa := by
  intro pa
  funext ⟨v, hv⟩
  apply Subtype.ext
  have hadj0 : ∀ u : Fin 6, sparseBipartite6Adj 0 u = true → u = 3 ∨ u = 4 := by decide
  have hadj1 : ∀ u : Fin 6, sparseBipartite6Adj 1 u = true → u = 4 ∨ u = 5 := by decide
  have hadj2 : ∀ u : Fin 6, sparseBipartite6Adj 2 u = true → u = 3 := by decide
  fin_cases v
  · have hadj : sparseBipartite6Adj 0 (x ⟨0, hv⟩).1 = true := (x ⟨0, hv⟩).2
    rcases hadj0 _ hadj with h | h <;> simp [alice6, pa, h, step6]
  · have hadj : sparseBipartite6Adj 1 (x ⟨1, hv⟩).1 = true := (x ⟨1, hv⟩).2
    rcases hadj1 _ hadj with h | h <;> simp [alice6, pa, h, step6]
  · have hadj : sparseBipartite6Adj 2 (x ⟨2, hv⟩).1 = true := (x ⟨2, hv⟩).2
    have h := hadj2 _ hadj; simp [alice6, h, step6]
  · simp [bipartite6MeanPayoff] at hv
  · simp [bipartite6MeanPayoff] at hv
  · simp [bipartite6MeanPayoff] at hv

private lemma sparseBipartite6_bob_eq (y : BobStrategy bipartite6MeanPayoff) :
    let pb : Fin 2 × Fin 2 :=
      (if (y ⟨3, by decide⟩).1 == 0 then 0 else 1, if (y ⟨4, by decide⟩).1 == 1 then 0 else 1)
    y = bob6 pb := by
  intro pb
  funext ⟨v, hv⟩
  apply Subtype.ext
  have hadj3 : ∀ u : Fin 6, sparseBipartite6Adj 3 u = true → u = 0 ∨ u = 1 := by decide
  have hadj4 : ∀ u : Fin 6, sparseBipartite6Adj 4 u = true → u = 1 ∨ u = 2 := by decide
  have hadj5 : ∀ u : Fin 6, sparseBipartite6Adj 5 u = true → u = 0 := by decide
  fin_cases v
  · simp [bipartite6MeanPayoff] at hv
  · simp [bipartite6MeanPayoff] at hv
  · simp [bipartite6MeanPayoff] at hv
  · have hadj : sparseBipartite6Adj 3 (y ⟨3, hv⟩).1 = true := (y ⟨3, hv⟩).2
    rcases hadj3 _ hadj with h | h <;> simp [bob6, pb, h, step6]
  · have hadj : sparseBipartite6Adj 4 (y ⟨4, hv⟩).1 = true := (y ⟨4, hv⟩).2
    rcases hadj4 _ hadj with h | h <;> simp [bob6, pb, h, step6]
  · have hadj : sparseBipartite6Adj 5 (y ⟨5, hv⟩).1 = true := (y ⟨5, hv⟩).2
    have h := hadj5 _ hadj; simp [bob6, h, step6]

/-- **Section 2.2 (non-Nash-solvability of mean payoff games)**: on a 6-vertex bipartite
sink-free mean payoff game, there exist utility vectors `(uA, uB)` without a pure-strategy
Nash equilibrium. -/
theorem exists_meanPayoff_not_isNashSolvableVec :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : MeanPayoffGame V)
      (_ : Fintype ↥G.digraph.arcSet) (v₀ : V),
      ¬ IsNashSolvableVec (meanPayoffVecForm G v₀) := by
  classical
  let instFinArc : Fintype ↥bipartite6Digraph.arcSet := Subtype.fintype _
  refine ⟨Fin 6, inferInstance, inferInstance, bipartite6MeanPayoff, instFinArc, 0, ?_⟩
  let uA : EuclideanSpace ℝ (bipartite6Digraph.arcSet) :=
    WithLp.toLp 2 fun e ↦ (arcWeightNatA e.1.1 e.1.2 : ℝ)
  let uB : EuclideanSpace ℝ (bipartite6Digraph.arcSet) :=
    WithLp.toLp 2 fun e ↦ (arcWeightNatB e.1.1 e.1.2 : ℝ)
  intro hns
  obtain ⟨x, y, hA, hB⟩ := hns uA uB
  let pa : Fin 2 × Fin 2 :=
    (if (x ⟨0, by decide⟩).1 == 3 then 0 else 1, if (x ⟨1, by decide⟩).1 == 4 then 0 else 1)
  let pb : Fin 2 × Fin 2 :=
    (if (y ⟨3, by decide⟩).1 == 0 then 0 else 1, if (y ⟨4, by decide⟩).1 == 1 then 0 else 1)
  have hx_eq : x = alice6 pa := sparseBipartite6_alice_eq x
  have hy_eq : y = bob6 pb := sparseBipartite6_bob_eq y
  rw [hx_eq, hy_eq] at hA hB
  have harc_eq : ∀ (pa' pb' : Fin 2 × Fin 2),
      cycleArcFinset (eventualCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0) =
        cycleArcFinset (cycle6 pa' pb') := by
    intro pa' pb'
    obtain ⟨_, hf6, k, hk⟩ := cycle6_props pa' pb'
    have hspec := Classical.choose_spec
      (exists_functional_cycle (bipartite6MeanPayoff.step (alice6 pa') (bob6 pb')) 0)
    have hfev :
        ∀ p ∈ cycleArcList
            (eventualCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0),
          p.2 = step6 pa' pb' p.1 := by
      intro p hp
      rw [← step_alice6_bob6]
      exact mem_cycleArcList_adj hspec.1 hp
    obtain ⟨s, hs⟩ := hspec.2
    have hs' : (step6 pa' pb')^[s] 0 ∈
        eventualCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0 := by
      simpa only [eventualCycle, step_alice6_bob6] using hs
    exact functional_cycles_same_arcFinset
      (eventualCycle_isDirectedCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0)
      (cycle6_isDirectedCycle pa' pb') hfev hf6 hs' hk
  have hsum_w : ∀ (w : Fin 6 → Fin 6 → ℕ) (p₀ q₀ : Fin 2 × Fin 2),
      (∑ e : bipartite6Digraph.arcSet with e.1 ∈ cycleArcFinset (cycle6 p₀ q₀),
        w e.1.1 e.1.2) = totalPayoff6Nat w p₀ q₀ := by
    intro w p₀ q₀
    have hC := cycle6_isDirectedCycle p₀ q₀
    have hzip_nd : (cycleArcList (cycle6 p₀ q₀)).Nodup := by
      cases hL : cycle6 p₀ q₀ with
      | nil => simp
      | cons a as =>
        rw [cycleArcList_cons]
        refine List.Nodup.of_map Prod.fst ?_
        rw [List.map_fst_zip (by simp)]
        exact hL ▸ hC.isDirectedPath.nodup
    have himg : (Finset.univ.filter
        (fun e : bipartite6Digraph.arcSet ↦ e.1 ∈ cycleArcFinset (cycle6 p₀ q₀))).image
        Subtype.val = cycleArcFinset (cycle6 p₀ q₀) := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨e, he, hp⟩ ↦ hp ▸ he, fun hp ↦
        ⟨⟨p, mem_cycleArcList_adj hC (mem_cycleArcFinset_iff.mp hp)⟩, hp, rfl⟩⟩
    have hsum_eq : (∑ e : bipartite6Digraph.arcSet with e.1 ∈ cycleArcFinset (cycle6 p₀ q₀),
        w e.1.1 e.1.2) = ∑ p ∈ cycleArcFinset (cycle6 p₀ q₀), w p.1 p.2 := by
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    rw [hsum_eq, cycleArcFinset, List.sum_toFinset _ hzip_nd]
    rfl
  have hrew_eq : ∀ (pa' pb' : Fin 2 × Fin 2),
      vecReward uA (meanPayoffVecForm bipartite6MeanPayoff 0 (alice6 pa') (bob6 pb')) =
        ((cycle6 pa' pb').length : ℝ)⁻¹ * (totalPayoff6Nat arcWeightNatA pa' pb' : ℝ) ∧
      vecReward uB (meanPayoffVecForm bipartite6MeanPayoff 0 (alice6 pa') (bob6 pb')) =
        ((cycle6 pa' pb').length : ℝ)⁻¹ * (totalPayoff6Nat arcWeightNatB pa' pb' : ℝ) := by
    intro pa' pb'
    have hC6 := cycle6_isDirectedCycle pa' pb'
    have hCev :=
      eventualCycle_isDirectedCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0
    have hlen_eq :
        (eventualCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0).length =
          (cycle6 pa' pb').length := by
      rw [← card_cycleArcFinset hCev, ← card_cycleArcFinset hC6, harc_eq]
    rw [meanPayoffVecForm_apply]
    change vecReward uA
          (cycleArcIndicator bipartite6Digraph
            (eventualCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0)) = _ ∧
        vecReward uB
          (cycleArcIndicator bipartite6Digraph
            (eventualCycle bipartite6MeanPayoff (alice6 pa') (bob6 pb') 0)) = _
    rw [vecReward_cycleArcIndicator bipartite6Digraph uA,
      vecReward_cycleArcIndicator bipartite6Digraph uB, hlen_eq, harc_eq]
    have hcastA :
        (∑ e : bipartite6Digraph.arcSet with e.1 ∈ cycleArcFinset (cycle6 pa' pb'),
          uA e) =
        ((∑ e : bipartite6Digraph.arcSet with e.1 ∈ cycleArcFinset (cycle6 pa' pb'),
          arcWeightNatA e.1.1 e.1.2 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    have hcastB :
        (∑ e : bipartite6Digraph.arcSet with e.1 ∈ cycleArcFinset (cycle6 pa' pb'),
          uB e) =
        ((∑ e : bipartite6Digraph.arcSet with e.1 ∈ cycleArcFinset (cycle6 pa' pb'),
          arcWeightNatB e.1.1 e.1.2 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    rw [hcastA, hcastB, hsum_w arcWeightNatA pa' pb', hsum_w arcWeightNatB pa' pb']
    exact ⟨rfl, rfl⟩
  obtain ⟨hrA, hrB⟩ := hrew_eq pa pb
  have hlen_pos : ∀ (pa' pb' : Fin 2 × Fin 2), (0 : ℝ) < (cycle6 pa' pb').length :=
    fun pa' pb' ↦ Nat.cast_pos.mpr (cycle6_isDirectedCycle pa' pb').isDirectedPath.length_pos
  rcases no_ne_6_dec pa pb with ⟨pa', hltA⟩ | ⟨pb', hltB⟩
  · have hleA := hA (alice6 pa')
    obtain ⟨hrA', _⟩ := hrew_eq pa' pb
    erw [hrA, hrA'] at hleA
    have h1 := hlen_pos pa pb
    have h2 := hlen_pos pa' pb
    have hlt_real :
        (totalPayoff6Nat arcWeightNatA pa pb : ℝ) * ((cycle6 pa' pb).length : ℝ) <
          (totalPayoff6Nat arcWeightNatA pa' pb : ℝ) * ((cycle6 pa pb).length : ℝ) := by
      exact_mod_cast hltA
    rw [inv_mul_le_iff₀ h2, mul_left_comm, mul_comm ((↑(cycle6 pa pb).length : ℝ)⁻¹),
      le_mul_inv_iff₀ h1] at hleA
    linarith
  · have hleB := hB (bob6 pb')
    obtain ⟨_, hrB'⟩ := hrew_eq pa pb'
    erw [hrB, hrB'] at hleB
    have h1 := hlen_pos pa pb
    have h2 := hlen_pos pa pb'
    have hlt_real :
        (totalPayoff6Nat arcWeightNatB pa pb : ℝ) * ((cycle6 pa pb').length : ℝ) <
          (totalPayoff6Nat arcWeightNatB pa pb' : ℝ) * ((cycle6 pa pb).length : ℝ) := by
      exact_mod_cast hltB
    rw [inv_mul_le_iff₀ h2, mul_left_comm, mul_comm ((↑(cycle6 pa pb).length : ℝ)⁻¹),
      le_mul_inv_iff₀ h1] at hleB
    linarith

end MeanPayoffGames

/-! ### Subsection 2.3: Simplex-Valued Vector Game Forms -/

section SimplexValuedVecForms

variable {X Y V ι : Type*}

/-- A vector game form `g_v : X → Y → EuclideanSpace ℝ ι` is **simplex-valued** if every
outcome vector `g_v x y` has nonnegative coordinates summing to `1` (Section 2.3). -/
def IsSimplexValuedVecForm [Fintype ι] (g_v : X → Y → EuclideanSpace ℝ ι) : Prop :=
  ∀ (x : X) (y : Y), (∀ i : ι, 0 ≤ g_v x y i) ∧ ∑ i : ι, g_v x y i = 1

/-- Definitional unfolding of `IsSimplexValuedVecForm`. -/
theorem isSimplexValuedVecForm_def [Fintype ι] (g_v : X → Y → EuclideanSpace ℝ ι) :
    IsSimplexValuedVecForm g_v =
      ∀ (x : X) (y : Y), (∀ i : ι, 0 ≤ g_v x y i) ∧ ∑ i : ι, g_v x y i = 1 :=
  rfl

/-- Characterization of `IsSimplexValuedVecForm`. -/
@[simp, grind =]
theorem isSimplexValuedVecForm_iff [Fintype ι] {g_v : X → Y → EuclideanSpace ℝ ι} :
    IsSimplexValuedVecForm g_v ↔
      ∀ (x : X) (y : Y), (∀ i : ι, 0 ≤ g_v x y i) ∧ ∑ i : ι, g_v x y i = 1 :=
  Iff.rfl

/-- Every outcome vector of a simplex-valued `v`-form lies in `Convexity.StdSimplex ℝ ι`. -/
theorem IsSimplexValuedVecForm.mem_range_stdSimplex [Fintype ι]
    {g_v : X → Y → EuclideanSpace ℝ ι} (h : IsSimplexValuedVecForm g_v) (x : X) (y : Y) :
    (⇑(g_v x y) : ι → ℝ) ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mpr (h x y)

/-- Every deterministic finite mean payoff game induces a simplex-valued `v`-form (Section 2.2
and Section 2.3, Remark 5). -/
theorem isSimplexValuedVecForm_meanPayoffVecForm [Fintype V] [DecidableEq V]
    (G : MeanPayoffGame V) [Fintype ↥G.digraph.arcSet] (v₀ : V) :
    IsSimplexValuedVecForm (meanPayoffVecForm G v₀) := fun x y ↦
  ⟨fun e ↦ cycleArcIndicator_nonneg G.digraph _ e,
    sum_cycleArcIndicator_eq_one G.digraph (eventualCycle_isDirectedCycle G x y v₀)⟩

end SimplexValuedVecForms

end Papers.arxiv_2204_10241

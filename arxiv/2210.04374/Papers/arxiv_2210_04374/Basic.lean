module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "The Fermat-Torricelli
   problem in the case of three-point sets in normed planes", arXiv:2210.04374,
   https://arxiv.org/abs/2210.04374. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.FermatSteiner.SteinerProblem
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import TauCeti.Analysis.Normed.Module.DualitySet

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Fermat--Torricelli Problem in Real Normed Spaces

Foundational definitions and geometric characterizations for the Fermat--Torricelli problem on
finite subsets of real normed spaces, formalized under standard Lean axioms:

- **Objective functional and solution set**: the total distance functional `ftSum`, its Lipschitz
  continuity and convexity (`lipschitz_ftSum`, `continuous_ftSum`, `convexOn_ftSum`), the
  solution set `ftSet`, the predicate `IsFermatTorricelliPoint`, and bridges to
  `Metric.fermatSteinerSum` and `Metric.fermatSteinerSet`.
- **Topological and convex structure**: nonemptiness, compactness, and convexity of `ftSet` in
  finite-dimensional real normed spaces (`nonempty_ftSet`, `isCompact_ftSet`, `convex_ftSet`,
  `ftSet_nonempty_compact_convex`).
- **Norming functionals and first-order optimality**: `IsNormingFunctional`, its bridge to
  `TauCeti.dualitySet` (`isNormingFunctional_iff_smul_mem_dualitySet`), positive scaling invariance
  (`isNormingFunctional_smul_pos`), Hahn--Banach existence (`exists_normingFunctional`,
  `exists_normingFunctional'`), and the dual equilibrium characterization of Fermat--Torricelli
  points outside the vertex set (`mem_ftSet_iff_exists_normingFunctional`,
  `mem_ftSet_image_iff_exists_normingFunctional`).
- **Supporting cones and locus representation**: the cone `ftCone`, its convexity and closedness
  (`convex_ftCone`, `isClosed_ftCone`), and the intersection representation of `ftSet`
  (`ftSet_eq_iInter_ftCone`, `ftSet_image_eq_iInter_ftCone`, `iInter_ftCone_eq_of_mem_ftSet`).
- **Odd collinear sets and strict convexity criterion**: unique median solution for odd collinear
  point configurations (`ftSet_odd_collinear`) and the Martini--Swanepoel--Weiss uniqueness
  characterization of strictly convex spaces (`ftSet_subsingleton_iff_strictConvexSpace`,
  `ftSet_singleton_iff_strictConvexSpace`).

## Main declarations

- `ftSum`, `ftSum_def`, `ftSum_eq_fermatSteinerSum`, `lipschitz_ftSum`, `continuous_ftSum`,
  `convexOn_ftSum`
- `ftSet`, `ftSet_def`, `mem_ftSet_iff`, `ftSet_eq_fermatSteinerSet`, `isClosed_ftSet`
- `IsFermatTorricelliPoint`, `isFermatTorricelliPoint_def`, `isFermatTorricelliPoint_iff`
- `nonempty_ftSet`, `isCompact_ftSet`, `convex_ftSet`, `ftSet_nonempty_compact_convex`
- `IsNormingFunctional`, `isNormingFunctional_def`, `isNormingFunctional_iff`,
  `isNormingFunctional_iff_smul_mem_dualitySet`, `isNormingFunctional_smul_pos`,
  `exists_normingFunctional`, `exists_normingFunctional'`
- `mem_ftSet_iff_exists_normingFunctional`, `mem_ftSet_image_iff_exists_normingFunctional`
- `ftCone`, `ftCone_def`, `mem_ftCone_iff`, `ftCone_eq_sub`, `self_mem_ftCone`,
  `convex_ftCone`, `isClosed_ftCone`
- `ftSet_eq_iInter_ftCone`, `ftSet_image_eq_iInter_ftCone`, `iInter_ftCone_eq_of_mem_ftSet`
- `ftSet_odd_collinear`
- `ftSet_subsingleton_iff_strictConvexSpace`, `ftSet_singleton_iff_strictConvexSpace`

## Source correspondence

Formalizes Section 1 (Theorem 1.1) and Section 2 (Definitions 2.1, 2.3, 2.5, Propositions 2.2, 2.9,
Theorems 2.4, 2.6, Remark 2.7) of `main.tex` (`arXiv:2210.04374`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04374

open Metric Set
open scoped NNReal

section ObjectiveAndSolutionSet

variable {E : Type*}

/-- The Fermat--Torricelli objective functional $y \mapsto \sum_{x \in A} d(x, y)$ for a finite
set `A` in a pseudometric space. -/
noncomputable def ftSum [PseudoMetricSpace E] (A : Finset E) (y : E) : ℝ :=
  ∑ x ∈ A, dist x y

/-- Definitional unfolding of `ftSum`. -/
theorem ftSum_def [PseudoMetricSpace E] (A : Finset E) (y : E) :
    ftSum A y = ∑ x ∈ A, dist x y :=
  rfl

/-- Compatibility of `ftSum` with `PaperLib.Metric.fermatSteinerSum` on the subtype `A`. -/
theorem ftSum_eq_fermatSteinerSum [PseudoMetricSpace E] (A : Finset E) (y : E) :
    ftSum A y = PaperLib.Metric.fermatSteinerSum (Subtype.val : A → E) y := by
  rw [ftSum_def, PaperLib.Metric.fermatSteinerSum_def, ← Finset.sum_coe_sort]

/-- The Fermat--Torricelli functional of `A : Finset E` is `A.card`-Lipschitz. -/
theorem lipschitz_ftSum [PseudoMetricSpace E] (A : Finset E) :
    LipschitzWith A.card (ftSum A) := by
  have h_eq : ftSum A = PaperLib.Metric.fermatSteinerSum (Subtype.val : A → E) :=
    funext (ftSum_eq_fermatSteinerSum A)
  rw [h_eq, ← Fintype.card_coe A]
  exact PaperLib.Metric.lipschitz_fermatSteinerSum (Subtype.val : A → E)

/-- The Fermat--Torricelli functional is continuous. -/
@[continuity, fun_prop]
theorem continuous_ftSum [PseudoMetricSpace E] (A : Finset E) : Continuous (ftSum A) :=
  (lipschitz_ftSum A).continuous

/-- In a real seminormed space, `ftSum A` is convex on `Set.univ`. -/
theorem convexOn_ftSum [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset E) :
    ConvexOn ℝ Set.univ (ftSum A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h0 : ftSum (∅ : Finset E) = fun _ : E ↦ (0 : ℝ) := by
      ext y
      simp [ftSum]
    rw [h0]
    exact convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have h_eq : ftSum (insert a s) = fun y : E ↦ dist y a + ftSum s y := by
      ext y
      rw [ftSum_def, Finset.sum_insert ha, dist_comm a y, ftSum_def]
    rw [h_eq]
    exact (convexOn_univ_dist a).add ih

/-- The set of Fermat--Torricelli points of a finite set `A`, consisting of all global minimizers
of `ftSum A`. -/
noncomputable def ftSet [PseudoMetricSpace E] (A : Finset E) : Set E :=
  {y | IsMinOn (ftSum A) Set.univ y}

/-- Definitional unfolding of `ftSet`. -/
theorem ftSet_def [PseudoMetricSpace E] (A : Finset E) :
    ftSet A = {y | IsMinOn (ftSum A) Set.univ y} :=
  rfl

/-- Membership characterization for `ftSet`. -/
@[simp, grind =]
theorem mem_ftSet_iff [PseudoMetricSpace E] {A : Finset E} {y : E} :
    y ∈ ftSet A ↔ IsMinOn (ftSum A) Set.univ y :=
  Iff.rfl

/-- Compatibility of `ftSet` with `PaperLib.Metric.fermatSteinerSet` on the subtype `A`. -/
theorem ftSet_eq_fermatSteinerSet [PseudoMetricSpace E] (A : Finset E) :
    ftSet A = PaperLib.Metric.fermatSteinerSet (Subtype.val : A → E) := by
  have h_eq : ftSum A = PaperLib.Metric.fermatSteinerSum (Subtype.val : A → E) :=
    funext (ftSum_eq_fermatSteinerSum A)
  ext y
  rw [mem_ftSet_iff, PaperLib.Metric.mem_fermatSteinerSet_iff, h_eq]

/-- The Fermat--Torricelli solution set `ftSet A` is closed. -/
theorem isClosed_ftSet [PseudoMetricSpace E] (A : Finset E) : IsClosed (ftSet A) := by
  rw [ftSet_eq_fermatSteinerSet]
  exact PaperLib.Metric.isClosed_fermatSteinerSet (Subtype.val : A → E)

/-- Predicate asserting that `x₀` is a Fermat--Torricelli point for `A`. -/
def IsFermatTorricelliPoint [PseudoMetricSpace E] (A : Finset E) (x₀ : E) : Prop :=
  x₀ ∈ ftSet A

/-- Definitional unfolding of `IsFermatTorricelliPoint`. -/
theorem isFermatTorricelliPoint_def [PseudoMetricSpace E] (A : Finset E) (x₀ : E) :
    IsFermatTorricelliPoint A x₀ ↔ x₀ ∈ ftSet A :=
  Iff.rfl

/-- Characterization of `IsFermatTorricelliPoint` via membership in `ftSet`. -/
@[simp, grind =]
theorem isFermatTorricelliPoint_iff [PseudoMetricSpace E] {A : Finset E} {x₀ : E} :
    IsFermatTorricelliPoint A x₀ ↔ x₀ ∈ ftSet A :=
  Iff.rfl

/-- In a real seminormed space, the Fermat--Torricelli solution set `ftSet A` is convex. -/
theorem convex_ftSet [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : Finset E} :
    Convex ℝ (ftSet A) := by
  intro x hx y hy a b ha hb hab z _
  have hconv := (convexOn_ftSum A).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hxz : ftSum A x ≤ ftSum A z := mem_ftSet_iff.mp hx (Set.mem_univ z)
  have hyz : ftSum A y ≤ ftSum A z := mem_ftSet_iff.mp hy (Set.mem_univ z)
  calc
    ftSum A (a • x + b • y) ≤ a * ftSum A x + b * ftSum A y := hconv
    _ ≤ a * ftSum A z + b * ftSum A z := by gcongr
    _ = ftSum A z := by linear_combination (ftSum A z) * hab

/-- In a finite-dimensional real normed space, the Fermat--Torricelli solution set of any
nonempty finite set is nonempty. -/
theorem nonempty_ftSet [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Finset E} (hA : A.Nonempty) : (ftSet A).Nonempty := by
  have : Nonempty A := hA.coe_sort
  rw [ftSet_eq_fermatSteinerSet]
  exact PaperLib.Metric.nonempty_fermatSteinerSet (Subtype.val : A → E)

/-- In a finite-dimensional real normed space, the Fermat--Torricelli solution set of any
nonempty finite set is compact. -/
theorem isCompact_ftSet [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Finset E} (hA : A.Nonempty) : IsCompact (ftSet A) := by
  have : Nonempty A := hA.coe_sort
  rw [ftSet_eq_fermatSteinerSet]
  exact PaperLib.Metric.isCompact_fermatSteinerSet (Subtype.val : A → E)

/-- In a finite-dimensional real normed space, the Fermat--Torricelli solution set of any
nonempty finite set is nonempty, compact, and convex. -/
theorem ftSet_nonempty_compact_convex [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Finset E} (hA : A.Nonempty) :
    (ftSet A).Nonempty ∧ IsCompact (ftSet A) ∧ Convex ℝ (ftSet A) :=
  ⟨nonempty_ftSet hA, isCompact_ftSet hA, convex_ftSet⟩

end ObjectiveAndSolutionSet

section NormingFunctionals

variable {E : Type*}

/-- A continuous linear functional `φ : StrongDual ℝ E` is a norming functional for `x : E` if
`‖φ‖ = 1` and `φ x = ‖x‖`. -/
def IsNormingFunctional [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E) (x : E) : Prop :=
  ‖φ‖ = 1 ∧ φ x = ‖x‖

/-- Definitional unfolding of `IsNormingFunctional`. -/
theorem isNormingFunctional_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E) (x : E) :
    IsNormingFunctional φ x ↔ ‖φ‖ = 1 ∧ φ x = ‖x‖ :=
  Iff.rfl

/-- Characterization of `IsNormingFunctional` by unit operator norm and attainment at `x`. -/
@[simp, grind =]
theorem isNormingFunctional_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : StrongDual ℝ E} {x : E} :
    IsNormingFunctional φ x ↔ ‖φ‖ = 1 ∧ φ x = ‖x‖ :=
  Iff.rfl

/-- A norming functional is bounded above by the norm on every vector. -/
theorem IsNormingFunctional.apply_le_norm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : StrongDual ℝ E} {x : E} (hφ : IsNormingFunctional φ x) (y : E) :
    φ y ≤ ‖y‖ := by
  calc
    φ y ≤ |φ y| := le_abs_self (φ y)
    _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
    _ = ‖y‖ := by rw [hφ.1, one_mul]

/-- For a nonzero vector `x`, `φ` is a norming functional for `x` if and only if `‖x‖ • φ` belongs
to the normalized duality set `TauCeti.dualitySet ℝ x`. -/
theorem isNormingFunctional_iff_smul_mem_dualitySet [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : StrongDual ℝ E} {x : E} (hx : x ≠ 0) :
    IsNormingFunctional φ x ↔ ‖x‖ • φ ∈ TauCeti.dualitySet ℝ x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  constructor
  · rintro ⟨hnorm, hval⟩
    exact TauCeti.smul_mem_dualitySet hnorm.le hval
  · intro hmem
    rw [TauCeti.mem_dualitySet_iff] at hmem
    obtain ⟨hval, hnorm⟩ := hmem
    simp only [smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg
      hx_pos.le] at hval hnorm
    refine ⟨mul_left_cancel₀ hx_pos.ne' (by simpa [mul_one] using hnorm),
      mul_left_cancel₀ hx_pos.ne' (by simpa [sq] using hval)⟩

/-- Positive scalar multiples of a vector share the exact same norming functionals. -/
theorem isNormingFunctional_smul_pos [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : StrongDual ℝ E} {x : E} {k : ℝ} (hk : 0 < k) :
    IsNormingFunctional φ (k • x) ↔ IsNormingFunctional φ x := by
  simp only [isNormingFunctional_iff, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hk.le, mul_right_inj' hk.ne']

/-- Every nonzero vector in a real normed space admits a norming functional. -/
theorem exists_normingFunctional [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ∃ φ : StrongDual ℝ E, IsNormingFunctional φ x :=
  exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)

/-- In a nontrivial real normed space, every vector admits a norming functional. -/
theorem exists_normingFunctional' [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : E) : ∃ φ : StrongDual ℝ E, IsNormingFunctional φ x :=
  exists_dual_vector' ℝ x

end NormingFunctionals

section OptimalityCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def singleProdCLM [DecidableEq E] (A : Finset E) (x : A) :
    E →L[ℝ] (A → E) × ℝ where
  toLinearMap :=
    { toFun := fun w ↦ (Pi.single x w, 0)
      map_add' := fun w₁ w₂ ↦ by ext <;> simp [Pi.single_add]
      map_smul' := fun r w ↦ by ext <;> simp [Pi.single_smul] }
  cont := (continuous_pi fun y ↦ by
    by_cases hy : y = x
    · subst hy
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp [hy, continuous_const]).prodMk continuous_const

private theorem prod_eq_sum_single_add_smul [DecidableEq E] {A : Finset E} (v : A → E) (r : ℝ) :
    (v, r) = (∑ x : A, (Pi.single x (v x), (0 : ℝ))) + r • ((0 : A → E), (1 : ℝ)) := by
  ext y
  · rw [Prod.fst_add, Prod.fst_sum]
    simp
  · rw [Prod.snd_add, Prod.snd_sum]
    simp

/-- First-order dual characterization of Fermat--Torricelli points outside the finite set `A`:
`x₀ ∈ ftSet A` if and only if each difference `(x : E) - x₀` admits a norming functional `φ x`
such that `∑ x : A, φ x = 0`. -/
theorem mem_ftSet_iff_exists_normingFunctional {A : Finset E} {x₀ : E} (hx₀ : x₀ ∉ A) :
    x₀ ∈ ftSet A ↔
      ∃ φ : A → StrongDual ℝ E,
        (∀ x : A, IsNormingFunctional (φ x) ((x : E) - x₀)) ∧ ∑ x : A, φ x = 0 := by
  classical
  constructor
  · intro hx₀_min
    let F := (A → E) × ℝ
    let g : (A → E) → ℝ := fun v ↦ ∑ x : A, ‖(x : E) - x₀ - v x‖
    let S : Set F := {p | g p.1 < p.2}
    let T : Set F := {p | ∃ y : E, p = ((fun _ : A ↦ y - x₀), ftSum A x₀)}
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
      simp only [g, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hsub : (x : E) - x₀ - (a • v₁ + b • v₂) x =
          a • ((x : E) - x₀ - v₁ x) + b • ((x : E) - x₀ - v₂ x) := by
        simp only [Pi.add_apply, Pi.smul_apply]
        calc
          (x : E) - x₀ - (a • v₁ x + b • v₂ x)
            = (a + b) • ((x : E) - x₀) - (a • v₁ x + b • v₂ x) := by rw [hab, one_smul]
          _ = a • ((x : E) - x₀ - v₁ x) + b • ((x : E) - x₀ - v₂ x) := by
            simp only [add_smul, smul_sub]
            abel
      rw [hsub]
      calc
        ‖a • ((x : E) - x₀ - v₁ x) + b • ((x : E) - x₀ - v₂ x)‖
          ≤ ‖a • ((x : E) - x₀ - v₁ x)‖ + ‖b • ((x : E) - x₀ - v₂ x)‖ := norm_add_le _ _
        _ = a * ‖(x : E) - x₀ - v₁ x‖ + b * ‖(x : E) - x₀ - v₂ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hS_conv : Convex ℝ S := by
      rintro ⟨v₁, r₁⟩ hr₁ ⟨v₂, r₂⟩ hr₂ a b ha hb hab
      change g v₁ < r₁ at hr₁
      change g v₂ < r₂ at hr₂
      change g (a • v₁ + b • v₂) < a * r₁ + b * r₂
      have hgv : g (a • v₁ + b • v₂) ≤ a * g v₁ + b * g v₂ :=
        hg_conv.2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
      have hlt : a * g v₁ + b * g v₂ < a * r₁ + b * r₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'
          linarith
        · have h1 : a * g v₁ < a * r₁ := mul_lt_mul_of_pos_left hr₁ ha'
          have h2 : b * g v₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hr₂.le hb
          linarith
      exact hgv.trans_lt hlt
    have hg_cont : Continuous g := by
      suffices ∀ s : Finset A, Continuous fun v : A → E ↦ ∑ x ∈ s, ‖(x : E) - x₀ - v x‖ from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (fun v : A → E ↦ ∑ x ∈ (∅ : Finset A), ‖(x : E) - x₀ - v x‖) =
            fun _ ↦ (0 : ℝ) := by
          ext
          simp
        rw [h0]
        exact continuous_const
      | insert a t ha ih =>
        have h_eq : (fun v : A → E ↦ ∑ x ∈ insert a t, ‖(x : E) - x₀ - v x‖) =
            fun v : A → E ↦ ‖(a : E) - x₀ - v a‖ + ∑ x ∈ t, ‖(x : E) - x₀ - v x‖ := by
          ext v
          exact Finset.sum_insert ha
        rw [h_eq]
        exact ((continuous_const.sub (continuous_apply a)).norm).add ih
    have hS_open : IsOpen S := by
      have h_eq : S = (fun p : F ↦ g p.1 - p.2) ⁻¹' Set.Iio 0 := by
        ext p
        simp [S]
      rw [h_eq]
      exact isOpen_Iio.preimage ((hg_cont.comp continuous_fst).sub continuous_snd)
    have hT_conv : Convex ℝ T := by
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ a b ha hb hab
      refine ⟨a • y₁ + b • y₂, Prod.ext ?_ ?_⟩
      · ext z
        change a • (y₁ - x₀) + b • (y₂ - x₀) = (a • y₁ + b • y₂) - x₀
        calc
          a • (y₁ - x₀) + b • (y₂ - x₀)
            = (a • y₁ + b • y₂) - (a + b) • x₀ := by
              simp only [smul_sub, add_smul]
              abel
          _ = (a • y₁ + b • y₂) - x₀ := by rw [hab, one_smul]
      · change a * ftSum A x₀ + b * ftSum A x₀ = ftSum A x₀
        linear_combination (ftSum A x₀) * hab
    have hST_disj : Disjoint S T := by
      rw [Set.disjoint_left]
      rintro _ hpS ⟨y, rfl⟩
      change g (fun _ : A ↦ y - x₀) < ftSum A x₀ at hpS
      have hg_eq : g (fun _ : A ↦ y - x₀) = ftSum A y := by
        rw [ftSum_def, ← Finset.sum_coe_sort A (fun x ↦ dist x y)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dist_eq_norm, sub_sub_sub_cancel_right]
      have hmin : ftSum A x₀ ≤ ftSum A y := mem_ftSet_iff.mp hx₀_min (Set.mem_univ y)
      linarith
    obtain ⟨Φ, u, hΦ_lt, hΦ_ge⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hST_disj
    let c : ℝ := Φ (0, 1)
    let ψ : A → StrongDual ℝ E := fun x ↦ Φ.comp (singleProdCLM A x)
    have hΦ_decomp : ∀ v : A → E, ∀ r : ℝ, Φ (v, r) = (∑ x : A, ψ x (v x)) + r * c := by
      intro v r
      conv_lhs => rw [prod_eq_sum_single_add_smul v r]
      rw [map_add, map_sum, map_smul, smul_eq_mul]
      rfl
    have hg_zero : g 0 = ftSum A x₀ := by
      rw [ftSum_def, ← Finset.sum_coe_sort A (fun x ↦ dist x x₀)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [dist_eq_norm]
    have hT_zero : ((0 : A → E), ftSum A x₀) ∈ T :=
      ⟨x₀, by ext <;> simp⟩
    have hu_le : u ≤ ftSum A x₀ * c := by
      have h := hΦ_ge _ hT_zero
      rwa [hΦ_decomp 0 (ftSum A x₀), Finset.sum_eq_zero (fun x _ ↦ by simp), zero_add] at h
    have hc_neg : c < 0 := by
      have hS_one : ((0 : A → E), ftSum A x₀ + 1) ∈ S := by
        change g 0 < ftSum A x₀ + 1
        linarith [hg_zero]
      have h := hΦ_lt _ hS_one
      rw [hΦ_decomp 0 (ftSum A x₀ + 1), Finset.sum_eq_zero (fun x _ ↦ by simp), zero_add] at h
      linarith
    have h_epigraph : ∀ v : A → E, ∀ r : ℝ, g v ≤ r →
        (∑ x : A, ψ x (v x)) + r * c ≤ ftSum A x₀ * c := by
      intro v r hvr
      by_contra! h_gt
      let ε : ℝ := ((∑ x : A, ψ x (v x)) + r * c - ftSum A x₀ * c) / (-2 * c)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr h_gt) (by linarith)
      have hS_mem : (v, r + ε) ∈ S := by
        change g v < r + ε
        linarith
      have h1 := (hΦ_lt _ hS_mem).trans_le hu_le
      rw [hΦ_decomp v (r + ε)] at h1
      have hεc : ε * c = -(((∑ x : A, ψ x (v x)) + r * c - ftSum A x₀ * c) / 2) := by
        dsimp [ε]
        field_simp [hc_neg.ne]
      linarith
    have hsum_ψ : ∑ x : A, ψ x = 0 := by
      have h_le_u : ftSum A x₀ * c ≤ u := by
        by_contra! h_gt
        let ε : ℝ := (u - ftSum A x₀ * c) / (2 * c)
        have hε_pos : 0 < ε := div_pos_of_neg_of_neg (sub_neg.mpr h_gt) (by linarith)
        have hS_mem : ((0 : A → E), ftSum A x₀ + ε) ∈ S := by
          change g 0 < ftSum A x₀ + ε
          linarith [hg_zero]
        have h1 := hΦ_lt _ hS_mem
        rw [hΦ_decomp 0 (ftSum A x₀ + ε), Finset.sum_eq_zero (fun x _ ↦ by simp), zero_add] at h1
        have hεc : ε * c = (u - ftSum A x₀ * c) / 2 := by
          dsimp [ε]
          field_simp [hc_neg.ne]
        linarith
      have h_nonneg : ∀ z : E, 0 ≤ (∑ x : A, ψ x) z := by
        intro z
        have hT_mem : ((fun _ : A ↦ z), ftSum A x₀) ∈ T :=
          ⟨x₀ + z, by ext <;> simp⟩
        have h1 := h_le_u.trans (hΦ_ge _ hT_mem)
        rw [hΦ_decomp (fun _ : A ↦ z) (ftSum A x₀)] at h1
        rw [sum_apply]
        linarith
      ext z
      rw [zero_apply]
      have h1 := h_nonneg z
      have h2 := h_nonneg (-z)
      rw [map_neg] at h2
      linarith
    let φ : A → StrongDual ℝ E := fun x ↦ c⁻¹ • ψ x
    refine ⟨φ, fun x₀' ↦ ?_, ?_⟩
    · have h_ineq : ∀ w : E, ‖(x₀' : E) - x₀‖ - ‖(x₀' : E) - x₀ - w‖ ≤ φ x₀' w := by
        intro w
        let v : A → E := Pi.single x₀' w
        have hvx : ∀ x : A, x ≠ x₀' → v x = 0 :=
          fun x hx ↦ Pi.single_eq_of_ne (M := fun _ : A ↦ E) hx w
        have hvx₀ : v x₀' = w := Pi.single_eq_same (M := fun _ : A ↦ E) x₀' w
        have h1 := h_epigraph v (g v) le_rfl
        have hsum_single : ∑ x : A, ψ x (v x) = ψ x₀' w := by
          rw [Finset.sum_eq_single x₀' (fun x _ hx ↦ by rw [hvx x hx, map_zero])
            (fun h ↦ absurd (Finset.mem_univ x₀') h), hvx₀]
        have hg_single : ftSum A x₀ - g v =
            ‖(x₀' : E) - x₀‖ - ‖(x₀' : E) - x₀ - w‖ := by
          have hft : ftSum A x₀ = ∑ x : A, ‖(x : E) - x₀‖ := by
            rw [ftSum_def, ← Finset.sum_coe_sort A (fun x ↦ dist x x₀)]
            exact Finset.sum_congr rfl fun x _ ↦ dist_eq_norm _ _
          rw [hft]
          simp only [g, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single x₀' (fun x _ hx ↦ by rw [hvx x hx, sub_zero, sub_self])
            (fun h ↦ absurd (Finset.mem_univ x₀') h), hvx₀]
        rw [hsum_single] at h1
        have h2 : c * (φ x₀' w) ≤ c * (ftSum A x₀ - g v) := by
          simp only [φ, smul_apply, smul_eq_mul]
          calc
            c * (c⁻¹ * ψ x₀' w) = ψ x₀' w := mul_inv_cancel_left₀ hc_neg.ne _
            _ ≤ ftSum A x₀ * c - g v * c := by linarith
            _ = c * (ftSum A x₀ - g v) := by ring
        have h3 : ftSum A x₀ - g v ≤ φ x₀' w :=
          le_of_mul_le_mul_left (by linarith) (by linarith : 0 < -c)
        linarith
      have h_le_norm : ∀ z : E, φ x₀' z ≤ ‖z‖ := by
        intro z
        have h := h_ineq (-z)
        rw [sub_neg_eq_add, map_neg] at h
        have htri : ‖(x₀' : E) - x₀ + z‖ ≤ ‖(x₀' : E) - x₀‖ + ‖z‖ := norm_add_le _ _
        linarith
      have hop : ‖φ x₀'‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound (φ x₀') zero_le_one fun z ↦ ?_
        rw [one_mul, Real.norm_eq_abs, abs_le]
        refine ⟨?_, h_le_norm z⟩
        have h := h_le_norm (-z)
        rw [map_neg, norm_neg] at h
        linarith
      have h_att : φ x₀' ((x₀' : E) - x₀) = ‖(x₀' : E) - x₀‖ := by
        have h_low := h_ineq ((x₀' : E) - x₀)
        rw [sub_self, norm_zero, sub_zero] at h_low
        have h_high : φ x₀' ((x₀' : E) - x₀) ≤ ‖(x₀' : E) - x₀‖ := h_le_norm _
        linarith
      refine ⟨le_antisymm hop ?_, h_att⟩
      have hne : (x₀' : E) - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ x₀'.2)
      have hpos : 0 < ‖(x₀' : E) - x₀‖ := norm_pos_iff.mpr hne
      have hle : ‖(x₀' : E) - x₀‖ ≤ ‖φ x₀'‖ * ‖(x₀' : E) - x₀‖ := by
        calc
          ‖(x₀' : E) - x₀‖ = φ x₀' ((x₀' : E) - x₀) := h_att.symm
          _ ≤ |φ x₀' ((x₀' : E) - x₀)| := le_abs_self _
          _ ≤ ‖φ x₀'‖ * ‖(x₀' : E) - x₀‖ := (φ x₀').le_opNorm _
      exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) hpos
    · simp only [φ, ← Finset.smul_sum, hsum_ψ, smul_zero]
  · rintro ⟨φ, hnorm, hsum⟩
    rw [mem_ftSet_iff, isMinOn_univ_iff]
    intro y
    have h_eq : ftSum A x₀ = ∑ x : A, φ x ((x : E) - y) := by
      have hzero : (∑ x : A, φ x) (x₀ - y) = 0 := by rw [hsum, zero_apply]
      rw [sum_apply] at hzero
      calc
        ftSum A x₀ = ∑ x : A, dist (x : E) x₀ := by rw [ftSum_def, ← Finset.sum_coe_sort]
        _ = ∑ x : A, ‖(x : E) - x₀‖ := Finset.sum_congr rfl fun x _ ↦ dist_eq_norm _ _
        _ = ∑ x : A, φ x ((x : E) - x₀) := Finset.sum_congr rfl fun x _ ↦ (hnorm x).2.symm
        _ = (∑ x : A, φ x ((x : E) - x₀)) + ∑ x : A, φ x (x₀ - y) := by rw [hzero, add_zero]
        _ = ∑ x : A, (φ x ((x : E) - x₀) + φ x (x₀ - y)) := Finset.sum_add_distrib.symm
        _ = ∑ x : A, φ x ((x : E) - y) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← map_add]
          congr 1
          abel
    rw [h_eq, ftSum_def, ← Finset.sum_coe_sort A (fun x ↦ dist x y)]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [dist_eq_norm]
    exact (hnorm x).apply_le_norm ((x : E) - y)

/-- Indexed variant of the first-order optimality criterion for injective finite families
`x : Fin n → E`. -/
theorem mem_ftSet_image_iff_exists_normingFunctional [DecidableEq E] {n : ℕ} {x : Fin n → E}
    (hx_inj : Function.Injective x) {x₀ : E} (hx₀ : ∀ i, x₀ ≠ x i) :
    x₀ ∈ ftSet (Finset.univ.image x) ↔
      ∃ φ : Fin n → StrongDual ℝ E,
        (∀ i, IsNormingFunctional (φ i) (x i - x₀)) ∧ ∑ i, φ i = 0 := by
  let A : Finset E := Finset.univ.image x
  have hx₀A : x₀ ∉ A := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hx₀ i hi.symm
  rw [mem_ftSet_iff_exists_normingFunctional hx₀A]
  let e : Fin n ≃ A :=
    { toFun := fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      left_inv := fun i ↦ hx_inj (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem x (Finset.mem_univ i)))).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  constructor
  · rintro ⟨ψ, hnorm, hsum⟩
    refine ⟨fun i ↦ ψ (e i), fun i ↦ hnorm (e i), ?_⟩
    rw [Fintype.sum_equiv e (fun i ↦ ψ (e i)) ψ (fun _ ↦ rfl)]
    exact hsum
  · rintro ⟨φ, hnorm, hsum⟩
    refine ⟨fun y ↦ φ (e.symm y), fun y ↦ ?_, ?_⟩
    · have hy_eq : (y : E) = x (e.symm y) := by
        simpa [e] using (Classical.choose_spec (Finset.mem_image.mp y.2)).2.symm
      rw [hy_eq]
      exact hnorm (e.symm y)
    · rw [← Fintype.sum_equiv e (fun i ↦ φ i) (fun y ↦ φ (e.symm y))
        (fun i ↦ by simp)]
      exact hsum

end OptimalityCriterion

section SupportingCones

variable {E : Type*}

/-- Supporting cone $C(x, \varphi) = \{y \mid \varphi(x - y) = \|x - y\|\}$ associated with a point
`x : E` and continuous linear functional `φ : StrongDual ℝ E`. -/
def ftCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : StrongDual ℝ E) : Set E :=
  {y | φ (x - y) = ‖x - y‖}

/-- Definitional unfolding of `ftCone`. -/
theorem ftCone_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : StrongDual ℝ E) :
    ftCone x φ = {y | φ (x - y) = ‖x - y‖} :=
  rfl

/-- Membership characterization for `ftCone`. -/
@[simp, grind =]
theorem mem_ftCone_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {φ : StrongDual ℝ E} :
    y ∈ ftCone x φ ↔ φ (x - y) = ‖x - y‖ :=
  Iff.rfl

/-- Translation-reflection representation of `ftCone`. -/
theorem ftCone_eq_sub [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : StrongDual ℝ E) :
    ftCone x φ = (fun a ↦ x - a) '' {a | φ a = ‖a‖} := by
  ext y
  simp only [mem_ftCone_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hy
    exact ⟨x - y, hy, sub_sub_cancel x y⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

/-- The apex `x` always belongs to `ftCone x φ`. -/
theorem self_mem_ftCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : StrongDual ℝ E) : x ∈ ftCone x φ := by
  simp [mem_ftCone_iff]

/-- For any functional `φ` with `‖φ‖ ≤ 1`, the supporting cone `ftCone x φ` is convex. -/
theorem convex_ftCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {φ : StrongDual ℝ E} (hφ : ‖φ‖ ≤ 1) : Convex ℝ (ftCone x φ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_ftCone_iff] at hy₁ hy₂ ⊢
  have hsub : x - (a • y₁ + b • y₂) = a • (x - y₁) + b • (x - y₂) := by
    calc
      x - (a • y₁ + b • y₂) = (a + b) • x - (a • y₁ + b • y₂) := by rw [hab, one_smul]
      _ = a • (x - y₁) + b • (x - y₂) := by
        simp only [add_smul, smul_sub]
        abel
  rw [hsub]
  have h_upper : φ (a • (x - y₁) + b • (x - y₂)) ≤ ‖a • (x - y₁) + b • (x - y₂)‖ :=
    calc
      φ (a • (x - y₁) + b • (x - y₂))
        ≤ |φ (a • (x - y₁) + b • (x - y₂))| := le_abs_self _
      _ ≤ ‖φ‖ * ‖a • (x - y₁) + b • (x - y₂)‖ := φ.le_opNorm _
      _ ≤ 1 * ‖a • (x - y₁) + b • (x - y₂)‖ := by gcongr
      _ = ‖a • (x - y₁) + b • (x - y₂)‖ := one_mul _
  have h_lower : ‖a • (x - y₁) + b • (x - y₂)‖ ≤ φ (a • (x - y₁) + b • (x - y₂)) :=
    calc
      ‖a • (x - y₁) + b • (x - y₂)‖
        ≤ ‖a • (x - y₁)‖ + ‖b • (x - y₂)‖ := norm_add_le _ _
      _ = a * ‖x - y₁‖ + b * ‖x - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * φ (x - y₁) + b * φ (x - y₂) := by rw [hy₁, hy₂]
      _ = φ (a • (x - y₁) + b • (x - y₂)) := by simp only [map_add, map_smul, smul_eq_mul]
  exact le_antisymm h_upper h_lower

/-- The supporting cone `ftCone x φ` is closed. -/
theorem isClosed_ftCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : StrongDual ℝ E) : IsClosed (ftCone x φ) :=
  isClosed_eq (φ.continuous.comp (continuous_const.sub continuous_id))
    (continuous_const.sub continuous_id).norm

/-- Cone-intersection characterization of the full Fermat--Torricelli solution set `ftSet A`
from `p ∈ ftSet A` and a balanced family of norming functionals. -/
theorem ftSet_eq_iInter_ftCone [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset E} {p : E} (hp : p ∈ ftSet A)
    {φ : A → StrongDual ℝ E}
    (hnorm : ∀ x : A, IsNormingFunctional (φ x) ((x : E) - p))
    (hsum : ∑ x : A, φ x = 0) :
    ftSet A = ⋂ x : A, ftCone (x : E) (φ x) := by
  ext y
  rw [mem_ftSet_iff, Set.mem_iInter]
  have h_eq_sum : ftSum A p = ∑ x : A, φ x ((x : E) - y) := by
    have hzero : (∑ x : A, φ x) (p - y) = 0 := by rw [hsum, zero_apply]
    rw [sum_apply] at hzero
    calc
      ftSum A p = ∑ x : A, dist (x : E) p := by rw [ftSum_def, ← Finset.sum_coe_sort]
      _ = ∑ x : A, ‖(x : E) - p‖ := Finset.sum_congr rfl fun x _ ↦ dist_eq_norm _ _
      _ = ∑ x : A, φ x ((x : E) - p) := Finset.sum_congr rfl fun x _ ↦ (hnorm x).2.symm
      _ = (∑ x : A, φ x ((x : E) - p)) + ∑ x : A, φ x (p - y) := by rw [hzero, add_zero]
      _ = ∑ x : A, (φ x ((x : E) - p) + φ x (p - y)) := Finset.sum_add_distrib.symm
      _ = ∑ x : A, φ x ((x : E) - y) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← map_add]
        congr 1
        abel
  have h_term_le : ∀ x : A, φ x ((x : E) - y) ≤ ‖(x : E) - y‖ :=
    fun x ↦ (hnorm x).apply_le_norm ((x : E) - y)
  have h_sum_y : ftSum A y = ∑ x : A, ‖(x : E) - y‖ := by
    rw [ftSum_def, ← Finset.sum_coe_sort A (fun x ↦ dist x y)]
    exact Finset.sum_congr rfl fun x _ ↦ dist_eq_norm _ _
  constructor
  · intro hy x
    rw [mem_ftCone_iff]
    have h_le : ftSum A y ≤ ftSum A p := mem_ftSet_iff.mp hy (Set.mem_univ p)
    have h_diff_nonpos : ∑ z : A, (‖(z : E) - y‖ - φ z ((z : E) - y)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, ← h_sum_y, ← h_eq_sum]
      linarith
    have h_nonneg : ∀ z ∈ (Finset.univ : Finset A), 0 ≤ ‖(z : E) - y‖ - φ z ((z : E) - y) :=
      fun z _ ↦ sub_nonneg.mpr (h_term_le z)
    have h_ge : ‖(x : E) - y‖ - φ x ((x : E) - y) ≤
        ∑ z : A, (‖(z : E) - y‖ - φ z ((z : E) - y)) :=
      Finset.single_le_sum h_nonneg (Finset.mem_univ x)
    have h_x_nonneg : 0 ≤ ‖(x : E) - y‖ - φ x ((x : E) - y) :=
      h_nonneg x (Finset.mem_univ x)
    linarith
  · intro hy z _
    have h_cone_eq : ∑ x : A, φ x ((x : E) - y) = ∑ x : A, ‖(x : E) - y‖ :=
      Finset.sum_congr rfl fun x _ ↦ mem_ftCone_iff.mp (hy x)
    have h_eq_p : ftSum A y = ftSum A p := by rw [h_sum_y, ← h_cone_eq, h_eq_sum]
    rw [h_eq_p]
    exact mem_ftSet_iff.mp hp (Set.mem_univ z)

/-- Indexed variant of the cone-intersection locus theorem for injective finite families
`x : Fin n → E`. -/
theorem ftSet_image_eq_iInter_ftCone [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {n : ℕ} {x : Fin n → E} (hx_inj : Function.Injective x) {p : E}
    (hp : p ∈ ftSet (Finset.univ.image x))
    {φ : Fin n → StrongDual ℝ E}
    (hnorm : ∀ i, IsNormingFunctional (φ i) (x i - p)) (hsum : ∑ i, φ i = 0) :
    ftSet (Finset.univ.image x) = ⋂ i, ftCone (x i) (φ i) := by
  let A : Finset E := Finset.univ.image x
  let e : Fin n ≃ A :=
    { toFun := fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
      invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
      left_inv := fun i ↦ hx_inj (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem x (Finset.mem_univ i)))).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  have hnorm' : ∀ y : A, IsNormingFunctional (φ (e.symm y)) ((y : E) - p) := by
    intro y
    have hy_eq : (y : E) = x (e.symm y) := by
      simpa [e] using (Classical.choose_spec (Finset.mem_image.mp y.2)).2.symm
    rw [hy_eq]
    exact hnorm (e.symm y)
  have hsum' : ∑ y : A, φ (e.symm y) = 0 := by
    rw [← Fintype.sum_equiv e (fun i ↦ φ i) (fun y ↦ φ (e.symm y)) (fun i ↦ by simp)]
    exact hsum
  rw [ftSet_eq_iInter_ftCone hp hnorm' hsum']
  ext z
  simp only [Set.mem_iInter]
  refine (Equiv.forall_congr e fun i ↦ ?_).symm
  have hi : e.symm (e i) = i := e.left_inv i
  change z ∈ ftCone (x i) (φ i) ↔ z ∈ ftCone (x i) (φ (e.symm (e i)))
  rw [hi]

/-- Independence of the cone-intersection representation `⋂ x : A, ftCone (x : E) (φ x)` from
the choice of solution point `p ∈ ftSet A` and norming functionals `φ`. -/
theorem iInter_ftCone_eq_of_mem_ftSet [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset E} {p₁ p₂ : E}
    (hp₁ : p₁ ∈ ftSet A) {φ₁ : A → StrongDual ℝ E}
    (hnorm₁ : ∀ x : A, IsNormingFunctional (φ₁ x) ((x : E) - p₁)) (hsum₁ : ∑ x : A, φ₁ x = 0)
    (hp₂ : p₂ ∈ ftSet A) {φ₂ : A → StrongDual ℝ E}
    (hnorm₂ : ∀ x : A, IsNormingFunctional (φ₂ x) ((x : E) - p₂)) (hsum₂ : ∑ x : A, φ₂ x = 0) :
    (⋂ x : A, ftCone (x : E) (φ₁ x)) = ⋂ x : A, ftCone (x : E) (φ₂ x) :=
  (ftSet_eq_iInter_ftCone hp₁ hnorm₁ hsum₁).symm.trans
    (ftSet_eq_iInter_ftCone hp₂ hnorm₂ hsum₂)

end SupportingCones

section OddCollinearAndStrictConvexity

variable {E : Type*}

private theorem sum_fin_two_mul_add_one :
    ∀ (k : ℕ) (f : Fin (2 * k + 1) → ℝ),
      ∑ i : Fin (2 * k + 1), f i =
        f ⟨k, by omega⟩ + ∑ j : Fin k, (f ⟨j, by omega⟩ + f ⟨2 * k - j, by omega⟩)
  | 0, f => by simp
  | k + 1, f => by
    have h_split : ∑ i : Fin (2 * (k + 1) + 1), f i =
        f 0 + (∑ j : Fin (2 * k + 1), f ⟨j + 1, by omega⟩) + f ⟨2 * k + 2, by omega⟩ := by
      have h1 : ∑ i : Fin (2 * (k + 1) + 1), f i =
          f 0 + ∑ i : Fin (2 * k + 2), f i.succ := Fin.sum_univ_succ f
      have h2 : ∑ i : Fin (2 * k + 2), f i.succ =
          (∑ j : Fin (2 * k + 1), f j.castSucc.succ) + f (Fin.last (2 * k + 1)).succ :=
        Fin.sum_univ_castSucc (fun i : Fin (2 * k + 2) ↦ f i.succ)
      have hsum : ∑ x : Fin (2 * k + 1), f x.castSucc.succ =
          ∑ j : Fin (2 * k + 1), f ⟨j + 1, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ congrArg f
          (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]))
      have hlast : f (Fin.last (2 * k + 1)).succ = f ⟨2 * k + 2, by omega⟩ :=
        congrArg f (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]))
      rw [h1, h2, hsum, hlast]
      ring
    have ih := sum_fin_two_mul_add_one k (fun j : Fin (2 * k + 1) ↦ f ⟨j + 1, by omega⟩)
    have h_mid : (⟨↑(⟨k, by omega⟩ : Fin (2 * k + 1)) + 1, by omega⟩ :
        Fin (2 * (k + 1) + 1)) = ⟨k + 1, by omega⟩ := rfl
    have h_pair : ∑ j : Fin k, (f ⟨↑(⟨j, by omega⟩ : Fin (2 * k + 1)) + 1, by omega⟩ +
          f ⟨↑(⟨2 * k - j, by omega⟩ : Fin (2 * k + 1)) + 1, by omega⟩) =
        ∑ j : Fin k, (f ⟨j + 1, by omega⟩ + f ⟨2 * k + 1 - j, by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha : (⟨↑(⟨j, by omega⟩ : Fin (2 * k + 1)) + 1, by omega⟩ :
          Fin (2 * (k + 1) + 1)) = ⟨j + 1, by omega⟩ := rfl
      have hb : (⟨↑(⟨2 * k - j, by omega⟩ : Fin (2 * k + 1)) + 1, by omega⟩ :
          Fin (2 * (k + 1) + 1)) = ⟨2 * k + 1 - j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha, hb]
    rw [h_mid, h_pair] at ih
    rw [h_split, ih]
    have h_rhs : ∑ j : Fin (k + 1), (f ⟨j, by omega⟩ + f ⟨2 * (k + 1) - j, by omega⟩) =
        (f 0 + f ⟨2 * k + 2, by omega⟩) +
          ∑ j : Fin k, (f ⟨j + 1, by omega⟩ + f ⟨2 * k + 1 - j, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      have h0a : (⟨0, by omega⟩ : Fin (2 * (k + 1) + 1)) = 0 := rfl
      have h0b : (⟨2 * (k + 1) - 0, by omega⟩ : Fin (2 * (k + 1) + 1)) =
          ⟨2 * k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have h_tail : ∑ j : Fin k,
            (f ⟨j + 1, by omega⟩ + f ⟨2 * (k + 1) - (j + 1), by omega⟩) =
          ∑ j : Fin k, (f ⟨j + 1, by omega⟩ + f ⟨2 * k + 1 - j, by omega⟩) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsb : (⟨2 * (k + 1) - (j + 1), by omega⟩ : Fin (2 * (k + 1) + 1)) =
            ⟨2 * k + 1 - j, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsb]
      rw [h0a, h0b, h_tail]
    rw [h_rhs]
    ring

/-- For an odd number `2 * k + 1` of distinct collinear points ordered along a line, the unique
Fermat--Torricelli point is the median point `x ⟨k, _⟩`. -/
theorem ftSet_odd_collinear [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {k : ℕ} {x : Fin (2 * k + 1) → E} (p₀ v : E) (hv : v ≠ 0)
    (t : Fin (2 * k + 1) → ℝ) (ht : StrictMono t) (hx : ∀ i, x i = p₀ + t i • v) :
    ftSet (Finset.univ.image x) = {x ⟨k, by omega⟩} := by
  let A := Finset.univ.image x
  let m : Fin (2 * k + 1) := ⟨k, by omega⟩
  let p : E := x m
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hsub : (t i - t j) • v = 0 := by
      calc
        (t i - t j) • v = (p₀ + t i • v) - (p₀ + t j • v) := by
          rw [sub_smul]
          abel
        _ = x i - x j := by rw [hx i, hx j]
        _ = 0 := sub_eq_zero.mpr hij
    rcases smul_eq_zero.mp hsub with h_eq | hv0
    · exact ht.injective (sub_eq_zero.mp h_eq)
    · exact absurd hv0 hv
  have h_sum_y : ∀ y : E, ftSum A y =
      dist p y + ∑ j : Fin k, (dist (x ⟨j, by omega⟩) y + dist (x ⟨2 * k - j, by omega⟩) y) := by
    intro y
    rw [ftSum_def, Finset.sum_image (fun i _ j _ hij ↦ hx_inj hij)]
    exact sum_fin_two_mul_add_one k (fun i ↦ dist (x i) y)
  have h_pair_eq : ∀ j : Fin k,
      dist (x ⟨j, by omega⟩) p + dist (x ⟨2 * k - j, by omega⟩) p =
        dist (x ⟨j, by omega⟩) (x ⟨2 * k - j, by omega⟩) := by
    intro j
    let i₁ : Fin (2 * k + 1) := ⟨j, by omega⟩
    let i₂ : Fin (2 * k + 1) := ⟨2 * k - j, by omega⟩
    have h1m : t i₁ < t m := ht (Fin.mk_lt_mk.mpr (by omega))
    have hm2 : t m < t i₂ := ht (Fin.mk_lt_mk.mpr (by omega))
    have h12 : t i₁ < t i₂ := h1m.trans hm2
    have h_dist : ∀ a b : Fin (2 * k + 1), t a ≤ t b → dist (x a) (x b) = (t b - t a) * ‖v‖ := by
      intro a b hab
      rw [dist_eq_norm, hx a, hx b]
      have hvec : (p₀ + t a • v) - (p₀ + t b • v) = (-(t b - t a)) • v := by
        rw [neg_smul, sub_smul]
        abel
      rw [hvec, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    have h_swap : dist (x i₂) (x m) = (t i₂ - t m) * ‖v‖ := by
      rw [dist_comm]
      exact h_dist m i₂ hm2.le
    rw [h_dist i₁ m h1m.le, h_swap, h_dist i₁ i₂ h12.le]
    ring
  have h_sum_p : ftSum A p =
      ∑ j : Fin k, dist (x ⟨j, by omega⟩) (x ⟨2 * k - j, by omega⟩) := by
    rw [h_sum_y p, dist_self, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ h_pair_eq j
  have h_pair_le : ∀ (y : E) (j : Fin k),
      dist (x ⟨j, by omega⟩) (x ⟨2 * k - j, by omega⟩) ≤
        dist (x ⟨j, by omega⟩) y + dist (x ⟨2 * k - j, by omega⟩) y := by
    intro y j
    calc
      dist (x ⟨j, by omega⟩) (x ⟨2 * k - j, by omega⟩)
        ≤ dist (x ⟨j, by omega⟩) y + dist y (x ⟨2 * k - j, by omega⟩) := dist_triangle _ _ _
      _ = dist (x ⟨j, by omega⟩) y + dist (x ⟨2 * k - j, by omega⟩) y := by
        rw [dist_comm y]
  have hp_mem : p ∈ ftSet A := by
    rw [mem_ftSet_iff, isMinOn_univ_iff]
    intro y
    rw [h_sum_p, h_sum_y y]
    have h0 : 0 ≤ dist p y := dist_nonneg
    have hsum : ∑ j : Fin k, dist (x ⟨j, by omega⟩) (x ⟨2 * k - j, by omega⟩) ≤
        ∑ j : Fin k, (dist (x ⟨j, by omega⟩) y + dist (x ⟨2 * k - j, by omega⟩) y) :=
      Finset.sum_le_sum fun j _ ↦ h_pair_le y j
    linarith
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have hy_le : ftSum A y ≤ ftSum A p := mem_ftSet_iff.mp hy (Set.mem_univ p)
    rw [h_sum_y y, h_sum_p] at hy_le
    have hsum : ∑ j : Fin k, dist (x ⟨j, by omega⟩) (x ⟨2 * k - j, by omega⟩) ≤
        ∑ j : Fin k, (dist (x ⟨j, by omega⟩) y + dist (x ⟨2 * k - j, by omega⟩) y) :=
      Finset.sum_le_sum fun j _ ↦ h_pair_le y j
    have h_dist_le : dist p y ≤ 0 := by linarith
    exact (dist_eq_zero.mp (le_antisymm h_dist_le dist_nonneg)).symm
  · rintro rfl
    exact hp_mem

private theorem exists_noncollinear_two_solutions_of_not_strictConvexSpace
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h_not : ¬ StrictConvexSpace ℝ E) :
    ∃ A : Finset E, ¬ Collinear ℝ (A : Set E) ∧ ¬ (ftSet A).Subsingleton := by
  classical
  have h_exists : ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧ ‖u + v‖ = 2 := by
    by_contra! h_all
    exact h_not (StrictConvexSpace.of_norm_add_ne_two fun u v hu hv huv ↦ h_all u v hu hv huv)
  rcases h_exists with ⟨u, v, hu, hv, huv, huv_norm⟩
  let w : E := (2⁻¹ : ℝ) • (u + v)
  let d : E := (2⁻¹ : ℝ) • (v - u)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), huv_norm]
    norm_num
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw_norm
    norm_num at hw_norm
  have hd_ne : d ≠ 0 := by
    intro h
    have hvu : v - u = 0 := by
      calc
        v - u = (2 : ℝ) • ((2⁻¹ : ℝ) • (v - u)) := by
          rw [smul_smul]
          norm_num
        _ = (2 : ℝ) • d := rfl
        _ = 0 := by rw [h, smul_zero]
    exact huv (sub_eq_zero.mp hvu).symm
  have hwd_add : w + d = v := by
    dsimp [w, d]
    rw [← smul_add]
    have h_eq : (u + v) + (v - u) = (2 : ℝ) • v := by
      rw [two_smul]
      abel
    rw [h_eq, smul_smul]
    norm_num
  have hwd_sub : w - d = u := by
    dsimp [w, d]
    rw [← smul_sub]
    have h_eq : (u + v) - (v - u) = (2 : ℝ) • u := by
      rw [two_smul]
      abel
    rw [h_eq, smul_smul]
    norm_num
  obtain ⟨φ, hφ_norm, hφ_w⟩ := exists_normingFunctional hw_ne
  rw [hw_norm] at hφ_w
  have hφ_le : ∀ z : E, φ z ≤ ‖z‖ := fun z ↦
    (le_abs_self (φ z)).trans ((φ.le_opNorm z).trans_eq (by rw [hφ_norm, one_mul]))
  have hφ_d : φ d = 0 := by
    have h1 : 1 + φ d ≤ 1 := by
      calc
        1 + φ d = φ w + φ d := by rw [hφ_w]
        _ = φ (w + d) := (map_add φ w d).symm
        _ ≤ ‖w + d‖ := hφ_le (w + d)
        _ = 1 := by rw [hwd_add, hv]
    have h2 : 1 - φ d ≤ 1 := by
      calc
        1 - φ d = φ w - φ d := by rw [hφ_w]
        _ = φ (w - d) := (map_sub φ w d).symm
        _ ≤ ‖w - d‖ := hφ_le (w - d)
        _ = 1 := by rw [hwd_sub, hu]
    linarith
  let A : Finset E := {w, -w, d, -d}
  refine ⟨A, ?_, ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    rintro ⟨p₀, dir, hdir⟩
    obtain ⟨r₁, hr₁⟩ := hdir w (by simp [A])
    obtain ⟨r₂, hr₂⟩ := hdir (-w) (by simp [A])
    obtain ⟨r₃, hr₃⟩ := hdir d (by simp [A])
    obtain ⟨r₄, hr₄⟩ := hdir (-d) (by simp [A])
    simp only [vadd_eq_add] at hr₁ hr₂ hr₃ hr₄
    have h2w : (2 : ℝ) • w = (r₁ - r₂) • dir := by
      have h_sub : (r₁ • dir + p₀) - (r₂ • dir + p₀) = w - (-w) := by rw [← hr₁, ← hr₂]
      calc
        (2 : ℝ) • w = w - (-w) := by
          rw [two_smul]
          abel
        _ = (r₁ • dir + p₀) - (r₂ • dir + p₀) := h_sub.symm
        _ = (r₁ - r₂) • dir := by
          rw [sub_smul]
          abel
    have h2d : (2 : ℝ) • d = (r₃ - r₄) • dir := by
      have h_sub : (r₃ • dir + p₀) - (r₄ • dir + p₀) = d - (-d) := by rw [← hr₃, ← hr₄]
      calc
        (2 : ℝ) • d = d - (-d) := by
          rw [two_smul]
          abel
        _ = (r₃ • dir + p₀) - (r₄ • dir + p₀) := h_sub.symm
        _ = (r₃ - r₄) • dir := by
          rw [sub_smul]
          abel
    have hr34 : r₃ - r₄ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h2d
      rcases smul_eq_zero.mp h2d with h2 | hd0
      · norm_num at h2
      · exact hd_ne hd0
    have h_cross : (r₃ - r₄) • ((2 : ℝ) • w) = (r₁ - r₂) • ((2 : ℝ) • d) := by
      rw [h2w, h2d, smul_smul, smul_smul, mul_comm]
    have h_phi := congrArg φ h_cross
    simp only [map_smul, smul_eq_mul, hφ_w, hφ_d, mul_one, mul_zero] at h_phi
    have h_ne : (r₃ - r₄) * 2 ≠ 0 := mul_ne_zero hr34 (by norm_num)
    exact h_ne h_phi
  · have h_w_nw : w ≠ -w := by
      intro h
      have h_eq : φ w = φ (-w) := congrArg φ h
      rw [map_neg, hφ_w] at h_eq
      linarith
    have h_w_d : w ≠ d := by
      intro h
      have h_eq : φ w = φ d := congrArg φ h
      rw [hφ_w, hφ_d] at h_eq
      linarith
    have h_w_nd : w ≠ -d := by
      intro h
      have h_eq : φ w = φ (-d) := congrArg φ h
      rw [map_neg, hφ_w, hφ_d] at h_eq
      linarith
    have h_nw_d : -w ≠ d := by
      intro h
      have h_eq : φ (-w) = φ d := congrArg φ h
      rw [map_neg, hφ_w, hφ_d] at h_eq
      linarith
    have h_nw_nd : -w ≠ -d := by
      intro h
      have h_eq : φ (-w) = φ (-d) := congrArg φ h
      rw [map_neg, map_neg, hφ_w, hφ_d] at h_eq
      linarith
    have h_d_nd : d ≠ -d := by
      intro h
      have h2 : (2 : ℝ) • d = 0 := by
        calc
          (2 : ℝ) • d = d - (-d) := by
            rw [two_smul]
            abel
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h2 with h2' | hd0
      · norm_num at h2'
      · exact hd_ne hd0
    have h_ftSum_eq : ∀ y : E,
        ftSum A y = dist w y + dist (-w) y + dist d y + dist (-d) y := by
      intro y
      have h1 : w ∉ ({-w, d, -d} : Finset E) := by simp [h_w_nw, h_w_d, h_w_nd]
      have h2 : -w ∉ ({d, -d} : Finset E) := by simp [h_nw_d, h_nw_nd]
      have h3 : d ∉ ({-d} : Finset E) := by simp [h_d_nd]
      rw [ftSum_def, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_singleton]
      ring
    have h_low : ∀ y : E, 2 + 2 * ‖d‖ ≤ ftSum A y := by
      intro y
      rw [h_ftSum_eq y]
      have hw_tri : 2 ≤ dist w y + dist (-w) y := by
        have h2w_norm : ‖(2 : ℝ) • w‖ = 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hw_norm, mul_one]
        calc
          (2 : ℝ) = ‖(2 : ℝ) • w‖ := h2w_norm.symm
          _ = dist w (-w) := by
            rw [dist_eq_norm]
            congr 1
            rw [two_smul]
            abel
          _ ≤ dist w y + dist y (-w) := dist_triangle _ _ _
          _ = dist w y + dist (-w) y := by rw [dist_comm y (-w)]
      have hd_tri : 2 * ‖d‖ ≤ dist d y + dist (-d) y := by
        have h2d_norm : ‖(2 : ℝ) • d‖ = 2 * ‖d‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        calc
          2 * ‖d‖ = ‖(2 : ℝ) • d‖ := h2d_norm.symm
          _ = dist d (-d) := by
            rw [dist_eq_norm]
            congr 1
            rw [two_smul]
            abel
          _ ≤ dist d y + dist y (-d) := dist_triangle _ _ _
          _ = dist d y + dist (-d) y := by rw [dist_comm y (-d)]
      linarith
    have h_w_smul_d : ∀ t : ℝ, |t| ≤ 1 → ‖w - t • d‖ = 1 := by
      intro t ht
      have ht_le : t ≤ 1 := (abs_le.mp ht).2
      have ht_ge : -1 ≤ t := (abs_le.mp ht).1
      have h_upper : ‖w - t • d‖ ≤ 1 := by
        have h_combo : w - t • d = ((1 - t) / 2) • (w + d) + ((1 + t) / 2) • (w - d) := by
          have h1 : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
          have h2 : (1 - t) / 2 - (1 + t) / 2 = -t := by ring
          calc
            w - t • d = (1 : ℝ) • w + (-t) • d := by rw [one_smul, neg_smul, sub_eq_add_neg]
            _ = ((1 - t) / 2 + (1 + t) / 2) • w + ((1 - t) / 2 - (1 + t) / 2) • d := by
              rw [h1, h2]
            _ = ((1 - t) / 2) • (w + d) + ((1 + t) / 2) • (w - d) := by
              rw [add_smul, sub_smul, smul_add, smul_sub]
              abel
        rw [h_combo]
        calc
          ‖((1 - t) / 2) • (w + d) + ((1 + t) / 2) • (w - d)‖
            ≤ ‖((1 - t) / 2) • (w + d)‖ + ‖((1 + t) / 2) • (w - d)‖ := norm_add_le _ _
          _ = ((1 - t) / 2) * ‖w + d‖ + ((1 + t) / 2) * ‖w - d‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg (by linarith)]
          _ = ((1 - t) / 2) * 1 + ((1 + t) / 2) * 1 := by rw [hwd_add, hwd_sub, hu, hv]
          _ = 1 := by ring
      have h_lower : 1 ≤ ‖w - t • d‖ := by
        have hφ_sub : φ (w - t • d) = 1 := by
          rw [map_sub, hφ_w, map_smul, smul_eq_mul, hφ_d, mul_zero, sub_zero]
        calc
          (1 : ℝ) = φ (w - t • d) := hφ_sub.symm
          _ ≤ ‖w - t • d‖ := hφ_le _
      exact le_antisymm h_upper h_lower
    have h_seg_mem : ∀ t : ℝ, |t| ≤ 1 → t • d ∈ ftSet A := by
      intro t ht
      rw [mem_ftSet_iff, isMinOn_univ_iff]
      intro y
      have ht_le : t ≤ 1 := (abs_le.mp ht).2
      have ht_ge : -1 ≤ t := (abs_le.mp ht).1
      have h_val : ftSum A (t • d) = 2 + 2 * ‖d‖ := by
        rw [h_ftSum_eq (t • d)]
        have hw1 : dist w (t • d) = 1 := by
          rw [dist_eq_norm]
          exact h_w_smul_d t ht
        have hw2 : dist (-w) (t • d) = 1 := by
          rw [dist_eq_norm]
          have h_neg : -w - t • d = -(w - (-t) • d) := by
            rw [neg_smul]
            abel
          rw [h_neg, norm_neg]
          exact h_w_smul_d (-t) (by simpa [abs_neg] using ht)
        have hd1 : dist d (t • d) = (1 - t) * ‖d‖ := by
          rw [dist_eq_norm]
          have h_eq : d - t • d = (1 - t) • d := by rw [sub_smul, one_smul]
          rw [h_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hd2 : dist (-d) (t • d) = (1 + t) * ‖d‖ := by
          rw [dist_eq_norm]
          have h_eq : -d - t • d = (-(1 + t)) • d := by
            rw [neg_smul, add_smul, one_smul]
            abel
          rw [h_eq, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
        rw [hw1, hw2, hd1, hd2]
        ring
      rw [h_val]
      exact h_low y
    have hd_mem : d ∈ ftSet A := by
      simpa using h_seg_mem 1 (by norm_num)
    have hnd_mem : -d ∈ ftSet A := by
      simpa using h_seg_mem (-1) (by norm_num)
    intro h_sub
    exact h_d_nd (h_sub hd_mem hnd_mem)

/-- Martini--Swanepoel--Weiss uniqueness criterion (subsingleton form): in a real normed space,
every non-collinear finite set has at most one Fermat--Torricelli point if and only if the space is
strictly convex. -/
theorem ftSet_subsingleton_iff_strictConvexSpace
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ A : Finset E, ¬ Collinear ℝ (A : Set E) → (ftSet A).Subsingleton) ↔
      StrictConvexSpace ℝ E := by
  constructor
  · intro h_uniq
    by_contra h_not
    obtain ⟨A, hA_noncol, hA_not_sub⟩ :=
      exists_noncollinear_two_solutions_of_not_strictConvexSpace h_not
    exact hA_not_sub (h_uniq A hA_noncol)
  · intro _ A hA_noncol p hp q hq
    by_contra hpq
    let m : E := (2⁻¹ : ℝ) • (p + q)
    have hm_mem : m ∈ ftSet A := by
      have hm_eq : m = (2⁻¹ : ℝ) • p + (2⁻¹ : ℝ) • q := smul_add _ _ _
      rw [hm_eq]
      exact convex_ftSet hp hq (by norm_num) (by norm_num) (by norm_num)
    have h_sum_eq : ftSum A p + ftSum A q = 2 * ftSum A m := by
      have h1 : ftSum A p ≤ ftSum A m := mem_ftSet_iff.mp hp (Set.mem_univ m)
      have h2 : ftSum A m ≤ ftSum A p := mem_ftSet_iff.mp hm_mem (Set.mem_univ p)
      have h3 : ftSum A q ≤ ftSum A m := mem_ftSet_iff.mp hq (Set.mem_univ m)
      have h4 : ftSum A m ≤ ftSum A q := mem_ftSet_iff.mp hm_mem (Set.mem_univ q)
      linarith
    have h_tri : ∀ x : E, 2 * dist x m ≤ dist x p + dist x q := by
      intro x
      have h2m : (2 : ℝ) • (x - m) = (x - p) + (x - q) := by
        dsimp [m]
        rw [smul_sub, smul_smul]
        norm_num
        rw [two_smul]
        abel
      calc
        2 * dist x m = ‖(2 : ℝ) • (x - m)‖ := by
          rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = ‖(x - p) + (x - q)‖ := by rw [h2m]
        _ ≤ ‖x - p‖ + ‖x - q‖ := norm_add_le _ _
        _ = dist x p + dist x q := by rw [dist_eq_norm, dist_eq_norm]
    have h_diff_zero : ∑ x ∈ A, (dist x p + dist x q - 2 * dist x m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← ftSum_def, ← ftSum_def, ← ftSum_def]
      linarith
    have h_ray : ∀ x ∈ A, SameRay ℝ (x - p) (x - q) := by
      intro x hx
      have h_nonneg : ∀ z ∈ A, 0 ≤ dist z p + dist z q - 2 * dist z m :=
        fun z _ ↦ sub_nonneg.mpr (h_tri z)
      have h_le0 : dist x p + dist x q - 2 * dist x m ≤ 0 := by
        have h1 := Finset.single_le_sum h_nonneg hx
        linarith
      have h_eq0 : 2 * dist x m = dist x p + dist x q := by
        linarith [h_tri x]
      have h2m : (2 : ℝ) • (x - m) = (x - p) + (x - q) := by
        dsimp [m]
        rw [smul_sub, smul_smul]
        norm_num
        rw [two_smul]
        abel
      have h_norm_eq : ‖(x - p) + (x - q)‖ = ‖x - p‖ + ‖x - q‖ := by
        calc
          ‖(x - p) + (x - q)‖ = ‖(2 : ℝ) • (x - m)‖ := by rw [h2m]
          _ = 2 * dist x m := by
            rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ = dist x p + dist x q := h_eq0
          _ = ‖x - p‖ + ‖x - q‖ := by rw [dist_eq_norm, dist_eq_norm]
      exact sameRay_iff_norm_add.mpr h_norm_eq
    apply hA_noncol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q - p, fun x hx ↦ ?_⟩
    rcases h_ray x hx with hxp0 | hxq0 | ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩
    · refine ⟨0, ?_⟩
      simp [sub_eq_zero.mp hxp0]
    · refine ⟨1, ?_⟩
      simp [sub_eq_zero.mp hxq0]
    · have hr12 : r₁ - r₂ ≠ 0 := by
        intro h0
        have hr_eq' : r₁ = r₂ := sub_eq_zero.mp h0
        rw [hr_eq'] at hr_eq
        have h_sub_eq := smul_right_injective E hr₂.ne' hr_eq
        have hpq' : p = q := by
          calc
            p = x - (x - p) := (sub_sub_cancel x p).symm
            _ = x - (x - q) := by rw [h_sub_eq]
            _ = q := sub_sub_cancel x q
        exact hpq hpq'
      refine ⟨(-r₂) / (r₁ - r₂), ?_⟩
      have h_rel : (r₁ - r₂) • (x - p) = (-r₂) • (q - p) := by
        calc
          (r₁ - r₂) • (x - p) = r₁ • (x - p) - r₂ • (x - p) := sub_smul r₁ r₂ (x - p)
          _ = r₂ • (x - q) - r₂ • (x - p) := by rw [hr_eq]
          _ = (-r₂) • (q - p) := by
            rw [neg_smul, smul_sub, smul_sub, smul_sub]
            abel
      have hxp : x - p = ((-r₂) / (r₁ - r₂)) • (q - p) := by
        calc
          x - p = (r₁ - r₂)⁻¹ • ((r₁ - r₂) • (x - p)) := (inv_smul_smul₀ hr12 (x - p)).symm
          _ = (r₁ - r₂)⁻¹ • ((-r₂) • (q - p)) := by rw [h_rel]
          _ = ((-r₂) / (r₁ - r₂)) • (q - p) := by
            rw [smul_smul, div_eq_inv_mul]
      simp only [vadd_eq_add]
      rw [← hxp]
      abel

/-- Martini--Swanepoel--Weiss uniqueness criterion (unique-existence form): in a finite-dimensional
real normed space, every non-collinear finite set has a unique Fermat--Torricelli point if and only
if the space is strictly convex. -/
theorem ftSet_singleton_iff_strictConvexSpace
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (∀ A : Finset E, ¬ Collinear ℝ (A : Set E) → ∃! p, p ∈ ftSet A) ↔
      StrictConvexSpace ℝ E := by
  rw [← ftSet_subsingleton_iff_strictConvexSpace]
  refine forall_congr' fun A ↦ imp_congr_right fun hA_noncol ↦ ?_
  have hA_ne : A.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.coe_empty] at hA_noncol
    exact hA_noncol (collinear_empty ℝ E)
  obtain ⟨p₀, hp₀⟩ := nonempty_ftSet hA_ne
  constructor
  · rintro ⟨p, _, hp⟩ x hx y hy
    exact (hp x hx).trans (hp y hy).symm
  · intro hsub
    exact ⟨p₀, hp₀, fun y hy ↦ hsub hy hp₀⟩

end OddCollinearAndStrictConvexity

end Papers.arxiv_2210_04374

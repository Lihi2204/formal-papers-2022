module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00268.HarmonicSpace

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# One-Step Harmonic Tree Extensions and Boundary Concentration Estimates

This module develops the one-step harmonic extension and level-by-level boundary concentration
machinery on a locally finite rooted tree $(T, x_0)$ with uniform branching
$\lvert S(x) \rvert \ge 2$ and positive transition weights $q(x, y) > 0$
($\sum_{y \in S(x)} q(x, y) = 1$):

1. **Absorbing children and one-step harmonic extensions**: selection of a minimum-weight child
   `absorbingChild` with $q(x, y_0) \le 1 / 2$ (`weight_absorbingChild_le_half`), constant child
   extension `constChildExtend`, and one-step harmonic extension `oneStepExtend` matching a
   target function on all non-absorbing children while preserving the weighted harmonic sum at level
   $N$ (`isHarmonicAt_oneStepExtend`, `oneStepExtend_eq_target_of_eq`).
2. **Level-by-level harmonic recursion (`treeLimit`)**: iterative construction `treeIter` and its
   pointwise limit `treeLimit` along graph distance from $x_0$, with stabilization below level $N$
   (`treeLimit_eq_treeIter`, `treeLimit_eq_of_dist_le`) and preservation of generalized harmonicity
   (`isHarmonic_treeLimit`).
3. **Sector values and concentration measure bounds**: canonical sector representatives `sectorVal`
   for level-constant boundary functions, level-$n$ disagreement probability `levelBadProb`,
   geometric $1 / 2$-contraction of `levelBadProb` under `oneStepExtend`
   (`levelBadProb_oneStepExtend_le`), and $L^0(\partial T, E)$ metric bounds
   (`boundaryProb_levelEvalFun_ne_le_of_levelBadProb`, `probDist_levelEval_le_of_ne_measure`).
4. **Concentrating harmonic extensions (`concentrateExtend`)**: freezing a harmonic function $f_0$
   on the closed root ball of radius $M$ (`concentrateExtend_eq_of_dist_le`) while applying
   `oneStepExtend` from level $M$ onward to preserve harmonicity (`isHarmonic_concentrateExtend`)
   and achieve $\mathrm{dist}(\omega_n(g), h) \le (1 / 2)^t$ for all $n \ge M + t$
   (`dist_levelEval_concentrateExtend_le`).

## Main declarations

- Absorbing child & one-step extensions: `absorbingChild`, `absorbingChild_mem`,
  `isChild_absorbingChild`, `weight_absorbingChild_le_half`, `constChildExtend`,
  `constChildExtend_def`, `constChildExtend_eq_of_dist_ne`, `isHarmonicAt_constChildExtend`,
  `oneStepExtend`, `oneStepExtend_eq_of_dist_ne`, `oneStepExtend_eq_target_of_ne`,
  `oneStepExtend_eq_target_of_eq`, `isHarmonicAt_oneStepExtend`.
- Level-by-level tree recursion: `treeIter`, `treeIter_zero`, `treeIter_succ`, `treeLimit`,
  `treeLimit_def`, `treeIter_eq_of_dist_le`, `treeLimit_eq_treeIter`, `treeLimit_eq_of_dist_le`,
  `isHarmonic_treeLimit`.
- Sector values & concentration bounds: `completedSector_nonempty`, `sectorVal`,
  `eq_sectorVal_of_isLevelConstant`, `sectorVal_child_eq`, `levelBadProb`, `levelBadProb_def`,
  `levelBadProb_nonneg`, `levelBadProb_le_one`, `levelBadProb_oneStepExtend_le`,
  `boundaryProb_levelEvalFun_ne_le_of_levelBadProb`, `probDist_levelEval_le_of_ne_measure`.
- Concentrating harmonic extension: `concentrateExtend`, `concentrateExtend_def`,
  `concentrateExtend_eq_of_dist_le`, `isHarmonic_concentrateExtend`,
  `dist_levelEval_concentrateExtend_le`.

## Source correspondence

Corresponds to `article.tex`:
- Section 2 (density of class $X(T, E)$ in $H(T, E)$, , citing Biehler's
  absorbing-child concentration construction on rooted trees).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2201_00268

/-! ### 1. Absorbing Child and One-Step Harmonic Extensions -/

section OneStepExtension

/-- A child $y_0 \in S(x)$ minimizing the transition weight $q(x, y)$ in a uniformly branching
tree. -/
noncomputable def absorbingChild {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (x : V) : V :=
  (Finset.exists_min_image (hT.childrenFinset x₀ x) (q x)
    (Finset.card_pos.mp (by have := hBranch x; omega))).choose

/-- The absorbing child of `x` belongs to `hT.childrenFinset x₀ x`. -/
theorem absorbingChild_mem {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (x : V) :
    absorbingChild T hT x₀ hBranch q x ∈ hT.childrenFinset x₀ x :=
  (Finset.exists_min_image (hT.childrenFinset x₀ x) (q x)
    (Finset.card_pos.mp (by have := hBranch x; omega))).choose_spec.1

/-- The absorbing child of `x` is a tree child of `x`. -/
theorem isChild_absorbingChild {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (x : V) :
    hT.IsChild x₀ x (absorbingChild T hT x₀ hBranch q x) :=
  hT.mem_childrenFinset_iff.mp (absorbingChild_mem T hT x₀ hBranch q x)

/-- Since each vertex has at least two children and transition weights are positive and sum to
$1$, the absorbing child has transition weight at most $1 / 2$. -/
theorem weight_absorbingChild_le_half {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (x : V) :
    q x (absorbingChild T hT x₀ hBranch q x) ≤ 1 / 2 := by
  let y₀ := absorbingChild T hT x₀ hBranch q x
  have hy₀_mem : y₀ ∈ hT.childrenFinset x₀ x := absorbingChild_mem T hT x₀ hBranch q x
  have hy₀_min : ∀ y ∈ hT.childrenFinset x₀ x, q x y₀ ≤ q x y :=
    (Finset.exists_min_image (hT.childrenFinset x₀ x) (q x)
      (Finset.card_pos.mp (by have := hBranch x; omega))).choose_spec.2
  have hq0 : 0 ≤ q x y₀ := (hq_pos x y₀ hy₀_mem).le
  have hcard : (2 : ℝ) ≤ (hT.childrenFinset x₀ x).card := by exact_mod_cast hBranch x
  have hmul : 2 * q x y₀ ≤ 1 := by
    calc
      2 * q x y₀
          ≤ ((hT.childrenFinset x₀ x).card : ℝ) * q x y₀ :=
            mul_le_mul_of_nonneg_right hcard hq0
      _ = ∑ _y ∈ hT.childrenFinset x₀ x, q x y₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ hT.childrenFinset x₀ x, q x y := Finset.sum_le_sum hy₀_min
      _ = 1 := hq_sum x
  linarith

/-- Constant child extension at level `N`: replaces values at distance `N + 1` from `x₀` by
the value at their tree parent. -/
noncomputable def constChildExtend {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f : V → E) (N : ℕ) (y : V) : E :=
  if T.dist x₀ y = N + 1 then f (hT.treeParent x₀ y) else f y

/-- Definitional unfolding of `constChildExtend`. -/
theorem constChildExtend_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f : V → E) (N : ℕ) (y : V) :
    constChildExtend T hT x₀ f N y =
      if T.dist x₀ y = N + 1 then f (hT.treeParent x₀ y) else f y :=
  rfl

/-- Outside level `N + 1`, `constChildExtend` leaves `f` unchanged. -/
theorem constChildExtend_eq_of_dist_ne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ : V) {E : Type*} (f : V → E) {N : ℕ} {y : V} (hy : T.dist x₀ y ≠ N + 1) :
    constChildExtend T hT x₀ f N y = f y :=
  ite_eq_right hy

/-- At every vertex `x` of level `N`, `constChildExtend` satisfies the weighted harmonic mean
equation whenever child weights sum to $1$. -/
theorem isHarmonicAt_constChildExtend {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (f : V → E) {N : ℕ} {x : V}
    (hx : x ∈ hT.levelFinset x₀ N) :
    ∑ y ∈ hT.childrenFinset x₀ x, w x y • constChildExtend T hT x₀ f N y = f x := by
  have hx_dist : T.dist x₀ x = N := hT.mem_levelFinset_iff.mp hx
  have hsum : (∑ y ∈ hT.childrenFinset x₀ x, w x y • constChildExtend T hT x₀ f N y) =
      ∑ y ∈ hT.childrenFinset x₀ x, w x y • f x := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : hT.IsChild x₀ x y := hT.mem_childrenFinset_iff.mp hy
    have hdy : T.dist x₀ y = N + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hxy).2.trans (by rw [hx_dist])
    rw [constChildExtend_def, ite_eq_left hdy, hT.isAncestor_treeParent_of_isChild hxy]
  rw [hsum, ← Finset.sum_smul, hw_sum x, one_smul]

/-- One-step harmonic extension at level `N`: on level `N + 1`, sets every non-absorbing child
of `x` to `target x` and adjusts the absorbing child `y₀` so that the weighted harmonic sum
at `x` equals `f x`. -/
noncomputable def oneStepExtend {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f target : V → E) (N : ℕ) (y : V) : E := by
  classical
  exact if T.dist x₀ y = N + 1 then
    let x := hT.treeParent x₀ y
    let y₀ := absorbingChild T hT x₀ hBranch q x
    if y = y₀ then
      (w x y₀)⁻¹ • (f x - ∑ z ∈ (hT.childrenFinset x₀ x).erase y₀, w x z • target x)
    else target x
  else f y

/-- Outside level `N + 1`, `oneStepExtend` leaves `f` unchanged. -/
theorem oneStepExtend_eq_of_dist_ne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f target : V → E) {N : ℕ} {y : V} (hy : T.dist x₀ y ≠ N + 1) :
    oneStepExtend T hT x₀ hBranch q w f target N y = f y := by
  classical
  exact ite_eq_right hy

/-- On every non-absorbing child `y` of a level-`N` vertex `x`, `oneStepExtend` equals
`target x`. -/
theorem oneStepExtend_eq_target_of_ne {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f target : V → E) {N : ℕ} {x y : V} (hx : x ∈ hT.levelFinset x₀ N)
    (hy : y ∈ hT.childrenFinset x₀ x) (hne : y ≠ absorbingChild T hT x₀ hBranch q x) :
    oneStepExtend T hT x₀ hBranch q w f target N y = target x := by
  classical
  have hxy : hT.IsChild x₀ x y := hT.mem_childrenFinset_iff.mp hy
  have hdy : T.dist x₀ y = N + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp hxy).2.trans (by rw [hT.mem_levelFinset_iff.mp hx])
  change (if T.dist x₀ y = N + 1 then _ else f y) = target x
  rw [ite_eq_left hdy]
  dsimp only
  rw [hT.isAncestor_treeParent_of_isChild hxy, ite_eq_right hne]

/-- When `f x = target x`, `oneStepExtend` equals `target x` on every child `y` of `x`,
including the absorbing child. -/
theorem oneStepExtend_eq_target_of_eq {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f target : V → E) {N : ℕ} {x : V} (hx : x ∈ hT.levelFinset x₀ N)
    (hw_ne : w x (absorbingChild T hT x₀ hBranch q x) ≠ 0)
    (hw_sum : ∑ z ∈ hT.childrenFinset x₀ x, w x z = 1) (hfx : f x = target x)
    {y : V} (hy : y ∈ hT.childrenFinset x₀ x) :
    oneStepExtend T hT x₀ hBranch q w f target N y = target x := by
  classical
  let y₀ := absorbingChild T hT x₀ hBranch q x
  by_cases hy₀ : y = y₀
  · subst hy₀
    have hxy₀ : hT.IsChild x₀ x y₀ := isChild_absorbingChild T hT x₀ hBranch q x
    have hdy₀ : T.dist x₀ y₀ = N + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hxy₀).2.trans (by rw [hT.mem_levelFinset_iff.mp hx])
    change (if T.dist x₀ y₀ = N + 1 then _ else f y₀) = target x
    rw [ite_eq_left hdy₀]
    dsimp only
    rw [hT.isAncestor_treeParent_of_isChild hxy₀, ite_eq_left rfl]
    have herase : w x y₀ + ∑ z ∈ (hT.childrenFinset x₀ x).erase y₀, w x z = 1 :=
      (Finset.add_sum_erase (hT.childrenFinset x₀ x) (w x)
        (absorbingChild_mem T hT x₀ hBranch q x)).trans hw_sum
    have hsub : f x - ∑ z ∈ (hT.childrenFinset x₀ x).erase y₀, w x z • target x =
        w x y₀ • target x := by
      rw [← Finset.sum_smul, hfx, show (∑ z ∈ (hT.childrenFinset x₀ x).erase y₀, w x z) =
        1 - w x y₀ from eq_sub_of_add_eq' herase, sub_smul, one_smul, sub_sub_cancel]
    rw [hsub, smul_smul, inv_mul_cancel₀ hw_ne, one_smul]
  · exact oneStepExtend_eq_target_of_ne T hT x₀ hBranch q w f target hx hy hy₀

/-- At every vertex `x` of level `N` with `w x (absorbingChild ...) ≠ 0`, `oneStepExtend`
preserves the weighted harmonic sum `f x`. -/
theorem isHarmonicAt_oneStepExtend {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f target : V → E) {N : ℕ} {x : V} (hx : x ∈ hT.levelFinset x₀ N)
    (hw_ne : w x (absorbingChild T hT x₀ hBranch q x) ≠ 0) :
    ∑ y ∈ hT.childrenFinset x₀ x,
      w x y • oneStepExtend T hT x₀ hBranch q w f target N y = f x := by
  classical
  let y₀ := absorbingChild T hT x₀ hBranch q x
  have hy₀_mem : y₀ ∈ hT.childrenFinset x₀ x := absorbingChild_mem T hT x₀ hBranch q x
  have hxy₀ : hT.IsChild x₀ x y₀ := isChild_absorbingChild T hT x₀ hBranch q x
  have hdy₀ : T.dist x₀ y₀ = N + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp hxy₀).2.trans (by rw [hT.mem_levelFinset_iff.mp hx])
  have hval₀ : oneStepExtend T hT x₀ hBranch q w f target N y₀ =
      (w x y₀)⁻¹ • (f x - ∑ z ∈ (hT.childrenFinset x₀ x).erase y₀, w x z • target x) := by
    change (if T.dist x₀ y₀ = N + 1 then _ else f y₀) = _
    rw [ite_eq_left hdy₀]
    dsimp only
    rw [hT.isAncestor_treeParent_of_isChild hxy₀, ite_eq_left rfl]
  have herase_eq :
      (∑ y ∈ (hT.childrenFinset x₀ x).erase y₀,
        w x y • oneStepExtend T hT x₀ hBranch q w f target N y) =
      ∑ z ∈ (hT.childrenFinset x₀ x).erase y₀, w x z • target x := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨hne, hy_mem⟩ := Finset.mem_erase.mp hy
    rw [oneStepExtend_eq_target_of_ne T hT x₀ hBranch q w f target hx hy_mem hne]
  rw [← Finset.add_sum_erase (hT.childrenFinset x₀ x)
    (fun y ↦ w x y • oneStepExtend T hT x₀ hBranch q w f target N y) hy₀_mem,
    hval₀, herase_eq, smul_smul, mul_inv_cancel₀ hw_ne, one_smul, sub_add_cancel]

end OneStepExtension

/-! ### 2. Level-by-Level Tree Recursion `treeLimit` -/

section TreeRecursion

/-- Iterative level-by-level construction `treeIter T hT x₀ f₀ step n` starting from `f₀` and
applying `step n` at stage `n`. -/
def treeIter {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V) {E : Type*}
    (f₀ : V → E) (step : ℕ → (V → E) → (V → E)) : ℕ → V → E
  | 0 => f₀
  | n + 1 => step n (treeIter T hT x₀ f₀ step n)

/-- Base step of `treeIter` at `0`. -/
@[simp]
theorem treeIter_zero {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E)) :
    treeIter T hT x₀ f₀ step 0 = f₀ := rfl

/-- Successor step of `treeIter` at `n + 1`. -/
@[simp]
theorem treeIter_succ {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E)) (n : ℕ) :
    treeIter T hT x₀ f₀ step (n + 1) = step n (treeIter T hT x₀ f₀ step n) := rfl

/-- Pointwise limit of `treeIter` evaluated at each vertex `x` at its root distance
`T.dist x₀ x`. -/
noncomputable def treeLimit {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E)) (x : V) : E :=
  treeIter T hT x₀ f₀ step (T.dist x₀ x) x

/-- Definitional unfolding of `treeLimit`. -/
theorem treeLimit_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E)) (x : V) :
    treeLimit T hT x₀ f₀ step x = treeIter T hT x₀ f₀ step (T.dist x₀ x) x := rfl

/-- When `step N` only modifies vertices at level `N + 1`, the value of `treeIter` at `y`
stabilizes from stage `N ≥ T.dist x₀ y` onward. -/
theorem treeIter_eq_of_dist_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E))
    (hstep_local : ∀ N u y, T.dist x₀ y ≠ N + 1 → step N u y = u y)
    {N m : ℕ} {y : V} (hy : T.dist x₀ y ≤ N) (hNm : N ≤ m) :
    treeIter T hT x₀ f₀ step m y = treeIter T hT x₀ f₀ step N y := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp hNm; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hNm with rfl | hlt
    · rfl
    · rw [treeIter_succ, hstep_local k (treeIter T hT x₀ f₀ step k) y (by omega), ih (by omega)]

/-- When `step N` only modifies vertices at level `N + 1`, `treeLimit` coincides with
`treeIter ... N` on the closed root ball of radius `N`. -/
theorem treeLimit_eq_treeIter {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E))
    (hstep_local : ∀ N u y, T.dist x₀ y ≠ N + 1 → step N u y = u y)
    {N : ℕ} {x : V} (hx : T.dist x₀ x ≤ N) :
    treeLimit T hT x₀ f₀ step x = treeIter T hT x₀ f₀ step N x :=
  (treeIter_eq_of_dist_le T hT x₀ f₀ step hstep_local le_rfl hx).symm

/-- If `step N = id` for all `N < M`, then `treeLimit` coincides with `f₀` on the closed root
ball of radius `M`. -/
theorem treeLimit_eq_of_dist_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (f₀ : V → E) (step : ℕ → (V → E) → (V → E))
    (hstep_local : ∀ N u y, T.dist x₀ y ≠ N + 1 → step N u y = u y)
    {M : ℕ} (hstep_id : ∀ N < M, step N = id) {x : V} (hx : T.dist x₀ x ≤ M) :
    treeLimit T hT x₀ f₀ step x = f₀ x := by
  have hiter : ∀ k ≤ M, treeIter T hT x₀ f₀ step k = f₀ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [treeIter_succ, hstep_id k (by omega), id_eq, ih (by omega)]
  rw [treeLimit_eq_treeIter T hT x₀ f₀ step hstep_local hx, hiter M le_rfl]

/-- If every step `step N` satisfies the weighted harmonic sum equation at every vertex of
level `N`, then `treeLimit` is generalized harmonic everywhere on `T`. -/
theorem isHarmonic_treeLimit {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f₀ : V → E) (step : ℕ → (V → E) → (V → E))
    (hstep_harm : ∀ N u, ∀ x ∈ hT.levelFinset x₀ N,
      ∑ y ∈ hT.childrenFinset x₀ x, w x y • step N u y = u x) :
    IsHarmonic T hT x₀ w (treeLimit T hT x₀ f₀ step) := by
  intro x
  let N := T.dist x₀ x
  have hx : x ∈ hT.levelFinset x₀ N := hT.mem_levelFinset_iff.mpr rfl
  have hsum : (∑ y ∈ hT.childrenFinset x₀ x, w x y • treeLimit T hT x₀ f₀ step y) =
      ∑ y ∈ hT.childrenFinset x₀ x, w x y • step N (treeIter T hT x₀ f₀ step N) y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hdy : T.dist x₀ y = N + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp (hT.mem_childrenFinset_iff.mp hy)).2
    rw [treeLimit_def, hdy, treeIter_succ]
  rw [hsum, hstep_harm N (treeIter T hT x₀ f₀ step N) x hx, treeLimit_def]

end TreeRecursion

/-! ### 3. Sector Values and Concentration Measure Bounds -/

section ConcentrationBounds

/-- Every completed boundary sector `completedSector x` is nonempty. -/
theorem completedSector_nonempty {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) (x : V) :
    (completedSector T hT x₀ q hq_pos hq_sum x).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hpos := boundaryProb_completedSector_pos T hT x₀ q hq_pos hq_sum x
  rw [hemp, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Representative value of a boundary function `h` on the boundary sector `completedSector x`. -/
noncomputable def sectorVal {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) (x : V) : E :=
  h (completedSector_nonempty T hT x₀ q hq_pos hq_sum x).some

/-- If `h` is level-`K₀` constant and `K₀ ≤ T.dist x₀ x`, then `h e = sectorVal h x` for every
`e ∈ completedSector x`. -/
theorem eq_sectorVal_of_isLevelConstant {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} {K₀ : ℕ} {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum K₀ h)
    {x : V} (hx : K₀ ≤ T.dist x₀ x)
    {e : CompletedBoundary T hT x₀ q hq_pos hq_sum}
    (he : e ∈ completedSector T hT x₀ q hq_pos hq_sum x) :
    h e = sectorVal T hT x₀ q hq_pos hq_sum h x := by
  have hlc_x : IsLevelConstant T hT x₀ q hq_pos hq_sum (T.dist x₀ x) h := hlc.mono hx
  obtain ⟨c, hc⟩ := hlc_x x (hT.mem_levelFinset_iff.mpr rfl)
  exact (hc e he).trans (hc _ (completedSector_nonempty T hT x₀ q hq_pos hq_sum x).some_mem).symm

/-- If `h` is level-`K₀` constant and `K₀ ≤ T.dist x₀ x`, then `sectorVal h y = sectorVal h x` for
every child `y` of `x`. -/
theorem sectorVal_child_eq {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} {K₀ : ℕ} {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum K₀ h)
    {x y : V} (hx : K₀ ≤ T.dist x₀ x) (hy : y ∈ hT.childrenFinset x₀ x) :
    sectorVal T hT x₀ q hq_pos hq_sum h y = sectorVal T hT x₀ q hq_pos hq_sum h x := by
  let e₀ := (completedSector_nonempty T hT x₀ q hq_pos hq_sum y).some
  have he₀_y : e₀ ∈ completedSector T hT x₀ q hq_pos hq_sum y :=
    (completedSector_nonempty T hT x₀ q hq_pos hq_sum y).some_mem
  have hxy : hT.IsChild x₀ x y := hT.mem_childrenFinset_iff.mp hy
  have he₀_x : e₀ ∈ completedSector T hT x₀ q hq_pos hq_sum x := by
    rw [completedSector_def] at he₀_y ⊢
    exact boundarySector_subset_of_isAncestor hxy.isAncestor he₀_y
  exact eq_sectorVal_of_isLevelConstant T hT x₀ q hq_pos hq_sum hlc hx he₀_x

/-- Total boundary probability of the level-`n` sectors where `u x ≠ sectorVal h x`. -/
noncomputable def levelBadProb {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} (u : V → E) (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) (n : ℕ) :
    ℝ := by
  classical
  exact ∑ x ∈ (hT.levelFinset x₀ n).filter
      (fun x ↦ u x ≠ sectorVal T hT x₀ q hq_pos hq_sum h x),
    (boundaryProb T hT x₀ q hq_pos hq_sum (completedSector T hT x₀ q hq_pos hq_sum x)).toReal

/-- Definitional unfolding of `levelBadProb`. -/
theorem levelBadProb_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} (u : V → E) (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) (n : ℕ)
    [DecidablePred fun x ↦ u x ≠ sectorVal T hT x₀ q hq_pos hq_sum h x] :
    levelBadProb T hT x₀ q hq_pos hq_sum u h n =
      ∑ x ∈ (hT.levelFinset x₀ n).filter
          (fun x ↦ u x ≠ sectorVal T hT x₀ q hq_pos hq_sum h x),
        (boundaryProb T hT x₀ q hq_pos hq_sum
          (completedSector T hT x₀ q hq_pos hq_sum x)).toReal := by
  dsimp only [levelBadProb]
  congr 1
  ext x
  simp

/-- Nonnegativity of `levelBadProb`. -/
theorem levelBadProb_nonneg {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} (u : V → E) (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) (n : ℕ) :
    0 ≤ levelBadProb T hT x₀ q hq_pos hq_sum u h n := by
  classical
  rw [levelBadProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma boundaryProb_completedSector_child {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {x y : V} (hy : y ∈ hT.childrenFinset x₀ x) :
    boundaryProb T hT x₀ q hq_pos hq_sum (completedSector T hT x₀ q hq_pos hq_sum y) =
      boundaryProb T hT x₀ q hq_pos hq_sum (completedSector T hT x₀ q hq_pos hq_sum x) *
        ENNReal.ofReal (q x y) := by
  change (boundaryPreProb T hT x₀ q hq_pos hq_sum).completion (boundarySector T hT x₀ y) =
    (boundaryPreProb T hT x₀ q hq_pos hq_sum).completion (boundarySector T hT x₀ x) *
      ENNReal.ofReal (q x y)
  rw [Measure.coe_completion]
  exact boundaryPreProb_boundarySector_succ T hT x₀ q hq_pos hq_sum hy

/-- Upper bound `levelBadProb ≤ 1`. -/
theorem levelBadProb_le_one {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} (u : V → E) (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) (n : ℕ) :
    levelBadProb T hT x₀ q hq_pos hq_sum u h n ≤ 1 := by
  classical
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  rw [levelBadProb_def]
  have hsub : (∑ x ∈ (hT.levelFinset x₀ n).filter
      (fun x ↦ u x ≠ sectorVal T hT x₀ q hq_pos hq_sum h x),
      (μ (completedSector T hT x₀ q hq_pos hq_sum x)).toReal) ≤
      ∑ x ∈ hT.levelFinset x₀ n, (μ (completedSector T hT x₀ q hq_pos hq_sum x)).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hunion : (∑ x ∈ hT.levelFinset x₀ n, μ (completedSector T hT x₀ q hq_pos hq_sum x)) = 1 := by
    rw [← measure_biUnion_finset
      (pairwise_disjoint_completedSector_levelFinset T hT x₀ q hq_pos hq_sum n)
      (fun _ _ ↦ measurableSet_completedSector T hT x₀ q hq_pos hq_sum _),
      biUnion_completedSector_levelFinset T hT x₀ q hq_pos hq_sum n, measure_univ]
  have htoReal : (∑ x ∈ hT.levelFinset x₀ n,
      (μ (completedSector T hT x₀ q hq_pos hq_sum x)).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), hunion, ENNReal.toReal_one]
  exact hsub.trans_eq htoReal

/-- Applying `oneStepExtend` toward `sectorVal h` at level `N ≥ K₀` contracts the bad sector
probability by at least a factor of `1 / 2`. -/
theorem levelBadProb_oneStepExtend_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x, w x (absorbingChild T hT x₀ hBranch q x) ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (u : V → E)
    {K₀ : ℕ} {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum K₀ h) {N : ℕ} (hKN : K₀ ≤ N) :
    levelBadProb T hT x₀ q hq_pos hq_sum
        (oneStepExtend T hT x₀ hBranch q w u (sectorVal T hT x₀ q hq_pos hq_sum h) N)
        h (N + 1) ≤
      (1 / 2 : ℝ) * levelBadProb T hT x₀ q hq_pos hq_sum u h N := by
  classical
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  let target := sectorVal T hT x₀ q hq_pos hq_sum h
  let u' := oneStepExtend T hT x₀ hBranch q w u target N
  let SN := (hT.levelFinset x₀ N).filter (fun x ↦ u x ≠ target x)
  let SN1 := (hT.levelFinset x₀ (N + 1)).filter (fun y ↦ u' y ≠ target y)
  have hsub : SN1 ⊆ SN.image (absorbingChild T hT x₀ hBranch q) := by
    intro y hy
    obtain ⟨hy_mem, hy_ne⟩ := Finset.mem_filter.mp hy
    obtain ⟨hx_mem, hxy⟩ := isChild_treeParent_of_mem_levelFinset_succ hy_mem
    let x := hT.treeParent x₀ y
    have hy_child : y ∈ hT.childrenFinset x₀ x := hT.mem_childrenFinset_iff.mpr hxy
    have htarget : target y = target x := sectorVal_child_eq T hT x₀ q hq_pos hq_sum hlc
      ((hT.mem_levelFinset_iff.mp hx_mem).symm ▸ hKN) hy_child
    have hy_eq : y = absorbingChild T hT x₀ hBranch q x := by
      by_contra hne
      exact hy_ne ((oneStepExtend_eq_target_of_ne T hT x₀ hBranch q w u target
        hx_mem hy_child hne).trans htarget.symm)
    have hux : u x ≠ target x := fun heq ↦ hy_ne
      ((oneStepExtend_eq_target_of_eq T hT x₀ hBranch q w u target hx_mem (hw_ne x) (hw_sum x)
        heq hy_child).trans htarget.symm)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_mem, hux⟩, hy_eq.symm⟩
  have hstep1 : levelBadProb T hT x₀ q hq_pos hq_sum u' h (N + 1) ≤
      ∑ y ∈ SN.image (absorbingChild T hT x₀ hBranch q),
        (μ (completedSector T hT x₀ q hq_pos hq_sum y)).toReal := by
    rw [levelBadProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hstep2 : (∑ y ∈ SN.image (absorbingChild T hT x₀ hBranch q),
      (μ (completedSector T hT x₀ q hq_pos hq_sum y)).toReal) ≤
      ∑ x ∈ SN, (μ (completedSector T hT x₀ q hq_pos hq_sum
        (absorbingChild T hT x₀ hBranch q x))).toReal :=
    Finset.sum_image_le_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hstep3 : (∑ x ∈ SN, (μ (completedSector T hT x₀ q hq_pos hq_sum
      (absorbingChild T hT x₀ hBranch q x))).toReal) ≤
      (1 / 2 : ℝ) * levelBadProb T hT x₀ q hq_pos hq_sum u h N := by
    rw [levelBadProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    let y₀ := absorbingChild T hT x₀ hBranch q x
    have hy₀_mem : y₀ ∈ hT.childrenFinset x₀ x := absorbingChild_mem T hT x₀ hBranch q x
    have hprod : (μ (completedSector T hT x₀ q hq_pos hq_sum y₀)).toReal =
        (μ (completedSector T hT x₀ q hq_pos hq_sum x)).toReal * q x y₀ := by
      rw [boundaryProb_completedSector_child T hT x₀ q hq_pos hq_sum hy₀_mem, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hq_pos x y₀ hy₀_mem).le]
    rw [hprod, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (weight_absorbingChild_le_half T hT x₀ hBranch q hq_pos hq_sum x) ENNReal.toReal_nonneg
  exact hstep1.trans (hstep2.trans hstep3)

/-- The boundary measure of `{e | levelEvalFun n u e ≠ h e}` is bounded above by
`ENNReal.ofReal (levelBadProb u h n)` whenever `h` is constant on level-`n` sectors. -/
theorem boundaryProb_levelEvalFun_ne_le_of_levelBadProb {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} (n : ℕ) (u : V → E)
    {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hn : IsLevelConstant T hT x₀ q hq_pos hq_sum n h) :
    boundaryProb T hT x₀ q hq_pos hq_sum
        {e | levelEvalFun T hT x₀ q hq_pos hq_sum n u e ≠ h e} ≤
      ENNReal.ofReal (levelBadProb T hT x₀ q hq_pos hq_sum u h n) := by
  classical
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  let bad := (hT.levelFinset x₀ n).filter
    (fun x ↦ u x ≠ sectorVal T hT x₀ q hq_pos hq_sum h x)
  have hsub : {e | levelEvalFun T hT x₀ q hq_pos hq_sum n u e ≠ h e} ⊆
      ⋃ x ∈ bad, completedSector T hT x₀ q hq_pos hq_sum x := by
    intro e he
    simp only [Set.mem_ofPred_eq] at he
    let x := (e : hT.Boundary x₀).1 n
    have hx_dist : T.dist x₀ x = n := by simpa using (e : hT.Boundary x₀).2.dist_root n
    have he_sec : e ∈ completedSector T hT x₀ q hq_pos hq_sum x :=
      (mem_completedSector_iff e).mpr (by rw [hx_dist])
    have hhe : h e = sectorVal T hT x₀ q hq_pos hq_sum h x :=
      eq_sectorVal_of_isLevelConstant T hT x₀ q hq_pos hq_sum hn hx_dist.ge he_sec
    have hux : u x ≠ sectorVal T hT x₀ q hq_pos hq_sum h x := by rwa [levelEvalFun_def, hhe] at he
    exact Set.mem_iUnion₂.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hT.mem_levelFinset_iff.mpr hx_dist, hux⟩, he_sec⟩
  have hsum_eq : (∑ x ∈ bad, μ (completedSector T hT x₀ q hq_pos hq_sum x)) =
      ENNReal.ofReal (levelBadProb T hT x₀ q hq_pos hq_sum u h n) := by
    rw [levelBadProb_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  exact ((measure_mono hsub).trans (measure_biUnion_finset_le bad _)).trans_eq hsum_eq

/-- If `levelEvalFun n u` differs from `h` on a set of measure at most `ENNReal.ofReal r`
(`0 ≤ r`), then `dist (levelEval n u) (L0Prob.mk h hh) ≤ r`. -/
theorem probDist_levelEval_le_of_ne_measure {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} [MetricSpace E] (n : ℕ) (u : V → E)
    (h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E)
    (hh : AEStronglyMeasurable h (boundaryProb T hT x₀ q hq_pos hq_sum))
    {r : ℝ} (hr : 0 ≤ r)
    (hle : boundaryProb T hT x₀ q hq_pos hq_sum
      {e | levelEvalFun T hT x₀ q hq_pos hq_sum n u e ≠ h e} ≤ ENNReal.ofReal r) :
    dist (levelEval T hT x₀ q hq_pos hq_sum n u) (L0Prob.mk h hh) ≤ r := by
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  let f := levelEvalFun T hT x₀ q hq_pos hq_sum n u
  have hf_sm : StronglyMeasurable f :=
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n u).stronglyMeasurable
  let S : Set (CompletedBoundary T hT x₀ q hq_pos hq_sum) := {e | f e ≠ h e}
  have hS'm : MeasurableSet {e | (0 : ℝ) < dist (f e) (hh.mk h e)} :=
    stronglyMeasurable_const.measurableSet_lt (hf_sm.dist hh.stronglyMeasurable_mk)
  have hSS' : S =ᵐ[μ] {e | (0 : ℝ) < dist (f e) (hh.mk h e)} := by
    filter_upwards [hh.ae_eq_mk] with e he
    simp only [S, Set.mem_ofPred_eq, he, ne_eq, dist_pos]
  have hSm : MeasurableSet S := (hS'm.nullMeasurableSet.congr hSS'.symm).measurable_of_complete
  have hf_int : Integrable (fun e ↦ boundedDist (f e) (h e)) μ := by
    refine (integrable_boundedDist (levelEval T hT x₀ q hq_pos hq_sum n u)
      (L0Prob.mk h hh)).congr ?_
    filter_upwards [L0Prob.coeFn_mk f hf_sm.aestronglyMeasurable, L0Prob.coeFn_mk h hh]
      with e he1 he2
    exact congrArg₂ boundedDist he1 he2
  have hmono : (∫ e, boundedDist (f e) (h e) ∂μ) ≤
      ∫ e, S.indicator (fun _ ↦ (1 : ℝ)) e ∂μ := by
    refine integral_mono hf_int ((integrable_const (1 : ℝ)).indicator hSm) fun e ↦ ?_
    by_cases he : e ∈ S
    · rw [Set.indicator_of_mem he]
      exact boundedDist_le_one (f e) (h e)
    · have hfe : f e = h e := by simpa [S] using he
      rw [Set.indicator_of_notMem he, hfe, boundedDist_self]
  rw [L0Prob.dist_eq, levelEval_def, probDist_mk_mk]
  calc
    (∫ e, boundedDist (f e) (h e) ∂μ)
      ≤ ∫ e, S.indicator (fun _ ↦ (1 : ℝ)) e ∂μ := hmono
    _ = (μ S).toReal := by
        rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    _ ≤ r := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hr)

end ConcentrationBounds

/-! ### 4. Concentrating Harmonic Extensions for `thm:Xdens` -/

section ConcentrateExtend

/-- Concentrating harmonic extension of `f₀` toward `target` starting at level `M`: leaves
levels `≤ M` unchanged and iterates `oneStepExtend` from level `M` onward. -/
noncomputable def concentrateExtend {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f₀ target : V → E) (M : ℕ) : V → E :=
  treeLimit T hT x₀ f₀
    (fun N u ↦ if M ≤ N then oneStepExtend T hT x₀ hBranch q w u target N else u)

/-- Definitional unfolding of `concentrateExtend`. -/
theorem concentrateExtend_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f₀ target : V → E) (M : ℕ) :
    concentrateExtend T hT x₀ hBranch q w f₀ target M =
      treeLimit T hT x₀ f₀
        (fun N u ↦ if M ≤ N then oneStepExtend T hT x₀ hBranch q w u target N else u) := rfl

private lemma concentrateExtend_step_local {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (target : V → E) (M N : ℕ) (u : V → E) {y : V} (hy : T.dist x₀ y ≠ N + 1) :
    (if M ≤ N then oneStepExtend T hT x₀ hBranch q w u target N else u) y = u y := by
  split_ifs
  · exact oneStepExtend_eq_of_dist_ne T hT x₀ hBranch q w u target hy
  · rfl

/-- On the closed root ball of radius `M`, `concentrateExtend` coincides with `f₀`. -/
theorem concentrateExtend_eq_of_dist_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f₀ target : V → E) {M : ℕ} {x : V} (hx : T.dist x₀ x ≤ M) :
    concentrateExtend T hT x₀ hBranch q w f₀ target M x = f₀ x := by
  rw [concentrateExtend_def]
  refine treeLimit_eq_of_dist_le T hT x₀ f₀ _
    (fun N u y hy ↦ concentrateExtend_step_local T hT x₀ hBranch q w target M N u hy)
    (fun N hN ↦ funext fun u ↦ ite_eq_right (by omega)) hx

/-- If `f₀` is generalized harmonic and `w x (absorbingChild ...) ≠ 0` at every vertex `x`,
then `concentrateExtend` is generalized harmonic everywhere on `T`. -/
theorem isHarmonic_concentrateExtend {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (w : V → V → ℂ)
    (hw_ne : ∀ x, w x (absorbingChild T hT x₀ hBranch q x) ≠ 0)
    {E : Type*} [AddCommGroup E] [Module ℂ E] {f₀ : V → E}
    (hf₀ : IsHarmonic T hT x₀ w f₀) (target : V → E) (M : ℕ) :
    IsHarmonic T hT x₀ w (concentrateExtend T hT x₀ hBranch q w f₀ target M) := by
  intro x
  let N := T.dist x₀ x
  rcases lt_or_ge N M with hNM | hMN
  · rw [concentrateExtend_eq_of_dist_le T hT x₀ hBranch q w f₀ target hNM.le, hf₀ x]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hdy : T.dist x₀ y = N + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp (hT.mem_childrenFinset_iff.mp hy)).2
    rw [concentrateExtend_eq_of_dist_le T hT x₀ hBranch q w f₀ target (by omega)]
  · let step : ℕ → (V → E) → (V → E) :=
      fun k u ↦ if M ≤ k then oneStepExtend T hT x₀ hBranch q w u target k else u
    have hsum :
        (∑ y ∈ hT.childrenFinset x₀ x,
          w x y • concentrateExtend T hT x₀ hBranch q w f₀ target M y) =
        ∑ y ∈ hT.childrenFinset x₀ x,
          w x y • oneStepExtend T hT x₀ hBranch q w
            (treeIter T hT x₀ f₀ step N) target N y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hdy : T.dist x₀ y = N + 1 :=
        (hT.isChild_iff_adj_and_dist_eq.mp (hT.mem_childrenFinset_iff.mp hy)).2
      rw [concentrateExtend_def, treeLimit_def, hdy, treeIter_succ]
      simp [step, hMN]
    rw [hsum, isHarmonicAt_oneStepExtend T hT x₀ hBranch q w
      (treeIter T hT x₀ f₀ step N) target (hT.mem_levelFinset_iff.mpr rfl) (hw_ne x),
      concentrateExtend_def, treeLimit_def]

/-- Quantitative boundary concentration bound: if `h` is level-`K₀` constant, `K₀ ≤ M`, and
`M + t ≤ n`, then the `L^0(\partial T, E)` distance between `levelEval n (concentrateExtend ...)`
and `h` is at most `(1 / 2) ^ t`. -/
theorem dist_levelEval_concentrateExtend_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x, w x (absorbingChild T hT x₀ hBranch q x) ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    (f₀ : V → E) {K₀ : ℕ} {h : CompletedBoundary T hT x₀ q hq_pos hq_sum → E}
    (hlc : IsLevelConstant T hT x₀ q hq_pos hq_sum K₀ h)
    (hh : AEStronglyMeasurable h (boundaryProb T hT x₀ q hq_pos hq_sum))
    {M t n : ℕ} (hKM : K₀ ≤ M) (hMn : M + t ≤ n) :
    dist (levelEval T hT x₀ q hq_pos hq_sum n
        (concentrateExtend T hT x₀ hBranch q w f₀ (sectorVal T hT x₀ q hq_pos hq_sum h) M))
      (L0Prob.mk h hh) ≤ (1 / 2 : ℝ) ^ t := by
  let target := sectorVal T hT x₀ q hq_pos hq_sum h
  let step : ℕ → (V → E) → (V → E) :=
    fun k u ↦ if M ≤ k then oneStepExtend T hT x₀ hBranch q w u target k else u
  let g := concentrateExtend T hT x₀ hBranch q w f₀ target M
  have hbad_ind : ∀ k : ℕ,
      levelBadProb T hT x₀ q hq_pos hq_sum (treeIter T hT x₀ f₀ step (M + k)) h (M + k) ≤
        (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [add_zero, pow_zero]
      exact levelBadProb_le_one T hT x₀ q hq_pos hq_sum (treeIter T hT x₀ f₀ step M) h M
    | succ k ih =>
      rw [show M + (k + 1) = (M + k) + 1 by omega, treeIter_succ,
        show step (M + k) (treeIter T hT x₀ f₀ step (M + k)) =
          oneStepExtend T hT x₀ hBranch q w (treeIter T hT x₀ f₀ step (M + k)) target (M + k) from
          ite_eq_left (Nat.le_add_right M k)]
      calc
        levelBadProb T hT x₀ q hq_pos hq_sum
            (oneStepExtend T hT x₀ hBranch q w (treeIter T hT x₀ f₀ step (M + k)) target (M + k))
            h ((M + k) + 1)
          ≤ (1 / 2 : ℝ) * levelBadProb T hT x₀ q hq_pos hq_sum
              (treeIter T hT x₀ f₀ step (M + k)) h (M + k) :=
            levelBadProb_oneStepExtend_le T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum
              (treeIter T hT x₀ f₀ step (M + k)) hlc (by omega)
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := (pow_succ' (1 / 2 : ℝ) k).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by omega)
  have hbad_le : levelBadProb T hT x₀ q hq_pos hq_sum
      (treeIter T hT x₀ f₀ step (M + k)) h (M + k) ≤ (1 / 2 : ℝ) ^ t :=
    (hbad_ind k).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  have hfun_eq : levelEvalFun T hT x₀ q hq_pos hq_sum (M + k) g =
      levelEvalFun T hT x₀ q hq_pos hq_sum (M + k) (treeIter T hT x₀ f₀ step (M + k)) := by
    ext e
    rw [levelEvalFun_def, levelEvalFun_def]
    exact treeLimit_eq_treeIter T hT x₀ f₀ step
      (fun m u y hy ↦ concentrateExtend_step_local T hT x₀ hBranch q w target M m u hy)
      (by simpa using ((e : hT.Boundary x₀).2.dist_root (M + k)).le)
  have hmeas_le : boundaryProb T hT x₀ q hq_pos hq_sum
      {e | levelEvalFun T hT x₀ q hq_pos hq_sum (M + k) g e ≠ h e} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := by
    rw [hfun_eq]
    exact (boundaryProb_levelEvalFun_ne_le_of_levelBadProb T hT x₀ q hq_pos hq_sum (M + k)
      (treeIter T hT x₀ f₀ step (M + k)) (hlc.mono (by omega))).trans
      (ENNReal.ofReal_le_ofReal hbad_le)
  exact probDist_levelEval_le_of_ne_measure T hT x₀ q hq_pos hq_sum (M + k) g h hh
    (by positivity) hmeas_le

end ConcentrateExtend

end Papers.arxiv_2201_00268

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "Viscosity approximation method
   for a variational problem", arXiv:2209.10202 (v1), https://arxiv.org/abs/2209.10202. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10202.PerturbedAndOptimization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simplex Projection and 2D Constrained Optimization System (Section 5)

Formalization of Section 5 of Ramzi May, *Viscosity approximation method for a variational
problem* (`arXiv:2209.10202v1`), under standard Lean axioms:

1. **General simplex projection formula**:
   - Definition and topological/convexity properties (`nonempty_simplexSet`, `isClosed_simplexSet`,
     `convex_simplexSet`) of the scaled probability simplex
     `Δ_a^n = {x ∈ ℝ^n | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = a}` on `EuclideanSpace ℝ (Fin n)`.
   - Existence and uniqueness of the water-filling threshold `α(x) : ℝ` satisfying
     `∑ i, max (x i - α(x)) 0 = a` (`existsUnique_simplexThreshold`, `simplexThreshold`,
     `simplexThreshold_spec`, `simplexThreshold_unique`).
   - Exact KKT projection formula `projSet (simplexSet n a) ... x = (max (x i - α(x)) 0)_i`
     (`projSet_simplexSet_eq`).

2. **Concrete 2D constrained convex optimization system and joint non-vacuity**:
   - Nonnegative orthant `nonnegOrthant2D = {x ∈ ℝ^2 | 0 ≤ x 0 ∧ 0 ≤ x 1}` satisfying Assumption
     (A1) (`nonempty_nonnegOrthant2D`, `isClosed_nonnegOrthant2D`, `convex_nonnegOrthant2D`).
   - Contraction `exampleContraction x = ((5 + cos (x 0 + x 1)) / 2, (6 - sin (x 0 + x 1)) / 2)`
     mapping into `nonnegOrthant2D` with contraction factor `√2 / 2 < 1`, satisfying Assumption
     (A4) (`exampleContraction_mem_nonnegOrthant2D`, `isContractionOn_exampleContraction`).
   - Smooth convex quadratic objective `exampleObjective x = (1 / 2) * ((x 0 + x 1 - 3)^2 +
     (2 * (x 0 + x 1) - 5)^2)` with gradient `exampleGrad x = (5 x 0 + 5 x 1 - 13,
     5 x 0 + 5 x 1 - 13)`, `10`-Lipschitz continuity, and `(1 / 10)`-cocoercivity satisfying
     Assumption (A3) (`hasGradientAt_exampleObjective`, `convexOn_exampleObjective`,
     `lipschitzWith_exampleGrad`, `isCocoerciveOn_exampleGrad`).
   - Identification of `viSolSet nonnegOrthant2D exampleGrad`,
     `{q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q}`, and
     `commonSolSet nonnegOrthant2D id exampleGrad` with the simplex `Δ_{13/5}^2`, joint
     non-vacuity of all standing assumptions (A1)–(A5), fixed-point characterization, and exact
     closed-form evaluation of the unique selection solution `q*`
     (`viSolSet_exampleGrad_eq_simplex`, `argMinOn_exampleObjective_eq_simplex`,
     `commonSolSet_example_eq_simplex`, `nonempty_commonSolSet_example`, `exampleVariationalSol`,
     `exampleVariationalSol_mem_simplex`, `exampleVariationalSol_eq_projSet`,
     `exampleVariationalSol_eq`).
   - Strong convergence of the perturbed viscosity algorithm on the Section 5 system for all
     exponents `θ ∈ (0, 1]` and all bounded perturbations `‖e n‖ ≤ √2 / (n + 1) ^ 2`, as well as
     direct instantiation of Corollary 4.1 (`tendsto_example_perturbedViscositySeq_rpow`,
     `tendsto_example_perturbedViscositySeq`, `tendsto_example_convexMin`).

3. **Unconditional nontrivial (`S ≠ id`) joint-hypothesis witnesses**:
   - Coordinate-swap nonexpansive self-map `swapCoord2D` on `nonnegOrthant2D` (`swapCoord2D_ne_id`,
     `swapCoord2D_mem_nonnegOrthant2D`, `isNonexpansiveOn_swapCoord2D`) with singleton common
     solution set `{(13 / 10, 13 / 10)}` (`commonSolSet_swap_eq_singleton`,
     `nonempty_commonSolSet_swap`).
   - Direct instantiations of Theorem 3.1, Theorem 4.1, and Theorem 4.2 with `S = swapCoord2D`,
     nonzero `A = exampleGrad`, non-constant `f = exampleContraction`, and nonzero perturbation `e`
     (`tendsto_swap_implicitViscosityCurve`, `tendsto_swap_explicitViscositySeq`,
     `tendsto_swap_perturbedViscositySeq`).

## Main declarations

- `Papers.arxiv_2209_10202.simplexSet`, `Papers.arxiv_2209_10202.nonempty_simplexSet`,
  `Papers.arxiv_2209_10202.isClosed_simplexSet`, `Papers.arxiv_2209_10202.convex_simplexSet`,
  `Papers.arxiv_2209_10202.existsUnique_simplexThreshold`,
  `Papers.arxiv_2209_10202.simplexThreshold`, `Papers.arxiv_2209_10202.simplexThreshold_spec`,
  `Papers.arxiv_2209_10202.simplexThreshold_unique`,
  `Papers.arxiv_2209_10202.projSet_simplexSet_eq`.
- `Papers.arxiv_2209_10202.nonnegOrthant2D`,
  `Papers.arxiv_2209_10202.nonempty_nonnegOrthant2D`,
  `Papers.arxiv_2209_10202.isClosed_nonnegOrthant2D`,
  `Papers.arxiv_2209_10202.convex_nonnegOrthant2D`,
  `Papers.arxiv_2209_10202.exampleContraction`,
  `Papers.arxiv_2209_10202.exampleContraction_mem_nonnegOrthant2D`,
  `Papers.arxiv_2209_10202.isContractionOn_exampleContraction`.
- `Papers.arxiv_2209_10202.exampleObjective`, `Papers.arxiv_2209_10202.exampleGrad`,
  `Papers.arxiv_2209_10202.hasGradientAt_exampleObjective`,
  `Papers.arxiv_2209_10202.convexOn_exampleObjective`,
  `Papers.arxiv_2209_10202.lipschitzWith_exampleGrad`,
  `Papers.arxiv_2209_10202.isCocoerciveOn_exampleGrad`.
- `Papers.arxiv_2209_10202.viSolSet_exampleGrad_eq_simplex`,
  `Papers.arxiv_2209_10202.argMinOn_exampleObjective_eq_simplex`,
  `Papers.arxiv_2209_10202.commonSolSet_example_eq_simplex`,
  `Papers.arxiv_2209_10202.nonempty_commonSolSet_example`,
  `Papers.arxiv_2209_10202.exampleVariationalSol`,
  `Papers.arxiv_2209_10202.exampleVariationalSol_mem_simplex`,
  `Papers.arxiv_2209_10202.exampleVariationalSol_eq_projSet`,
  `Papers.arxiv_2209_10202.exampleVariationalSol_eq`,
  `Papers.arxiv_2209_10202.tendsto_example_perturbedViscositySeq_rpow`,
  `Papers.arxiv_2209_10202.tendsto_example_perturbedViscositySeq`,
  `Papers.arxiv_2209_10202.tendsto_example_convexMin`.
- `Papers.arxiv_2209_10202.swapCoord2D`,
  `Papers.arxiv_2209_10202.swapCoord2D_ne_id`,
  `Papers.arxiv_2209_10202.swapCoord2D_mem_nonnegOrthant2D`,
  `Papers.arxiv_2209_10202.isNonexpansiveOn_swapCoord2D`,
  `Papers.arxiv_2209_10202.commonSolSet_swap_eq_singleton`,
  `Papers.arxiv_2209_10202.nonempty_commonSolSet_swap`,
  `Papers.arxiv_2209_10202.tendsto_swap_implicitViscosityCurve`,
  `Papers.arxiv_2209_10202.tendsto_swap_explicitViscositySeq`,
  `Papers.arxiv_2209_10202.tendsto_swap_perturbedViscositySeq`.

## Source correspondence

Anchored to
`Viscosity_approximation_method_for_a_variational_prblem.tex`
(`arXiv:2209.10202v1`), Section 5:
- Scaled simplex `Δ_a^n` and water-filling projection `P_{Δ_a^n}`: `simplexSet`,
  `nonempty_simplexSet`, `isClosed_simplexSet`, `convex_simplexSet`,
  `existsUnique_simplexThreshold`, `simplexThreshold`, `projSet_simplexSet_eq`.
- Concrete 2D constrained optimization system `(1)`–`(5)` and `Ω = Δ_{2.6}^2`:
  `nonnegOrthant2D`, `exampleContraction`, `isContractionOn_exampleContraction`,
  `exampleObjective`, `exampleGrad`, `hasGradientAt_exampleObjective`,
  `convexOn_exampleObjective`, `lipschitzWith_exampleGrad`, `isCocoerciveOn_exampleGrad`,
  `viSolSet_exampleGrad_eq_simplex`, `argMinOn_exampleObjective_eq_simplex`,
  `commonSolSet_example_eq_simplex`, `nonempty_commonSolSet_example`, `exampleVariationalSol`,
  `exampleVariationalSol_mem_simplex`, `exampleVariationalSol_eq_projSet`,
  `exampleVariationalSol_eq`.
- Numerical convergence experiments `(6)`–`(9)` (`α_k = (k + 1)^{-θ}`, `θ ∈ (0, 1]`,
  `λ_k = 0.1`, `e_k = X_k / k^2`): `tendsto_example_perturbedViscositySeq_rpow`,
  `tendsto_example_perturbedViscositySeq`, `tendsto_example_convexMin`.
- Nontrivial `S ≠ id` joint-hypothesis witnesses for Theorems 3.1, 4.1, and 4.2:
  `swapCoord2D`, `swapCoord2D_ne_id`, `commonSolSet_swap_eq_singleton`,
  `tendsto_swap_implicitViscosityCurve`, `tendsto_swap_explicitViscositySeq`,
  `tendsto_swap_perturbedViscositySeq`.

## Formalization notes

- **Positive-dimension guard `0 < n` on `simplexSet`**
  (`Viscosity_approximation_method_for_a_variational_prblem.tex:967-980`, `arXiv:2209.10202v1`):
  Section 5 defines `Δ_a^n` for `a > 0` and `n ∈ ℕ` with coordinates `(x₁, …, xₙ)` and sum
  `∑_{k=1}^n`. Since Lean's `ℕ` includes `0` (where `Δ_a^0 = ∅` for `a > 0`),
  `nonempty_simplexSet`, `existsUnique_simplexThreshold`, `simplexThreshold`, and
  `projSet_simplexSet_eq` carry the explicit guard `(hn : 0 < n)`.
-/

public section

namespace Papers.arxiv_2209_10202

open Filter Set Topology
open scoped InnerProductSpace NNReal

section SimplexProjection

/-- The scaled probability simplex `Δ_a^n = {x ∈ ℝ^n | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = a}` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def simplexSet (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = a}

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def (n : ℕ) (a : ℝ) :
    simplexSet n a = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = a} := rfl

/-- Membership characterization of `simplexSet`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {n : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ simplexSet n a ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = a := Iff.rfl

/-- For `0 < n` and `0 ≤ a`, `simplexSet n a` is nonempty (containing the uniform point
`i ↦ a / n`). -/
theorem nonempty_simplexSet {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    (simplexSet n a).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ a / (n : ℝ)), fun _ ↦ by positivity, ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ a hn_ne]

/-- For every `n : ℕ` and `a : ℝ`, `simplexSet n a` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_simplexSet (n : ℕ) (a : ℝ) : IsClosed (simplexSet n a) := by
  have hcoord : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)
  have hsum_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, x i := by
    refine Finset.induction_on Finset.univ ?_ ?_
    · simpa using continuous_const
    · intro i s _ ih
      simp only [Finset.sum_insert ‹i ∉ s›]
      exact (hcoord i).add ih
  have heq : simplexSet n a =
      (⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i}) ∩
        {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, x i = a} := by
    ext x
    simp [mem_simplexSet_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (hcoord i)).inter
    (isClosed_eq hsum_cont continuous_const)

/-- For every `n : ℕ` and `a : ℝ`, `simplexSet n a` is convex. -/
theorem convex_simplexSet (n : ℕ) (a : ℝ) : Convex ℝ (simplexSet n a) := by
  intro x hx y hy u v hu hv huv
  rw [mem_simplexSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · change 0 ≤ u * x i + v * y i
    have hxi := hx.1 i
    have hyi := hy.1 i
    positivity
  · calc ∑ i : Fin n, (u • x + v • y) i
        = ∑ i : Fin n, (u * x i + v * y i) := rfl
      _ = u * (∑ i : Fin n, x i) + v * (∑ i : Fin n, y i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = u * a + v * a := by rw [hx.2, hy.2]
      _ = (u + v) * a := by ring
      _ = a := by rw [huv, one_mul]

/-- Existence and uniqueness of the water-filling threshold `α : ℝ` satisfying
`∑ i : Fin n, max (x i - α) 0 = a` for `0 < n` and `0 < a`. -/
theorem existsUnique_simplexThreshold {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃! α : ℝ, ∑ i : Fin n, max (x i - α) 0 = a := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let g : ℝ → ℝ := fun α ↦ ∑ i : Fin n, max (x i - α) 0
  have hg_cont : Continuous g := by
    dsimp [g]
    refine Finset.induction_on Finset.univ ?_ ?_
    · simpa using continuous_const
    · intro i s _ ih
      simp only [Finset.sum_insert ‹i ∉ s›]
      exact ((continuous_const.sub continuous_id).max continuous_const).add ih
  let i₀ : Fin n := ⟨0, hn⟩
  let α_low : ℝ := x i₀ - a
  let α_high : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
  have hlow_le_high : α_low ≤ α_high := by
    have hle : x i₀ ≤ α_high := Finset.le_sup' (fun i ↦ x i) (Finset.mem_univ i₀)
    dsimp [α_low]
    linarith
  have ha_le_glow : a ≤ g α_low := by
    have hterm : max (x i₀ - α_low) 0 = a := by
      have hsub : x i₀ - α_low = a := by dsimp [α_low]; ring
      rw [hsub, max_eq_left ha.le]
    calc a = max (x i₀ - α_low) 0 := hterm.symm
      _ ≤ ∑ i : Fin n, max (x i - α_low) 0 :=
          Finset.single_le_sum (f := fun i : Fin n ↦ max (x i - α_low) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀)
  have hghigh_eq : g α_high = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hle : x i ≤ α_high := Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)
    exact max_eq_right (sub_nonpos.mpr hle)
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc' hlow_le_high hg_cont.continuousOn
    ⟨by linarith [hghigh_eq], ha_le_glow⟩
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  suffices hstrict : ∀ u v : ℝ, u < v → g u = a → g v = a → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstrict β α hlt hβ hα
    · exact hstrict α β hgt hα hβ
  intro u v huv hu hv
  have hex_pos : ∃ j : Fin n, 0 < max (x j - u) 0 := by
    by_contra! hall
    have hzero : g u = 0 := Finset.sum_eq_zero fun j _ ↦
      le_antisymm (hall j) (le_max_right _ _)
    linarith
  obtain ⟨j, hj⟩ := hex_pos
  have hj_sub : 0 < x j - u := by
    rcases lt_or_ge (x j - u) 0 with hneg | hnonneg
    · rw [max_eq_right hneg.le] at hj; exact (lt_irrefl 0 hj).elim
    · rwa [max_eq_left hnonneg] at hj
  have hlt_sum : g v < g u := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · exact max_le_max_right 0 (by linarith)
    · rw [max_eq_left hj_sub.le]
      exact max_lt (by linarith) hj_sub
  linarith

/-- Unique water-filling threshold `α(x) : ℝ` satisfying
`∑ i : Fin n, max (x i - α(x)) 0 = a`. -/
noncomputable def simplexThreshold (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (existsUnique_simplexThreshold hn ha x).choose

/-- Defining sum equation for `simplexThreshold`. -/
theorem simplexThreshold_spec {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, max (x i - simplexThreshold n hn a ha x) 0 = a :=
  (existsUnique_simplexThreshold hn ha x).choose_spec.1

/-- Uniqueness characterization of `simplexThreshold`. -/
theorem simplexThreshold_unique {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : ∑ i : Fin n, max (x i - α) 0 = a) :
    α = simplexThreshold n hn a ha x :=
  (existsUnique_simplexThreshold hn ha x).choose_spec.2 α hα

/-- Simplex projection formula: for `0 < n`, `0 < a`, and `x : EuclideanSpace ℝ (Fin n)`, the
orthogonal projection of `x` onto `Δ_a^n` has coordinates `max (x i - α(x)) 0`, where
`α(x) = simplexThreshold n hn a ha x`. -/
theorem projSet_simplexSet_eq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    projSet (simplexSet n a) (nonempty_simplexSet hn ha.le) (isClosed_simplexSet n a)
        (convex_simplexSet n a) x =
      WithLp.toLp 2 (fun i ↦ max (x i - simplexThreshold n hn a ha x) 0) := by
  symm
  set α := simplexThreshold n hn a ha x
  set p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max (x i - α) 0)
  refine (eq_projSet_iff (nonempty_simplexSet hn ha.le) (isClosed_simplexSet n a)
    (convex_simplexSet n a)).mpr ⟨?_, fun y hy ↦ ?_⟩
  · exact ⟨fun _ ↦ le_max_right _ _, simplexThreshold_spec hn ha x⟩
  · rw [mem_simplexSet_iff] at hy
    rw [PiLp.inner_apply]
    have hcoord : ∀ i : Fin n, inner ℝ ((p - x) i) ((p - y) i) ≤ (-α) * (p i - y i) := fun i ↦ by
      rw [RCLike.inner_apply, conj_trivial]
      rcases le_total 0 (x i - α) with hnonneg | hnonpos
      · have hpi : p i = x i - α := max_eq_left hnonneg
        change (p i - y i) * (p i - x i) ≤ (-α) * (p i - y i)
        rw [hpi]
        have hdiff : x i - α - x i = -α := by ring
        rw [hdiff, mul_comm]
      · have hpi : p i = 0 := max_eq_right hnonpos
        change (p i - y i) * (p i - x i) ≤ (-α) * (p i - y i)
        rw [hpi, zero_sub, zero_sub]
        have hyi : 0 ≤ y i := hy.1 i
        have hxi : -x i ≥ -α := by linarith
        nlinarith
    have hsum : ∑ i : Fin n, inner ℝ ((p - x) i) ((p - y) i) ≤
        ∑ i : Fin n, (-α) * (p i - y i) :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    have hrhs : ∑ i : Fin n, (-α) * (p i - y i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, simplexThreshold_spec hn ha x, hy.2,
        sub_self, mul_zero]
    linarith

end SimplexProjection

section ExampleSystem

private lemma projSet_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K₁ K₂ : Set H} (hK : K₁ = K₂)
    (h1ne : K₁.Nonempty) (h1cl : IsClosed K₁) (h1conv : Convex ℝ K₁)
    (h2ne : K₂.Nonempty) (h2cl : IsClosed K₂) (h2conv : Convex ℝ K₂) (x : H) :
    projSet K₁ h1ne h1cl h1conv x = projSet K₂ h2ne h2cl h2conv x := by
  refine (eq_projSet_iff h2ne h2cl h2conv).mpr ⟨?_, fun y hy ↦ ?_⟩
  · rw [← hK]; exact projSet_mem K₁ h1ne h1cl h1conv x
  · rw [← hK] at hy; exact inner_projSet_le_zero h1ne h1cl h1conv x hy

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma cos_sub_sq_add_sin_sub_sq_le (s t : ℝ) :
    (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 ≤ (s - t) ^ 2 := by
  have hcos : Real.cos s - Real.cos t =
      -2 * Real.sin ((s + t) / 2) * Real.sin ((s - t) / 2) := Real.cos_sub_cos s t
  have hsin : Real.sin s - Real.sin t =
      2 * Real.sin ((s - t) / 2) * Real.cos ((s + t) / 2) := Real.sin_sub_sin s t
  rw [hcos, hsin]
  have hid : (-2 * Real.sin ((s + t) / 2) * Real.sin ((s - t) / 2)) ^ 2 +
      (2 * Real.sin ((s - t) / 2) * Real.cos ((s + t) / 2)) ^ 2 =
      4 * (Real.sin ((s + t) / 2) ^ 2 + Real.cos ((s + t) / 2) ^ 2) *
        Real.sin ((s - t) / 2) ^ 2 := by ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one]
  have habs : |Real.sin ((s - t) / 2)| ≤ |(s - t) / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin ((s - t) / 2) ^ 2 ≤ ((s - t) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin ((s - t) / 2)), ← sq_abs ((s - t) / 2)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr habs
  linarith [show 4 * ((s - t) / 2) ^ 2 = (s - t) ^ 2 by ring]

/-- Nonnegative orthant `Q = {x ∈ ℝ^2 | 0 ≤ x 0 ∧ 0 ≤ x 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def nonnegOrthant2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Definitional unfolding of `nonnegOrthant2D`. -/
theorem nonnegOrthant2D_def :
    nonnegOrthant2D = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := rfl

/-- Membership characterization of `nonnegOrthant2D`. -/
@[simp, grind =]
theorem mem_nonnegOrthant2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegOrthant2D ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

/-- `nonnegOrthant2D` is nonempty (`0 ∈ nonnegOrthant2D`). -/
theorem nonempty_nonnegOrthant2D : nonnegOrthant2D.Nonempty :=
  ⟨0, by simp [nonnegOrthant2D]⟩

/-- `nonnegOrthant2D` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_nonnegOrthant2D : IsClosed nonnegOrthant2D := by
  have hcoord : ∀ i : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  have heq : nonnegOrthant2D =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} := by
    ext x; simp [mem_nonnegOrthant2D_iff]
  rw [heq]
  exact (isClosed_le continuous_const (hcoord 0)).inter (isClosed_le continuous_const (hcoord 1))

/-- `nonnegOrthant2D` is convex (Assumption (A1)). -/
theorem convex_nonnegOrthant2D : Convex ℝ nonnegOrthant2D := by
  intro x hx y hy u v hu hv _
  rw [mem_nonnegOrthant2D_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · change 0 ≤ u * x 0 + v * y 0
    have hx0 := hx.1; have hy0 := hy.1; positivity
  · change 0 ≤ u * x 1 + v * y 1
    have hx1 := hx.2; have hy1 := hy.2; positivity

/-- Contraction mapping `f(x) = (1 / 2) * (5 + cos (x 0 + x 1), 6 - sin (x 0 + x 1))` on `ℝ^2`. -/
@[expose] noncomputable def exampleContraction (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(1 / 2 : ℝ) * (5 + Real.cos (x 0 + x 1)), (1 / 2 : ℝ) * (6 - Real.sin (x 0 + x 1))]

/-- `exampleContraction` maps `nonnegOrthant2D` into itself. -/
theorem exampleContraction_mem_nonnegOrthant2D :
    ∀ x ∈ nonnegOrthant2D, exampleContraction x ∈ nonnegOrthant2D := by
  intro x _
  rw [mem_nonnegOrthant2D_iff]
  have hcos := Real.neg_one_le_cos (x 0 + x 1)
  have hsin := Real.sin_le_one (x 0 + x 1)
  refine ⟨?_, ?_⟩
  · change 0 ≤ (1 / 2 : ℝ) * (5 + Real.cos (x 0 + x 1))
    linarith
  · change 0 ≤ (1 / 2 : ℝ) * (6 - Real.sin (x 0 + x 1))
    linarith

/-- `exampleContraction` is a contraction on `nonnegOrthant2D` with coefficient `√2 / 2`
(Assumption (A4)). -/
theorem isContractionOn_exampleContraction :
    IsContractionOn nonnegOrthant2D (Real.sqrt 2 / 2) exampleContraction := by
  refine ⟨by positivity, ?_, fun x _ y _ ↦ ?_⟩
  · have hsqrt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
    have h0 : (exampleContraction x - exampleContraction y) 0 =
        (1 / 2 : ℝ) * (Real.cos (x 0 + x 1) - Real.cos (y 0 + y 1)) := by
      change (1 / 2 : ℝ) * (5 + Real.cos (x 0 + x 1)) -
        (1 / 2 : ℝ) * (5 + Real.cos (y 0 + y 1)) = _
      ring
    have h1 : (exampleContraction x - exampleContraction y) 1 =
        (1 / 2 : ℝ) * (Real.sin (y 0 + y 1) - Real.sin (x 0 + x 1)) := by
      change (1 / 2 : ℝ) * (6 - Real.sin (x 0 + x 1)) -
        (1 / 2 : ℝ) * (6 - Real.sin (y 0 + y 1)) = _
      ring
    rw [h0, h1]
    have htrig := cos_sub_sq_add_sin_sub_sq_le (x 0 + x 1) (y 0 + y 1)
    have hcs : ((x 0 + x 1) - (y 0 + y 1)) ^ 2 ≤
        2 * ((x - y) 0 ^ 2 + (x - y) 1 ^ 2) := by
      have hd0 : (x - y) 0 = x 0 - y 0 := rfl
      have hd1 : (x - y) 1 = x 1 - y 1 := rfl
      rw [hd0, hd1]
      nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq2]
    nlinarith [sq_nonneg (Real.sin (x 0 + x 1) - Real.sin (y 0 + y 1))]

/-- Smooth convex objective `φ(x) = (1 / 2) * ((x 0 + x 1 - 3)^2 + (2 * (x 0 + x 1) - 5)^2)`
on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def exampleObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0 + x 1 - 3) ^ 2 + (2 * (x 0 + x 1) - 5) ^ 2)

/-- Gradient `∇φ(x) = (5 x 0 + 5 x 1 - 13, 5 x 0 + 5 x 1 - 13)` of `exampleObjective`. -/
@[expose] def exampleGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 * x 0 + 5 * x 1 - 13, 5 * x 0 + 5 * x 1 - 13]

/-- `exampleObjective` has gradient `exampleGrad x` at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_exampleObjective :
    ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt exampleObjective (exampleGrad x) x := by
  intro x
  rw [hasGradientAt_iff_tendsto]
  refine squeeze_zero (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ 5 * ‖y - x‖)
    (fun y ↦ ?_) (fun y ↦ ?_) ?_
  · have hinner : ⟪exampleGrad x, y - x⟫_ℝ =
        (5 * x 0 + 5 * x 1 - 13) * ((y 0 - x 0) + (y 1 - x 1)) := by
      rw [inner_fin2]
      change (5 * x 0 + 5 * x 1 - 13) * (y 0 - x 0) +
        (5 * x 0 + 5 * x 1 - 13) * (y 1 - x 1) = _
      ring
    have hrem : exampleObjective y - exampleObjective x - ⟪exampleGrad x, y - x⟫_ℝ =
        (5 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2 := by
      rw [hinner]
      dsimp [exampleObjective]
      ring
    rw [hrem]
    positivity
  · have hinner : ⟪exampleGrad x, y - x⟫_ℝ =
        (5 * x 0 + 5 * x 1 - 13) * ((y 0 - x 0) + (y 1 - x 1)) := by
      rw [inner_fin2]
      change (5 * x 0 + 5 * x 1 - 13) * (y 0 - x 0) +
        (5 * x 0 + 5 * x 1 - 13) * (y 1 - x 1) = _
      ring
    have hrem : exampleObjective y - exampleObjective x - ⟪exampleGrad x, y - x⟫_ℝ =
        (5 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2 := by
      rw [hinner]
      dsimp [exampleObjective]
      ring
    rw [hrem]
    have hbound : (5 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2 ≤ 5 * ‖y - x‖ ^ 2 := by
      rw [norm_sq_fin2]
      have hd0 : (y - x) 0 = y 0 - x 0 := rfl
      have hd1 : (y - x) 1 = y 1 - x 1 := rfl
      rw [hd0, hd1]
      nlinarith [sq_nonneg ((y 0 - x 0) - (y 1 - x 1))]
    by_cases hyx : y = x
    · simp [hyx]
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖y - x‖⁻¹ * ((5 / 2 : ℝ) * ((y 0 - x 0) + (y 1 - x 1)) ^ 2)
          ≤ ‖y - x‖⁻¹ * (5 * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hnorm_pos.le)
        _ = 5 * ‖y - x‖ := by
            rw [sq]
            field_simp [hnorm_pos.ne']
  · have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ 5 * ‖y - x‖ :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa using hcont.tendsto x

/-- `exampleObjective` is convex on `Set.univ`. -/
theorem convexOn_exampleObjective : ConvexOn ℝ Set.univ exampleObjective := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have ha' : a = 1 - b := by linarith
  have hdiff : a * exampleObjective x + b * exampleObjective y -
      exampleObjective (a • x + b • y) =
      (5 / 2 : ℝ) * a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by
    dsimp [exampleObjective]
    rw [ha']
    ring
  have hnonneg : 0 ≤ (5 / 2 : ℝ) * a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

/-- `exampleGrad` is globally `10`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_exampleGrad :
    ∀ x y : EuclideanSpace ℝ (Fin 2), ‖exampleGrad x - exampleGrad y‖ ≤ 10 * ‖x - y‖ := by
  intro x y
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
  have h0 : (exampleGrad x - exampleGrad y) 0 = 5 * ((x 0 - y 0) + (x 1 - y 1)) := by
    change (5 * x 0 + 5 * x 1 - 13) - (5 * y 0 + 5 * y 1 - 13) = _
    ring
  have h1 : (exampleGrad x - exampleGrad y) 1 = 5 * ((x 0 - y 0) + (x 1 - y 1)) := by
    change (5 * x 0 + 5 * x 1 - 13) - (5 * y 0 + 5 * y 1 - 13) = _
    ring
  have hd0 : (x - y) 0 = x 0 - y 0 := rfl
  have hd1 : (x - y) 1 = x 1 - y 1 := rfl
  rw [h0, h1, hd0, hd1]
  nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]

/-- `exampleGrad` is `(1 / 10)`-cocoercive on `nonnegOrthant2D`
(Assumption (A3) with `ν = 1 / 10`). -/
theorem isCocoerciveOn_exampleGrad :
    MonotoneOperator.IsCocoerciveOn nonnegOrthant2D (1 / 10) exampleGrad := by
  intro u v _ _
  rw [norm_sq_fin2, inner_fin2]
  have h0 : (exampleGrad u - exampleGrad v) 0 = 5 * ((u 0 - v 0) + (u 1 - v 1)) := by
    change (5 * u 0 + 5 * u 1 - 13) - (5 * v 0 + 5 * v 1 - 13) = _
    ring
  have h1 : (exampleGrad u - exampleGrad v) 1 = 5 * ((u 0 - v 0) + (u 1 - v 1)) := by
    change (5 * u 0 + 5 * u 1 - 13) - (5 * v 0 + 5 * v 1 - 13) = _
    ring
  have hd0 : (u - v) 0 = u 0 - v 0 := rfl
  have hd1 : (u - v) 1 = u 1 - v 1 := rfl
  rw [h0, h1, hd0, hd1]
  linarith [show (1 / 10 : ℝ) * ((5 * ((u 0 - v 0) + (u 1 - v 1))) ^ 2 +
      (5 * ((u 0 - v 0) + (u 1 - v 1))) ^ 2) =
      5 * ((u 0 - v 0) + (u 1 - v 1)) * (u 0 - v 0) +
        5 * ((u 0 - v 0) + (u 1 - v 1)) * (u 1 - v 1) by ring]

/-- The variational inequality solution set `S_{VI(∇φ, Q)}` equals the simplex
`Δ_{13/5}^2`. -/
theorem viSolSet_exampleGrad_eq_simplex :
    viSolSet nonnegOrthant2D exampleGrad = simplexSet 2 (13 / 5) := by
  ext q
  rw [mem_viSolSet_iff, mem_simplexSet_iff, mem_nonnegOrthant2D_iff]
  constructor
  · intro ⟨⟨hq0, hq1⟩, hvi⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hq0
      · exact hq1
    · rw [Fin.sum_univ_two]
      have h0 := hvi 0 ⟨le_rfl, le_rfl⟩
      rw [inner_fin2] at h0
      have h0_eval : exampleGrad q 0 * (0 - q) 0 + exampleGrad q 1 * (0 - q) 1 =
          -(5 * (q 0 + q 1) - 13) * (q 0 + q 1) := by
        change (5 * q 0 + 5 * q 1 - 13) * (0 - q 0) +
          (5 * q 0 + 5 * q 1 - 13) * (0 - q 1) = _
        ring
      rw [h0_eval] at h0
      have hle : q 0 + q 1 ≤ 13 / 5 := by
        by_contra! hgt
        have hpos1 : 0 < 5 * (q 0 + q 1) - 13 := by linarith
        have hpos2 : 0 < q 0 + q 1 := by linarith
        nlinarith
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
      have hw : w ∈ nonnegOrthant2D := by
        rw [mem_nonnegOrthant2D_iff]
        refine ⟨?_, ?_⟩ <;> norm_num [w]
      have h2 := hvi w hw
      rw [inner_fin2] at h2
      have h2_eval : exampleGrad q 0 * (w - q) 0 + exampleGrad q 1 * (w - q) 1 =
          (5 * (q 0 + q 1) - 13) * (4 - (q 0 + q 1)) := by
        change (5 * q 0 + 5 * q 1 - 13) * (2 - q 0) +
          (5 * q 0 + 5 * q 1 - 13) * (2 - q 1) = _
        ring
      rw [h2_eval] at h2
      have hge : 13 / 5 ≤ q 0 + q 1 := by
        by_contra! hlt
        have hneg : 5 * (q 0 + q 1) - 13 < 0 := by linarith
        have hpos : 0 < 4 - (q 0 + q 1) := by linarith
        nlinarith
      linarith
  · intro ⟨hq_nonneg, hq_sum⟩
    rw [Fin.sum_univ_two] at hq_sum
    refine ⟨⟨hq_nonneg 0, hq_nonneg 1⟩, fun x _ ↦ ?_⟩
    rw [inner_fin2]
    have heval : exampleGrad q 0 * (x - q) 0 + exampleGrad q 1 * (x - q) 1 =
        (5 * (q 0 + q 1) - 13) * ((x 0 - q 0) + (x 1 - q 1)) := by
      change (5 * q 0 + 5 * q 1 - 13) * (x 0 - q 0) +
        (5 * q 0 + 5 * q 1 - 13) * (x 1 - q 1) = _
      ring
    rw [heval, hq_sum]
    norm_num

/-- The constrained minimizer set `arg min_Q φ` of `exampleObjective` on `nonnegOrthant2D`
equals the simplex `Δ_{13/5}^2`. -/
theorem argMinOn_exampleObjective_eq_simplex :
    {q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q} = simplexSet 2 (13 / 5) := by
  rw [← viSolSet_grad_eq_argMinOn convex_nonnegOrthant2D
    (convexOn_exampleObjective.subset (Set.subset_univ _) convex_nonnegOrthant2D)
    (fun x _ ↦ hasGradientAt_exampleObjective x)]
  exact viSolSet_exampleGrad_eq_simplex

/-- With `S = id` on `nonnegOrthant2D`, the common solution set `Ω = Fix_Q(id) ∩ S_{VI(∇φ, Q)}`
equals `simplexSet 2 (13 / 5)`. -/
theorem commonSolSet_example_eq_simplex :
    commonSolSet nonnegOrthant2D id exampleGrad = simplexSet 2 (13 / 5) := by
  ext q
  rw [mem_commonSolSet_iff]
  have hmem : q ∈ viSolSet nonnegOrthant2D exampleGrad ↔ q ∈ simplexSet 2 (13 / 5) := by
    rw [viSolSet_exampleGrad_eq_simplex]
  rw [mem_viSolSet_iff] at hmem
  constructor
  · intro ⟨hqQ, _, hvi⟩
    exact hmem.mp ⟨hqQ, hvi⟩
  · intro hqS
    obtain ⟨hqQ, hvi⟩ := hmem.mpr hqS
    exact ⟨hqQ, rfl, hvi⟩

/-- **Joint non-vacuity (Assumption (A5))**: the common solution set `Ω = Δ_{13/5}^2` of the
concrete 2D system is nonempty. -/
theorem nonempty_commonSolSet_example :
    (commonSolSet nonnegOrthant2D id exampleGrad).Nonempty := by
  rw [commonSolSet_example_eq_simplex]
  exact nonempty_simplexSet (by decide) (by norm_num)

/-- The unique solution `q* ∈ Ω = Δ_{13/5}^2` of the variational problem `(VP)` for the
concrete 2D system. -/
noncomputable def exampleVariationalSol : EuclideanSpace ℝ (Fin 2) :=
  variationalSol nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D convex_nonnegOrthant2D
    (fun _ _ _ _ ↦ le_rfl) (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
    isContractionOn_exampleContraction nonempty_commonSolSet_example

/-- `exampleVariationalSol` lies in the simplex `Δ_{13/5}^2`. -/
theorem exampleVariationalSol_mem_simplex :
    exampleVariationalSol ∈ simplexSet 2 (13 / 5) := by
  rw [← commonSolSet_example_eq_simplex]
  exact variationalSol_mem nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D convex_nonnegOrthant2D
    (fun _ _ _ _ ↦ le_rfl) (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
    isContractionOn_exampleContraction nonempty_commonSolSet_example

/-- Fixed-point characterization `q* = P_{Δ_{13/5}^2}(f q*)` of `exampleVariationalSol`. -/
theorem exampleVariationalSol_eq_projSet :
    exampleVariationalSol =
      projSet (simplexSet 2 (13 / 5)) (nonempty_simplexSet (by decide) (by norm_num))
        (isClosed_simplexSet 2 (13 / 5)) (convex_simplexSet 2 (13 / 5))
        (exampleContraction exampleVariationalSol) := by
  have hvp := variationalSol_eq_projSet nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D (fun _ _ _ _ ↦ le_rfl) (by norm_num : (0 : ℝ) < 1 / 10)
    isCocoerciveOn_exampleGrad isContractionOn_exampleContraction nonempty_commonSolSet_example
  exact hvp.trans (projSet_congr commonSolSet_example_eq_simplex nonempty_commonSolSet_example _ _
    (nonempty_simplexSet (by decide) (by norm_num)) (isClosed_simplexSet 2 (13 / 5))
    (convex_simplexSet 2 (13 / 5)) (exampleContraction exampleVariationalSol))

/-- Exact closed-form evaluation of `exampleVariationalSol` (numerically
`q* ≈ (0.9647, 1.6353)`). -/
theorem exampleVariationalSol_eq :
    exampleVariationalSol =
      WithLp.toLp 2
        ![21 / 20 + (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4,
          31 / 20 - (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4] := by
  symm
  set q : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2
      ![21 / 20 + (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4,
        31 / 20 - (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4]
  have hq0 : q 0 = 21 / 20 + (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4 := rfl
  have hq1 : q 1 = 31 / 20 - (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4 := rfl
  have hq_sum : q 0 + q 1 = 13 / 5 := by rw [hq0, hq1]; ring
  have hq_mem : q ∈ commonSolSet nonnegOrthant2D id exampleGrad := by
    rw [commonSolSet_example_eq_simplex, mem_simplexSet_iff]
    have hcos_lo := Real.neg_one_le_cos (13 / 5)
    have hcos_hi := Real.cos_le_one (13 / 5)
    have hsin_lo := Real.neg_one_le_sin (13 / 5)
    have hsin_hi := Real.sin_le_one (13 / 5)
    refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_two, hq_sum]⟩
    fin_cases i
    · change 0 ≤ 21 / 20 + (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4
      linarith
    · change 0 ≤ 31 / 20 - (Real.cos (13 / 5) + Real.sin (13 / 5)) / 4
      linarith
  refine variationalSol_unique (S := id) nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D (fun _ _ _ _ ↦ le_rfl) (by norm_num : (0 : ℝ) < 1 / 10)
    isCocoerciveOn_exampleGrad isContractionOn_exampleContraction nonempty_commonSolSet_example
    hq_mem fun x hx ↦ ?_
  rw [commonSolSet_example_eq_simplex, mem_simplexSet_iff, Fin.sum_univ_two] at hx
  have hfx0 : (exampleContraction q - q) 0 =
      29 / 20 + (Real.cos (13 / 5) - Real.sin (13 / 5)) / 4 := by
    change (1 / 2 : ℝ) * (5 + Real.cos (q 0 + q 1)) - q 0 = _
    rw [hq_sum, hq0]
    ring
  have hfx1 : (exampleContraction q - q) 1 =
      29 / 20 + (Real.cos (13 / 5) - Real.sin (13 / 5)) / 4 := by
    change (1 / 2 : ℝ) * (6 - Real.sin (q 0 + q 1)) - q 1 = _
    rw [hq_sum, hq1]
    ring
  rw [inner_fin2, hfx0, hfx1]
  have hd0 : (x - q) 0 = x 0 - q 0 := rfl
  have hd1 : (x - q) 1 = x 1 - q 1 := rfl
  rw [hd0, hd1]
  have hzero :
      (29 / 20 + (Real.cos (13 / 5) - Real.sin (13 / 5)) / 4) * (x 0 - q 0) +
        (29 / 20 + (Real.cos (13 / 5) - Real.sin (13 / 5)) / 4) * (x 1 - q 1) =
      (29 / 20 + (Real.cos (13 / 5) - Real.sin (13 / 5)) / 4) *
        ((x 0 + x 1) - (q 0 + q 1)) := by ring
  rw [hzero, hx.2, hq_sum, sub_self, mul_zero]

private lemma rpow_step_mem {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    ((n : ℝ) + 1) ^ (-θ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos (by positivity) (-θ),
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [hθ.1])⟩

private lemma tendsto_rpow_step {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-θ)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hθ.1).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma not_summable_rpow_step {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-θ)) := by
  intro hsum
  have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((n : ℝ) + 1) ^ (-θ) := fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (-1 : ℝ) ≤ -θ := by linarith [hθ.2]
    have hpow := Real.rpow_le_rpow_of_exponent_le h1 h2
    rw [Real.rpow_neg_one] at hpow
    simpa [Nat.cast_add, Nat.cast_one] using hpow
  have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

private lemma summable_abs_sub_rpow_step {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ |(((n + 1 : ℕ) : ℝ) + 1) ^ (-θ) - ((n : ℝ) + 1) ^ (-θ)|) := by
  let α : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-θ)
  have hanti : ∀ n : ℕ, α (n + 1) ≤ α n := fun n ↦ by
    dsimp [α]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by push_cast; linarith) (by linarith [hθ.1])
  have habs : ∀ n : ℕ, |α (n + 1) - α n| = α n - α (n + 1) := fun n ↦ by
    rw [abs_of_nonpos (sub_nonpos.mpr (hanti n)), neg_sub]
  refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := 1) fun m ↦ ?_
  have hsum : ∑ k ∈ Finset.range m, |α (k + 1) - α k| = α 0 - α m := by
    simp_rw [habs]
    exact Finset.sum_range_sub' α m
  have h0 : α 0 = 1 := by simp [α]
  have hm : 0 < α m := (rpow_step_mem hθ m).1
  linarith

private lemma summable_norm_of_le_sqrt_two_div_sq {e : ℕ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ n, ‖e n‖ ≤ Real.sqrt 2 / ((n : ℝ) + 1) ^ 2) :
    Summable (fun n : ℕ ↦ ‖e n‖) := by
  have hbase : Summable (fun n : ℕ ↦ Real.sqrt 2 / ((n : ℝ) + 1) ^ 2) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr h2
    have heq : (fun n : ℕ ↦ Real.sqrt 2 / ((n : ℝ) + 1) ^ 2) =
        fun n : ℕ ↦ Real.sqrt 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      ext n
      rw [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact hshift.mul_left (Real.sqrt 2)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he hbase

/-- Strong convergence of the perturbed viscosity algorithm on the concrete 2D problem for all
exponents `θ ∈ (0, 1]` (`α n = (n + 1) ^ (-θ)`), constant step size `λ n = 1 / 10`, arbitrary
bounded perturbations `‖e n‖ ≤ √2 / (n + 1) ^ 2` (covering `e_k = X_k / k ^ 2` for any
`X_k ∈ [-1, 1] × [-1, 1]`), and initial iterate `z₀ = (2, 3)`. -/
theorem tendsto_example_perturbedViscositySeq_rpow {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    {e : ℕ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ n, ‖e n‖ ≤ Real.sqrt 2 / ((n : ℝ) + 1) ^ 2) :
    Tendsto
      (perturbedViscositySeq nonnegOrthant2D nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
        convex_nonnegOrthant2D id exampleGrad exampleContraction
        (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-θ)) (fun _ : ℕ ↦ (1 / 10 : ℝ)) e
        (WithLp.toLp 2 ![2, 3]))
      atTop (nhds exampleVariationalSol) := by
  have hz₀ : (WithLp.toLp 2 ![2, 3] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthant2D := by
    rw [mem_nonnegOrthant2D_iff]
    refine ⟨?_, ?_⟩ <;> norm_num
  exact tendsto_perturbedViscositySeq nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D (fun _ hx ↦ hx) (fun _ _ _ _ ↦ le_rfl)
    (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
    exampleContraction_mem_nonnegOrthant2D isContractionOn_exampleContraction
    nonempty_commonSolSet_example (rpow_step_mem hθ) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (tendsto_rpow_step hθ) (not_summable_rpow_step hθ)
    (by simp [Filter.liminf_const]) (by simp [Filter.limsup_const])
    (Or.inr (summable_abs_sub_rpow_step hθ)) (Or.inr (by simp [summable_zero]))
    (Or.inr (summable_norm_of_le_sqrt_two_div_sq he)) hz₀

/-- Joint non-vacuity instantiation of constrained convex minimization convergence on the
concrete 2D problem with `α n = 1 / (n + 1)`, constant step size `λ n = 1 / 10`, vanishing
perturbation `e n = 0`, and initial iterate `z₀ = (2, 3)`. -/
theorem tendsto_example_perturbedViscositySeq :
    Tendsto
      (perturbedViscositySeq nonnegOrthant2D nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
        convex_nonnegOrthant2D id exampleGrad exampleContraction
        (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ : ℕ ↦ (1 / 10 : ℝ))
        (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (WithLp.toLp 2 ![2, 3]))
      atTop (nhds exampleVariationalSol) := by
  have hα_eq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
    ext n
    rw [Real.rpow_neg_one, one_div]
  rw [hα_eq]
  exact tendsto_example_perturbedViscositySeq_rpow ⟨zero_lt_one, le_rfl⟩
    (fun _ ↦ by simp only [norm_zero]; positivity)

/-- Direct instantiation of constrained convex minimization convergence
(`tendsto_perturbedViscositySeq_convexMin`) on the concrete 2D objective `exampleObjective` with
`L = 10`, `α n = (n + 1) ^ (-θ)` (`θ ∈ (0, 1]`), `λ n = 1 / 10`, bounded perturbation
`‖e n‖ ≤ √2 / (n + 1) ^ 2`, and initial iterate `z₀ = (2, 3)`. -/
theorem tendsto_example_convexMin {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    {e : ℕ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ n, ‖e n‖ ≤ Real.sqrt 2 / ((n : ℝ) + 1) ^ 2) :
    ∃ qStar ∈ fixedPointsOn nonnegOrthant2D id ∩
        {q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q},
      (∀ x ∈ fixedPointsOn nonnegOrthant2D id ∩
          {q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q},
        ⟪exampleContraction qStar - qStar, x - qStar⟫_ℝ ≤ 0) ∧
      (∀ y ∈ fixedPointsOn nonnegOrthant2D id ∩
          {q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q},
        (∀ x ∈ fixedPointsOn nonnegOrthant2D id ∩
            {q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q},
          ⟪exampleContraction y - y, x - y⟫_ℝ ≤ 0) →
        y = qStar) ∧
      Tendsto
        (perturbedViscositySeq nonnegOrthant2D nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
          convex_nonnegOrthant2D id exampleGrad exampleContraction
          (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-θ)) (fun _ : ℕ ↦ (1 / 10 : ℝ)) e
          (WithLp.toLp 2 ![2, 3]))
        atTop (nhds qStar) := by
  have hΩ_min_ne :
      (fixedPointsOn nonnegOrthant2D id ∩
        {q ∈ nonnegOrthant2D | IsMinOn exampleObjective nonnegOrthant2D q}).Nonempty := by
    rw [argMinOn_exampleObjective_eq_simplex]
    refine ⟨WithLp.toLp 2 ![13 / 10, 13 / 10], ?_, ?_⟩
    · rw [mem_fixedPointsOn_iff, mem_nonnegOrthant2D_iff]
      refine ⟨⟨?_, ?_⟩, rfl⟩ <;> norm_num
    · rw [mem_simplexSet_iff, Fin.sum_univ_two]
      refine ⟨fun i ↦ ?_, by norm_num⟩
      fin_cases i <;> norm_num
  have hz₀ : (WithLp.toLp 2 ![2, 3] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthant2D := by
    rw [mem_nonnegOrthant2D_iff]
    refine ⟨?_, ?_⟩ <;> norm_num
  exact tendsto_perturbedViscositySeq_convexMin nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D (fun _ hx ↦ hx) (fun _ _ _ _ ↦ le_rfl)
    (convexOn_exampleObjective.subset (Set.subset_univ _) convex_nonnegOrthant2D)
    (fun x _ ↦ hasGradientAt_exampleObjective x) (by norm_num : (0 : ℝ) < 10)
    (fun x _ y _ ↦ lipschitzWith_exampleGrad x y)
    exampleContraction_mem_nonnegOrthant2D isContractionOn_exampleContraction hΩ_min_ne
    (rpow_step_mem hθ) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (tendsto_rpow_step hθ)
    (not_summable_rpow_step hθ) (by simp [Filter.liminf_const])
    (by simp only [Filter.limsup_const]; norm_num)
    (Or.inr (summable_abs_sub_rpow_step hθ)) (Or.inr (by simp [summable_zero]))
    (Or.inr (summable_norm_of_le_sqrt_two_div_sq he)) hz₀

end ExampleSystem

section SwapWitnesses

/-- Coordinate swap involution `(x 0, x 1) ↦ (x 1, x 0)` on `EuclideanSpace ℝ (Fin 2)`, serving as
a nontrivial nonexpansive self-map (`S ≠ id`) on `nonnegOrthant2D`. -/
@[expose] def swapCoord2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0]

/-- Definitional unfolding of `swapCoord2D`. -/
theorem swapCoord2D_def :
    swapCoord2D = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1, x 0] := rfl

/-- Coordinate evaluation of `swapCoord2D` at index `0`. -/
@[simp]
theorem swapCoord2D_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : swapCoord2D x 0 = x 1 := rfl

/-- Coordinate evaluation of `swapCoord2D` at index `1`. -/
@[simp]
theorem swapCoord2D_apply_one (x : EuclideanSpace ℝ (Fin 2)) : swapCoord2D x 1 = x 0 := rfl

/-- `swapCoord2D` is not the identity map on `EuclideanSpace ℝ (Fin 2)`. -/
theorem swapCoord2D_ne_id : swapCoord2D ≠ id := by
  intro h
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
    f (WithLp.toLp 2 ![1, 0]) 0) h
  norm_num [swapCoord2D] at h0

/-- `swapCoord2D` maps `nonnegOrthant2D` into itself. -/
theorem swapCoord2D_mem_nonnegOrthant2D :
    ∀ x ∈ nonnegOrthant2D, swapCoord2D x ∈ nonnegOrthant2D := by
  intro x hx
  rw [mem_nonnegOrthant2D_iff] at hx ⊢
  exact ⟨hx.2, hx.1⟩

/-- `swapCoord2D` is nonexpansive (in fact isometric) on `nonnegOrthant2D`. -/
theorem isNonexpansiveOn_swapCoord2D : IsNonexpansiveOn nonnegOrthant2D swapCoord2D := by
  intro x _ y _
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_fin2, norm_sq_fin2]
  have h0 : (swapCoord2D x - swapCoord2D y) 0 = x 1 - y 1 := rfl
  have h1 : (swapCoord2D x - swapCoord2D y) 1 = x 0 - y 0 := rfl
  have hd0 : (x - y) 0 = x 0 - y 0 := rfl
  have hd1 : (x - y) 1 = x 1 - y 1 := rfl
  rw [h0, h1, hd0, hd1]
  linarith

/-- For `S = swapCoord2D` and `A = exampleGrad` on `nonnegOrthant2D`, the common solution set
`Fix_Q(S) ∩ S_{VI(A, Q)}` is the singleton `{(13 / 10, 13 / 10)}`. -/
theorem commonSolSet_swap_eq_singleton :
    commonSolSet nonnegOrthant2D swapCoord2D exampleGrad =
      {WithLp.toLp 2 ![13 / 10, 13 / 10]} := by
  ext q
  rw [mem_commonSolSet_iff, Set.mem_singleton_iff]
  have hmem : q ∈ viSolSet nonnegOrthant2D exampleGrad ↔ q ∈ simplexSet 2 (13 / 5) := by
    rw [viSolSet_exampleGrad_eq_simplex]
  rw [mem_viSolSet_iff] at hmem
  constructor
  · intro ⟨hqQ, hSq, hvi⟩
    have hS := hmem.mp ⟨hqQ, hvi⟩
    rw [mem_simplexSet_iff, Fin.sum_univ_two] at hS
    have h01 : q 1 = q 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hSq
      simpa using h0
    ext i
    fin_cases i
    · change q 0 = (13 / 10 : ℝ); linarith
    · change q 1 = (13 / 10 : ℝ); linarith
  · rintro rfl
    have hS : (WithLp.toLp 2 ![13 / 10, 13 / 10] : EuclideanSpace ℝ (Fin 2)) ∈
        simplexSet 2 (13 / 5) := by
      rw [mem_simplexSet_iff, Fin.sum_univ_two]
      refine ⟨fun i ↦ ?_, by norm_num⟩
      fin_cases i <;> norm_num
    obtain ⟨hqQ, hvi⟩ := hmem.mpr hS
    refine ⟨hqQ, ?_, hvi⟩
    ext i
    fin_cases i <;> rfl

/-- Nonemptiness of the common solution set for `S = swapCoord2D` and `A = exampleGrad`. -/
theorem nonempty_commonSolSet_swap :
    (commonSolSet nonnegOrthant2D swapCoord2D exampleGrad).Nonempty := by
  rw [commonSolSet_swap_eq_singleton]
  exact Set.singleton_nonempty _

private lemma variationalSol_swap_eq :
    variationalSol nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D convex_nonnegOrthant2D
        isNonexpansiveOn_swapCoord2D (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
        isContractionOn_exampleContraction nonempty_commonSolSet_swap =
      WithLp.toLp 2 ![13 / 10, 13 / 10] := by
  have hmem := variationalSol_mem nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D isNonexpansiveOn_swapCoord2D (by norm_num : (0 : ℝ) < 1 / 10)
    isCocoerciveOn_exampleGrad isContractionOn_exampleContraction nonempty_commonSolSet_swap
  rw [commonSolSet_swap_eq_singleton, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Unconditional joint-hypothesis witness for implicit viscosity convergence
(`tendsto_implicitViscosityCurve`) with nontrivial `S = swapCoord2D ≠ id`, nonzero cocoercive
`A = exampleGrad`, non-constant contraction `f = exampleContraction`, `a = 1 / 20`, `b = 3 / 20`,
and `λ t = 1 / 10`. -/
theorem tendsto_swap_implicitViscosityCurve :
    Tendsto
      (implicitViscosityCurve nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
        convex_nonnegOrthant2D swapCoord2D_mem_nonnegOrthant2D isNonexpansiveOn_swapCoord2D
        isCocoerciveOn_exampleGrad exampleContraction_mem_nonnegOrthant2D
        isContractionOn_exampleContraction (a := (1 / 20 : ℝ)) (b := (3 / 20 : ℝ))
        (by norm_num) (by norm_num) (lam := fun _ : ℝ ↦ (1 / 10 : ℝ))
        (fun _ _ ↦ ⟨by norm_num, by norm_num⟩))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (WithLp.toLp 2 ![13 / 10, 13 / 10])) := by
  rw [← variationalSol_swap_eq]
  exact tendsto_implicitViscosityCurve nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D swapCoord2D_mem_nonnegOrthant2D isNonexpansiveOn_swapCoord2D
    (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
    exampleContraction_mem_nonnegOrthant2D isContractionOn_exampleContraction
    nonempty_commonSolSet_swap (a := (1 / 20 : ℝ)) (b := (3 / 20 : ℝ))
    (by norm_num) (by norm_num) (lam := fun _ : ℝ ↦ (1 / 10 : ℝ))
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)

/-- Unconditional joint-hypothesis witness for explicit viscosity convergence
(`tendsto_explicitViscositySeq`) with nontrivial `S = swapCoord2D ≠ id`, nonzero cocoercive
`A = exampleGrad`, non-constant contraction `f = exampleContraction`, `α n = 1 / (n + 1)`,
`λ n = 1 / 10`, and `x₀ = (2, 3)`. -/
theorem tendsto_swap_explicitViscositySeq :
    Tendsto
      (explicitViscositySeq nonnegOrthant2D nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
        convex_nonnegOrthant2D swapCoord2D exampleGrad exampleContraction
        (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ : ℕ ↦ (1 / 10 : ℝ))
        (WithLp.toLp 2 ![2, 3]))
      atTop (nhds (WithLp.toLp 2 ![13 / 10, 13 / 10])) := by
  have hθ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hα_eq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
    ext n
    rw [Real.rpow_neg_one, one_div]
  have hx₀ : (WithLp.toLp 2 ![2, 3] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthant2D := by
    rw [mem_nonnegOrthant2D_iff]
    refine ⟨?_, ?_⟩ <;> norm_num
  rw [hα_eq, ← variationalSol_swap_eq]
  exact tendsto_explicitViscositySeq nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D swapCoord2D_mem_nonnegOrthant2D isNonexpansiveOn_swapCoord2D
    (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
    exampleContraction_mem_nonnegOrthant2D isContractionOn_exampleContraction
    nonempty_commonSolSet_swap (rpow_step_mem hθ) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (tendsto_rpow_step hθ) (not_summable_rpow_step hθ)
    (by simp [Filter.liminf_const]) (by simp [Filter.limsup_const])
    (Or.inr (summable_abs_sub_rpow_step hθ)) (Or.inr (by simp [summable_zero])) hx₀

/-- Unconditional joint-hypothesis witness for perturbed viscosity convergence
(`tendsto_perturbedViscositySeq`) with nontrivial `S = swapCoord2D ≠ id`, nonzero cocoercive
`A = exampleGrad`, non-constant contraction `f = exampleContraction`, `α n = 1 / (n + 1)`,
`λ n = 1 / 10`, nonzero perturbation `e n = (1 / (n + 1) ^ 2) • (1, -1)`, and `x₀ = (2, 3)`. -/
theorem tendsto_swap_perturbedViscositySeq :
    Tendsto
      (perturbedViscositySeq nonnegOrthant2D nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
        convex_nonnegOrthant2D swapCoord2D exampleGrad exampleContraction
        (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ : ℕ ↦ (1 / 10 : ℝ))
        (fun n : ℕ ↦
          (1 / ((n : ℝ) + 1) ^ 2) • (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![2, 3]))
      atTop (nhds (WithLp.toLp 2 ![13 / 10, 13 / 10])) := by
  have hθ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hα_eq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
    ext n
    rw [Real.rpow_neg_one, one_div]
  have hx₀ : (WithLp.toLp 2 ![2, 3] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthant2D := by
    rw [mem_nonnegOrthant2D_iff]
    refine ⟨?_, ?_⟩ <;> norm_num
  have hv_norm : ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    have hsq : ‖(WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [norm_sq_fin2]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have he_le : ∀ n : ℕ,
      ‖(1 / ((n : ℝ) + 1) ^ 2) • (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))‖ ≤
        Real.sqrt 2 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hv_norm, one_div,
      inv_mul_eq_div]
  rw [hα_eq, ← variationalSol_swap_eq]
  exact tendsto_perturbedViscositySeq nonempty_nonnegOrthant2D isClosed_nonnegOrthant2D
    convex_nonnegOrthant2D swapCoord2D_mem_nonnegOrthant2D isNonexpansiveOn_swapCoord2D
    (by norm_num : (0 : ℝ) < 1 / 10) isCocoerciveOn_exampleGrad
    exampleContraction_mem_nonnegOrthant2D isContractionOn_exampleContraction
    nonempty_commonSolSet_swap (rpow_step_mem hθ) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (tendsto_rpow_step hθ) (not_summable_rpow_step hθ)
    (by simp [Filter.liminf_const]) (by simp [Filter.limsup_const])
    (Or.inr (summable_abs_sub_rpow_step hθ)) (Or.inr (by simp [summable_zero]))
    (Or.inr (summable_norm_of_le_sqrt_two_div_sq he_le)) hx₀

end SwapWitnesses

end Papers.arxiv_2209_10202

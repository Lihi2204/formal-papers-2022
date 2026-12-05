module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Orthogonal Projections onto Convex Sets and Squared-Distance Calculus

This module formalizes distance-minimizing orthogonal projections onto convex subsets of real
inner product and Hilbert spaces, obtuse-angle projection inequalities, residual Lipschitz bounds,
outward normal ray invariance, and the Fréchet gradient of squared distance to a convex set for
Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.IsOrthogonalProjOn`,
  `Papers.arxiv_2203_00342.isOrthogonalProjOn_def`,
  `Papers.arxiv_2203_00342.isOrthogonalProjOn_iff`,
  `Papers.arxiv_2203_00342.isOrthogonalProjOn_iff_inner_le_zero`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.unique`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.closure`,
  `Papers.arxiv_2203_00342.isOrthogonalProjOn_iff_eq_hilbertProjection`,
  `Papers.arxiv_2203_00342.isOrthogonalProjOn_singleton_iff`,
  `Papers.arxiv_2203_00342.hilbertProjection_singleton`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.inner_sub_nonneg`,
  `Papers.arxiv_2203_00342.inner_hilbertProjection_sub_nonneg`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.norm_proj_sub_proj_le`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.norm_sub_sub_le_norm`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.norm_sub_sub_le_two_mul_norm`,
  `Papers.arxiv_2203_00342.norm_sub_hilbertProjection_sub_le_norm`,
  `Papers.arxiv_2203_00342.norm_sub_hilbertProjection_sub_le_two_mul_norm`,
  `Papers.arxiv_2203_00342.abs_norm_sub_hilbertProjection_sub_le`,
  `Papers.arxiv_2203_00342.hilbertProjection_add_smul_sub_eq`,
  `Papers.arxiv_2203_00342.hasGradientAt_half_norm_sub_hilbertProjection_sq`,
  `Papers.arxiv_2203_00342.hasGradientAt_const_mul_norm_sub_hilbertProjection_sq`,
  `Papers.arxiv_2203_00342.differentiable_const_mul_norm_sub_hilbertProjection_sq`,
  `Papers.arxiv_2203_00342.gradient_const_mul_norm_sub_hilbertProjection_sq`.

## Source correspondence

- `sections/interpolation.tex`:
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn`.
- `sections/proof_interpolation.tex`:
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.inner_sub_nonneg`,
  `Papers.arxiv_2203_00342.inner_hilbertProjection_sub_nonneg`,
  `Papers.arxiv_2203_00342.IsOrthogonalProjOn.norm_sub_sub_le_two_mul_norm`,
  `Papers.arxiv_2203_00342.norm_sub_hilbertProjection_sub_le_norm`,
  `Papers.arxiv_2203_00342.norm_sub_hilbertProjection_sub_le_two_mul_norm`,
  `Papers.arxiv_2203_00342.hasGradientAt_half_norm_sub_hilbertProjection_sq`,
  `Papers.arxiv_2203_00342.hasGradientAt_const_mul_norm_sub_hilbertProjection_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2203_00342

/-! ### Convex-Set Orthogonal Projections, Lemmas B.1 & B.2, and Squared-Distance Gradient -/

section OrthogonalProjNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- A point `p : E` is an orthogonal (metric) projection of `x : E` onto `K : Set E` if `p ∈ K` and
`‖x - p‖ ≤ ‖x - y‖` for every `y ∈ K`. -/
def IsOrthogonalProjOn (K : Set E) (x p : E) : Prop :=
  p ∈ K ∧ ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2203_00342.IsOrthogonalProjOn`. -/
theorem isOrthogonalProjOn_def (K : Set E) (x p : E) :
    IsOrthogonalProjOn K x p = (p ∈ K ∧ ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2203_00342.IsOrthogonalProjOn`. -/
@[simp, grind =]
theorem isOrthogonalProjOn_iff {K : Set E} {x p : E} :
    IsOrthogonalProjOn K x p ↔ p ∈ K ∧ ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖ :=
  Iff.rfl

/-- Membership accessor for `Papers.arxiv_2203_00342.IsOrthogonalProjOn`. -/
theorem IsOrthogonalProjOn.mem {K : Set E} {x p : E} (h : IsOrthogonalProjOn K x p) : p ∈ K :=
  h.1

/-- Distance-minimality accessor for `Papers.arxiv_2203_00342.IsOrthogonalProjOn`. -/
theorem IsOrthogonalProjOn.norm_sub_le {K : Set E} {x p y : E} (h : IsOrthogonalProjOn K x p)
    (hy : y ∈ K) : ‖x - p‖ ≤ ‖x - y‖ :=
  h.2 y hy

/-- Any point `x ∈ K` is its own orthogonal projection onto `K`. -/
theorem isOrthogonalProjOn_self {K : Set E} {x : E} (hx : x ∈ K) : IsOrthogonalProjOn K x x :=
  ⟨hx, fun _ _ ↦ by simp⟩

/-- Any orthogonal projection `p` of `x` onto `K` remains an orthogonal projection of `x` onto
`closure K`. -/
theorem IsOrthogonalProjOn.closure {K : Set E} {x p : E} (h : IsOrthogonalProjOn K x p) :
    IsOrthogonalProjOn (closure K) x p := by
  refine ⟨subset_closure h.1, ?_⟩
  have hcl : IsClosed {y : E | ‖x - p‖ ≤ ‖x - y‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  exact hcl.closure_subset_iff.mpr h.2

/-- Metric projection onto a singleton `{xStar}` uniquely selects `xStar`. -/
theorem isOrthogonalProjOn_singleton_iff {xStar x p : E} :
    IsOrthogonalProjOn {xStar} x p ↔ p = xStar := by
  refine ⟨fun h ↦ Set.mem_singleton_iff.mp h.1, ?_⟩
  rintro rfl
  exact ⟨Set.mem_singleton p, fun _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩

/-- `1`-Lipschitzness of distance to `K` under `Papers.arxiv_2203_00342.IsOrthogonalProjOn`. -/
theorem IsOrthogonalProjOn.abs_norm_sub_sub_le {K : Set E} {x p y q : E}
    (hp : IsOrthogonalProjOn K x p) (hq : IsOrthogonalProjOn K y q) :
    |‖x - p‖ - ‖y - q‖| ≤ ‖x - y‖ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hle : ‖x - p‖ ≤ ‖x - q‖ := hp.norm_sub_le hq.mem
    have htri : ‖x - q‖ ≤ ‖x - y‖ + ‖y - q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - q)
    linarith
  · have hle : ‖y - q‖ ≤ ‖y - p‖ := hq.norm_sub_le hp.mem
    have htri : ‖y - p‖ ≤ ‖y - x‖ + ‖x - p‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - p)
    rw [norm_sub_rev y x] at htri
    linarith

end OrthogonalProjNorm

section OrthogonalProjInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Obtuse-angle variational characterization of orthogonal projection onto a convex set `K`:
`IsOrthogonalProjOn K x p` holds if and only if `p ∈ K` and `inner ℝ (x - p) (y - p) ≤ 0` for all
`y ∈ K`. -/
theorem isOrthogonalProjOn_iff_inner_le_zero {K : Set E} (hconv : Convex ℝ K) {x p : E} :
    IsOrthogonalProjOn K x p ↔ p ∈ K ∧ ∀ y ∈ K, inner ℝ (x - p) (y - p) ≤ 0 := by
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, fun y hy ↦ ?_⟩, fun ⟨hp, hle⟩ ↦ ⟨hp, fun y hy ↦ ?_⟩⟩
  · by_contra hpos_not
    have hpos : 0 < inner ℝ (x - p) (y - p) := lt_of_not_ge hpos_not
    set θ : ℝ := min 1 (inner ℝ (x - p) (y - p) / (‖y - p‖ ^ 2 + 1))
    have hθ_pos : 0 < θ := lt_min one_pos (div_pos hpos (by positivity))
    have hθ_le : θ ≤ 1 := min_le_left _ _
    have hz_mem : (1 - θ) • p + θ • y ∈ K :=
      hconv hp hy (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - ((1 - θ) • p + θ • y)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ hz_mem) 2
    have hrew : x - ((1 - θ) • p + θ • y) = (x - p) - θ • (y - p) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hrew, norm_sub_sq_real (x - p) (θ • (y - p)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hθ_pos.le, mul_pow] at hsq
    have h2 : 2 * inner ℝ (x - p) (y - p) ≤ θ * ‖y - p‖ ^ 2 := by
      have hmul : 2 * inner ℝ (x - p) (y - p) * θ ≤ (θ * ‖y - p‖ ^ 2) * θ := by linarith
      exact le_of_mul_le_mul_right hmul hθ_pos
    have hθ_div : θ ≤ inner ℝ (x - p) (y - p) / (‖y - p‖ ^ 2 + 1) := min_le_right _ _
    have hstrict : θ * ‖y - p‖ ^ 2 < inner ℝ (x - p) (y - p) := by
      have hdenom : 0 < ‖y - p‖ ^ 2 + 1 := by positivity
      calc θ * ‖y - p‖ ^ 2
          < θ * (‖y - p‖ ^ 2 + 1) := by linarith
        _ ≤ (inner ℝ (x - p) (y - p) / (‖y - p‖ ^ 2 + 1)) * (‖y - p‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right hθ_div hdenom.le
        _ = inner ℝ (x - p) (y - p) := div_mul_cancel₀ _ hdenom.ne'
    linarith
  · have hrew : x - y = (x - p) - (y - p) := by abel
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hrew, norm_sub_sq_real (x - p) (y - p)]
      linarith [hle y hy, sq_nonneg ‖y - p‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - y)]

/-- Uniqueness of the orthogonal projection onto a convex set `K`. -/
theorem IsOrthogonalProjOn.unique {K : Set E} (hconv : Convex ℝ K) {x p q : E}
    (hp : IsOrthogonalProjOn K x p) (hq : IsOrthogonalProjOn K x q) : p = q := by
  obtain ⟨hpK, hp_in⟩ := (isOrthogonalProjOn_iff_inner_le_zero hconv).mp hp
  obtain ⟨hqK, hq_in⟩ := (isOrthogonalProjOn_iff_inner_le_zero hconv).mp hq
  have h1 : inner ℝ (x - p) (q - p) ≤ 0 := hp_in q hqK
  have h2 : inner ℝ (x - q) (p - q) ≤ 0 := hq_in p hpK
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_right] at h1
  have hsub : (x - q) - (x - p) = p - q := by abel
  have hself : inner ℝ (p - q) (p - q) ≤ 0 := by
    calc inner ℝ (p - q) (p - q)
        = inner ℝ ((x - q) - (x - p)) (p - q) := by rw [hsub]
      _ = inner ℝ (x - q) (p - q) - inner ℝ (x - p) (p - q) := inner_sub_left _ _ _
      _ ≤ 0 := by linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-- `GameTheory.hilbertProjection` onto a nonempty complete convex set `K` satisfies
`IsOrthogonalProjOn K x`. -/
theorem isOrthogonalProjOn_hilbertProjection {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) :
    IsOrthogonalProjOn K x (GameTheory.hilbertProjection K hne hcomp hconv x) :=
  (isOrthogonalProjOn_iff_inner_le_zero hconv).mpr
    ⟨GameTheory.hilbertProjection_mem K hne hcomp hconv x,
      fun _ hy ↦ GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hy⟩

/-- On a nonempty complete convex set `K`, `IsOrthogonalProjOn K x p` holds if and only if
`p = GameTheory.hilbertProjection K hne hcomp hconv x`. -/
theorem isOrthogonalProjOn_iff_eq_hilbertProjection {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {x p : E} :
    IsOrthogonalProjOn K x p ↔ p = GameTheory.hilbertProjection K hne hcomp hconv x :=
  (isOrthogonalProjOn_iff_inner_le_zero hconv).trans
    (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).symm

/-- The Hilbert metric projection onto a singleton `{xStar}` equals `xStar`. -/
@[simp]
theorem hilbertProjection_singleton (xStar : E) (hne : ({xStar} : Set E).Nonempty)
    (hcomp : IsComplete ({xStar} : Set E)) (hconv : Convex ℝ ({xStar} : Set E)) (x : E) :
    GameTheory.hilbertProjection {xStar} hne hcomp hconv x = xStar := by
  have h := (isOrthogonalProjOn_iff_eq_hilbertProjection hne hcomp hconv (x := x)
    (p := xStar)).mp (isOrthogonalProjOn_singleton_iff.mpr rfl)
  exact h.symm

/-- Projection obtuse-angle inequality for `Papers.arxiv_2203_00342.IsOrthogonalProjOn`: if `K` is
convex, `p`
is an orthogonal projection of `x` onto `K`, and `y ∈ K`, then `0 ≤ inner ℝ (p - y) (x - p)`. -/
theorem IsOrthogonalProjOn.inner_sub_nonneg {K : Set E} (hconv : Convex ℝ K) {x p : E}
    (hp : IsOrthogonalProjOn K x p) {y : E} (hy : y ∈ K) :
    0 ≤ inner ℝ (p - y) (x - p) := by
  have hle : inner ℝ (x - p) (y - p) ≤ 0 :=
    ((isOrthogonalProjOn_iff_inner_le_zero hconv).mp hp).2 y hy
  have hneg : p - y = -(y - p) := by abel
  rw [hneg, inner_neg_left, real_inner_comm]
  linarith

/-- Projection obtuse-angle inequality for `GameTheory.hilbertProjection` onto a nonempty closed
convex subset `K` of a real Hilbert space `E`: for any `x : E` and `y ∈ K`,
`0 ≤ inner ℝ (hilbertProjection K _ _ _ x - y) (x - hilbertProjection K _ _ _ x)`. -/
theorem inner_hilbertProjection_sub_nonneg [CompleteSpace E] {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (x : E) {y : E} (hy : y ∈ K) :
    0 ≤ inner ℝ (GameTheory.hilbertProjection K hne hcl.isComplete hconv x - y)
      (x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x) :=
  (isOrthogonalProjOn_hilbertProjection hne hcl.isComplete hconv x).inner_sub_nonneg hconv hy

/-- Non-expansiveness (`1`-Lipschitzness) of orthogonal projections onto a convex set `K`. -/
theorem IsOrthogonalProjOn.norm_proj_sub_proj_le {K : Set E} (hconv : Convex ℝ K) {x p y q : E}
    (hp : IsOrthogonalProjOn K x p) (hq : IsOrthogonalProjOn K y q) :
    ‖p - q‖ ≤ ‖x - y‖ := by
  have h1 : 0 ≤ inner ℝ (p - q) (x - p) := hp.inner_sub_nonneg hconv hq.mem
  have h2 : 0 ≤ inner ℝ (q - p) (y - q) := hq.inner_sub_nonneg hconv hp.mem
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_left] at h2
  have hinner : 0 ≤ inner ℝ (p - q) (x - p - (y - q)) := by
    rw [inner_sub_right]
    linarith
  have hsplit : x - y = (x - p - (y - q)) + (p - q) := by abel
  have hsq : ‖p - q‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, real_inner_comm]
    linarith [sq_nonneg ‖x - p - (y - q)‖]
  nlinarith [norm_nonneg (p - q), norm_nonneg (x - y)]

/-- Non-expansiveness (`1`-Lipschitzness) of the projection residual `x ↦ x - p` for orthogonal
projections onto a convex set `K`. -/
theorem IsOrthogonalProjOn.norm_sub_sub_le_norm {K : Set E} (hconv : Convex ℝ K) {x p y q : E}
    (hp : IsOrthogonalProjOn K x p) (hq : IsOrthogonalProjOn K y q) :
    ‖x - p - (y - q)‖ ≤ ‖x - y‖ := by
  have h1 : 0 ≤ inner ℝ (p - q) (x - p) := hp.inner_sub_nonneg hconv hq.mem
  have h2 : 0 ≤ inner ℝ (q - p) (y - q) := hq.inner_sub_nonneg hconv hp.mem
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_left] at h2
  have hinner : 0 ≤ inner ℝ (p - q) (x - p - (y - q)) := by
    rw [inner_sub_right]
    linarith
  have hsplit : x - y = (x - p - (y - q)) + (p - q) := by abel
  have hsq : ‖x - p - (y - q)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, real_inner_comm]
    linarith [sq_nonneg ‖p - q‖]
  nlinarith [norm_nonneg (x - p - (y - q)), norm_nonneg (x - y)]

/-- Upper bound `‖x - p - (y - q)‖ ≤ 2 * ‖x - y‖` for orthogonal projections `p, q` of `x, y` onto
a convex set `K`. -/
theorem IsOrthogonalProjOn.norm_sub_sub_le_two_mul_norm {K : Set E} (hconv : Convex ℝ K)
    {x p y q : E} (hp : IsOrthogonalProjOn K x p) (hq : IsOrthogonalProjOn K y q) :
    ‖x - p - (y - q)‖ ≤ 2 * ‖x - y‖ :=
  (hp.norm_sub_sub_le_norm hconv hq).trans (by linarith [norm_nonneg (x - y)])

/-- Non-expansiveness (`1`-Lipschitzness) of `id - hilbertProjection` onto a nonempty complete
convex set `K`, derived from firm non-expansiveness. -/
theorem norm_sub_hilbertProjection_sub_le_norm {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x y : E) :
    ‖x - GameTheory.hilbertProjection K hne hcomp hconv x -
        (y - GameTheory.hilbertProjection K hne hcomp hconv y)‖ ≤ ‖x - y‖ := by
  set px := GameTheory.hilbertProjection K hne hcomp hconv x
  set py := GameTheory.hilbertProjection K hne hcomp hconv y
  have hfirm := GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hcomp hconv x y
  have hrew : x - px - (y - py) = (x - y) - (px - py) := by abel
  have hsq : ‖x - px - (y - py)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hrew, norm_sub_sq_real (x - y) (px - py)]
    linarith [sq_nonneg ‖px - py‖]
  nlinarith [norm_nonneg (x - px - (y - py)), norm_nonneg (x - y)]

/-- `2`-Lipschitz bound `‖x - p_x - (y - p_y)‖ ≤ 2 * ‖x - y‖` for `GameTheory.hilbertProjection`
onto a nonempty complete convex set `K`. -/
theorem norm_sub_hilbertProjection_sub_le_two_mul_norm {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x y : E) :
    ‖x - GameTheory.hilbertProjection K hne hcomp hconv x -
        (y - GameTheory.hilbertProjection K hne hcomp hconv y)‖ ≤ 2 * ‖x - y‖ :=
  (norm_sub_hilbertProjection_sub_le_norm hne hcomp hconv x y).trans
    (by linarith [norm_nonneg (x - y)])

/-- `1`-Lipschitzness of distance to `K`: `|‖x - p_x‖ - ‖y - p_y‖| ≤ ‖x - y‖`. -/
theorem abs_norm_sub_hilbertProjection_sub_le {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x y : E) :
    |‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ -
        ‖y - GameTheory.hilbertProjection K hne hcomp hconv y‖| ≤ ‖x - y‖ :=
  (isOrthogonalProjOn_hilbertProjection hne hcomp hconv x).abs_norm_sub_sub_le
    (isOrthogonalProjOn_hilbertProjection hne hcomp hconv y)

/-- Ray invariance of `GameTheory.hilbertProjection`: moving from `p = hilbertProjection K _ _ _ x`
along the outward normal ray `p + t • (x - p)` (`0 ≤ t`) leaves the projection equal to `p`. -/
theorem hilbertProjection_add_smul_sub_eq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    GameTheory.hilbertProjection K hne hcomp hconv
        (GameTheory.hilbertProjection K hne hcomp hconv x +
          t • (x - GameTheory.hilbertProjection K hne hcomp hconv x)) =
      GameTheory.hilbertProjection K hne hcomp hconv x := by
  refine eq_comm.mp ((GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr ⟨?_, fun y hy ↦ ?_⟩)
  · exact GameTheory.hilbertProjection_mem K hne hcomp hconv x
  · rw [add_sub_cancel_left, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht
      (GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hy)

/-- Fréchet gradient of half the squared distance to a nonempty complete convex subset `K` of a
real Hilbert space `E`: `x ↦ (1 / 2) * ‖x - p(x)‖ ^ 2` has gradient `x - p(x)` at every `x : E`. -/
theorem hasGradientAt_half_norm_sub_hilbertProjection_sq [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : E) :
    HasGradientAt
      (fun z : E ↦ (1 / 2 : ℝ) * ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2)
      (x - GameTheory.hilbertProjection K hne hcomp hconv x) x := by
  let p : E → E := GameTheory.hilbertProjection K hne hcomp hconv
  let q : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - p z‖ ^ 2
  have hup : ∀ a b : E, q b - q a - inner ℝ (a - p a) (b - a) ≤ (1 / 2 : ℝ) * ‖b - a‖ ^ 2 := by
    intro a b
    have hmin : ‖b - p b‖ ^ 2 ≤ ‖b - p a‖ ^ 2 := by
      have hle : ‖b - p b‖ ≤ ‖b - p a‖ :=
        (isOrthogonalProjOn_hilbertProjection hne hcomp hconv b).norm_sub_le
          (GameTheory.hilbertProjection_mem K hne hcomp hconv a)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hexp : ‖b - p a‖ ^ 2 = ‖a - p a‖ ^ 2 + 2 * inner ℝ (a - p a) (b - a) + ‖b - a‖ ^ 2 := by
      have hrew : b - p a = (a - p a) + (b - a) := by abel
      rw [hrew, norm_add_sq_real]
    dsimp only [q]
    linarith
  have hbound : ∀ y : E, |q y - q x - inner ℝ (x - p x) (y - x)| ≤ (3 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro y
    refine abs_le.mpr ⟨?_, (hup x y).trans (by linarith [sq_nonneg ‖y - x‖])⟩
    have hswap := hup y x
    have hneg_in : inner ℝ (y - p y) (x - y) = -inner ℝ (y - p y) (y - x) := by
      have hrew : x - y = -(y - x) := by abel
      rw [hrew, inner_neg_right]
    rw [norm_sub_rev x y, hneg_in] at hswap
    have hcs : |inner ℝ (y - p y - (x - p x)) (y - x)| ≤ ‖y - x‖ ^ 2 := by
      calc |inner ℝ (y - p y - (x - p x)) (y - x)|
          ≤ ‖y - p y - (x - p x)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y - x‖ * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right
              (norm_sub_hilbertProjection_sub_le_norm hne hcomp hconv y x) (norm_nonneg _)
        _ = ‖y - x‖ ^ 2 := (sq ‖y - x‖).symm
    have hcs_lo : -‖y - x‖ ^ 2 ≤ inner ℝ (y - p y - (x - p x)) (y - x) := (abs_le.mp hcs).1
    have hdiff_in : inner ℝ (y - p y - (x - p x)) (y - x) =
        inner ℝ (y - p y) (y - x) - inner ℝ (x - p x) (y - x) := inner_sub_left _ _ _
    linarith
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by norm_num : (0 : ℝ) < 3 / 2))] with y hy
  rw [Real.norm_eq_abs]
  have hdist : ‖y - x‖ ≤ ε / (3 / 2) := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le
  have hmul : (3 / 2 : ℝ) * ‖y - x‖ ≤ ε := by linarith
  calc |q y - q x - inner ℝ (x - p x) (y - x)|
      ≤ ((3 / 2 : ℝ) * ‖y - x‖) * ‖y - x‖ := by
        have hb := hbound y
        linarith [hb]
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Scaled squared-distance gradient: for any `c : ℝ`, `x ↦ c * ‖x - p(x)‖ ^ 2` has gradient
`(2 * c) • (x - p(x))` at `x`. -/
theorem hasGradientAt_const_mul_norm_sub_hilbertProjection_sq [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) (x : E) :
    HasGradientAt
      (fun z : E ↦ c * ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2)
      ((2 * c) • (x - GameTheory.hilbertProjection K hne hcomp hconv x)) x := by
  have hhalf :=
    (hasGradientAt_half_norm_sub_hilbertProjection_sq hne hcomp hconv x).hasFDerivAt.const_mul
      (2 * c)
  rw [← map_smul] at hhalf
  have hfun :
      (fun z : E ↦ (2 * c) * ((1 / 2 : ℝ) *
          ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2)) =
        fun z : E ↦ c * ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2 := by
    ext z
    ring
  rw [hfun] at hhalf
  exact hasGradientAt_iff_hasFDerivAt.mpr hhalf

/-- Differentiability of `x ↦ c * ‖x - hilbertProjection K hne hcomp hconv x‖ ^ 2` on a real
Hilbert space `E`. -/
theorem differentiable_const_mul_norm_sub_hilbertProjection_sq [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) :
    Differentiable ℝ
      (fun z : E ↦ c * ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2) :=
  fun x ↦
    (hasGradientAt_const_mul_norm_sub_hilbertProjection_sq hne hcomp hconv c x).differentiableAt

/-- Explicit formula for `gradient` of
`x ↦ c * ‖x - hilbertProjection K hne hcomp hconv x‖ ^ 2`. -/
theorem gradient_const_mul_norm_sub_hilbertProjection_sq [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) (x : E) :
    gradient (fun z : E ↦ c * ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2) x =
      (2 * c) • (x - GameTheory.hilbertProjection K hne hcomp hconv x) :=
  (hasGradientAt_const_mul_norm_sub_hilbertProjection_sq hne hcomp hconv c x).gradient

end OrthogonalProjInner

end Papers.arxiv_2203_00342

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.FixedPoint.Demiclosedness
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Convex-Analytic and Fixed-Point Preliminaries for Continuous Viscosity Approximation

This module formalizes the Hilbert-space convex-analytic and nonexpansive fixed-point
preliminaries from Section 2 and the variational problem `(VP)` from Sections 1 and 3 of
Ramzi May, *On the convergence of the continuous version of the Moudafi's viscosity approximation
method* (`arXiv:2211.06948`, staged source `main.tex` dated September 27, 2023):

1. **Metric projection onto nonempty closed convex subsets of a Hilbert space** (`metricProj`,
   abbreviating `Optimization.metricProj`): distance minimization, obtuse-angle variational
   inequality characterization, and `1`-Lipschitz nonexpansiveness, bridging to
   `PaperLib.Optimization.TrustRegion.ProjectedGradient` and `GameTheory.hilbertProjection`.
2. **Subset fixed-point locus of a nonexpansive mapping** (`fixedPointsOn`, abbreviating
   `_root_.fixedPointsOn`): closedness and convexity of `K ∩ Function.fixedPoints A`
   (`isClosed_fixedPointsOn`, `convex_fixedPointsOn`, `isClosed_and_convex_fixedPointsOn`), and
   Browder demi-closedness on closed convex sets (`mem_fixedPointsOn_of_tendsto_toWeakSpace`),
   delegating to `PaperLib.Analysis.FixedPoint.{KrasnoselskiiAveraging,Demiclosedness}`.
3. **Moudafi's viscosity variational problem `(VP)`** (`IsViscosityVPSol`, `viscosityVPSol`):
   bridge to `GameTheory.IsVariationalInequalitySol`
   (`isViscosityVPSol_iff_isVariationalInequalitySol`) and Banach contraction proof of unique
   existence on `fixedPointsOn C T` (`existsUnique_isViscosityVPSol`).

## Main declarations

- `Papers.arxiv_2211_06948.metricProj`, `Papers.arxiv_2211_06948.metricProj_def`,
  `Papers.arxiv_2211_06948.metricProj_mem`, `Papers.arxiv_2211_06948.metricProj_eq_self`,
  `Papers.arxiv_2211_06948.metricProj_idem`,
  `Papers.arxiv_2211_06948.norm_sub_metricProj_le`,
  `Papers.arxiv_2211_06948.eq_metricProj_iff_forall_norm_sub_le`,
  `Papers.arxiv_2211_06948.existsUnique_mem_forall_norm_sub_le`,
  `Papers.arxiv_2211_06948.inner_metricProj_sub_le_zero`,
  `Papers.arxiv_2211_06948.inner_sub_metricProj_le_zero`,
  `Papers.arxiv_2211_06948.eq_metricProj_iff_inner_sub_le_zero`,
  `Papers.arxiv_2211_06948.existsUnique_mem_forall_inner_sub_le_zero`,
  `Papers.arxiv_2211_06948.norm_metricProj_sub_le`,
  `Papers.arxiv_2211_06948.lipschitzWith_one_metricProj`,
  `Papers.arxiv_2211_06948.continuous_metricProj`.
- `Papers.arxiv_2211_06948.fixedPointsOn`, `Papers.arxiv_2211_06948.fixedPointsOn_def`,
  `Papers.arxiv_2211_06948.mem_fixedPointsOn_iff`,
  `Papers.arxiv_2211_06948.fixedPointsOn_subset`,
  `Papers.arxiv_2211_06948.apply_eq_of_mem_fixedPointsOn`,
  `Papers.arxiv_2211_06948.fixedPointsOn_univ`,
  `Papers.arxiv_2211_06948.isClosed_fixedPointsOn`,
  `Papers.arxiv_2211_06948.convex_fixedPointsOn`,
  `Papers.arxiv_2211_06948.isClosed_and_convex_fixedPointsOn`,
  `Papers.arxiv_2211_06948.mem_fixedPointsOn_of_tendsto_toWeakSpace`.
- `Papers.arxiv_2211_06948.IsViscosityVPSol`,
  `Papers.arxiv_2211_06948.isViscosityVPSol_def`,
  `Papers.arxiv_2211_06948.isViscosityVPSol_iff`,
  `Papers.arxiv_2211_06948.isViscosityVPSol_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2211_06948.IsViscosityVPSol.mem_fixedPointsOn`,
  `Papers.arxiv_2211_06948.IsViscosityVPSol.mem_set`,
  `Papers.arxiv_2211_06948.IsViscosityVPSol.fixedPt`,
  `Papers.arxiv_2211_06948.IsViscosityVPSol.inner_le_zero`,
  `Papers.arxiv_2211_06948.existsUnique_isViscosityVPSol`,
  `Papers.arxiv_2211_06948.viscosityVPSol`,
  `Papers.arxiv_2211_06948.viscosityVPSol_def`,
  `Papers.arxiv_2211_06948.isViscosityVPSol_viscosityVPSol`,
  `Papers.arxiv_2211_06948.eq_viscosityVPSol_of_isViscosityVPSol`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

-  (Section 2, Lemma 2.1): `metricProj`, `metricProj_def`, `metricProj_mem`,
  `metricProj_eq_self`, `metricProj_idem`, `norm_sub_metricProj_le`,
  `eq_metricProj_iff_forall_norm_sub_le`, `existsUnique_mem_forall_norm_sub_le`,
  `inner_metricProj_sub_le_zero`, `inner_sub_metricProj_le_zero`,
  `eq_metricProj_iff_inner_sub_le_zero`, `existsUnique_mem_forall_inner_sub_le_zero`,
  `norm_metricProj_sub_le`, `lipschitzWith_one_metricProj`, `continuous_metricProj`.
-  (Section 2, Lemma 2.2): `fixedPointsOn`, `fixedPointsOn_def`,
  `mem_fixedPointsOn_iff`, `fixedPointsOn_subset`, `apply_eq_of_mem_fixedPointsOn`,
  `fixedPointsOn_univ`, `isClosed_fixedPointsOn`, `convex_fixedPointsOn`,
  `isClosed_and_convex_fixedPointsOn`.
-  (Section 2, Lemma 2.3): `mem_fixedPointsOn_of_tendsto_toWeakSpace`.
- `(VP)` (Section 1 and Section 3, Theorem 3.1 preamble): `IsViscosityVPSol`,
  `isViscosityVPSol_def`, `isViscosityVPSol_iff`,
  `isViscosityVPSol_iff_isVariationalInequalitySol`, `IsViscosityVPSol.mem_fixedPointsOn`,
  `IsViscosityVPSol.mem_set`, `IsViscosityVPSol.fixedPt`, `IsViscosityVPSol.inner_le_zero`,
  `existsUnique_isViscosityVPSol`, `viscosityVPSol`, `viscosityVPSol_def`,
  `isViscosityVPSol_viscosityVPSol`, `eq_viscosityVPSol_of_isViscosityVPSol`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter Set
open scoped InnerProductSpace NNReal Topology

/-! ### Metric projection onto nonempty closed convex subsets of a Hilbert space -/

section MetricProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric projection of `x : H` onto a subset `K` of a real Hilbert space `H`, reusing the
canonical proof-irrelevant Hilbert metric projection `Optimization.metricProj`. -/
noncomputable abbrev metricProj (K : Set H) (x : H) : H :=
  Optimization.metricProj K x

/-- Definitional unfolding of `metricProj` to `GameTheory.hilbertProjection` on nonempty closed
convex sets. -/
theorem metricProj_def (K : Set H) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : H) :
    metricProj K x =
      GameTheory.hilbertProjection K hK_ne hK_closed.isComplete hK_conv x :=
  Optimization.metricProj_eq_hilbertProjection hK_ne hK_closed hK_conv x

/-- The metric projection of any `x : H` onto a nonempty closed convex set `K` belongs to `K`. -/
@[simp]
theorem metricProj_mem {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : H) : metricProj K x ∈ K :=
  Optimization.metricProj_mem hK_ne hK_closed hK_conv x

/-- Every point already belonging to `K` is fixed by `metricProj`. -/
theorem metricProj_eq_self {K : Set H} {x : H} (hx : x ∈ K) : metricProj K x = x :=
  Optimization.metricProj_eq_self hx

/-- Idempotence of `metricProj K`. -/
theorem metricProj_idem (K : Set H) (x : H) :
    metricProj K (metricProj K x) = metricProj K x :=
  Optimization.metricProj_idem K x

/-- Obtuse-angle variational inequality for `metricProj` in the form
`⟪x - P_K x, y - P_K x⟫_ℝ ≤ 0` for all `y ∈ K`. -/
theorem inner_sub_metricProj_le_zero {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : H) :
    ∀ y ∈ K, ⟪x - metricProj K x, y - metricProj K x⟫_ℝ ≤ 0 :=
  fun _ hy ↦ Optimization.inner_sub_metricProj_le_zero hK_ne hK_closed hK_conv x hy

/-- Obtuse-angle variational inequality for `metricProj` in the form
`⟪P_K x - x, P_K x - y⟫_ℝ ≤ 0` for all `y ∈ K`. -/
theorem inner_metricProj_sub_le_zero {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : H) :
    ∀ y ∈ K, ⟪metricProj K x - x, metricProj K x - y⟫_ℝ ≤ 0 := by
  intro y hy
  set p := metricProj K x
  rw [show p - x = -(x - p) by abel, show p - y = -(y - p) by abel, inner_neg_left,
    inner_neg_right, neg_neg]
  exact inner_sub_metricProj_le_zero hK_ne hK_closed hK_conv x y hy

/-- Variational inequality characterization of `metricProj`: a point `p : H` equals
`metricProj K x` if and only if `p ∈ K` and `⟪p - x, p - y⟫_ℝ ≤ 0` for all `y ∈ K`. -/
theorem eq_metricProj_iff_inner_sub_le_zero {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {x p : H} :
    p = metricProj K x ↔ p ∈ K ∧ ∀ y ∈ K, ⟪p - x, p - y⟫_ℝ ≤ 0 := by
  rw [Optimization.eq_metricProj_iff hK_ne hK_closed hK_conv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [show p - x = -(x - p) by abel, show p - y = -(y - p) by abel, inner_neg_left,
    inner_neg_right, neg_neg]

/-- Existence and uniqueness of the point `p ∈ K` satisfying the variational inequality
`⟪p - x, p - y⟫_ℝ ≤ 0` for all `y ∈ K`. -/
theorem existsUnique_mem_forall_inner_sub_le_zero {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : H) :
    ∃! p, p ∈ K ∧ ∀ y ∈ K, ⟪p - x, p - y⟫_ℝ ≤ 0 :=
  ⟨metricProj K x,
    (eq_metricProj_iff_inner_sub_le_zero hK_ne hK_closed hK_conv).mp rfl,
    fun _ hp ↦ (eq_metricProj_iff_inner_sub_le_zero hK_ne hK_closed hK_conv).mpr hp⟩

private lemma sq_norm_sub_metricProj_add_le {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : H) {y : H} (hy : y ∈ K) :
    ‖x - metricProj K x‖ ^ 2 + ‖y - metricProj K x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  set p := metricProj K x
  have hsplit : x - y = (x - p) - (y - p) := by abel
  have hinner := inner_sub_metricProj_le_zero hK_ne hK_closed hK_conv x y hy
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real]
  linarith

/-- Distance-minimizing property of `metricProj`: for every `y ∈ K`,
`‖x - metricProj K x‖ ≤ ‖x - y‖`. -/
theorem norm_sub_metricProj_le {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : H) :
    ∀ y ∈ K, ‖x - metricProj K x‖ ≤ ‖x - y‖ := by
  intro y hy
  have hsq := sq_norm_sub_metricProj_add_le hK_ne hK_closed hK_conv x hy
  nlinarith [sq_nonneg ‖y - metricProj K x‖, norm_nonneg (x - y), norm_nonneg (x - metricProj K x)]

/-- Distance-minimization characterization of `metricProj`: a point `p : H` equals
`metricProj K x` if and only if `p ∈ K` and `‖x - p‖ ≤ ‖x - y‖` for all `y ∈ K`. -/
theorem eq_metricProj_iff_forall_norm_sub_le {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {x p : H} :
    p = metricProj K x ↔ p ∈ K ∧ ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖ := by
  refine ⟨?_, fun ⟨hpK, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨metricProj_mem hK_ne hK_closed hK_conv x,
      norm_sub_metricProj_le hK_ne hK_closed hK_conv x⟩
  · set p₀ := metricProj K x
    have hle : ‖x - p‖ ≤ ‖x - p₀‖ := hmin p₀ (metricProj_mem hK_ne hK_closed hK_conv x)
    have hle_sq : ‖x - p‖ ^ 2 ≤ ‖x - p₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpyth := sq_norm_sub_metricProj_add_le hK_ne hK_closed hK_conv x hpK
    have hzero : ‖p - p₀‖ ≤ 0 := by nlinarith [norm_nonneg (p - p₀)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- Unique existence of the metric projection minimizing distance from `x` to a nonempty closed
convex subset `K` of a real Hilbert space. -/
theorem existsUnique_mem_forall_norm_sub_le {K : Set H} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : H) :
    ∃! p, p ∈ K ∧ ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖ :=
  ⟨metricProj K x,
    (eq_metricProj_iff_forall_norm_sub_le hK_ne hK_closed hK_conv).mp rfl,
    fun _ hp ↦ (eq_metricProj_iff_forall_norm_sub_le hK_ne hK_closed hK_conv).mpr hp⟩

/-- `1`-Lipschitz continuity of `metricProj K`. -/
theorem lipschitzWith_one_metricProj (K : Set H) : LipschitzWith 1 (metricProj K) :=
  Optimization.lipschitzWith_one_metricProj K

/-- Nonexpansiveness of `metricProj K`: `‖P_K x - P_K y‖ ≤ ‖x - y‖` for all `x, y : H`. -/
theorem norm_metricProj_sub_le (K : Set H) (x y : H) :
    ‖metricProj K x - metricProj K y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_metricProj K).dist_le_mul x y

/-- Continuity of `metricProj K`. -/
theorem continuous_metricProj (K : Set H) : Continuous (metricProj K) :=
  Optimization.continuous_metricProj K

end MetricProj

/-! ### Subset fixed-point locus and demi-closedness for nonexpansive maps -/

section FixedPointsOnBasic

variable {α : Type*}

/-- Subset fixed-point locus `{x ∈ K | A x = x}` of an operator `A : α → α` on `K : Set α`. -/
abbrev fixedPointsOn (K : Set α) (A : α → α) : Set α := _root_.fixedPointsOn K A

/-- Definitional unfolding of `fixedPointsOn`. -/
theorem fixedPointsOn_def (K : Set α) (A : α → α) : fixedPointsOn K A = {x ∈ K | A x = x} := rfl

/-- Membership characterization for `fixedPointsOn`. -/
theorem mem_fixedPointsOn_iff {K : Set α} {A : α → α} {x : α} :
    x ∈ fixedPointsOn K A ↔ x ∈ K ∧ A x = x := Iff.rfl

/-- The subset fixed-point locus `fixedPointsOn K A` is contained in `K`. -/
theorem fixedPointsOn_subset (K : Set α) (A : α → α) : fixedPointsOn K A ⊆ K := fun _ hx ↦ hx.1

/-- Any element of `fixedPointsOn K A` is fixed by `A`. -/
theorem apply_eq_of_mem_fixedPointsOn {K : Set α} {A : α → α} {x : α}
    (hx : x ∈ fixedPointsOn K A) : A x = x := hx.2

/-- On `Set.univ`, `fixedPointsOn` coincides with `Function.fixedPoints`. -/
theorem fixedPointsOn_univ (A : α → α) : fixedPointsOn Set.univ A = Function.fixedPoints A :=
  _root_.fixedPointsOn_univ A

end FixedPointsOnBasic

section FixedPointsOnClosed

variable {H : Type*} [NormedAddCommGroup H]

/-- If `K` is a closed subset of a normed additive group `H` and `A : H → H` is nonexpansive on
`K`, then `fixedPointsOn K A` is closed. -/
theorem isClosed_fixedPointsOn {K : Set H} {A : H → H} (hK_closed : IsClosed K)
    (hA_lip : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ ‖x - y‖) :
    IsClosed (fixedPointsOn K A) :=
  (isNonexpansiveOn_iff.mpr fun _ hx _ hy ↦ hA_lip _ hx _ hy).isClosed_fixedPointsOn hK_closed

end FixedPointsOnClosed

section FixedPointsOnHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `K` is a convex subset of a real inner product space `H` and `A : H → H` is nonexpansive on
`K`, then `fixedPointsOn K A` is convex. -/
theorem convex_fixedPointsOn {K : Set H} {A : H → H} (hK_conv : Convex ℝ K)
    (hA_lip : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ ‖x - y‖) :
    Convex ℝ (fixedPointsOn K A) :=
  (isNonexpansiveOn_iff.mpr fun _ hx _ hy ↦ hA_lip _ hx _ hy).convex_fixedPointsOn hK_conv

/-- If `K` is a closed convex subset of a real inner product space `H` and `A : H → H` is
nonexpansive on `K`, then `fixedPointsOn K A` is closed and convex. -/
theorem isClosed_and_convex_fixedPointsOn {K : Set H} {A : H → H} (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hA_lip : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ ‖x - y‖) :
    IsClosed (fixedPointsOn K A) ∧ Convex ℝ (fixedPointsOn K A) :=
  ⟨isClosed_fixedPointsOn hK_closed hA_lip, convex_fixedPointsOn hK_conv hA_lip⟩

/-- **Demi-closedness of `I - A` on closed convex subsets**: if `K` is a closed convex subset of a
real inner product space `H`, `A : H → H` is nonexpansive on `K`, `(x n)` is a sequence in `K`
converging weakly to `xBar`, and `x n - A (x n)` converges strongly to `0`, then
`xBar ∈ fixedPointsOn K A`. -/
theorem mem_fixedPointsOn_of_tendsto_toWeakSpace {K : Set H} {A : H → H} {x : ℕ → H} {xBar : H}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hA_lip : ∀ u ∈ K, ∀ v ∈ K, ‖A u - A v‖ ≤ ‖u - v‖) (hxK : ∀ n, x n ∈ K)
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xBar)))
    (hres : Tendsto (fun n ↦ x n - A (x n)) atTop (𝓝 0)) :
    xBar ∈ fixedPointsOn K A :=
  ((isNonexpansiveOn_iff.mpr fun _ hu _ hv ↦ hA_lip _ hu _ hv).isDemiclosedAtOn_sub_zero
    hK_closed hK_conv).mem_fixedPointsOn hxK hx_weak hres

end FixedPointsOnHilbert

/-! ### Moudafi's viscosity variational problem `(VP)` -/

section ViscosityVPBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for Moudafi's viscosity variational problem `(VP)` associated with a subset
`C : Set H`, a map `f : H → H`, and an operator `T : H → H`: `q ∈ fixedPointsOn C T` and
`⟪f q - q, z - q⟫_ℝ ≤ 0` for all `z ∈ fixedPointsOn C T`. -/
@[expose] def IsViscosityVPSol (C : Set H) (f T : H → H) (q : H) : Prop :=
  q ∈ fixedPointsOn C T ∧ ∀ z ∈ fixedPointsOn C T, ⟪f q - q, z - q⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsViscosityVPSol`. -/
theorem isViscosityVPSol_def (C : Set H) (f T : H → H) (q : H) :
    IsViscosityVPSol C f T q =
      (q ∈ fixedPointsOn C T ∧ ∀ z ∈ fixedPointsOn C T, ⟪f q - q, z - q⟫_ℝ ≤ 0) := rfl

/-- Logical equivalence unfolding `IsViscosityVPSol`. -/
@[simp, grind =]
theorem isViscosityVPSol_iff {C : Set H} {f T : H → H} {q : H} :
    IsViscosityVPSol C f T q ↔
      q ∈ fixedPointsOn C T ∧ ∀ z ∈ fixedPointsOn C T, ⟪f q - q, z - q⟫_ℝ ≤ 0 := Iff.rfl

/-- Equivalence between Moudafi's viscosity variational problem `(VP)` and the Stampacchia
variational inequality `VI(fixedPointsOn C T, I - f)`. -/
theorem isViscosityVPSol_iff_isVariationalInequalitySol (C : Set H) (f T : H → H) (q : H) :
    IsViscosityVPSol C f T q ↔
      GameTheory.IsVariationalInequalitySol (fixedPointsOn C T) (fun x ↦ x - f x) q := by
  rw [isViscosityVPSol_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [show f q - q = -(q - f q) by abel, inner_neg_left, neg_nonpos]

/-- Every solution of `(VP)` belongs to `fixedPointsOn C T`. -/
theorem IsViscosityVPSol.mem_fixedPointsOn {C : Set H} {f T : H → H} {q : H}
    (h : IsViscosityVPSol C f T q) : q ∈ fixedPointsOn C T := h.1

/-- Every solution of `(VP)` belongs to `C`. -/
theorem IsViscosityVPSol.mem_set {C : Set H} {f T : H → H} {q : H}
    (h : IsViscosityVPSol C f T q) : q ∈ C := h.1.1

/-- Every solution of `(VP)` is a fixed point of `T`. -/
theorem IsViscosityVPSol.fixedPt {C : Set H} {f T : H → H} {q : H}
    (h : IsViscosityVPSol C f T q) : T q = q := h.1.2

/-- Every solution `q` of `(VP)` satisfies `⟪f q - q, z - q⟫_ℝ ≤ 0` for all
`z ∈ fixedPointsOn C T`. -/
theorem IsViscosityVPSol.inner_le_zero {C : Set H} {f T : H → H} {q z : H}
    (h : IsViscosityVPSol C f T q) (hz : z ∈ fixedPointsOn C T) : ⟪f q - q, z - q⟫_ℝ ≤ 0 :=
  h.2 z hz

private lemma eq_of_isViscosityVPSol {C : Set H} {f T : H → H} {α : ℝ} (hα₁ : α < 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖) {q₁ q₂ : H}
    (hq₁ : IsViscosityVPSol C f T q₁) (hq₂ : IsViscosityVPSol C f T q₂) :
    q₁ = q₂ := by
  have h1 : ⟪f q₁ - q₁, q₂ - q₁⟫_ℝ ≤ 0 := hq₁.inner_le_zero hq₂.mem_fixedPointsOn
  have h2 : ⟪f q₂ - q₂, q₁ - q₂⟫_ℝ ≤ 0 := hq₂.inner_le_zero hq₁.mem_fixedPointsOn
  have hneg : q₂ - q₁ = -(q₁ - q₂) := by abel
  rw [hneg, inner_neg_right] at h1
  have hsum : 0 ≤ ⟪(f q₁ - q₁) - (f q₂ - q₂), q₁ - q₂⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hrew : (f q₁ - q₁) - (f q₂ - q₂) = (f q₁ - f q₂) - (q₁ - q₂) := by abel
  rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq] at hsum
  have hcs : ⟪f q₁ - f q₂, q₁ - q₂⟫_ℝ ≤ α * ‖q₁ - q₂‖ ^ 2 := by
    calc ⟪f q₁ - f q₂, q₁ - q₂⟫_ℝ ≤ ‖f q₁ - f q₂‖ * ‖q₁ - q₂‖ := real_inner_le_norm _ _
      _ ≤ (α * ‖q₁ - q₂‖) * ‖q₁ - q₂‖ :=
        mul_le_mul_of_nonneg_right (hf_lip q₁ hq₁.mem_set q₂ hq₂.mem_set) (norm_nonneg _)
      _ = α * ‖q₁ - q₂‖ ^ 2 := by ring
  have hsq : ‖q₁ - q₂‖ ^ 2 ≤ 0 := by nlinarith
  have hzero : q₁ - q₂ = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q₁ - q₂)])
  exact sub_eq_zero.mp hzero

/-- Canonical selector for a solution of Moudafi's viscosity variational problem `(VP)`, returning
`0` if no solution exists. -/
@[expose] noncomputable def viscosityVPSol (C : Set H) (f T : H → H) : H := by
  classical exact if h : ∃ q, IsViscosityVPSol C f T q then h.choose else 0

/-- Definitional unfolding of `viscosityVPSol`. -/
theorem viscosityVPSol_def (C : Set H) (f T : H → H) :
    viscosityVPSol C f T =
      (by classical exact if h : ∃ q, IsViscosityVPSol C f T q then h.choose else 0) :=
  rfl

/-- Uniqueness characterization of `viscosityVPSol`: when `f` is `α`-contractive on `C` with
`α < 1`, any solution `q` of `(VP)` equals `viscosityVPSol C f T`. -/
theorem eq_viscosityVPSol_of_isViscosityVPSol {C : Set H} {f T : H → H} {α : ℝ} (hα₁ : α < 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖) {q : H}
    (hq : IsViscosityVPSol C f T q) :
    q = viscosityVPSol C f T := by
  classical
  have hex : ∃ q', IsViscosityVPSol C f T q' := ⟨q, hq⟩
  have hsel : IsViscosityVPSol C f T (viscosityVPSol C f T) := by
    rw [viscosityVPSol_def, dite_eq_left hex]
    exact hex.choose_spec
  exact eq_of_isViscosityVPSol hα₁ hf_lip hq hsel

end ViscosityVPBasic

section ViscosityVPComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence and uniqueness for Moudafi's viscosity variational problem `(VP)`**: if `C` is a
closed convex subset of a real Hilbert space `H`, `f` is an `α`-strict contraction on `C` with
`0 ≤ α < 1`, and `T` is nonexpansive on `C` with `(fixedPointsOn C T).Nonempty`, then `(VP)` has a
unique solution `q`. -/
theorem existsUnique_isViscosityVPSol {C : Set H} {f T : H → H} {α : ℝ} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty) :
    ∃! q, IsViscosityVPSol C f T q := by
  set F := fixedPointsOn C T
  have hF_closed : IsClosed F := isClosed_fixedPointsOn hC_closed hT_lip
  have hF_conv : Convex ℝ F := convex_fixedPointsOn hC_conv hT_lip
  let G : H → H := fun x ↦ metricProj F (f x)
  have hmaps : MapsTo G F F := fun _ _ ↦ metricProj_mem hFix_ne hF_closed hF_conv _
  let k : ℝ≥0 := ⟨α, hα₀⟩
  have hk_lt : k < 1 := hα₁
  have hlip_G : LipschitzWith k (hmaps.restrict G F F) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      MapsTo.val_restrict_apply, MapsTo.val_restrict_apply]
    dsimp only [G, k]
    exact (norm_metricProj_sub_le F (f u.1) (f v.1)).trans
      (hf_lip u.1 u.2.1 v.1 v.2.1)
  have hcontract : ContractingWith k (hmaps.restrict G F F) := ⟨hk_lt, hlip_G⟩
  have hvp_iff_fix : ∀ x, IsViscosityVPSol C f T x ↔ G x = x := by
    intro x
    rw [isViscosityVPSol_iff_isVariationalInequalitySol,
      GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
        hFix_ne hF_closed.isComplete hF_conv zero_lt_one,
      ← metricProj_def F hFix_ne hF_closed hF_conv]
    simp only [one_smul, sub_sub_cancel]
    rfl
  have ⟨z₀, hz₀⟩ := hFix_ne
  obtain ⟨q, -, hq_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hF_closed.isComplete hmaps hz₀ (edist_ne_top z₀ (G z₀))
  have hq_vp : IsViscosityVPSol C f T q := (hvp_iff_fix q).mpr hq_fix
  exact ⟨q, hq_vp, fun y hy ↦ eq_of_isViscosityVPSol hα₁ hf_lip hy hq_vp⟩

/-- Under the standing hypotheses of Moudafi's viscosity problem, `viscosityVPSol C f T` satisfies
`IsViscosityVPSol C f T`. -/
theorem isViscosityVPSol_viscosityVPSol {C : Set H} {f T : H → H} {α : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty) :
    IsViscosityVPSol C f T (viscosityVPSol C f T) := by
  classical
  obtain ⟨q, hq, -⟩ := existsUnique_isViscosityVPSol hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip hFix_ne
  have hex : ∃ q', IsViscosityVPSol C f T q' := ⟨q, hq⟩
  rw [viscosityVPSol_def, dite_eq_left hex]
  exact hex.choose_spec

end ViscosityVPComplete

end Papers.arxiv_2211_06948

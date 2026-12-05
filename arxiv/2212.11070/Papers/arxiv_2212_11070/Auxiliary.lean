module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11070.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Auxiliary Statements and Shared Geometric Lemmas

This module formalizes Section 6 (`Auxiliary statements`, `main.tex:448-507`) together with
shared geometric, topological, and continuity lemmas on simplices, barycentric coordinates,
the metric projection `projU`, and the global optimal recovery spline operator `optimalGlobalAlg`.

## Main declarations

- `lemma_distconv_closed`, `lemma_distconv`: Lemma `distconv` (`main.tex:455`), existence,
  uniqueness, and variational characterization of the closest point in a closed/compact convex set.
- `lemma_phiLip`, `lipschitzWith_projU`, `continuous_projU`: Lemma `phiLip` (`main.tex:463`),
  `1`-Lipschitz continuity of the metric projection `projU`.
- `prop_W2`, `prop_W2_univ`: Proposition `W2` (`main.tex:491`), `C¹` functions with `1`-Lipschitz
  gradient on a convex set with nonempty interior belong to `W²`.
- `nonempty_interior_simplexSet`, `uniqueDiffOn_of_convex_superset_simplex`,
  `existsUnique_openFaceU_mem`, `projU_vertex`, `isAdmissibleDomain_univ`, `optimalGlobalAlg`.
-/

public section

namespace Papers.arxiv_2212_11070

noncomputable section

open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Lemma `distconv` (`main.tex:455`) -/

/-- Closed-convex version of Lemma `distconv` (`main.tex:455`, remark at `main.tex:1130`):
for a nonempty closed convex set `K ⊆ ℝ^d` and `x ∈ ℝ^d`, there is a unique closest point
`y ∈ K`, and `y ∈ K` is closest to `x` iff `⟪x - y, z - y⟫ ≤ 0` for all `z ∈ K`. -/
theorem lemma_distconv_closed {K : Set (E d)} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : E d) :
    (∃! y : E d, y ∈ K ∧ ∀ z ∈ K, ‖x - y‖ ≤ ‖x - z‖) ∧
    (∀ y ∈ K, (∀ z ∈ K, ⟪x - y, z - y⟫ ≤ 0) ↔ ∀ z ∈ K, ‖x - y‖ ≤ ‖x - z‖) := by
  have hchar : ∀ y ∈ K, (∀ z ∈ K, ⟪x - y, z - y⟫ ≤ 0) ↔ ∀ z ∈ K, ‖x - y‖ ≤ ‖x - z‖ := by
    intro y hy
    constructor
    · intro hinner z hz
      have hsq : ‖x - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
        have hdecomp : x - z = (x - y) - (z - y) := by abel
        have hnorm : ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, z - y⟫ + ‖z - y‖ ^ 2 := by
          rw [hdecomp, norm_sub_sq_real]
        have h1 : ⟪x - y, z - y⟫ ≤ 0 := hinner z hz
        have h2 : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
        linarith
      nlinarith [norm_nonneg (x - y), norm_nonneg (x - z)]
    · intro hmin z hz
      have hne_sub : Nonempty K := hKne.to_subtype
      have hbdd : BddBelow (Set.range fun w : K ↦ ‖x - (w : E d)‖) :=
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      have hinf : ‖x - y‖ = ⨅ w : K, ‖x - (w : E d)‖ := by
        apply le_antisymm
        · exact le_ciInf fun w ↦ hmin w.1 w.2
        · exact ciInf_le hbdd ⟨y, hy⟩
      have huniq := existsUnique_convexProjection hKne hKcl hKconv x
      have hy_eq : y = convexProjection K x :=
        huniq.unique ⟨hy, hinf⟩
          ⟨convexProjection_mem hKne hKcl hKconv x,
            convexProjection_norm_sub_eq_iInf hKne hKcl hKconv x⟩
      rw [hy_eq]
      exact convexProjection_inner_le_zero hKne hKcl hKconv x hz
  refine ⟨?_, hchar⟩
  refine ⟨convexProjection K x, ⟨convexProjection_mem hKne hKcl hKconv x, ?_⟩, ?_⟩
  · exact (hchar _ (convexProjection_mem hKne hKcl hKconv x)).1
      (fun z hz ↦ convexProjection_inner_le_zero hKne hKcl hKconv x hz)
  · rintro y ⟨hy, hmin⟩
    have hinner := (hchar y hy).2 hmin
    exact ((convexProjection_eq_iff_inner_le_zero hKne hKcl hKconv x y).2 ⟨hy, hinner⟩).symm

/-- Lemma `distconv` (`main.tex:455`): for a nonempty compact convex set `K ⊆ ℝ^d` and
`x ∈ ℝ^d`, there is a unique point `y ∈ K` closest to `x`, characterized by the variational
inequality `⟪x - y, z - y⟫ ≤ 0` for all `z ∈ K`. -/
theorem lemma_distconv {K : Set (E d)} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (x : E d) :
    (∃! y : E d, y ∈ K ∧ ∀ z ∈ K, ‖x - y‖ ≤ ‖x - z‖) ∧
    (∀ y ∈ K, (∀ z ∈ K, ⟪x - y, z - y⟫ ≤ 0) ↔ ∀ z ∈ K, ‖x - y‖ ≤ ‖x - z‖) :=
  lemma_distconv_closed hKne hKcomp.isClosed hKconv x

/-! ### Lemma `phiLip` (`main.tex:463`) -/

/-- Lemma `phiLip` (`main.tex:463`): the metric projection `φ = projU T` is `1`-Lipschitz on
`ℝ^d`. -/
theorem lemma_phiLip (T : SimplexD d) (x y : E d) :
    ‖projU T x - projU T y‖ ≤ ‖x - y‖ := by
  have hx : ⟪x - projU T x, projU T y - projU T x⟫ ≤ 0 :=
    projU_inner_le_zero T x (projU_mem T y)
  have hy : ⟪y - projU T y, projU T x - projU T y⟫ ≤ 0 :=
    projU_inner_le_zero T y (projU_mem T x)
  have h1 : ⟪projU T x - x, projU T x - projU T y⟫ ≤ 0 := by
    have : ⟪projU T x - x, projU T x - projU T y⟫ = ⟪x - projU T x, projU T y - projU T x⟫ := by
      have ha : projU T x - x = -(x - projU T x) := by abel
      have hb : projU T x - projU T y = -(projU T y - projU T x) := by abel
      rw [ha, hb, inner_neg_left, inner_neg_right, neg_neg]
    linarith
  have hsum : ‖projU T x - projU T y‖ ^ 2 ≤ ⟪x - y, projU T x - projU T y⟫ := by
    have hdiff : (projU T x - projU T y) - (x - y) = (projU T x - x) + (y - projU T y) := by abel
    have hnn : ⟪(projU T x - projU T y) - (x - y), projU T x - projU T y⟫ ≤ 0 := by
      rw [hdiff, inner_add_left]
      linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hnn
    linarith
  have hcs : ⟪x - y, projU T x - projU T y⟫ ≤ ‖x - y‖ * ‖projU T x - projU T y‖ :=
    real_inner_le_norm (x - y) (projU T x - projU T y)
  have hsq : ‖projU T x - projU T y‖ ^ 2 ≤ ‖x - y‖ * ‖projU T x - projU T y‖ := le_trans hsum hcs
  by_cases h0 : ‖projU T x - projU T y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖projU T x - projU T y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- `projU T` is `LipschitzWith 1`. -/
theorem lipschitzWith_projU (T : SimplexD d) : LipschitzWith 1 (projU T) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm] using lemma_phiLip T x y

/-- `projU T` is continuous on `ℝ^d`. -/
theorem continuous_projU (T : SimplexD d) : Continuous (projU T) :=
  (lipschitzWith_projU T).continuous

/-! ### Proposition `W2` (`main.tex:491`) -/

/-- Directional derivative along a line segment inside a convex set `K` for a `C¹` function `f`. -/
lemma hasDerivWithinAt_line_of_contDiffOn {K : Set (E d)} (hK : Convex ℝ K)
    {f : E d → ℝ} (hf : ContDiffOn ℝ 1 f K)
    {x y : E d} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ‖y - x‖) :
    HasDerivWithinAt (fun s : ℝ ↦ f (x + (s / ‖y - x‖) • (y - x)))
      ⟪gradientWithin f K (x + (t / ‖y - x‖) • (y - x)), (1 / ‖y - x‖) • (y - x)⟫
      (Set.Icc (0 : ℝ) ‖y - x‖) t := by
  set r : ℝ := ‖y - x‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  set γ : ℝ → E d := fun s ↦ x + (s / r) • (y - x)
  have hmaps : Set.MapsTo γ (Set.Icc (0 : ℝ) r) K := by
    intro s hs
    have h0 : 0 ≤ s / r := div_nonneg hs.1 hr.le
    have h1 : s / r ≤ 1 := (div_le_one hr).2 hs.2
    have hcomb : γ s = (1 - s / r) • x + (s / r) • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hK hx hy (sub_nonneg.2 h1) h0 (by ring)
  have hγ_mem : γ t ∈ K := hmaps ht
  have hdiff_f : DifferentiableWithinAt ℝ f K (γ t) :=
    (hf.differentiableOn one_ne_zero) (γ t) hγ_mem
  have hgrad_f : HasGradientWithinAt f (gradientWithin f K (γ t)) K (γ t) :=
    hdiff_f.hasGradientWithinAt
  have hderiv_γ : HasDerivWithinAt γ ((1 / r) • (y - x)) (Set.Icc (0 : ℝ) r) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t :=
      HasDerivAt.div_const (hasDerivAt_id t) r
    have h2 : HasDerivAt (fun s : ℝ ↦ (s / r) • (y - x)) ((1 / r) • (y - x)) t :=
      HasDerivAt.smul_const h1 (y - x)
    exact (HasDerivAt.const_add x h2).hasDerivWithinAt
  have hcomp :=
    HasFDerivWithinAt.comp_hasDerivWithinAt t hgrad_f.hasFDerivWithinAt hderiv_γ hmaps
  rw [InnerProductSpace.toDual_apply_apply] at hcomp
  exact hcomp

/-- Proposition `W2` (`main.tex:491`): if `K ⊆ ℝ^d` is convex, `f ∈ C¹(K)`, and `∇f` is
`1`-Lipschitz on `K`, then `f ∈ W²(K)`. -/
theorem prop_W2 {K : Set (E d)} (hK : Convex ℝ K)
    {f : E d → ℝ} (hf : ContDiffOn ℝ 1 f K)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, ‖gradientWithin f K x - gradientWithin f K y‖ ≤ ‖x - y‖) :
    f ∈ W2Class K := by
  rw [mem_W2Class_iff]
  refine ⟨hf, fun x hx y hy hxy ↦ ?_⟩
  set r : ℝ := ‖y - x‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  set g : ℝ → ℝ := fun s ↦ f (x + (s / r) • (y - x))
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivWithinAt g
        ⟪gradientWithin f K (x + (t / r) • (y - x)), (1 / r) • (y - x)⟫
        (Set.Icc (0 : ℝ) r) t :=
    fun t ht ↦ hasDerivWithinAt_line_of_contDiffOn hK hf hx hy hxy ht
  have huniqIcc : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
  rw [mem_W2Infty_iff]
  refine ⟨fun t ht ↦ (hg_deriv t ht).differentiableWithinAt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hd₁ : derivWithin g (Set.Icc (0 : ℝ) r) t₁ =
      ⟪gradientWithin f K (x + (t₁ / r) • (y - x)), (1 / r) • (y - x)⟫ :=
    (hg_deriv t₁ ht₁).derivWithin (huniqIcc t₁ ht₁)
  have hd₂ : derivWithin g (Set.Icc (0 : ℝ) r) t₂ =
      ⟪gradientWithin f K (x + (t₂ / r) • (y - x)), (1 / r) • (y - x)⟫ :=
    (hg_deriv t₂ ht₂).derivWithin (huniqIcc t₂ ht₂)
  rw [hd₁, hd₂, ← inner_sub_left]
  set p₁ : E d := x + (t₁ / r) • (y - x)
  set p₂ : E d := x + (t₂ / r) • (y - x)
  have hp₁ : p₁ ∈ K := by
    have hcomb : p₁ = (1 - t₁ / r) • x + (t₁ / r) • y := by
      simp only [p₁, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hK hx hy (sub_nonneg.2 ((div_le_one hr).2 ht₁.2)) (div_nonneg ht₁.1 hr.le) (by ring)
  have hp₂ : p₂ ∈ K := by
    have hcomb : p₂ = (1 - t₂ / r) • x + (t₂ / r) • y := by
      simp only [p₂, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hK hx hy (sub_nonneg.2 ((div_le_one hr).2 ht₂.2)) (div_nonneg ht₂.1 hr.le) (by ring)
  have hunit : ‖(1 / r) • (y - x)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hr), one_div_mul_cancel hr.ne']
  have hdiff : p₁ - p₂ = ((t₁ - t₂) / r) • (y - x) := by
    simp only [p₁, p₂]
    rw [sub_div, sub_smul]
    abel
  have hnorm_diff : ‖p₁ - p₂‖ = |t₁ - t₂| := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
  calc |⟪gradientWithin f K p₁ - gradientWithin f K p₂, (1 / r) • (y - x)⟫|
      ≤ ‖gradientWithin f K p₁ - gradientWithin f K p₂‖ * ‖(1 / r) • (y - x)‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖gradientWithin f K p₁ - gradientWithin f K p₂‖ := by rw [hunit, mul_one]
    _ ≤ ‖p₁ - p₂‖ := hLip p₁ hp₁ p₂ hp₂
    _ = |t₁ - t₂| := hnorm_diff

/-- Specialization of Proposition `W2` to `K = Set.univ` with global `ContDiff ℝ 1` and
`gradient`. -/
theorem prop_W2_univ {f : E d → ℝ} (hf : ContDiff ℝ 1 f)
    (hLip : ∀ x y : E d, ‖gradient f x - gradient f y‖ ≤ ‖x - y‖) :
    f ∈ W2Class (Set.univ : Set (E d)) := by
  apply prop_W2 convex_univ hf.contDiffOn
  intro x _ y _
  simpa [gradientWithin_univ] using hLip x y

/-! ### Shared simplex, barycentric, interior, and `projU` API -/

/-- Barycentric coordinates are continuous on `ℝ^d`. -/
theorem continuous_baryCoord (T : SimplexD d) (i : Fin (d + 1)) :
    Continuous (baryCoord T i) := by
  have h : (baryCoord T i : E d → ℝ) =
      fun x ↦ (baryCoord T i).linear (x - 0) + baryCoord T i 0 := by
    ext x
    have := (baryCoord T i).map_vadd (0 : E d) x
    simpa [vadd_eq_add, add_comm] using this
  rw [h]
  exact ((baryCoord T i).linear.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)).add continuous_const

/-- Half-simplex barycentric coordinates `b_i` are continuous on `ℝ^d`. -/
theorem continuous_halfBaryCoord (T : SimplexD d) (i : Fin (d + 1)) :
    Continuous (halfBaryCoord T i) := by
  rw [halfBaryCoord_def]
  exact continuous_baryCoord (halfSimplex T) i

/-- The open top face `D_Σ` is open in `ℝ^d`. -/
theorem isOpen_openFaceT_univ (T : SimplexD d) :
    IsOpen (openFaceT T Finset.univ) := by
  have h : openFaceT T Finset.univ = ⋂ i : Fin (d + 1), {x | 0 < baryCoord T i x} := by
    ext x
    simp [openFaceT_def]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_baryCoord T i)

/-- Every open face `D_I` is contained in `simplexSet T`. -/
theorem openFaceT_subset_simplexSet (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceT T I ⊆ simplexSet T := by
  intro x hx
  rw [mem_openFaceT_iff] at hx
  rw [mem_simplexSet_iff]
  intro i
  by_cases hi : i ∈ I
  · exact (hx.1 i hi).le
  · exact (hx.2 i hi).ge

/-- The open top face `D_Σ` is nonempty (contains the barycenter of `T`). -/
theorem nonempty_openFaceT_univ (T : SimplexD d) :
    (openFaceT T Finset.univ).Nonempty := by
  set c : ℝ := (d + 1 : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (by positivity)
  set w : Fin (d + 1) → ℝ := fun _ ↦ c
  have hw : ∑ i : Fin (d + 1), w i = 1 := by
    simp [w, c, mul_inv_cancel₀ (by positivity : (d + 1 : ℝ) ≠ 0)]
  refine ⟨∑ i : Fin (d + 1), w i • T.points i, ?_⟩
  rw [mem_openFaceT_iff]
  refine ⟨fun i _ ↦ ?_, fun i hi ↦ absurd (Finset.mem_univ i) hi⟩
  rw [baryCoord_sum_smul T hw i]
  exact hc_pos

/-- Every non-degenerate `d`-simplex in `ℝ^d` has nonempty interior. -/
theorem nonempty_interior_simplexSet (T : SimplexD d) :
    (interior (simplexSet T)).Nonempty :=
  (nonempty_openFaceT_univ T).mono
    (interior_maximal (openFaceT_subset_simplexSet T Finset.univ) (isOpen_openFaceT_univ T))

/-- The half-simplex `U` has nonempty interior. -/
theorem nonempty_interior_halfSimplexSet (T : SimplexD d) :
    (interior (halfSimplexSet T)).Nonempty := by
  rw [halfSimplexSet_def, ← simplexSet_def]
  exact nonempty_interior_simplexSet (halfSimplex T)

/-- Any convex set `P` containing a non-degenerate simplex `T` has nonempty interior and
`UniqueDiffOn ℝ P`. -/
theorem uniqueDiffOn_of_convex_superset_simplex (T : SimplexD d) {P : Set (E d)}
    (hP : Convex ℝ P) (hTP : simplexSet T ⊆ P) :
    UniqueDiffOn ℝ P :=
  uniqueDiffOn_convex hP ((nonempty_interior_simplexSet T).mono (interior_mono hTP))

/-- Vertices of `T` belong to `simplexSet T`. -/
theorem vertex_mem_simplexSet (T : SimplexD d) (i : Fin (d + 1)) :
    T.points i ∈ simplexSet T := by
  rw [mem_simplexSet_iff]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [baryCoord_apply_ne T hji]

/-- Vertices of `U` belong to `halfSimplexSet T`. -/
theorem halfVertex_mem_halfSimplexSet (T : SimplexD d) (i : Fin (d + 1)) :
    (halfSimplex T).points i ∈ halfSimplexSet T := by
  rw [halfSimplexSet_def, ← simplexSet_def]
  exact vertex_mem_simplexSet (halfSimplex T) i

/-- Difference of two vertices of `U` equals half the difference of the corresponding vertices of
`T`. -/
lemma halfSimplex_points_sub (T : SimplexD d) (i j : Fin (d + 1)) :
    (halfSimplex T).points i - (halfSimplex T).points j =
      (1 / 2 : ℝ) • (T.points i - T.points j) := by
  simp only [halfSimplex_points, smul_add, smul_sub]
  abel

/-- Every vertex of `T` lies at distance `T.circumradius` from `T.circumcenter`. -/
lemma norm_vertex_sub_circumcenter (T : SimplexD d) (i : Fin (d + 1)) :
    ‖T.points i - T.circumcenter‖ = T.circumradius := by
  rw [← dist_eq_norm]
  exact T.dist_circumcenter_eq_circumradius i

/-- Symmetric form `‖c - v_i‖ = R`. -/
lemma norm_circumcenter_sub_vertex (T : SimplexD d) (i : Fin (d + 1)) :
    ‖T.circumcenter - T.points i‖ = T.circumradius := by
  rw [norm_sub_rev]
  exact norm_vertex_sub_circumcenter T i

/-- `halfSimplexSet T` is the image of `simplexSet T` under `halfMap T.circumcenter`. -/
theorem halfSimplexSet_eq_image_halfMap (T : SimplexD d) :
    halfSimplexSet T = halfMap T.circumcenter '' simplexSet T := by
  ext y
  constructor
  · intro hy
    refine ⟨(2 : ℝ) • y - T.circumcenter, ?_, ?_⟩
    · rw [mem_simplexSet_iff]
      intro i
      have hmap : halfMap T.circumcenter ((2 : ℝ) • y - T.circumcenter) = y := by
        simp only [halfMap_apply, add_sub_cancel, smul_smul]
        norm_num
      have hb := halfBaryCoord_halfMap T i ((2 : ℝ) • y - T.circumcenter)
      rw [hmap] at hb
      rw [← hb]
      exact (mem_halfSimplexSet_iff T).1 hy i
    · simp only [halfMap_apply, add_sub_cancel, smul_smul]
      norm_num
  · rintro ⟨x, hx, rfl⟩
    rw [mem_halfSimplexSet_iff]
    intro i
    rw [halfBaryCoord_halfMap]
    exact (mem_simplexSet_iff T).1 hx i

/-- `openFaceU T I` is the image of `openFaceT T I` under `halfMap T.circumcenter`. -/
theorem openFaceU_eq_image_halfMap (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceU T I = halfMap T.circumcenter '' openFaceT T I := by
  ext y
  constructor
  · intro hy
    rw [mem_openFaceU_iff] at hy
    refine ⟨(2 : ℝ) • y - T.circumcenter, ?_, ?_⟩
    · have hmap : halfMap T.circumcenter ((2 : ℝ) • y - T.circumcenter) = y := by
        simp only [halfMap_apply, add_sub_cancel, smul_smul]; norm_num
      rw [mem_openFaceT_iff]
      constructor
      · intro i hi
        have hb := halfBaryCoord_halfMap T i ((2 : ℝ) • y - T.circumcenter)
        rw [hmap] at hb
        rw [← hb]
        exact hy.1 i hi
      · intro i hi
        have hb := halfBaryCoord_halfMap T i ((2 : ℝ) • y - T.circumcenter)
        rw [hmap] at hb
        rw [← hb]
        exact hy.2 i hi
    · simp only [halfMap_apply, add_sub_cancel, smul_smul]; norm_num
  · rintro ⟨x, hx, rfl⟩
    rw [mem_openFaceT_iff] at hx
    rw [mem_openFaceU_iff]
    exact ⟨fun i hi ↦ by rw [halfBaryCoord_halfMap]; exact hx.1 i hi,
      fun i hi ↦ by rw [halfBaryCoord_halfMap]; exact hx.2 i hi⟩

/-- If `x ∈ U`, then `projU T x = x`. -/
theorem projU_eq_self_of_mem (T : SimplexD d) {x : E d} (hx : x ∈ halfSimplexSet T) :
    projU T x = x := by
  rw [projU_eq_iff]
  exact ⟨hx, fun z _ ↦ by simp⟩

/-- At every vertex `v_i` of `T`, the closest point in `U` is `u_i = (c + v_i) / 2`
(`main.tex:835`). -/
theorem projU_vertex (T : SimplexD d) (i : Fin (d + 1)) :
    projU T (T.points i) = (halfSimplex T).points i := by
  rw [projU_eq_iff]
  refine ⟨halfVertex_mem_halfSimplexSet T i, fun z hz ↦ ?_⟩
  have h1 : T.points i - (halfSimplex T).points i =
      (1 / 2 : ℝ) • (T.points i - T.circumcenter) := by
    simp only [halfSimplex_points, smul_add, smul_sub]
    ext k
    simp
    ring
  have h2 : z - (halfSimplex T).points i =
      (z - T.circumcenter) - (1 / 2 : ℝ) • (T.points i - T.circumcenter) := by
    simp only [halfSimplex_points, smul_add, smul_sub]
    ext k
    simp
    ring
  have hz_ball : ‖z - T.circumcenter‖ ≤ T.circumradius / 2 := by
    have hz_eq : z - T.circumcenter =
        ∑ j : Fin (d + 1), halfBaryCoord T j z • ((halfSimplex T).points j - T.circumcenter) := by
      have hsum := sum_halfBaryCoord_smul T z
      have h1sum := sum_halfBaryCoord T z
      calc z - T.circumcenter
          = (∑ j, halfBaryCoord T j z • (halfSimplex T).points j) -
            (∑ j, halfBaryCoord T j z) • T.circumcenter := by rw [hsum, h1sum, one_smul]
        _ = ∑ j, halfBaryCoord T j z • ((halfSimplex T).points j - T.circumcenter) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            congr 1; ext j; rw [smul_sub]
    rw [hz_eq]
    calc ‖∑ j : Fin (d + 1),
            halfBaryCoord T j z • ((halfSimplex T).points j - T.circumcenter)‖
        ≤ ∑ j : Fin (d + 1),
            ‖halfBaryCoord T j z • ((halfSimplex T).points j - T.circumcenter)‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin (d + 1), halfBaryCoord T j z * (T.circumradius / 2) := by
          congr 1; ext j
          have hnn : 0 ≤ halfBaryCoord T j z := (mem_halfSimplexSet_iff T).1 hz j
          have hpt : (halfSimplex T).points j - T.circumcenter =
              (1 / 2 : ℝ) • (T.points j - T.circumcenter) := by
            simp only [halfSimplex_points, smul_add, smul_sub]
            ext k; simp; ring
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, hpt, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            norm_vertex_sub_circumcenter]
          ring
      _ = (∑ j : Fin (d + 1), halfBaryCoord T j z) * (T.circumradius / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = T.circumradius / 2 := by rw [sum_halfBaryCoord, one_mul]
  rw [h1, h2, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, real_inner_self_eq_norm_sq, norm_vertex_sub_circumcenter]
  have hcs : ⟪T.points i - T.circumcenter, z - T.circumcenter⟫ ≤
      ‖T.points i - T.circumcenter‖ * ‖z - T.circumcenter‖ := real_inner_le_norm _ _
  rw [norm_vertex_sub_circumcenter] at hcs
  have hR : 0 ≤ T.circumradius := T.circumradius_nonneg
  nlinarith

/-- The active index set `I` of a point `y ∈ U`: indices with strictly positive `U`-barycentric
coordinate. -/
def activeFace (T : SimplexD d) (y : E d) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦ 0 < halfBaryCoord T i y

/-- Definitional unfolding of `activeFace`. -/
lemma activeFace_def (T : SimplexD d) (y : E d) :
    activeFace T y = Finset.univ.filter fun i ↦ 0 < halfBaryCoord T i y := by rfl

/-- Every point `y ∈ U` lies in `openFaceU T (activeFace T y)` with `activeFace T y` nonempty. -/
theorem mem_openFaceU_activeFace (T : SimplexD d) {y : E d} (hy : y ∈ halfSimplexSet T) :
    (activeFace T y).Nonempty ∧ y ∈ openFaceU T (activeFace T y) := by
  have hnonneg : ∀ i, 0 ≤ halfBaryCoord T i y := (mem_halfSimplexSet_iff T).1 hy
  have hmem : y ∈ openFaceU T (activeFace T y) := by
    rw [mem_openFaceU_iff]
    refine ⟨fun i hi ↦ (Finset.mem_filter.1 hi).2, fun i hi ↦ ?_⟩
    have hle : halfBaryCoord T i y ≤ 0 := by
      by_contra hlt
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hlt⟩)
    exact le_antisymm hle (hnonneg i)
  refine ⟨?_, hmem⟩
  rw [mem_openFaceU_iff] at hmem
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsum0 : ∑ i : Fin (d + 1), halfBaryCoord T i y = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hmem.2 i (by simp [hempty])
  linarith [sum_halfBaryCoord T y]

/-- The open faces `G_I` are pairwise disjoint: if `y ∈ G_I` and `y ∈ G_J`, then `I = J`. -/
theorem openFaceU_eq_of_mem (T : SimplexD d) {I J : Finset (Fin (d + 1))} {y : E d}
    (hI : y ∈ openFaceU T I) (hJ : y ∈ openFaceU T J) : I = J := by
  rw [mem_openFaceU_iff] at hI hJ
  ext i
  constructor
  · intro hi
    by_contra hni
    linarith [hI.1 i hi, hJ.2 i hni]
  · intro hi
    by_contra hni
    linarith [hJ.1 i hi, hI.2 i hni]

/-- Every point `y ∈ U` belongs to a unique `openFaceU T I` (necessarily with `I.Nonempty`). -/
theorem existsUnique_openFaceU_mem (T : SimplexD d) {y : E d} (hy : y ∈ halfSimplexSet T) :
    ∃! I : Finset (Fin (d + 1)), I.Nonempty ∧ y ∈ openFaceU T I :=
  ⟨activeFace T y, mem_openFaceU_activeFace T hy,
    fun _ hJ ↦ openFaceU_eq_of_mem T hJ.2 (mem_openFaceU_activeFace T hy).2⟩

/-- `ℝ^d = Set.univ` is always an admissible domain for any non-degenerate simplex `T`
(`main.tex:235`). -/
theorem isAdmissibleDomain_univ (T : SimplexD d) :
    IsAdmissibleDomain T (Set.univ : Set (E d)) := by
  rw [isAdmissibleDomain_def]
  exact ⟨convex_univ, Set.subset_univ _, fun _ _ _ _ _ _ ↦ Set.mem_univ _⟩

/-- For every information vector `v`, `optimalSplineOfInfo T v` is continuous on `ℝ^d`. -/
theorem continuous_optimalSplineOfInfo (T : SimplexD d) (v : InfoVec d) :
    Continuous (optimalSplineOfInfo T v) := by
  have hfun : optimalSplineOfInfo T v = fun w ↦
      ∑ i : Fin (d + 1), halfBaryCoord T i (projU T w) *
        (v.1 i + ⟪v.2 i, w - projU T w + (1 / 2 : ℝ) • (T.circumcenter - T.points i)⟫) := by
    ext w; exact optimalSplineOfInfo_def T v w
  rw [hfun]
  have hterm : ∀ i : Fin (d + 1), Continuous (fun w : E d ↦
      halfBaryCoord T i (projU T w) *
        (v.1 i + ⟪v.2 i, w - projU T w + (1 / 2 : ℝ) • (T.circumcenter - T.points i)⟫)) := by
    intro i
    refine ((continuous_halfBaryCoord T i).comp (continuous_projU T)).mul ?_
    refine continuous_const.add ?_
    exact continuous_const.inner ((continuous_id.sub (continuous_projU T)).add continuous_const)
  induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih

/-- The global recovery algorithm `Φ* : ℝ^{(d+1)^2} → C(P, ℝ)` producing the continuous
pointwise-optimal spline `p_f` restricted to `P` (`main.tex:308`). -/
def optimalGlobalAlg (T : SimplexD d) (P : Set (E d)) (v : InfoVec d) : C(P, ℝ) :=
  ⟨fun w : P ↦ optimalSplineOfInfo T v w,
    (continuous_optimalSplineOfInfo T v).comp continuous_subtype_val⟩

/-- Definitional unfolding of `optimalGlobalAlg`. -/
lemma optimalGlobalAlg_def (T : SimplexD d) (P : Set (E d)) (v : InfoVec d) :
    optimalGlobalAlg T P v =
      ⟨fun w : P ↦ optimalSplineOfInfo T v w,
        (continuous_optimalSplineOfInfo T v).comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `optimalGlobalAlg`. -/
@[simp]
lemma optimalGlobalAlg_apply (T : SimplexD d) (P : Set (E d)) (v : InfoVec d) (w : P) :
    optimalGlobalAlg T P v w = optimalSplineOfInfo T v w := by rfl

end

end Papers.arxiv_2212_11070

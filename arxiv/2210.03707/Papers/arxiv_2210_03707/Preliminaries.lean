module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Man Shun Ma, Yuan Shyong Ooi, Juncheol
   Pyo, "Rigidity results for mean curvature flow graphical translators moving in non-graphical
   direction", arXiv:2210.03707v1, https://arxiv.org/abs/2210.03707v1, DOI:
   https://doi.org/10.1090/proc/16546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TranslatingSoliton.Entropy
public import PaperLib.Geometry.TranslatingSoliton.Examples
public import PaperLib.Geometry.TranslatingSoliton.StructuralPDE

/-!
# Section 1 Examples and Section 2 Preliminaries for `arXiv:2210.03707v1`

Formalization under standard Lean axioms of the introductory examples and Section 2 preliminaries
from Ma–Ooi–Pyo (`arXiv:2210.03707v1`), all placed inside `namespace Papers.arxiv_2210_03707`:

1. **Introductory graphical translator examples**:
   - `section_1_vertical_translator_strictly_meanConvex`: strict mean-convexity of upward vertical
     graphical translators.
   - `section_1_grimReaper_is_vertical_translator`: the grim reaper curve and its Euclidean
     products as complete non-affine vertical graphical translators.
   - `section_1_tiltedGrimReaper_is_vertical_translator`: the tilted grim reaper family for
     `θ ∈ (0, π / 2)` as complete non-affine vertical graphical translators.
   - `section_1_minimal_product_horizontal_translator`: Cartesian product of an entire smooth
     minimal graph with `ℝ` as a static entire horizontal graphical translator.
2. **Colding–Minicozzi entropy under parabolic rescaling (Eq. (2.3))**:
   - `eq_2_3_entropy_parabolic_rescaling`: `λ(Σ^δ_t) = λ(Σ_t) = λ(Σ)` for every `δ > 0` and
     `t ∈ ℝ`.
3. **Extrinsic Euclidean area growth from finite entropy (Lemma 2.1 and Eq. (2.4))**:
   - `lemma_2_1_area_growth_ennreal`, `lemma_2_1_area_growth_explicit`,
     `lemma_2_1_area_growth_of_finite_entropy`, `lemma_2_1_area_growth_gt_one`, and
     `eq_2_4_rescaled_area_growth_2d`.
4. **Bounded-domain non-existence for non-vertical graphical translators (Proposition 2.2)**:
   - `proposition_2_2_no_bounded_domain_nonvertical_translator` (extrinsic completeness),
     `proposition_2_2_no_bounded_domain_nonvertical_translator_of_isClosed`, and
     `proposition_2_2_no_bounded_domain_nonvertical_translator_of_isProperMap`.
5. **Joint non-vacuity witnesses**:
   - `tiltedPlane_oblique_translator_entropy_witness`: a concrete tilted plane moving in an
     oblique non-vertical, non-horizontal direction with unit entropy `λ(Σ) = 1 ≠ ⊤`, jointly
     instantiating Eq. (2.3), Lemma 2.1, and Eq. (2.4).
   - `rotatedGrimReaper_nonvertical_translator_witness`: a concrete non-affine, complete,
     strictly mean-convex non-vertical graphical translating surface in `ℝ³`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti TranslatingSoliton
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2210_03707

/-! ### Part 1: Explicit graphical translator examples -/

section ExplicitExamples

/-- Every upward vertical graphical translating soliton (`T = e_{n+1}`) is strictly mean-convex
at every point of its open domain. -/
theorem section_1_vertical_translator_strictly_meanConvex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω (EuclideanSpace.single (Fin.last n) (1 : ℝ)) u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 < graphMeanCurvature u x :=
  graphMeanCurvature_pos_of_isGraphicalTranslatorOn_vertical hu hx

/-- The grim reaper curve (`n = 0`, domain `(-π / 2, π / 2)`) and its Euclidean products
`Γ_gr × ℝⁿ` (`n ≥ 1`) are complete, non-affine vertical graphical translating solitons. -/
theorem section_1_grimReaper_is_vertical_translator (n : ℕ) :
    IsGraphicalTranslatorOn (grimReaperSlab n)
      (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) (grimReaperFun (n := n)) ∧
    IsClosed (graphImmersion (grimReaperFun (n := n)) '' grimReaperSlab n) ∧
    IsIntrinsicCompleteGraphOn (grimReaperSlabOpen n) (grimReaperFun (n := n))
      (contDiffOn_grimReaperFun n) ∧
    ¬ IsAffineGraphFunOn (grimReaperSlab n) (grimReaperFun (n := n)) :=
  ⟨isGraphicalTranslatorOn_grimReaperFun n, isClosed_image_grimReaperFun n,
    isIntrinsicCompleteGraphOn_grimReaperFun n, not_isAffineGraphFunOn_grimReaperFun n⟩

/-- For every angle `θ ∈ (0, π / 2)`, the tilted grim reaper family on the open slab
`(-π / (2 cos θ), π / (2 cos θ)) × ℝ^{n+1}` (`n = 0` gives the tilted grim reaper surface in
`ℝ³`) consists of complete, non-affine vertical graphical translating solitons. -/
theorem section_1_tiltedGrimReaper_is_vertical_translator (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsGraphicalTranslatorOn (tiltedGrimReaperSlab n θ)
      (EuclideanSpace.single (Fin.last (n + 2)) (1 : ℝ)) (tiltedGrimReaperFun (n := n) θ) ∧
    IsClosed (graphImmersion (tiltedGrimReaperFun (n := n) θ) '' tiltedGrimReaperSlab n θ) ∧
    IsIntrinsicCompleteGraphOn (tiltedGrimReaperSlabOpen n θ) (tiltedGrimReaperFun (n := n) θ)
      (contDiffOn_tiltedGrimReaperFun n ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) ∧
    ¬ IsAffineGraphFunOn (tiltedGrimReaperSlab n θ) (tiltedGrimReaperFun (n := n) θ) := by
  have hθ' : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  exact ⟨isGraphicalTranslatorOn_tiltedGrimReaperFun n hθ',
    isClosed_image_tiltedGrimReaperFun n hθ',
    isIntrinsicCompleteGraphOn_tiltedGrimReaperFun n hθ',
    not_isAffineGraphFunOn_tiltedGrimReaperFun n hθ'⟩

/-- The Cartesian product of an entire smooth minimal graph in `ℝ^{k+1}` with `ℝ` yields an
entire horizontal graphical translating soliton in `ℝ^{k+2}` whose mean curvature vanishes
identically (hence static under mean curvature flow). -/
theorem section_1_minimal_product_horizontal_translator {k : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin k) → ℝ} (hu₀ : ContDiff ℝ (∞ : ℕ∞ω) u₀)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin k), graphMeanCurvature u₀ x = 0) :
    IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ))
      (cylindricalGraphLift (Nat.le_succ k) u₀) ∧
    IsNonVerticalDirection (EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ)) ∧
    (EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ)) (Fin.last (k + 1)) = 0 ∧
    ∀ x : EuclideanSpace ℝ (Fin (k + 1)),
      graphMeanCurvature (cylindricalGraphLift (Nat.le_succ k) u₀) x = 0 := by
  have hT_nonvert :
      IsNonVerticalDirection (EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ)) := by
    rw [isNonVerticalDirection_iff_horizontalProj_ne_zero]
    intro hzero
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v (Fin.last k)) hzero
    simp [horizontalProj_apply_coord] at hcoord
  have hT_horiz :
      (EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ)) (Fin.last (k + 1)) = 0 := by
    simp [Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last k))]
  refine ⟨isEntireGraphicalTranslator_cylindricalGraphLift hu₀ hmin, hT_nonvert, hT_horiz,
    fun x ↦ ?_⟩
  rw [graphMeanCurvature_cylindricalGraphLift (Nat.le_succ k)
    ((hu₀.of_le (by simp) : ContDiff ℝ 2 u₀).contDiffAt), hmin]

end ExplicitExamples

/-! ### Part 2: Colding–Minicozzi entropy under parabolic rescaling -/

section EntropyParabolicRescaling

/-- Invariance of Colding–Minicozzi entropy under translation along a translating family and under
parabolic rescaling: for every `S ⊆ ℝ^{n+1}`, direction `T ∈ ℝ^{n+1}`, scale `δ > 0`, and time
`t ∈ ℝ`, `λ(S^δ_t) = λ(S_t) = λ(S)`. -/
theorem eq_2_3_entropy_parabolic_rescaling {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (T : EuclideanSpace ℝ (Fin (n + 1))) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    hypersurfaceEntropy (parabolicRescaledTranslatorSlice S T δ t) =
        hypersurfaceEntropy ((fun p ↦ p + t • T) '' S) ∧
      hypersurfaceEntropy ((fun p ↦ p + t • T) '' S) = hypersurfaceEntropy S := by
  have htrans : hypersurfaceEntropy ((fun p ↦ p + t • T) '' S) = hypersurfaceEntropy S :=
    hypersurfaceEntropy_translate S (t • T)
  have hres : hypersurfaceEntropy (parabolicRescaledTranslatorSlice S T δ t) =
      hypersurfaceEntropy S :=
    hypersurfaceEntropy_parabolicRescaledTranslatorSlice S T hδ t
  exact ⟨hres.trans htrans.symm, htrans⟩

end EntropyParabolicRescaling

/-! ### Part 3: Extrinsic Euclidean area growth from finite entropy -/

section EntropyAreaGrowth

/-- Extrinsic Euclidean ball area growth bound in `ℝ≥0∞`: for every `S ⊆ ℝ^{n+1}` and `R > 0`,
`μHE[n](S ∩ B_R(0)) ≤ e^{1/4} (4π)^{n/2} Rⁿ λ(S)`. -/
theorem lemma_2_1_area_growth_ennreal {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) {R : ℝ} (hR : 0 < R) :
    μHE[n] (S ∩ Metric.ball 0 R) ≤
      ENNReal.ofReal (Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) * R ^ n) *
        hypersurfaceEntropy S :=
  measure_inter_ball_le_hypersurfaceEntropy S 0 hR

/-- Explicit real-valued extrinsic Euclidean ball area growth bound for any finite-entropy subset
`S ⊆ ℝ^{n+1}` and radius `R > 0`, with dimensional constant `C(n) = e^{1/4} (4π)^{n/2}`. -/
theorem lemma_2_1_area_growth_explicit {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hfin : hypersurfaceEntropy S ≠ ⊤)
    {R : ℝ} (hR : 0 < R) :
    (μHE[n] (S ∩ Metric.ball 0 R)).toReal ≤
      Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) *
        (hypersurfaceEntropy S).toReal * R ^ n := by
  have h := toReal_measure_inter_ball_le_of_hypersurfaceEntropy_ne_top hfin 0 hR
  linarith [h]

/-- Extrinsic Euclidean area growth from finite entropy: for any subset `S ⊆ ℝ^{n+1}` with
`λ(S) < ∞`, there exists a positive dimensional constant `C = e^{1/4} (4π)^{n/2}` such that
`(μHE[n](S ∩ B_R(0))).toReal ≤ C · λ(S).toReal · Rⁿ` for every `R > 0`. -/
theorem lemma_2_1_area_growth_of_finite_entropy {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hfin : hypersurfaceEntropy S ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ C = Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) ∧
      ∀ R : ℝ, 0 < R →
        (μHE[n] (S ∩ Metric.ball 0 R)).toReal ≤
          C * (hypersurfaceEntropy S).toReal * R ^ n := by
  refine ⟨Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2), by positivity, rfl,
    fun R hR ↦ lemma_2_1_area_growth_explicit hfin hR⟩

/-- Uniform dimensional-constant formulation of extrinsic Euclidean area growth for `R > 1`:
there exists `C = C(n) > 0` depending only on `n` such that every finite-entropy subset
`S ⊆ ℝ^{n+1}` satisfies `(μHE[n](S ∩ B_R(0))).toReal ≤ C · λ(S).toReal · Rⁿ` for all `R > 1`. -/
theorem lemma_2_1_area_growth_gt_one (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))), hypersurfaceEntropy S ≠ ⊤ →
        ∀ R : ℝ, 1 < R →
          (μHE[n] (S ∩ Metric.ball 0 R)).toReal ≤
            C * (hypersurfaceEntropy S).toReal * R ^ n :=
  ⟨Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2), by positivity,
    fun _ hfin _ hR ↦ lemma_2_1_area_growth_explicit hfin (zero_lt_one.trans hR)⟩

/-- Uniform quadratic extrinsic area growth for parabolically rescaled two-dimensional translator
slices in `ℝ³`: for every finite-entropy `S ⊆ ℝ³`, velocity `T ∈ ℝ³`, scale `δ > 0`, time `t ∈ ℝ`
(in particular every `t < 0`), and radius `R > 0`,
`(μHE[2](S^δ_t ∩ B_R(0))).toReal ≤ e^{1/4} (4π) λ(S).toReal R²`. -/
theorem eq_2_4_rescaled_area_growth_2d
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hfin : hypersurfaceEntropy S ≠ ⊤)
    (T : EuclideanSpace ℝ (Fin 3)) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    (μHE[2] (parabolicRescaledTranslatorSlice S T δ t ∩ Metric.ball 0 R)).toReal ≤
      Real.exp (1 / 4) * (4 * Real.pi) * (hypersurfaceEntropy S).toReal * R ^ 2 := by
  have hent : hypersurfaceEntropy (parabolicRescaledTranslatorSlice S T δ t) =
      hypersurfaceEntropy S :=
    (eq_2_3_entropy_parabolic_rescaling S T hδ t).1.trans
      (eq_2_3_entropy_parabolic_rescaling S T hδ t).2
  have hfin' : hypersurfaceEntropy (parabolicRescaledTranslatorSlice S T δ t) ≠ ⊤ := by
    rwa [hent]
  have hgrow := lemma_2_1_area_growth_explicit hfin' hR
  rw [hent] at hgrow
  have hexp : (4 * Real.pi) ^ (((2 : ℕ) : ℝ) / 2) = 4 * Real.pi := by
    norm_num
  simpa [hexp] using hgrow

end EntropyAreaGrowth

/-! ### Part 4: Non-existence of complete non-vertical graphical translators on bounded domains -/

section BoundedDomainNonexistence

/-- No extrinsically complete (`IsComplete`) graphical translating soliton moving in a
non-vertical direction exists over a bounded domain `Ω ⊆ ℝⁿ`. -/
theorem proposition_2_2_no_bounded_domain_nonvertical_translator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} (hT : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsGraphicalTranslatorOn Ω T u)
    (hS_complete : IsComplete (graphImmersion u '' Ω)) :
    False :=
  not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection_of_isComplete
    hΩ_bdd hT hu hS_complete

/-- Closed-graph formulation of bounded-domain non-existence for non-vertical graphical
translating solitons. -/
theorem proposition_2_2_no_bounded_domain_nonvertical_translator_of_isClosed {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} (hT : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsGraphicalTranslatorOn Ω T u)
    (hS_closed : IsClosed (graphImmersion u '' Ω)) :
    False :=
  not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection hΩ_bdd hT hu hS_closed

/-- Proper-immersion formulation of bounded-domain non-existence for non-vertical graphical
translating solitons. -/
theorem proposition_2_2_no_bounded_domain_nonvertical_translator_of_isProperMap {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} (hT : IsNonVerticalDirection T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsGraphicalTranslatorOn Ω T u)
    (hS_proper : IsProperMap (fun x : Ω ↦ graphImmersion u x.1)) :
    False :=
  not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection_of_isProperMap
    hΩ_bdd hT hu hS_proper

end BoundedDomainNonexistence

/-! ### Part 5: Joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for finite entropy, parabolic rescaling invariance, and quadratic
extrinsic area growth: the tilted hyperplane `u(x) = x₀` in `ℝ³` is an entire graphical
translating soliton along the oblique unit vector `T = (e₁ + e₃) / √2` (neither vertical nor
horizontal), has exact entropy `λ(Σ) = 1 ≠ ⊤`, and satisfies both parabolic rescaling invariance
and the quadratic extrinsic area growth bound for all `δ > 0`, `t ∈ ℝ`, and `R > 0`. -/
theorem tiltedPlane_oblique_translator_entropy_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let T : EuclideanSpace ℝ (Fin 3) :=
      (Real.sqrt 2)⁻¹ •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    let S : Set (EuclideanSpace ℝ (Fin 3)) := Set.range (graphImmersion u)
    IsEntireGraphicalTranslator T u ∧
    IsNonVerticalDirection T ∧
    T (Fin.last 2) ≠ 0 ∧
    hypersurfaceEntropy S = 1 ∧
    hypersurfaceEntropy S ≠ ⊤ ∧
    (∀ δ t : ℝ, 0 < δ →
      hypersurfaceEntropy (parabolicRescaledTranslatorSlice S T δ t) = 1) ∧
    (∀ δ t R : ℝ, 0 < δ → 0 < R →
      (μHE[2] (parabolicRescaledTranslatorSlice S T δ t ∩ Metric.ball 0 R)).toReal ≤
        Real.exp (1 / 4) * (4 * Real.pi) * R ^ 2) := by
  intro u T S
  have haff : IsAffineGraphFun u := by
    rw [isAffineGraphFun_iff]
    refine ⟨0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun x ↦ ?_⟩
    simp [u, EuclideanSpace.inner_single_left]
  have hT_norm : ‖T‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg T) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have h00 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
    have h20 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
    have h01 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
    have h21 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
    have h02 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
    have h22 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
    rw [h00, h20, h01, h21, h02, h22]
    ring_nf
    rw [inv_pow, hsq]
    norm_num
  have hT_nonvert : IsNonVerticalDirection T := by
    rw [isNonVerticalDirection_iff_horizontalProj_ne_zero]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp only [T, horizontalProj_apply_coord, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, PiLp.zero_apply] at h0
    have hs0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (0 : Fin 2).castSucc = 1 := by simp
    have hs2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (0 : Fin 2).castSucc = 0 := by simp
    rw [hs0, hs2] at h0
    norm_num at h0
  have hT_nonhoriz : T (Fin.last 2) ≠ 0 := by
    simp only [T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hs0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Fin.last 2) = 0 := by simp
    have hs2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (Fin.last 2) = 1 := by simp
    rw [hs0, hs2]
    norm_num
  have hgrad0 : ∇ u 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hfderiv : fderiv ℝ u 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
    ext i
    rw [gradient_euclidean_apply, hfderiv]
    fin_cases i <;> simp
  have horth : ⟪graphUpwardNormal u 0, T⟫_ℝ = 0 := by
    rw [inner_graphUpwardNormal_eq_div_graphAreaElement, hgrad0,
      EuclideanSpace.inner_single_left, horizontalProj_apply_coord]
    simp only [conj_trivial, one_mul]
    have hcancel : -(T (0 : Fin 2).castSucc) + T (Fin.last 2) = 0 := by
      simp only [T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (0 : Fin 2).castSucc = 1 := by simp
      have h2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (0 : Fin 2).castSucc = 0 := by simp
      have h3 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Fin.last 2) = 0 := by simp
      have h4 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (Fin.last 2) = 1 := by simp
      rw [h1, h2, h3, h4]
      ring
    rw [hcancel, zero_div]
  have htrans : IsEntireGraphicalTranslator T u :=
    (isAffineGraphFun_isEntireGraphicalTranslator_iff hT_norm haff).mpr horth
  have hent : hypersurfaceEntropy S = 1 :=
    hypersurfaceEntropy_range_graphImmersion_of_isAffineGraphFun haff
  have hfin : hypersurfaceEntropy S ≠ ⊤ := by
    rw [hent]
    exact ENNReal.one_ne_top
  refine ⟨htrans, hT_nonvert, hT_nonhoriz, hent, hfin, fun δ t hδ ↦ ?_, fun δ t R hδ hR ↦ ?_⟩
  · have hpar := eq_2_3_entropy_parabolic_rescaling S T hδ t
    rw [hpar.1, hpar.2, hent]
  · have harea := eq_2_4_rescaled_area_growth_2d hfin T hδ t hR
    simpa [hent] using harea

/-- Concrete curved non-vertical complete graphical translating surface in `ℝ³`: the rotated grim
reaper surface at angle `θ = π / 4` on the open slab `(-π / 2, π / 2) × ℝ` is a strictly
mean-convex, non-affine, complete graphical translator moving in a non-vertical direction. -/
theorem rotatedGrimReaper_nonvertical_translator_witness :
    let θ : ℝ := Real.pi / 4
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := rotatedGrimReaperFun (n := 0) θ
    let T : EuclideanSpace ℝ (Fin 3) := rotatedGrimReaperVelocity (n := 0) θ
    IsGraphicalTranslatorOn (grimReaperSlab 1) T u ∧
    IsNonVerticalDirection T ∧
    IsClosed (graphImmersion u '' grimReaperSlab 1) ∧
    IsIntrinsicCompleteGraphOn (grimReaperSlabOpen 1) u (contDiffOn_rotatedGrimReaperFun 0 θ) ∧
    (∀ x ∈ grimReaperSlab 1, 0 < graphMeanCurvature u x) ∧
    ¬ IsAffineGraphFunOn (grimReaperSlab 1) u := by
  intro θ u T
  have hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
    dsimp [θ]
    constructor <;> linarith [Real.pi_pos]
  have hθ0 : θ ≠ 0 := by
    dsimp [θ]
    linarith [Real.pi_pos]
  exact ⟨isGraphicalTranslatorOn_rotatedGrimReaperFun 0 hθ,
    isNonVerticalDirection_rotatedGrimReaperVelocity hθ hθ0,
    isClosed_image_rotatedGrimReaperFun 0 hθ,
    isIntrinsicCompleteGraphOn_rotatedGrimReaperFun 0 hθ,
    fun x hx ↦ graphMeanCurvature_rotatedGrimReaperFun_pos hθ hx,
    not_isAffineGraphFunOn_rotatedGrimReaperFun 0 hθ⟩

end NonVacuityWitnesses

end Papers.arxiv_2210_03707

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.CanonicalAtlas
public import Papers.arxiv_2212_11104.HRepPolytope

/-!
# Generalized Hirzebruch Surfaces

Section 3.3 of Battaglia–Prato (`arXiv:2212.11104`), constructing the one-parameter family of
generalized Hirzebruch surfaces `ℍ_a` (`a > 0`) as complex toric quasifolds:

- **Erratum 2 counterexample**: the literal vertex list `(0, 0), (1, 0), (1, 1), (a + 1, 0)` in
  `laurent.tex:742-743` has `(1, 0)` strictly inside the bottom edge from `(0, 0)` to `(a + 1, 0)`,
  so its convex hull is a triangle rather than a trapezoid, `(1, 0)` is not an extreme point, and
  `X_4 = (0, -1)` defines a 0-dimensional support face `{(1, 1)}` rather than a facet.
- **Corrected trapezoid `𝒯_a`**: convex hull of `(0, 0), (a + 1, 0), (1, 1), (0, 1)` (matching
  Figure 2 `quasihirze.pdf`), matching the H-representation with inward normals
  `X_1 = (1, 0), X_2 = (-1, -a), X_3 = (0, 1), X_4 = (0, -1)`, together with rationality with
  respect to the lattice `ℤ(1, 0) + ℤ(0, a)`.
- **Fundamental triple, `U_Σ`, and `N_ℂ`**: quasilattice `ℤ × (ℤ + aℤ)`, fundamental triple
  `hirzebruchTriple a ha`, generalized Hirzebruch surface `GeneralizedHirzebruchSurface a ha`,
  explicit open fan set `U_Σ = (ℂ² \ {0}) × (ℂ² \ {0})`, and complex kernel
  `N_ℂ = {(e^{2πi r}, e^{2πi r}, e^{2πi (a r + s)}, e^{2πi s})}`.
- **Canonical 4-chart atlas and Laurent transition**: the four maximal cones `σ₁₃, σ₂₃, σ₂₄, σ₁₄`,
  explicit local cone groups `Γ₂₃ = Γ₁₃ = {(1, e^{2πi a h}) | h ∈ ℤ}`, charts `V₂₃, η₂₃` around
  `[1 : 0 : 0 : 1]` and `V₁₃, η₁₃` around `[0 : 1 : 0 : 1]`, and the generalized Laurent transition
  `[z₂ : z₃] ↦ [z₂⁻¹ : z₂^{-a} z₃]`.

## Main declarations

- `Papers.arxiv_2212_11104.literalHirzebruchPolytope`,
  `hirzebruch_literal_vertices_is_triangle`, `hirzebruch_literal_vertices_no_top_facet`.
- `Papers.arxiv_2212_11104.trapezoidVerts`, `hirzebruchRays`, `hirzebruchBounds`,
  `hirzebruchTrapezoid`, `hirzebruchTrapezoid_eq_convexHull`,
  `hirzebruchTrapezoid_isRationalPolytope`.
- `Papers.arxiv_2212_11104.hirzebruchQuasilattice`, `mem_hirzebruchQuasilattice_iff`,
  `isQuasilattice_hirzebruchQuasilattice`, `hirzebruchTriple`, `GeneralizedHirzebruchSurface`,
  `mem_hirzebruch_openFanSet_iff_mul`, `mem_hirzebruch_openFanSet_iff_prod`,
  `mem_hirzebruch_complexKernel_iff`.
- `Papers.arxiv_2212_11104.hirzebruchCone13`, `hirzebruchCone23`, `hirzebruchCone24`,
  `hirzebruchCone14`, `hirzebruch_maximalCones_eq`, `hirzebruch_fixedPoint_23`,
  `hirzebruch_fixedPoint_13`, `mem_hirzebruch_coneGroup23_iff`, `mem_hirzebruch_coneGroup13_iff`,
  `hirzebruch_chartDomain23_eq`, `hirzebruch_chartMap23_apply`,
  `hirzebruch_chartDomain13_eq`, `hirzebruch_chartMap13_apply`,
  `hirzebruch_chartTransition_23_to_13`, `hirzebruch_chartTransition_23_to_13_chosenLog`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 3.3 (lines 738–811) and Figure 2 (`quasihirze.pdf`, `quasihirzefan.pdf`).

## Formalization Notes

- **Erratum 2 (`laurent.tex:742-743`)**: the printed vertex list `(0, 0), (1, 0), (1, 1),`
  `(a + 1, 0)` has `(1, 0)` instead of `(0, 1)`; `hirzebruch_literal_vertices_is_triangle` and
  `hirzebruch_literal_vertices_no_top_facet` formalize the counterexample, and the rest of the
  module uses the repaired trapezoid `(0, 0), (a + 1, 0), (1, 1), (0, 1)` matching Figure 2 and the
  normals `X_1, ..., X_4`.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped InnerProductSpace

private lemma inner_toLp_two (x : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    ⟪x, WithLp.toLp 2 ![u, v]⟫_ℝ = x 0 * u + x 1 * v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma toLp_two_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! ### 1. Erratum 2 Counterexample: Literal Printed Vertex List -/

/-- The convex hull of the literal printed vertex list `(0, 0), (1, 0), (1, 1), (a + 1, 0)`. -/
def literalHirzebruchPolytope (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ
    ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![a + 1, 0]} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `literalHirzebruchPolytope`. -/
theorem literalHirzebruchPolytope_def (a : ℝ) :
    literalHirzebruchPolytope a =
      convexHull ℝ
        ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
          WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![a + 1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- **Erratum 2 (degenerate triangle)**: for every `a > 0`, the point `(1, 0)` lies in the segment
between `(0, 0)` and `(a + 1, 0)`, so the convex hull of the literal printed vertices collapses to
the triangle `conv{(0, 0), (1, 1), (a + 1, 0)}` and `(1, 0)` is not an extreme point. -/
theorem hirzebruch_literal_vertices_is_triangle {a : ℝ} (ha : 0 < a) :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        segment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![a + 1, 0]) ∧
      literalHirzebruchPolytope a =
        convexHull ℝ
          ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1],
            WithLp.toLp 2 ![a + 1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        (literalHirzebruchPolytope a).extremePoints ℝ := by
  have ha1 : 0 < a + 1 := by linarith
  have hopen : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      openSegment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![a + 1, 0]) := by
    refine ⟨a / (a + 1), 1 / (a + 1), div_pos ha ha1, div_pos one_pos ha1, by field_simp, ?_⟩
    apply toLp_two_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero]
  have hseg : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      segment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![a + 1, 0]) :=
    openSegment_subset_segment ℝ _ _ hopen
  have heq : literalHirzebruchPolytope a =
      convexHull ℝ
        ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1],
          WithLp.toLp 2 ![a + 1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Set.Subset.antisymm
    · rw [literalHirzebruchPolytope_def]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp)
      · exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hseg
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
    · rw [literalHirzebruchPolytope_def]
      refine convexHull_mono ?_
      intro x hx
      rcases hx with rfl | rfl | rfl <;> simp
  have hnot_ext : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      (literalHirzebruchPolytope a).extremePoints ℝ := by
    intro hmem
    have h00 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        literalHirzebruchPolytope a := by
      rw [literalHirzebruchPolytope_def]
      exact subset_convexHull ℝ _ (by simp)
    have ha0 : (WithLp.toLp 2 ![a + 1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        literalHirzebruchPolytope a := by
      rw [literalHirzebruchPolytope_def]
      exact subset_convexHull ℝ _ (by simp)
    have h10_eq : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![1, 0] := hmem.2 h00 ha0 hopen
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h10_eq
    simp at hcoord
  exact ⟨hseg, heq, hnot_ext⟩

/-- **Erratum 2 (no top horizontal facet)**: for `X_4 = (0, -1)` and any `a > 0`, the support face
of `literalHirzebruchPolytope a` in the outward direction `-X_4 = (0, 1)` is the singleton
`{(1, 1)}` of dimension 0, hence not a facet of `literalHirzebruchPolytope a`. -/
theorem hirzebruch_literal_vertices_no_top_facet {a : ℝ} (ha : 0 < a) :
    Convex.supportFaceSet (literalHirzebruchPolytope a) (-(WithLp.toLp 2 ![0, -1])) =
        {WithLp.toLp 2 ![1, 1]} ∧
      ¬ Convex.IsFacet (literalHirzebruchPolytope a)
          (Convex.supportFaceSet (literalHirzebruchPolytope a) (-(WithLp.toLp 2 ![0, -1]))) := by
  have hneg : (-(WithLp.toLp 2 ![0, -1]) : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 1] := by
    apply toLp_two_ext <;> simp
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 1 ≤ 1 ∧ (y 1 = 1 → y = WithLp.toLp 2 ![1, 1])}
  have hS_conv : Convex ℝ S := by
    intro y₁ hy₁ y₂ hy₂ c d hc hd hcd
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hy₁.1, hy₂.1]
    · intro h1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd1 : d = 1 := by linarith
        subst hd1
        have hy2_eq : y₂ = WithLp.toLp 2 ![1, 1] := hy₂.2 (by linarith)
        simp [hy2_eq]
      · rcases eq_or_lt_of_le hd with rfl | hd_pos
        · have hc1 : c = 1 := by linarith
          subst hc1
          have hy1_eq : y₁ = WithLp.toLp 2 ![1, 1] := hy₁.2 (by linarith)
          simp [hy1_eq]
        · have hdiff : c * (1 - y₁ 1) + d * (1 - y₂ 1) = 0 := by nlinarith
          have hterm1 : 0 ≤ c * (1 - y₁ 1) := mul_nonneg hc (by linarith [hy₁.1])
          have hterm2 : 0 ≤ d * (1 - y₂ 1) := mul_nonneg hd (by linarith [hy₂.1])
          have hy1_1 : y₁ 1 = 1 := by nlinarith
          have hy2_1 : y₂ 1 = 1 := by nlinarith
          rw [hy₁.2 hy1_1, hy₂.2 hy2_1, ← add_smul, hcd, one_smul]
  have hsub_S : literalHirzebruchPolytope a ⊆ S := by
    rw [(hirzebruch_literal_vertices_is_triangle ha).2.1]
    refine convexHull_min ?_ hS_conv
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, fun _ ↦ rfl⟩
    · exact ⟨by simp, by simp⟩
  have h11_mem : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      literalHirzebruchPolytope a := by
    rw [literalHirzebruchPolytope_def]
    exact subset_convexHull ℝ _ (by simp)
  have hface :
      Convex.supportFaceSet (literalHirzebruchPolytope a) (-(WithLp.toLp 2 ![0, -1])) =
        {WithLp.toLp 2 ![1, 1]} := by
    rw [hneg, Convex.supportFaceSet_def]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, inner_toLp_two, mul_zero, mul_one,
      zero_add]
    constructor
    · rintro ⟨hxP, hmax⟩
      have hxS := hsub_S hxP
      have hge : (1 : ℝ) ≤ x 1 := by simpa using hmax _ h11_mem
      exact hxS.2 (le_antisymm hxS.1 hge)
    · rintro rfl
      refine ⟨h11_mem, fun y hy ↦ ?_⟩
      simpa using (hsub_S hy).1
  refine ⟨hface, ?_⟩
  rw [hface, Convex.isFacet_iff]
  rintro ⟨_, _, _, hdim⟩
  rw [Convex.affineDim_singleton, zero_add, Convex.affineDim_def] at hdim
  have h00_mem : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      literalHirzebruchPolytope a := by
    rw [literalHirzebruchPolytope_def]
    exact subset_convexHull ℝ _ (by simp)
  have ha0_mem : (WithLp.toLp 2 ![a + 1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      literalHirzebruchPolytope a := by
    rw [literalHirzebruchPolytope_def]
    exact subset_convexHull ℝ _ (by simp)
  have hspan_top : vectorSpan ℝ (literalHirzebruchPolytope a) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv1 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
        vectorSpan ℝ (literalHirzebruchPolytope a) := by
      have h := vsub_mem_vectorSpan ℝ h11_mem h00_mem
      have hsub : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) -ᵥ WithLp.toLp 2 ![0, 0] =
          WithLp.toLp 2 ![1, 1] := by
        apply toLp_two_ext <;> simp
      rwa [hsub] at h
    have hv2 : (WithLp.toLp 2 ![a + 1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        vectorSpan ℝ (literalHirzebruchPolytope a) := by
      have h := vsub_mem_vectorSpan ℝ ha0_mem h00_mem
      have hsub : (WithLp.toLp 2 ![a + 1, 0] : EuclideanSpace ℝ (Fin 2)) -ᵥ WithLp.toLp 2 ![0, 0] =
          WithLp.toLp 2 ![a + 1, 0] := by
        apply toLp_two_ext <;> simp
      rwa [hsub] at h
    have hcomb : v = v 1 • WithLp.toLp 2 ![1, 1] +
        ((v 0 - v 1) / (a + 1)) • WithLp.toLp 2 ![a + 1, 0] := by
      have ha1 : a + 1 ≠ 0 := by linarith
      apply toLp_two_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        field_simp
        ring
      · simp
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
  rw [hspan_top, finrank_top, finrank_euclideanSpace_fin] at hdim
  omega

/-! ### 2. Corrected Trapezoid `𝒯_a` and Rationality -/

/-- The four vertices `(0, 0), (a + 1, 0), (1, 1), (0, 1)` of the trapezoid `𝒯_a`. -/
def trapezoidVerts (a : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a + 1, 0],
    WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `trapezoidVerts`. -/
theorem trapezoidVerts_def (a : ℝ) :
    trapezoidVerts a =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a + 1, 0],
        WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]] := by rfl

@[simp]
theorem trapezoidVerts_zero (a : ℝ) : trapezoidVerts a 0 = WithLp.toLp 2 ![0, 0] := by rfl

@[simp]
theorem trapezoidVerts_one (a : ℝ) : trapezoidVerts a 1 = WithLp.toLp 2 ![a + 1, 0] := by rfl

@[simp]
theorem trapezoidVerts_two (a : ℝ) : trapezoidVerts a 2 = WithLp.toLp 2 ![1, 1] := by rfl

@[simp]
theorem trapezoidVerts_three (a : ℝ) : trapezoidVerts a 3 = WithLp.toLp 2 ![0, 1] := by rfl

/-- The four inward facet normals `X_1 = (1, 0)`, `X_2 = (-1, -a)`, `X_3 = (0, 1)`,
`X_4 = (0, -1)` of `𝒯_a`. -/
def hirzebruchRays (a : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, -a],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]

/-- Definitional unfolding of `hirzebruchRays`. -/
theorem hirzebruchRays_def (a : ℝ) :
    hirzebruchRays a =
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, -a],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]] := by rfl

@[simp]
theorem hirzebruchRays_zero (a : ℝ) : hirzebruchRays a 0 = WithLp.toLp 2 ![1, 0] := by rfl

@[simp]
theorem hirzebruchRays_one (a : ℝ) : hirzebruchRays a 1 = WithLp.toLp 2 ![-1, -a] := by rfl

@[simp]
theorem hirzebruchRays_two (a : ℝ) : hirzebruchRays a 2 = WithLp.toLp 2 ![0, 1] := by rfl

@[simp]
theorem hirzebruchRays_three (a : ℝ) : hirzebruchRays a 3 = WithLp.toLp 2 ![0, -1] := by rfl

/-- The four H-representation lower bounds `b_j` for `𝒯_a`: `0, -(a + 1), 0, -1`. -/
def hirzebruchBounds (a : ℝ) : Fin 4 → ℝ :=
  ![0, -(a + 1), 0, -1]

/-- Definitional unfolding of `hirzebruchBounds`. -/
theorem hirzebruchBounds_def (a : ℝ) : hirzebruchBounds a = ![0, -(a + 1), 0, -1] := by rfl

@[simp]
theorem hirzebruchBounds_zero (a : ℝ) : hirzebruchBounds a 0 = 0 := by rfl

@[simp]
theorem hirzebruchBounds_one (a : ℝ) : hirzebruchBounds a 1 = -(a + 1) := by rfl

@[simp]
theorem hirzebruchBounds_two (a : ℝ) : hirzebruchBounds a 2 = 0 := by rfl

@[simp]
theorem hirzebruchBounds_three (a : ℝ) : hirzebruchBounds a 3 = -1 := by rfl

/-- The trapezoid `𝒯_a = {x ∈ ℝ² | ∀ j, b_j ≤ ⟪x, X_j⟫}`. -/
def hirzebruchTrapezoid (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin 4, hirzebruchBounds a j ≤ ⟪x, hirzebruchRays a j⟫_ℝ}

/-- Definitional unfolding of `hirzebruchTrapezoid`. -/
theorem hirzebruchTrapezoid_def (a : ℝ) :
    hirzebruchTrapezoid a =
      {x | ∀ j : Fin 4, hirzebruchBounds a j ≤ ⟪x, hirzebruchRays a j⟫_ℝ} := by rfl

/-- Coordinate characterization of membership in `hirzebruchTrapezoid a`. -/
theorem mem_hirzebruchTrapezoid_iff {a : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hirzebruchTrapezoid a ↔
      0 ≤ x 0 ∧ x 0 + a * x 1 ≤ a + 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [hirzebruchTrapezoid_def, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [hirzebruchBounds_zero, hirzebruchBounds_one, hirzebruchBounds_two,
      hirzebruchBounds_three, hirzebruchRays_zero, hirzebruchRays_one, hirzebruchRays_two,
      hirzebruchRays_three, inner_toLp_two] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ j
    fin_cases j <;> (simp [inner_toLp_two]; linarith)

/-- H/V-representation equivalence: `𝒯_a` is the convex hull of its four vertices
`(0, 0), (a + 1, 0), (1, 1), (0, 1)`. -/
theorem hirzebruchTrapezoid_eq_convexHull {a : ℝ} (ha : 0 < a) :
    hirzebruchTrapezoid a = convexHull ℝ (Set.range (trapezoidVerts a)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hx0, hx_sl, hx1_lo, hx1_hi⟩ := mem_hirzebruchTrapezoid_iff.mp hx
    let pL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, x 1]
    let pR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a + 1 - a * x 1, x 1]
    have hv : ∀ i : Fin 4, trapezoidVerts a i ∈ convexHull ℝ (Set.range (trapezoidVerts a)) :=
      fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    have hpL : pL ∈ convexHull ℝ (Set.range (trapezoidVerts a)) := by
      have hseg : pL ∈ segment ℝ (trapezoidVerts a 0) (trapezoidVerts a 3) := by
        refine ⟨1 - x 1, x 1, by linarith, hx1_lo, by ring, ?_⟩
        apply toLp_two_ext <;> simp [pL]
      exact (convex_convexHull ℝ _).segment_subset (hv 0) (hv 3) hseg
    have hpR : pR ∈ convexHull ℝ (Set.range (trapezoidVerts a)) := by
      have hseg : pR ∈ segment ℝ (trapezoidVerts a 1) (trapezoidVerts a 2) := by
        refine ⟨1 - x 1, x 1, by linarith, hx1_lo, by ring, ?_⟩
        apply toLp_two_ext
        · simp only [pR, trapezoidVerts_one, trapezoidVerts_two, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero]
          ring
        · simp [pR]
      exact (convex_convexHull ℝ _).segment_subset (hv 1) (hv 2) hseg
    have hwidth : 0 < a + 1 - a * x 1 := by nlinarith
    have hx_seg : x ∈ segment ℝ pL pR := by
      let t : ℝ := x 0 / (a + 1 - a * x 1)
      refine ⟨1 - t, t, ?_, div_nonneg hx0 hwidth.le, by ring, ?_⟩
      · have ht1 : t ≤ 1 := (div_le_one hwidth).mpr (by linarith)
        linarith
      · apply toLp_two_ext
        · simp only [pL, pR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            mul_zero, zero_add, t]
          exact div_mul_cancel₀ _ hwidth.ne'
        · simp only [pL, pR, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
    exact (convex_convexHull ℝ _).segment_subset hpL hpR hx_seg
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      rw [mem_hirzebruchTrapezoid_iff]
      fin_cases i <;> simp <;> linarith
    · intro x hx y hy c d hc hd hcd
      rw [mem_hirzebruchTrapezoid_iff] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `(1/2, 1/2)` is a strict interior point of `hirzebruchTrapezoid a` for `a > 0`. -/
theorem hirzebruchTrapezoid_strict_interior {a : ℝ} (ha : 0 < a) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      ∀ j : Fin 4, hirzebruchBounds a j < ⟪x₀, hirzebruchRays a j⟫_ℝ := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], fun j ↦ ?_⟩
  fin_cases j <;> simp [inner_toLp_two] <;> linarith

/-- Each of the four facet inequalities of `𝒯_a` is uniquely tight at its edge midpoint:
`(0, 1/2)`, `(1 + a/2, 1/2)`, `((a + 1)/2, 0)`, and `(1/2, 1)`. -/
theorem hirzebruchTrapezoid_tight_midpoints {a : ℝ} (ha : 0 < a) :
    ∀ j : Fin 4, ∃ p ∈ hirzebruchTrapezoid a,
      ⟪p, hirzebruchRays a j⟫_ℝ = hirzebruchBounds a j ∧
      ∀ k ≠ j, hirzebruchBounds a k < ⟪p, hirzebruchRays a k⟫_ℝ := by
  intro j
  fin_cases j
  · refine ⟨WithLp.toLp 2 ![0, 1 / 2],
      mem_hirzebruchTrapezoid_iff.mpr (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
      by simp [inner_toLp_two], fun k hk ↦ ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · simp [inner_toLp_two]; linarith
    · simp [inner_toLp_two]
    · simp [inner_toLp_two]; linarith
  · refine ⟨WithLp.toLp 2 ![1 + a / 2, 1 / 2],
      mem_hirzebruchTrapezoid_iff.mpr (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
      by simp [inner_toLp_two]; ring, fun k hk ↦ ?_⟩
    fin_cases k
    · simp [inner_toLp_two]; linarith
    · exact (hk rfl).elim
    · simp [inner_toLp_two]
    · simp [inner_toLp_two]; linarith
  · refine ⟨WithLp.toLp 2 ![(a + 1) / 2, 0],
      mem_hirzebruchTrapezoid_iff.mpr (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
      by simp [inner_toLp_two], fun k hk ↦ ?_⟩
    fin_cases k
    · simp [inner_toLp_two]; linarith
    · simp [inner_toLp_two]; linarith
    · exact (hk rfl).elim
    · simp [inner_toLp_two]
  · refine ⟨WithLp.toLp 2 ![1 / 2, 1],
      mem_hirzebruchTrapezoid_iff.mpr (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
      by simp [inner_toLp_two], fun k hk ↦ ?_⟩
    fin_cases k
    · simp [inner_toLp_two]
    · simp [inner_toLp_two]; linarith
    · simp [inner_toLp_two]
    · exact (hk rfl).elim

private lemma filter_tight_trapezoidVert {a : ℝ} (ha : 0 < a) (i : Fin 4) :
    Finset.univ.filter (fun j : Fin 4 ↦ ⟪trapezoidVerts a i, hirzebruchRays a j⟫_ℝ =
      hirzebruchBounds a j) =
      match i with
      | ⟨0, _⟩ => ({0, 2} : Finset (Fin 4))
      | ⟨1, _⟩ => ({1, 2} : Finset (Fin 4))
      | ⟨2, _⟩ => ({1, 3} : Finset (Fin 4))
      | ⟨3, _⟩ => ({0, 3} : Finset (Fin 4)) := by
  fin_cases i
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> simp [inner_toLp_two]
    linarith
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> simp [inner_toLp_two]
    linarith
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> simp [inner_toLp_two]
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> simp [inner_toLp_two]

private lemma linearIndependent_pair_fin4 {a : ℝ} {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂)
    (hdet : (hirzebruchRays a j₁) 0 * (hirzebruchRays a j₂) 1 -
        (hirzebruchRays a j₁) 1 * (hirzebruchRays a j₂) 0 ≠ 0) :
    LinearIndependent ℝ (fun j : ({j₁, j₂} : Finset (Fin 4)) ↦ hirzebruchRays a j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ i : ({j₁, j₂} : Finset (Fin 4)), g i • hirzebruchRays a i.1 =
      g ⟨j₁, by simp⟩ • hirzebruchRays a j₁ + g ⟨j₂, by simp⟩ • hirzebruchRays a j₂ := by
    rw [Finset.univ_eq_attach]
    have hmem : ({j₁, j₂} : Finset (Fin 4)).attach =
        {⟨j₁, by simp⟩, ⟨j₂, by simp⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simpa using hx
    rw [hmem, Finset.sum_pair (by simpa [Subtype.ext_iff] using hne)]
  rw [hsum] at hg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have hc1 : g ⟨j₁, by simp⟩ = 0 := by
    have : g ⟨j₁, by simp⟩ * ((hirzebruchRays a j₁) 0 * (hirzebruchRays a j₂) 1 -
        (hirzebruchRays a j₁) 1 * (hirzebruchRays a j₂) 0) = 0 := by
      linear_combination (hirzebruchRays a j₂) 1 * h0 - (hirzebruchRays a j₂) 0 * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hc2 : g ⟨j₂, by simp⟩ = 0 := by
    have : g ⟨j₂, by simp⟩ * ((hirzebruchRays a j₁) 0 * (hirzebruchRays a j₂) 1 -
        (hirzebruchRays a j₁) 1 * (hirzebruchRays a j₂) 0) = 0 := by
      linear_combination (hirzebruchRays a j₁) 0 * h1 - (hirzebruchRays a j₁) 1 * h0
    exact (mul_eq_zero.mp this).resolve_right hdet
  rintro ⟨j, hj⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact hc1
  · exact hc2

/-- Every vertex of `𝒯_a` has exactly 2 tight facet inequalities, and their inward normals are
linearly independent over `ℝ`. -/
theorem hirzebruchTrapezoid_vertex_linearIndependent {a : ℝ} (ha : 0 < a) :
    ∀ i : Fin 4,
      let I := Finset.univ.filter (fun j : Fin 4 ↦
        ⟪trapezoidVerts a i, hirzebruchRays a j⟫_ℝ = hirzebruchBounds a j)
      I.card = 2 ∧ LinearIndependent ℝ (fun j : I ↦ hirzebruchRays a j.1) := by
  intro i
  dsimp only
  rw [filter_tight_trapezoidVert ha i]
  fin_cases i
  · exact ⟨by decide, linearIndependent_pair_fin4 (by decide) (by simp)⟩
  · exact ⟨by decide, linearIndependent_pair_fin4 (by decide) (by simp)⟩
  · exact ⟨by decide, linearIndependent_pair_fin4 (by decide) (by simp)⟩
  · exact ⟨by decide, linearIndependent_pair_fin4 (by decide) (by simp)⟩

/-- The lattice `L_a = ℤ(1, 0) + ℤ(0, a)` with respect to which `𝒯_a` is always rational. -/
def hirzebruchLattice (a : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, a]] :
    Fin 2 → EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `hirzebruchLattice`. -/
theorem hirzebruchLattice_def (a : ℝ) :
    hirzebruchLattice a =
      Submodule.span ℤ (Set.range (![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, a]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2))) := by rfl

/-- For every `a > 0`, the trapezoid `𝒯_a` is rational with respect to the lattice
`ℤ(1, 0) + ℤ(0, a)`. -/
theorem hirzebruchTrapezoid_isRationalPolytope {a : ℝ} (ha : 0 < a) :
    IsRationalPolytope
      (isPolytope_of_eq_convexHull_range (hirzebruchTrapezoid_eq_convexHull ha))
      (interior_nonempty_of_strict_ineq (hirzebruchTrapezoid_def a)
        (hirzebruchTrapezoid_strict_interior ha)) := by
  rw [isRationalPolytope_iff, isRationalFan_iff]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, a]]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    intro i
    fin_cases i
    · exact h0
    · exact (mul_eq_zero.mp h1).resolve_right ha.ne'
  have hsp : Submodule.span ℝ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hcomb : v = v 0 • f 0 + (v 1 / a) • f 1 := by
      apply toLp_two_ext
      · simp [f]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
        exact (div_mul_cancel₀ _ ha.ne').symm
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
    (Module.Basis.mk hli hsp.ge).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hL_eq : hirzebruchLattice a = Submodule.span ℤ (Set.range b) := by
    rw [hirzebruchLattice_def]
    congr 1
    ext x
    simp only [Set.mem_range, b, Module.Basis.reindex_apply, Module.Basis.coe_mk]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨finCongr finrank_euclideanSpace_fin.symm i, by rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(finCongr finrank_euclideanSpace_fin.symm).symm i, rfl⟩
  have hQL : IsQuasilattice (hirzebruchLattice a) := by
    rw [isQuasilattice_iff_exists_finset_span]
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hsp
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hirzebruchLattice_def]
  have hdisc : DiscreteTopology (hirzebruchLattice a) :=
    (isQuasilattice_discrete_iff_exists_basis hQL).mpr ⟨b, hL_eq⟩
  refine ⟨hirzebruchLattice a, hdisc, hQL.isZLattice, ?_⟩
  have hSimp := inwardNormalFan_isSimplicial_of_hrep (hirzebruchTrapezoid_eq_convexHull ha)
    (hirzebruchTrapezoid_def a) (hirzebruchTrapezoid_strict_interior ha)
    (hirzebruchTrapezoid_tight_midpoints ha) (hirzebruchTrapezoid_vertex_linearIndependent ha)
  have hRay := inwardNormalFan_hasRayGenerators_of_hrep (hirzebruchTrapezoid_eq_convexHull ha)
    (hirzebruchTrapezoid_def a) (hirzebruchTrapezoid_strict_interior ha)
    (hirzebruchTrapezoid_tight_midpoints ha) (hirzebruchTrapezoid_vertex_linearIndependent ha)
  rw [generatingRays_eq_range hSimp hRay]
  rintro _ ⟨j, rfl⟩
  have hf0 : f 0 ∈ hirzebruchLattice a := Submodule.subset_span ⟨0, rfl⟩
  have hf1 : f 1 ∈ hirzebruchLattice a := Submodule.subset_span ⟨1, rfl⟩
  fin_cases j
  · refine ⟨f 0, hf0, PointedCone.subset_hull rfl, ?_⟩
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [f] at this
  · have hneg : hirzebruchRays a 1 = -f 0 - f 1 := by
      apply toLp_two_ext <;> simp [f]
    refine ⟨hirzebruchRays a 1, hneg ▸ Submodule.sub_mem _ (Submodule.neg_mem _ hf0) hf1,
      PointedCone.subset_hull rfl, ?_⟩
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at this
  · have hmul : f 1 = (⟨a, ha.le⟩ : NNReal) • hirzebruchRays a 2 := by
      apply toLp_two_ext <;> simp [f]
    refine ⟨f 1, hf1, hmul ▸ Submodule.smul_mem _ _ (PointedCone.subset_hull rfl), ?_⟩
    intro h0
    exact ha.ne' (by simpa [f] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0)
  · have hmul : -f 1 = (⟨a, ha.le⟩ : NNReal) • hirzebruchRays a 3 := by
      apply toLp_two_ext <;> simp [f]
    refine ⟨-f 1, Submodule.neg_mem _ hf1,
      hmul ▸ Submodule.smul_mem _ _ (PointedCone.subset_hull rfl), ?_⟩
    intro h0
    exact ha.ne' (by simpa [f] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0)

/-! ### 3. Quasilattice, Fundamental Triple, `U_Σ`, and `N_ℂ` -/

/-- The quasilattice `Q_a = ℤ × (ℤ + aℤ)` spanned by the four normals `X_1, X_2, X_3, X_4`. -/
def hirzebruchQuasilattice (a : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (hirzebruchRays a))

/-- Definitional unfolding of `hirzebruchQuasilattice`. -/
theorem hirzebruchQuasilattice_def (a : ℝ) :
    hirzebruchQuasilattice a = Submodule.span ℤ (Set.range (hirzebruchRays a)) := by rfl

/-- Explicit membership criterion: `v ∈ Q_a ↔ v 0 ∈ ℤ ∧ v 1 ∈ ℤ + aℤ`. -/
theorem mem_hirzebruchQuasilattice_iff {a : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ hirzebruchQuasilattice a ↔
      (∃ m : ℤ, v 0 = m) ∧ (∃ k h : ℤ, v 1 = k + h * a) := by
  constructor
  · intro hv
    rw [hirzebruchQuasilattice_def] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨⟨1, by simp⟩, ⟨0, 0, by simp⟩⟩
      · exact ⟨⟨-1, by simp⟩, ⟨0, -1, by simp⟩⟩
      · exact ⟨⟨0, by simp⟩, ⟨1, 0, by simp⟩⟩
      · exact ⟨⟨0, by simp⟩, ⟨-1, 0, by simp⟩⟩
    | zero => exact ⟨⟨0, by simp⟩, ⟨0, 0, by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨m₁, hm₁⟩, ⟨k₁, h₁, hkh₁⟩⟩ := hx
      obtain ⟨⟨m₂, hm₂⟩, ⟨k₂, h₂, hkh₂⟩⟩ := hy
      refine ⟨⟨m₁ + m₂, ?_⟩, ⟨k₁ + k₂, h₁ + h₂, ?_⟩⟩
      · simp [hm₁, hm₂]
      · simp only [PiLp.add_apply, hkh₁, hkh₂, Int.cast_add]
        ring
    | smul c x _ hx =>
      obtain ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩ := hx
      refine ⟨⟨c * m, ?_⟩, ⟨c * k, c * h, ?_⟩⟩
      · simp [hm]
      · simp only [PiLp.smul_apply, zsmul_eq_mul, hkh, Int.cast_mul]
        ring
  · rintro ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩
    have hv : v = (m - h) • hirzebruchRays a 0 + (-h) • hirzebruchRays a 1 +
        k • hirzebruchRays a 2 := by
      apply toLp_two_ext
      · simp only [hm, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, hirzebruchRays_zero,
          hirzebruchRays_one, hirzebruchRays_two, Matrix.cons_val_zero, Int.cast_sub,
          Int.cast_neg]
        ring
      · simp only [hkh, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, hirzebruchRays_zero,
          hirzebruchRays_one, hirzebruchRays_two, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_sub, Int.cast_neg]
        ring
    rw [hv, hirzebruchQuasilattice_def]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- `Q_a = ℤ × (ℤ + aℤ)` is a quasilattice in `ℝ²`. -/
theorem isQuasilattice_hirzebruchQuasilattice (a : ℝ) :
    IsQuasilattice (hirzebruchQuasilattice a) := by
  rw [isQuasilattice_iff]
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • hirzebruchRays a 0 + v 1 • hirzebruchRays a 2 := by
    apply toLp_two_ext <;> simp
  rw [hv]
  have h0 : hirzebruchRays a 0 ∈ (hirzebruchQuasilattice a : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h2 : hirzebruchRays a 2 ∈ (hirzebruchQuasilattice a : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.subset_span ⟨2, rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

private lemma hirzebruchRays_mem_quasilattice (a : ℝ) (j : Fin 4) :
    hirzebruchRays a j ∈ hirzebruchQuasilattice a := by
  rw [hirzebruchQuasilattice_def]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- The fundamental triple `(Σ_{𝒯_a}, ℤ × (ℤ + aℤ), {X_1, X_2, X_3, X_4})` of the generalized
Hirzebruch surface `ℍ_a`. -/
noncomputable def hirzebruchTriple (a : ℝ) (ha : 0 < a) : FundamentalTriple 2 4 :=
  fundamentalTripleOfHRep
    (hirzebruchTrapezoid_eq_convexHull ha)
    (hirzebruchTrapezoid_def a)
    (hirzebruchTrapezoid_strict_interior ha)
    (hirzebruchTrapezoid_tight_midpoints ha)
    (hirzebruchTrapezoid_vertex_linearIndependent ha)
    (hirzebruchQuasilattice a)
    (isQuasilattice_hirzebruchQuasilattice a)
    (hirzebruchRays_mem_quasilattice a)

@[simp]
theorem hirzebruchTriple_fan (a : ℝ) (ha : 0 < a) :
    (hirzebruchTriple a ha).fan =
      inwardNormalFan
        (isPolytope_of_eq_convexHull_range (hirzebruchTrapezoid_eq_convexHull ha))
        (interior_nonempty_of_strict_ineq (hirzebruchTrapezoid_def a)
          (hirzebruchTrapezoid_strict_interior ha)) := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_fan]

@[simp]
theorem hirzebruchTriple_quasilattice (a : ℝ) (ha : 0 < a) :
    (hirzebruchTriple a ha).quasilattice = hirzebruchQuasilattice a := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_quasilattice]

@[simp]
theorem hirzebruchTriple_rays (a : ℝ) (ha : 0 < a) :
    (hirzebruchTriple a ha).rays = hirzebruchRays a := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_rays]

/-- The generalized Hirzebruch surface `ℍ_a`, defined as the complex toric quasifold associated to
`hirzebruchTriple a ha`. -/
abbrev GeneralizedHirzebruchSurface (a : ℝ) (ha : 0 < a) : Type :=
  ToricQuasifold (hirzebruchTriple a ha)

/-! ### 4. Four Maximal Cones, Explicit `U_Σ`, and Explicit `N_ℂ` -/

private lemma trapezoidVert_subset_trapezoid {a : ℝ} (ha : 0 < a) (i : Fin 4) :
    {trapezoidVerts a i} ⊆ hirzebruchTrapezoid a :=
  Set.singleton_subset_iff.mpr
    (hirzebruchTrapezoid_eq_convexHull ha ▸ subset_convexHull ℝ _ ⟨i, rfl⟩)

/-- Maximal cone `σ₁₃` at vertex `(0, 0)` with active ray indices `{0, 2}`. -/
noncomputable def hirzebruchCone13 (a : ℝ) (ha : 0 < a) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (hirzebruchTrapezoid a) {trapezoidVerts a 0}
    (trapezoidVert_subset_trapezoid ha 0)

/-- Maximal cone `σ₂₃` at vertex `(a + 1, 0)` with active ray indices `{1, 2}`. -/
noncomputable def hirzebruchCone23 (a : ℝ) (ha : 0 < a) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (hirzebruchTrapezoid a) {trapezoidVerts a 1}
    (trapezoidVert_subset_trapezoid ha 1)

/-- Maximal cone `σ₂₄` at vertex `(1, 1)` with active ray indices `{1, 3}`. -/
noncomputable def hirzebruchCone24 (a : ℝ) (ha : 0 < a) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (hirzebruchTrapezoid a) {trapezoidVerts a 2}
    (trapezoidVert_subset_trapezoid ha 2)

/-- Maximal cone `σ₁₄` at vertex `(0, 1)` with active ray indices `{0, 3}`. -/
noncomputable def hirzebruchCone14 (a : ℝ) (ha : 0 < a) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (hirzebruchTrapezoid a) {trapezoidVerts a 3}
    (trapezoidVert_subset_trapezoid ha 3)

theorem hirzebruchCone13_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    hirzebruchCone13 a ha ∈ maximalCones (hirzebruchTriple a ha).fan := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  exact ⟨0, rfl⟩

theorem hirzebruchCone23_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    hirzebruchCone23 a ha ∈ maximalCones (hirzebruchTriple a ha).fan := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  exact ⟨1, rfl⟩

theorem hirzebruchCone24_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    hirzebruchCone24 a ha ∈ maximalCones (hirzebruchTriple a ha).fan := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  exact ⟨2, rfl⟩

theorem hirzebruchCone14_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    hirzebruchCone14 a ha ∈ maximalCones (hirzebruchTriple a ha).fan := by
  rw [hirzebruchTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  exact ⟨3, rfl⟩

/-- The fan of `𝒯_a` has exactly the four maximal cones `σ₁₃, σ₂₃, σ₂₄, σ₁₄`. -/
theorem hirzebruch_maximalCones_eq {a : ℝ} (ha : 0 < a) :
    maximalCones (hirzebruchTriple a ha).fan =
      {hirzebruchCone13 a ha, hirzebruchCone23 a ha,
        hirzebruchCone24 a ha, hirzebruchCone14 a ha} := by
  ext σ
  rw [hirzebruchTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

@[simp]
theorem hirzebruchCone13_indexSet {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).indexSet (hirzebruchCone13 a ha) = {0, 2} := by
  rw [hirzebruchTriple, hirzebruchCone13, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_trapezoidVert ha 0

@[simp]
theorem hirzebruchCone23_indexSet {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).indexSet (hirzebruchCone23 a ha) = {1, 2} := by
  rw [hirzebruchTriple, hirzebruchCone23, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_trapezoidVert ha 1

@[simp]
theorem hirzebruchCone24_indexSet {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).indexSet (hirzebruchCone24 a ha) = {1, 3} := by
  rw [hirzebruchTriple, hirzebruchCone24, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_trapezoidVert ha 2

@[simp]
theorem hirzebruchCone14_indexSet {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).indexSet (hirzebruchCone14 a ha) = {0, 3} := by
  rw [hirzebruchTriple, hirzebruchCone14, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_trapezoidVert ha 3

private lemma mem_openConeSet_hirzebruch13_iff {a : ℝ} (ha : 0 < a) {z : Fin 4 → ℂ} :
    z ∈ (hirzebruchTriple a ha).openConeSet (hirzebruchCone13 a ha) ↔ z 1 * z 3 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, hirzebruchCone13_indexSet, mul_ne_zero_iff]
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 3 (by decide)⟩
  · rintro ⟨h1, h3⟩ j hj
    fin_cases j <;> simp_all

private lemma mem_openConeSet_hirzebruch23_iff {a : ℝ} (ha : 0 < a) {z : Fin 4 → ℂ} :
    z ∈ (hirzebruchTriple a ha).openConeSet (hirzebruchCone23 a ha) ↔ z 0 * z 3 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, hirzebruchCone23_indexSet, mul_ne_zero_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 3 (by decide)⟩
  · rintro ⟨h0, h3⟩ j hj
    fin_cases j <;> simp_all

private lemma mem_openConeSet_hirzebruch24_iff {a : ℝ} (ha : 0 < a) {z : Fin 4 → ℂ} :
    z ∈ (hirzebruchTriple a ha).openConeSet (hirzebruchCone24 a ha) ↔ z 0 * z 2 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, hirzebruchCone24_indexSet, mul_ne_zero_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 2 (by decide)⟩
  · rintro ⟨h0, h2⟩ j hj
    fin_cases j <;> simp_all

private lemma mem_openConeSet_hirzebruch14_iff {a : ℝ} (ha : 0 < a) {z : Fin 4 → ℂ} :
    z ∈ (hirzebruchTriple a ha).openConeSet (hirzebruchCone14 a ha) ↔ z 1 * z 2 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, hirzebruchCone14_indexSet, mul_ne_zero_iff]
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 2 (by decide)⟩
  · rintro ⟨h1, h2⟩ j hj
    fin_cases j <;> simp_all

/-- Explicit four-open-set union description of `U_Σ` for `ℍ_a`. -/
theorem mem_hirzebruch_openFanSet_iff_mul {a : ℝ} (ha : 0 < a) {z : Fin 4 → ℂ} :
    z ∈ (hirzebruchTriple a ha).openFanSet ↔
      z 0 * z 2 ≠ 0 ∨ z 0 * z 3 ≠ 0 ∨ z 1 * z 2 ≠ 0 ∨ z 1 * z 3 ≠ 0 := by
  rw [FundamentalTriple.mem_openFanSet_iff, hirzebruch_maximalCones_eq ha]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    mem_openConeSet_hirzebruch13_iff, mem_openConeSet_hirzebruch23_iff,
    mem_openConeSet_hirzebruch24_iff, mem_openConeSet_hirzebruch14_iff]
  tauto

/-- Explicit product description `U_Σ = (ℂ² \ {0}) × (ℂ² \ {0})` for `ℍ_a`. -/
theorem mem_hirzebruch_openFanSet_iff_prod {a : ℝ} (ha : 0 < a) {z : Fin 4 → ℂ} :
    z ∈ (hirzebruchTriple a ha).openFanSet ↔
      (z 0 ≠ 0 ∨ z 1 ≠ 0) ∧ (z 2 ≠ 0 ∨ z 3 ≠ 0) := by
  rw [mem_hirzebruch_openFanSet_iff_mul ha]
  simp only [mul_ne_zero_iff]
  tauto

/-- Explicit complex kernel `N_ℂ = {(e^{2πi r}, e^{2πi r}, e^{2πi (a r + s)}, e^{2πi s})}`
for `ℍ_a`. -/
theorem mem_hirzebruch_complexKernel_iff {a : ℝ} (ha : 0 < a) {u : (Fin 4 → ℂ)ˣ} :
    u ∈ (hirzebruchTriple a ha).complexKernel ↔
      ∃ r s : ℂ, u = torusExp ![r, r, (a : ℂ) * r + s, s] := by
  have hker : (hirzebruchTriple a ha).complexKernel = (hirzebruchTriple a ha).expComplexLieAlg :=
    (hirzebruchTriple a ha).complexKernel_eq_expComplexLieAlg_of_span_rays (by
      rw [hirzebruchTriple_quasilattice, hirzebruchTriple_rays, hirzebruchQuasilattice_def])
  rw [hker, FundamentalTriple.mem_expComplexLieAlg_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff] at hz
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp only [FundamentalTriple.rayLinearMapComplex_apply, Fin.sum_univ_four,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, hirzebruchTriple_rays,
      hirzebruchRays_zero, hirzebruchRays_one, hirzebruchRays_two, hirzebruchRays_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg] at h0 h1
    refine ⟨z 1, z 3, ?_⟩
    congr 1
    ext j
    fin_cases j
    · simp; linear_combination h0
    · simp
    · simp; linear_combination h1
    · simp
  · rintro ⟨r, s, rfl⟩
    refine ⟨![r, r, (a : ℂ) * r + s, s], ?_, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff]
    ext i
    fin_cases i
    · simp [FundamentalTriple.rayLinearMapComplex_apply, Fin.sum_univ_four]
    · simp [FundamentalTriple.rayLinearMapComplex_apply, Fin.sum_univ_four]
      ring

/-! ### 5. Charts `V₂₃` and `V₁₃`, Fixed Points, and Generalized Laurent Transition -/

/-- The fixed point of `σ₂₃` is `[1 : 0 : 0 : 1]`. -/
theorem hirzebruch_fixedPoint_23 {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).fixedPoint (hirzebruchCone23_mem_maximalCones ha) =
      (hirzebruchTriple a ha).toricMk
        ⟨![1, 0, 0, 1], (mem_hirzebruch_openFanSet_iff_prod ha).mpr
          ⟨Or.inl one_ne_zero, Or.inr one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, hirzebruchCone23_indexSet]
  fin_cases j <;> simp

/-- The fixed point of `σ₁₃` is `[0 : 1 : 0 : 1]`. -/
theorem hirzebruch_fixedPoint_13 {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).fixedPoint (hirzebruchCone13_mem_maximalCones ha) =
      (hirzebruchTriple a ha).toricMk
        ⟨![0, 1, 0, 1], (mem_hirzebruch_openFanSet_iff_prod ha).mpr
          ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, hirzebruchCone13_indexSet]
  fin_cases j <;> simp

/-- Index enumeration `Fin 2 ≃ I_{σ₂₃}` sending `0 ↦ 1` (`X_2`) and `1 ↦ 2` (`X_3`). -/
noncomputable def hirzebruchEquiv23 (a : ℝ) (ha : 0 < a) :
    Fin 2 ≃ (hirzebruchTriple a ha).indexSet (hirzebruchCone23 a ha) where
  toFun := ![⟨1, by rw [hirzebruchCone23_indexSet]; decide⟩,
             ⟨2, by rw [hirzebruchCone23_indexSet]; decide⟩]
  invFun := fun i ↦ if i.1 = 1 then 0 else 1
  left_inv := fun k ↦ by fin_cases k <;> simp
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [hirzebruchCone23_indexSet] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp

/-- Index enumeration `Fin 2 ≃ I_{σ₁₃}` sending `0 ↦ 0` (`X_1`) and `1 ↦ 2` (`X_3`). -/
noncomputable def hirzebruchEquiv13 (a : ℝ) (ha : 0 < a) :
    Fin 2 ≃ (hirzebruchTriple a ha).indexSet (hirzebruchCone13 a ha) where
  toFun := ![⟨0, by rw [hirzebruchCone13_indexSet]; decide⟩,
             ⟨2, by rw [hirzebruchCone13_indexSet]; decide⟩]
  invFun := fun i ↦ if i.1 = 0 then 0 else 1
  left_inv := fun k ↦ by fin_cases k <;> simp
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [hirzebruchCone13_indexSet] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp

@[simp]
theorem hirzebruchEquiv23_zero (a : ℝ) (ha : 0 < a) :
    (hirzebruchEquiv23 a ha 0).1 = 1 := by rfl

@[simp]
theorem hirzebruchEquiv23_one (a : ℝ) (ha : 0 < a) :
    (hirzebruchEquiv23 a ha 1).1 = 2 := by rfl

@[simp]
theorem hirzebruchEquiv13_zero (a : ℝ) (ha : 0 < a) :
    (hirzebruchEquiv13 a ha 0).1 = 0 := by rfl

@[simp]
theorem hirzebruchEquiv13_one (a : ℝ) (ha : 0 < a) :
    (hirzebruchEquiv13 a ha 1).1 = 2 := by rfl

private lemma piRestricted_hirzebruch23 {a : ℝ} (ha : 0 < a) (x : Fin 2 → ℝ) :
    (hirzebruchTriple a ha).piRestricted (hirzebruchCone23_mem_maximalCones ha)
      (x ∘ (hirzebruchEquiv23 a ha).symm) = WithLp.toLp 2 ![-x 0, -a * x 0 + x 1] := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : (hirzebruchTriple a ha).indexSet (hirzebruchCone23 a ha),
        (x ∘ (hirzebruchEquiv23 a ha).symm) i • (hirzebruchTriple a ha).rays i.1) =
      ∑ k : Fin 2, x k • hirzebruchRays a (hirzebruchEquiv23 a ha k).1 := by
    refine Fintype.sum_equiv (hirzebruchEquiv23 a ha).symm _ _ fun i ↦ ?_
    simp
  rw [hsum, Fin.sum_univ_two]
  apply toLp_two_ext <;> simp [mul_comm]

private lemma piRestricted_hirzebruch13 {a : ℝ} (ha : 0 < a) (x : Fin 2 → ℝ) :
    (hirzebruchTriple a ha).piRestricted (hirzebruchCone13_mem_maximalCones ha)
      (x ∘ (hirzebruchEquiv13 a ha).symm) = WithLp.toLp 2 ![x 0, x 1] := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : (hirzebruchTriple a ha).indexSet (hirzebruchCone13 a ha),
        (x ∘ (hirzebruchEquiv13 a ha).symm) i • (hirzebruchTriple a ha).rays i.1) =
      ∑ k : Fin 2, x k • hirzebruchRays a (hirzebruchEquiv13 a ha k).1 := by
    refine Fintype.sum_equiv (hirzebruchEquiv13 a ha).symm _ _ fun i ↦ ?_
    simp
  rw [hsum, Fin.sum_univ_two]
  apply toLp_two_ext <;> simp

private lemma realTorusExp_eq_iff_sub_int {ι : Type*} {x y : ι → ℝ} :
    realTorusExp x = realTorusExp y ↔ ∀ j, ∃ k : ℤ, x j - y j = k := by
  have h : realTorusExp x = realTorusExp y ↔ realTorusExp (x - y) = 1 := by
    rw [sub_eq_add_neg, realTorusExp_add, realTorusExp_neg, mul_inv_eq_one]
  rw [h, realTorusExp_eq_one_iff]
  rfl

/-- Explicit local cone group `Γ₂₃ = {(1, e^{2πi a h}) | h ∈ ℤ}`. -/
theorem mem_hirzebruch_coneGroup23_iff {a : ℝ} (ha : 0 < a) {u : (Fin 2 → ℂ)ˣ} :
    u ∈ (hirzebruchTriple a ha).reindexLocalConeGroup
        (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha) ↔
      ∃ h : ℤ, u = realTorusExp ![0, a * (h : ℝ)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [piRestricted_hirzebruch23 ha, hirzebruchTriple_quasilattice,
      mem_hirzebruchQuasilattice_iff] at hxq
    obtain ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩ := hxq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm hkh
    refine ⟨h - m, realTorusExp_eq_iff_sub_int.mpr fun j ↦ ?_⟩
    fin_cases j
    · exact ⟨-m, by simp; linarith⟩
    · refine ⟨k, ?_⟩
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_sub]
      linear_combination hkh - a * hm
  · rintro ⟨h, rfl⟩
    refine ⟨![0, a * (h : ℝ)], ?_, rfl⟩
    rw [piRestricted_hirzebruch23 ha, hirzebruchTriple_quasilattice,
      mem_hirzebruchQuasilattice_iff]
    exact ⟨⟨0, by simp⟩, ⟨0, h, by simp [mul_comm]⟩⟩

/-- Explicit local cone group `Γ₁₃ = {(1, e^{2πi a h}) | h ∈ ℤ}`. -/
theorem mem_hirzebruch_coneGroup13_iff {a : ℝ} (ha : 0 < a) {u : (Fin 2 → ℂ)ˣ} :
    u ∈ (hirzebruchTriple a ha).reindexLocalConeGroup
        (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha) ↔
      ∃ h : ℤ, u = realTorusExp ![0, a * (h : ℝ)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [piRestricted_hirzebruch13 ha, hirzebruchTriple_quasilattice,
      mem_hirzebruchQuasilattice_iff] at hxq
    obtain ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩ := hxq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm hkh
    refine ⟨h, realTorusExp_eq_iff_sub_int.mpr fun j ↦ ?_⟩
    fin_cases j
    · exact ⟨m, by simp [hm]⟩
    · refine ⟨k, ?_⟩
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  · rintro ⟨h, rfl⟩
    refine ⟨![0, a * (h : ℝ)], ?_, rfl⟩
    rw [piRestricted_hirzebruch13 ha, hirzebruchTriple_quasilattice,
      mem_hirzebruchQuasilattice_iff]
    exact ⟨⟨0, by simp⟩, ⟨0, h, by simp [mul_comm]⟩⟩

/-- Explicit chart domain `V₂₃ = {[z₁ : z₂ : z₃ : z₄] ∈ ℍ_a | z₁ z₄ ≠ 0}`. -/
theorem hirzebruch_chartDomain23_eq {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).chartDomain (hirzebruchCone23_mem_maximalCones ha) =
      (hirzebruchTriple a ha).toricMk ''
        {z : (hirzebruchTriple a ha).openFanSet | z.1 0 * z.1 3 ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1
  ext z
  exact mem_openConeSet_hirzebruch23_iff ha

/-- Explicit chart map `η₂₃([z₂ : z₃]) = [1 : z₂ : z₃ : 1]`. -/
theorem hirzebruch_chartMap23_apply {a : ℝ} (ha : 0 < a) (z₂ z₃ : ℂ) :
    (hirzebruchTriple a ha).chartMap
        (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha)
        (localQuasifoldMk _ ![z₂, z₃]) =
      (hirzebruchTriple a ha).toricMk
        ⟨![1, z₂, z₃, 1], (mem_hirzebruch_openFanSet_iff_prod ha).mpr
          ⟨Or.inl one_ne_zero, Or.inr one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  ext j
  fin_cases j
  · simp
  · simpa using (hirzebruchTriple a ha).chartLift_coe_equiv
      (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha) ![z₂, z₃] 0
  · simpa using (hirzebruchTriple a ha).chartLift_coe_equiv
      (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha) ![z₂, z₃] 1
  · simp

/-- Explicit chart domain `V₁₃ = {[w₁ : w₂ : w₃ : w₄] ∈ ℍ_a | w₂ w₄ ≠ 0}`. -/
theorem hirzebruch_chartDomain13_eq {a : ℝ} (ha : 0 < a) :
    (hirzebruchTriple a ha).chartDomain (hirzebruchCone13_mem_maximalCones ha) =
      (hirzebruchTriple a ha).toricMk ''
        {w : (hirzebruchTriple a ha).openFanSet | w.1 1 * w.1 3 ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1
  ext w
  exact mem_openConeSet_hirzebruch13_iff ha

/-- Explicit chart map `η₁₃([w₁ : w₃]) = [w₁ : 1 : w₃ : 1]`. -/
theorem hirzebruch_chartMap13_apply {a : ℝ} (ha : 0 < a) (w₁ w₃ : ℂ) :
    (hirzebruchTriple a ha).chartMap
        (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha)
        (localQuasifoldMk _ ![w₁, w₃]) =
      (hirzebruchTriple a ha).toricMk
        ⟨![w₁, 1, w₃, 1], (mem_hirzebruch_openFanSet_iff_prod ha).mpr
          ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  ext j
  fin_cases j
  · simpa using (hirzebruchTriple a ha).chartLift_coe_equiv
      (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha) ![w₁, w₃] 0
  · simp
  · simpa using (hirzebruchTriple a ha).chartLift_coe_equiv
      (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha) ![w₁, w₃] 1
  · simp

/-- Overlap membership criterion for `[z₂ : z₃]` in `η₂₃⁻¹(V₂₃ ∩ V₁₃)`: `z₂ ≠ 0`. -/
theorem hirzebruch_mem_overlap_23_13 {a : ℝ} (ha : 0 < a) {z₂ z₃ : ℂ} (hz₂ : z₂ ≠ 0) :
    localQuasifoldMk
        ((hirzebruchTriple a ha).reindexLocalConeGroup
          (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha))
        ![z₂, z₃] ∈
      (hirzebruchTriple a ha).chartOverlap
        (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha)
        (hirzebruchCone13_mem_maximalCones ha) := by
  rw [FundamentalTriple.mem_chartOverlap_iff]
  intro l hl
  fin_cases l
  · exact hz₂
  · simp at hl

/-- **Chart transition `η₁₃⁻¹ ∘ η₂₃` on `ℍ_a`**: for `z₂ ≠ 0` and any logarithm branch `w₂` with
`e^{2πi w₂} = z₂`, the transition sends `[z₂ : z₃]` to `[z₂⁻¹ : z₂^{-a} z₃]`. -/
theorem hirzebruch_chartTransition_23_to_13 {a : ℝ} (ha : 0 < a) {z₂ z₃ w₂ : ℂ}
    (hz₂ : z₂ ≠ 0) (hw₂ : Complex.exp (2 * ↑Real.pi * Complex.I * w₂) = z₂) :
    ((hirzebruchTriple a ha).chartTransition
        (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha)
        (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha)
        ⟨localQuasifoldMk _ ![z₂, z₃], hirzebruch_mem_overlap_23_13 ha hz₂⟩).1 =
      localQuasifoldMk _ ![z₂⁻¹, expRealPower (-a) w₂ * z₃] := by
  let T := hirzebruchTriple a ha
  apply T.chartMap_injective (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha)
  rw [FundamentalTriple.chartMap_chartTransition, hirzebruch_chartMap23_apply ha,
    hirzebruch_chartMap13_apply ha, FundamentalTriple.toricMk_eq_iff]
  let g : (Fin 4 → ℂ)ˣ := torusExp ![w₂, w₂, (a : ℂ) * w₂, 0]
  have hg : g ∈ T.complexKernel := by
    refine (mem_hirzebruch_complexKernel_iff ha).mpr ⟨w₂, 0, ?_⟩
    simp [g]
  refine ⟨g, hg, funext fun j ↦ ?_⟩
  simp only [Pi.mul_apply, g, torusExp_coe_apply]
  fin_cases j
  · simp [hw₂, mul_inv_cancel₀ hz₂]
  · simp [hw₂]
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      expRealPower_def, Complex.ofReal_neg]
    rw [← mul_assoc, ← Complex.exp_add]
    have hzero : 2 * ↑Real.pi * Complex.I * ((a : ℂ) * w₂) +
        2 * ↑Real.pi * Complex.I * -(a : ℂ) * w₂ = 0 := by ring
    rw [hzero, Complex.exp_zero, one_mul]
  · simp

/-- Principal-branch specialization of `hirzebruch_chartTransition_23_to_13` using
`chosenLog z₂`. -/
theorem hirzebruch_chartTransition_23_to_13_chosenLog {a : ℝ} (ha : 0 < a) {z₂ z₃ : ℂ}
    (hz₂ : z₂ ≠ 0) :
    ((hirzebruchTriple a ha).chartTransition
        (hirzebruchCone23_mem_maximalCones ha) (hirzebruchEquiv23 a ha)
        (hirzebruchCone13_mem_maximalCones ha) (hirzebruchEquiv13 a ha)
        ⟨localQuasifoldMk _ ![z₂, z₃], hirzebruch_mem_overlap_23_13 ha hz₂⟩).1 =
      localQuasifoldMk _ ![z₂⁻¹, expRealPower (-a) (chosenLog z₂) * z₃] :=
  hirzebruch_chartTransition_23_to_13 ha hz₂ (exp_chosenLog hz₂)

end Papers.arxiv_2212_11104

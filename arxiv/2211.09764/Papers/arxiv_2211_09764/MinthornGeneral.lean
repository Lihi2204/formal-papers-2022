module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rauan Kaldybayev, "A generalization of
   Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem",
   arXiv:2211.09764 (v1), https://arxiv.org/abs/2211.09764v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09764.MinthornNormalized

/-!
# Minthorn's Quadrilateral Theorem for General Quadrilaterals

Formalizes Theorem 4.4 and Corollary 4.5 of `arXiv:2211.09764v1` for
arbitrary planar quadrilaterals `Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4` under standard Lean
axioms by reducing to the normalized quadrilateral `stdQuad p` via Lemma 4.1
(`exists_affineEquiv_stdQuad`) and transporting every geometric predicate across the resulting
invertible affine transformation.

## Main declarations

* `Papers.arxiv_2211_09764.isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple`:
  equivalence of strict convexity and convex vertex position for any simple quadrilateral with no
  three collinear vertices.
* `Papers.arxiv_2211_09764.theorem_2_of_convexPosition`: unconditional general Minthorn
  nine-point conic theorem (without assuming `Q.IsSimple ℝ`), where hyperbolicity is equivalent to
  `VerticesInConvexPosition Q`.
* `Papers.arxiv_2211_09764.theorem_2`: repaired Theorem 4.4 for simple
  quadrilaterals `Q.IsSimple ℝ`, where hyperbolicity is equivalent to `IsStrictlyConvexQuad Q`.
* `Papers.arxiv_2211_09764.theorem_2_unique_locus`: uniqueness of the nine-point conic locus
  determined by Parts 1 and 2.
* `Papers.arxiv_2211_09764.theorem_2_part5_counterexample_without_isSimple`: counterexample
  witnessed by the self-intersecting bowtie quadrilateral `bowtieCounterexampleQuad`, showing that
  Part 5 of Theorem 4.4 fails literally if `Q.IsSimple ℝ` is omitted.
* `Papers.arxiv_2211_09764.corollary_4_5`: Corollary 4.5 (complete-quadrangle reformulation:
  all six pairwise midpoints and all three opposite-pair line intersections lie on the nine-point
  conic).
* `Papers.arxiv_2211_09764.theorem_2_nonvacuous_strictlyConvex`,
  `Papers.arxiv_2211_09764.theorem_2_nonvacuous_nonConvex_simple`: non-vacuity witnesses for both
  hyperbolic (strictly convex) and elliptic (simple non-convex) regimes of Theorem 4.4.

## Source correspondence

`main.tex` (`arXiv:2211.09764v1`):
* `\label{thm:theorem 2}`: `theorem_2`, `theorem_2_of_convexPosition`, `theorem_2_unique_locus`.
* Corollary following `\label{thm:theorem 2}`: `corollary_4_5`.

## Formalization Notes

Part 5 of `\label{thm:theorem 2}` in `arXiv:2211.09764v1` omits the hypothesis that the
quadrilateral $Q$ is simple (non-self-intersecting);
`theorem_2_part5_counterexample_without_isSimple` refutes the literal statement without
`Q.IsSimple ℝ`, while `theorem_2` proves the repaired statement and
`theorem_2_of_convexPosition` proves the unconditional characterization via
`VerticesInConvexPosition`. See `README.md#formalization-notes`.
-/

public section

open scoped EuclideanGeometry Affine

namespace Papers.arxiv_2211_09764

/-! ### Private Affine Transport Helpers -/

private lemma quad_mean_eq_midpoint_midpoints (a b c d : EuclideanSpace ℝ (Fin 2)) :
    (1 / 4 : ℝ) • (a + b + c + d) = midpoint ℝ (midpoint ℝ a b) (midpoint ℝ c d) := by
  simp only [midpoint_eq_smul_add, invOf_eq_inv]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private lemma affineEquiv_map_quad_mean
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    φ ((1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) =
      (1 / 4 : ℝ) • ((Q.map φ.toAffineMap) 0 + (Q.map φ.toAffineMap) 1 +
        (Q.map φ.toAffineMap) 2 + (Q.map φ.toAffineMap) 3) := by
  rw [quad_mean_eq_midpoint_midpoints, quad_mean_eq_midpoint_midpoints,
    ← AffineEquiv.coe_toAffineMap, AffineMap.map_midpoint, AffineMap.map_midpoint,
    AffineMap.map_midpoint]
  simp only [Polygon.map_apply]

private lemma affineEquiv_map_midpoint
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b : EuclideanSpace ℝ (Fin 2)) :
    φ (midpoint ℝ a b) = midpoint ℝ (φ a) (φ b) := by
  rw [← AffineEquiv.coe_toAffineMap, AffineMap.map_midpoint]

private lemma mem_symm_image_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {H' : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ φ.symm '' H' ↔ φ x ∈ H' := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨φ x, hx, by simp⟩

private lemma image_symm_image
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (H' : Set (EuclideanSpace ℝ (Fin 2))) :
    φ '' (φ.symm '' H') = H' := by
  ext y
  exact ⟨by rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hy ↦ ⟨φ.symm y, ⟨y, hy, rfl⟩, by simp⟩⟩

private lemma mem_affineSpan_pair_map_iff
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b x : EuclideanSpace ℝ (Fin 2)) :
    φ x ∈ affineSpan ℝ ({φ a, φ b} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
  change φ.toAffineMap x ∈ (affineSpan ℝ ({φ.toAffineMap a, φ.toAffineMap b} :
      Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ↔
    x ∈ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))
  rw [← Set.image_pair, ← AffineSubspace.map_span, AffineSubspace.coe_map]
  exact φ.injective.mem_set_image

private lemma inter_mem_of_pair_symm
    {H : Set (EuclideanSpace ℝ (Fin 2))} {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : (∃ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H)) :
    (∃ x, x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H) :=
  ⟨let ⟨x, hx1, hx2, hxH⟩ := h.1; ⟨x, hx2, hx1, hxH⟩,
    fun x hx1 hx2 ↦ h.2 x hx2 hx1⟩

private lemma inter_mem_of_pair_comm_left
    {H : Set (EuclideanSpace ℝ (Fin 2))} {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : (∃ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H)) :
    (∃ x, x ∈ affineSpan ℝ ({b, a} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({b, a} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H) := by
  simpa only [Set.pair_comm a b] using h

private lemma inter_mem_of_pair_comm_right
    {H : Set (EuclideanSpace ℝ (Fin 2))} {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : (∃ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({c, d} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H)) :
    (∃ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({d, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({d, c} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H) := by
  simpa only [Set.pair_comm c d] using h

/-! ### Convexity Equivalence for General Simple Quadrilaterals -/

/-- For any simple planar quadrilateral with no three collinear vertices, strict convexity is
equivalent to its four vertices lying in convex position. -/
theorem isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnc : NoThreeCollinear Q) (hsimp : Q.IsSimple ℝ) :
    IsStrictlyConvexQuad Q ↔ VerticesInConvexPosition Q := by
  obtain ⟨φ, p, hQ⟩ := exists_affineEquiv_stdQuad hnc
  have hnc' : NoThreeCollinear (stdQuad p) := by
    rwa [← hQ, noThreeCollinear_map_iff]
  have hsimp' : (stdQuad p).IsSimple ℝ := by
    rw [← hQ]
    exact (Polygon.isSimple_map_iff (f := φ.toAffineMap) φ.injective).mpr hsimp
  calc IsStrictlyConvexQuad Q
      ↔ IsStrictlyConvexQuad (Q.map φ.toAffineMap) := (isStrictlyConvexQuad_map_iff φ Q).symm
    _ ↔ IsStrictlyConvexQuad (stdQuad p) := by rw [hQ]
    _ ↔ VerticesInConvexPosition (stdQuad p) :=
        isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple_stdQuad hnc' hsimp'
    _ ↔ VerticesInConvexPosition (Q.map φ.toAffineMap) := by rw [hQ]
    _ ↔ VerticesInConvexPosition Q := verticesInConvexPosition_map_iff φ Q

/-! ### General Minthorn Quadrilateral Theorem (Theorem 4.4) -/

/-- General Minthorn nine-point conic theorem without assuming simplicity: for any quadrilateral
$Q$ that is not a trapezoid, has non-parallel diagonals, and has no three collinear vertices, the
locus $H$ of centers of conics passing through all four vertices of $Q$ is an ellipse or hyperbola
containing the nine characteristic points, uniquely centered at the arithmetic mean of the four
vertices, and hyperbolic if and only if the four vertices of $Q$ are in convex position. -/
theorem theorem_2_of_convexPosition {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnt : ¬ IsTrapezoid Q) (hnd : ¬ HasParallelDiagonals Q) (hnc : NoThreeCollinear Q) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)),
      (IsConic H ∧ (IsEllipse H ∨ IsHyperbola H)) ∧
      (∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H) ∧
      (∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d ∧
        ∀ c', IsCenter K c' → c' = d) ∧
      ((∀ i : Fin 4, midpoint ℝ (Q i) (Q (finRotate 4 i)) ∈ H) ∧
        midpoint ℝ (Q 0) (Q 2) ∈ H ∧
        midpoint ℝ (Q 1) (Q 3) ∈ H ∧
        (∃ h02, IsHiddenVertex02 Q h02 ∧ h02 ∈ H) ∧
        (∀ h02, IsHiddenVertex02 Q h02 → h02 ∈ H) ∧
        (∃ h13, IsHiddenVertex13 Q h13 ∧ h13 ∈ H) ∧
        (∀ h13, IsHiddenVertex13 Q h13 → h13 ∈ H) ∧
        (∃ d, d ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ H) ∧
        (∀ d, d ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ H)) ∧
      (IsCenter H ((1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) ∧
        ∀ c', IsCenter H c' → c' = (1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) ∧
      (IsHyperbola H ↔ VerticesInConvexPosition Q) := by
  obtain ⟨φ, p, hQ⟩ := exists_affineEquiv_stdQuad hnc
  have hnt' : ¬ IsTrapezoid (stdQuad p) := by rwa [← hQ, isTrapezoid_map_iff]
  have hnd' : ¬ HasParallelDiagonals (stdQuad p) := by rwa [← hQ, hasParallelDiagonals_map_iff]
  have hnc' : NoThreeCollinear (stdQuad p) := by rwa [← hQ, noThreeCollinear_map_iff]
  obtain ⟨H', hcls', h2', h1', hpts', hctr', hhyp'⟩ :=
    theorem_2_square_of_convexPosition hnt' hnd' hnc'
  have hvert : ∀ i : Fin 4, φ (Q i) = stdQuad p i := fun i ↦ by
    rw [← hQ, Polygon.map_apply, AffineEquiv.coe_toAffineMap]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := φ.symm '' H'
  have hcls : IsEllipse H ∨ IsHyperbola H := by
    rcases hcls' with hE | hHyp
    · exact .inl ((isEllipse_image_affineEquiv_iff φ.symm H').mpr hE)
    · exact .inr ((isHyperbola_image_affineEquiv_iff φ.symm H').mpr hHyp)
  have hconic : IsConic H := by
    rcases hcls with hE | hHyp
    · exact isEllipse_isConic hE
    · exact isHyperbola_isConic hHyp
  have hpart1 : ∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H := by
    intro K c hK hpass hc
    rw [mem_symm_image_iff]
    have hK' : IsConic (φ '' K) := (isConic_image_affineEquiv_iff φ K).mpr hK
    have hpass' : PassesThroughQuad (stdQuad p) (φ '' K) := by
      rw [← hQ]
      exact (passesThroughQuad_map_iff φ Q K).mpr hpass
    have hc' : IsCenter (φ '' K) (φ c) := (isCenter_image_affineEquiv_iff φ K c).mpr hc
    exact h1' (φ '' K) (φ c) hK' hpass' hc'
  have hpart2 : ∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d ∧
      ∀ c', IsCenter K c' → c' = d := by
    intro d hd
    have hd' : φ d ∈ H' := (mem_symm_image_iff φ).mp hd
    obtain ⟨K', hK', hpass', hc', huniq'⟩ := h2' (φ d) hd'
    refine ⟨φ.symm '' K', (isConic_image_affineEquiv_iff φ.symm K').mpr hK', ?_, ?_, ?_⟩
    · apply (passesThroughQuad_map_iff φ Q (φ.symm '' K')).mp
      rw [hQ, image_symm_image]
      exact hpass'
    · apply (isCenter_image_affineEquiv_iff φ (φ.symm '' K') d).mp
      rw [image_symm_image]
      exact hc'
    · intro c' hc''
      have hc''' : IsCenter K' (φ c') := by
        have := (isCenter_image_affineEquiv_iff φ (φ.symm '' K') c').mpr hc''
        rwa [image_symm_image] at this
      exact φ.injective (huniq' (φ c') hc''')
  rcases hpts' with ⟨_, _, _, _, _, _, _, _, _, hside', hdm02', hdm13',
    ⟨h02', hh02', h02'mem⟩, h02'all, ⟨h13', hh13', h13'mem⟩, h13'all,
    ⟨d', hd'02, hd'13, hd'mem⟩, hd'all⟩
  have hpart3_side : ∀ i : Fin 4, midpoint ℝ (Q i) (Q (finRotate 4 i)) ∈ H := by
    intro i
    rw [mem_symm_image_iff, affineEquiv_map_midpoint, hvert i, hvert (finRotate 4 i)]
    exact hside' i
  have hpart3_dm02 : midpoint ℝ (Q 0) (Q 2) ∈ H := by
    rw [mem_symm_image_iff, affineEquiv_map_midpoint, hvert 0, hvert 2]
    exact hdm02'
  have hpart3_dm13 : midpoint ℝ (Q 1) (Q 3) ∈ H := by
    rw [mem_symm_image_iff, affineEquiv_map_midpoint, hvert 1, hvert 3]
    exact hdm13'
  have hpart3_h02_ex : ∃ h02, IsHiddenVertex02 Q h02 ∧ h02 ∈ H := by
    refine ⟨φ.symm h02', ?_, ⟨h02', h02'mem, rfl⟩⟩
    apply (isHiddenVertex02_map_iff φ Q (φ.symm h02')).mp
    rw [hQ, φ.apply_symm_apply]
    exact hh02'
  have hpart3_h02_all : ∀ h02, IsHiddenVertex02 Q h02 → h02 ∈ H := by
    intro h02 hh
    rw [mem_symm_image_iff]
    apply h02'all (φ h02)
    rw [← hQ]
    exact (isHiddenVertex02_map_iff φ Q h02).mpr hh
  have hpart3_h13_ex : ∃ h13, IsHiddenVertex13 Q h13 ∧ h13 ∈ H := by
    refine ⟨φ.symm h13', ?_, ⟨h13', h13'mem, rfl⟩⟩
    apply (isHiddenVertex13_map_iff φ Q (φ.symm h13')).mp
    rw [hQ, φ.apply_symm_apply]
    exact hh13'
  have hpart3_h13_all : ∀ h13, IsHiddenVertex13 Q h13 → h13 ∈ H := by
    intro h13 hh
    rw [mem_symm_image_iff]
    apply h13'all (φ h13)
    rw [← hQ]
    exact (isHiddenVertex13_map_iff φ Q h13).mpr hh
  have hpart3_diag_ex :
      ∃ d, d ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        d ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧ d ∈ H := by
    refine ⟨φ.symm d', ?_, ?_, ⟨d', hd'mem, rfl⟩⟩
    · apply (mem_affineSpan_pair_map_iff φ (Q 0) (Q 2) (φ.symm d')).mp
      rw [φ.apply_symm_apply, hvert 0, hvert 2]
      exact hd'02
    · apply (mem_affineSpan_pair_map_iff φ (Q 1) (Q 3) (φ.symm d')).mp
      rw [φ.apply_symm_apply, hvert 1, hvert 3]
      exact hd'13
  have hpart3_diag_all :
      ∀ d, d ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) →
        d ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) → d ∈ H := by
    intro d hd02 hd13
    rw [mem_symm_image_iff]
    apply hd'all (φ d)
    · rw [← hvert 0, ← hvert 2]
      exact (mem_affineSpan_pair_map_iff φ (Q 0) (Q 2) d).mpr hd02
    · rw [← hvert 1, ← hvert 3]
      exact (mem_affineSpan_pair_map_iff φ (Q 1) (Q 3) d).mpr hd13
  have hmean_eq : φ ((1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) = !₂[(1 + p 0) / 4, (1 + p 1) / 4] := by
    rw [affineEquiv_map_quad_mean φ Q, hQ, hctr'.2.2]
  have hpart4_ctr : IsCenter H ((1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) := by
    apply (isCenter_image_affineEquiv_iff φ H _).mp
    rw [image_symm_image, hmean_eq]
    exact hctr'.1
  have hpart4_uniq : ∀ c', IsCenter H c' → c' = (1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3) := by
    intro c' hc'
    have hc'' : IsCenter H' (φ c') := by
      have := (isCenter_image_affineEquiv_iff φ H c').mpr hc'
      rwa [image_symm_image] at this
    exact φ.injective ((hctr'.2.1 (φ c') hc'').trans hmean_eq.symm)
  have hpart5 : IsHyperbola H ↔ VerticesInConvexPosition Q := by
    calc IsHyperbola H
        ↔ IsHyperbola H' := isHyperbola_image_affineEquiv_iff φ.symm H'
      _ ↔ VerticesInConvexPosition (stdQuad p) := hhyp'
      _ ↔ VerticesInConvexPosition (Q.map φ.toAffineMap) := by rw [hQ]
      _ ↔ VerticesInConvexPosition Q := verticesInConvexPosition_map_iff φ Q
  exact ⟨H, ⟨hconic, hcls⟩, hpart1, hpart2,
    ⟨hpart3_side, hpart3_dm02, hpart3_dm13, hpart3_h02_ex, hpart3_h02_all,
      hpart3_h13_ex, hpart3_h13_all, hpart3_diag_ex, hpart3_diag_all⟩,
    ⟨hpart4_ctr, hpart4_uniq⟩, hpart5⟩

/-- Minthorn's nine-point conic theorem (repaired with `Q.IsSimple ℝ`): for any simple
quadrilateral $Q$ that is not a trapezoid, has non-parallel diagonals, and has no three collinear
vertices, there exists a conic $H$ (an ellipse or hyperbola) whose points are precisely the centers
of conics passing through the four vertices of $Q$, containing the nine characteristic points,
uniquely centered at the arithmetic mean of the four vertices, and forming a hyperbola if and only
if $Q$ is strictly convex. -/
theorem theorem_2 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hsimp : Q.IsSimple ℝ) (hnt : ¬ IsTrapezoid Q)
    (hnd : ¬ HasParallelDiagonals Q) (hnc : NoThreeCollinear Q) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)),
      (IsConic H ∧ (IsEllipse H ∨ IsHyperbola H)) ∧
      (∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H) ∧
      (∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d ∧
        ∀ c', IsCenter K c' → c' = d) ∧
      ((∀ i : Fin 4, midpoint ℝ (Q i) (Q (finRotate 4 i)) ∈ H) ∧
        midpoint ℝ (Q 0) (Q 2) ∈ H ∧
        midpoint ℝ (Q 1) (Q 3) ∈ H ∧
        (∃ h02, IsHiddenVertex02 Q h02 ∧ h02 ∈ H) ∧
        (∀ h02, IsHiddenVertex02 Q h02 → h02 ∈ H) ∧
        (∃ h13, IsHiddenVertex13 Q h13 ∧ h13 ∈ H) ∧
        (∀ h13, IsHiddenVertex13 Q h13 → h13 ∈ H) ∧
        (∃ d, d ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          d ∈ H) ∧
        (∀ d, d ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) →
          d ∈ H)) ∧
      (IsCenter H ((1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) ∧
        ∀ c', IsCenter H c' → c' = (1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)) ∧
      (IsHyperbola H ↔ IsStrictlyConvexQuad Q) := by
  obtain ⟨H, hcls, h1, h2, h3, h4, h5⟩ := theorem_2_of_convexPosition hnt hnd hnc
  exact ⟨H, hcls, h1, h2, h3, h4,
    h5.trans (isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple hnc hsimp).symm⟩

/-- Uniqueness of the nine-point conic locus: any two planar sets containing all centers of conics
passing through $Q$ and consisting solely of such centers coincide. -/
theorem theorem_2_unique_locus {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {H₁ H₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h₁1 : ∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H₁)
    (h₁2 : ∀ d ∈ H₁, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d)
    (h₂1 : ∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H₂)
    (h₂2 : ∀ d ∈ H₂, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d) :
    H₁ = H₂ := by
  ext d
  constructor
  · intro hd
    rcases h₁2 d hd with ⟨K, hK, hpass, hc⟩
    exact h₂1 K d hK hpass hc
  · intro hd
    rcases h₂2 d hd with ⟨K, hK, hpass, hc⟩
    exact h₁1 K d hK hpass hc

/-! ### Counterexample to Literal Hyperbolicity Equivalence Without Simplicity -/

/-- Counterexample refuting the literal equivalence between hyperbolicity of the nine-point conic
and strict convexity when `Q.IsSimple ℝ` is omitted: for the self-intersecting bowtie quadrilateral
`bowtieCounterexampleQuad`, all standing hypotheses (`¬ IsTrapezoid`, `¬ HasParallelDiagonals`,
`NoThreeCollinear`) hold, yet the unique nine-point conic locus is a hyperbola even though the
quadrilateral is not strictly convex. -/
theorem theorem_2_part5_counterexample_without_isSimple :
    ∃ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      ¬ IsTrapezoid Q ∧ ¬ HasParallelDiagonals Q ∧ NoThreeCollinear Q ∧
      ∀ H : Set (EuclideanSpace ℝ (Fin 2)),
        (∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H) →
        (∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d) →
        ¬ (IsHyperbola H ↔ IsStrictlyConvexQuad Q) := by
  refine ⟨bowtieCounterexampleQuad, ?_⟩
  rw [bowtieCounterexampleQuad_def]
  have hnc : NoThreeCollinear (stdQuad !₂[(1 / 2 : ℝ), -1]) := by
    rw [noThreeCollinear_stdQuad_iff]
    norm_num
  have hnt : ¬ IsTrapezoid (stdQuad !₂[(1 / 2 : ℝ), -1]) := by
    rw [isTrapezoid_stdQuad_iff hnc]
    norm_num
  have hnd : ¬ HasParallelDiagonals (stdQuad !₂[(1 / 2 : ℝ), -1]) := by
    rw [hasParallelDiagonals_stdQuad_iff hnc]
    norm_num
  refine ⟨hnt, hnd, hnc, fun H h1 h2 hiff ↦ ?_⟩
  have hHeq : H = ninePointConic !₂[(1 / 2 : ℝ), -1] :=
    ninePointConic_eq_of_center_iff hnc hnt hnd h2 h1
  have hhyp : IsHyperbola H := by
    rw [hHeq, ninePointConic_isHyperbola_iff_verticesInConvexPosition hnc hnt hnd]
    exact verticesInConvexPosition_stdQuad_bowtie
  exact not_isStrictlyConvexQuad_stdQuad_bowtie (hiff.mp hhyp)

/-! ### Complete-Quadrangle Nine-Point Formulation -/

/-- Complete-quadrangle nine-point corollary: for any non-trapezoid quadrilateral $Q$ with
non-parallel diagonals and no three collinear vertices and its nine-point conic locus $H$, $H$
contains the midpoint of every segment joining two distinct vertices of $Q$, and for every partition
of the four vertices into two complementary pairs, the two lines joining the pairs meet at a point
of $H$ (and every such intersection point lies on $H$). -/
theorem corollary_4_5 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hnt : ¬ IsTrapezoid Q) (hnd : ¬ HasParallelDiagonals Q) (hnc : NoThreeCollinear Q)
    {H : Set (EuclideanSpace ℝ (Fin 2))}
    (h1 : ∀ K c, IsConic K → PassesThroughQuad Q K → IsCenter K c → c ∈ H)
    (h2 : ∀ d ∈ H, ∃ K, IsConic K ∧ PassesThroughQuad Q K ∧ IsCenter K d) :
    (∀ i j : Fin 4, i ≠ j → midpoint ℝ (Q i) (Q j) ∈ H) ∧
    (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (∃ x, x ∈ affineSpan ℝ ({Q i, Q j} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∈ affineSpan ℝ ({Q k, Q l} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
      (∀ x, x ∈ affineSpan ℝ ({Q i, Q j} : Set (EuclideanSpace ℝ (Fin 2))) →
        x ∈ affineSpan ℝ ({Q k, Q l} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H)) := by
  obtain ⟨H₀, -, h₀1, h₀2,
    ⟨hside, hdm02, hdm13, hh02_ex, hh02_all, hh13_ex, hh13_all, hdiag_ex, hdiag_all⟩,
    -, -⟩ := theorem_2_of_convexPosition hnt hnd hnc
  have hEq : H = H₀ :=
    theorem_2_unique_locus h1 h2 h₀1 fun d hd ↦
      let ⟨K, hK, hpass, hc, _⟩ := h₀2 d hd; ⟨K, hK, hpass, hc⟩
  subst hEq
  have hs0 : midpoint ℝ (Q 0) (Q 1) ∈ H := by simpa using hside 0
  have hs1 : midpoint ℝ (Q 1) (Q 2) ∈ H := by simpa using hside 1
  have hs2 : midpoint ℝ (Q 2) (Q 3) ∈ H := by simpa using hside 2
  have hs3 : midpoint ℝ (Q 3) (Q 0) ∈ H := by simpa using hside 3
  have hpair0123 :
      (∃ x, x ∈ affineSpan ℝ ({Q 0, Q 1} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          x ∈ affineSpan ℝ ({Q 2, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
        (∀ x, x ∈ affineSpan ℝ ({Q 0, Q 1} : Set (EuclideanSpace ℝ (Fin 2))) →
          x ∈ affineSpan ℝ ({Q 2, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H) := by
    constructor
    · rcases hh02_ex with ⟨x, hx, hxH⟩
      rcases isHiddenVertex02_iff.mp hx with ⟨-, hx0, hx2⟩
      exact ⟨x, by simpa [mem_extSide_iff] using hx0, by simpa [mem_extSide_iff] using hx2, hxH⟩
    · intro x hx0 hx2
      exact hh02_all x (isHiddenVertex02_iff.mpr
        ⟨hnt, by simpa [mem_extSide_iff] using hx0, by simpa [mem_extSide_iff] using hx2⟩)
  have hpair1230 :
      (∃ x, x ∈ affineSpan ℝ ({Q 1, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          x ∈ affineSpan ℝ ({Q 3, Q 0} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
        (∀ x, x ∈ affineSpan ℝ ({Q 1, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) →
          x ∈ affineSpan ℝ ({Q 3, Q 0} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H) := by
    constructor
    · rcases hh13_ex with ⟨x, hx, hxH⟩
      rcases isHiddenVertex13_iff.mp hx with ⟨-, hx1, hx3⟩
      exact ⟨x, by simpa [mem_extSide_iff] using hx1, by simpa [mem_extSide_iff] using hx3, hxH⟩
    · intro x hx1 hx3
      exact hh13_all x (isHiddenVertex13_iff.mpr
        ⟨hnt, by simpa [mem_extSide_iff] using hx1, by simpa [mem_extSide_iff] using hx3⟩)
  have hpair0213 :
      (∃ x, x ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          x ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) ∧ x ∈ H) ∧
        (∀ x, x ∈ affineSpan ℝ ({Q 0, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) →
          x ∈ affineSpan ℝ ({Q 1, Q 3} : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ H) :=
    ⟨hdiag_ex, hdiag_all⟩
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact hs0
      | exact hs1
      | exact hs2
      | exact hs3
      | exact hdm02
      | exact hdm13
      | rwa [midpoint_comm]
  · intro i j k l hij hik hil hjk hjl hkl
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hil
      | exact absurd rfl hjk
      | exact absurd rfl hjl
      | exact absurd rfl hkl
      | exact hpair0123
      | exact inter_mem_of_pair_comm_right hpair0123
      | exact inter_mem_of_pair_comm_left hpair0123
      | exact inter_mem_of_pair_comm_left (inter_mem_of_pair_comm_right hpair0123)
      | exact inter_mem_of_pair_symm hpair0123
      | exact inter_mem_of_pair_comm_right (inter_mem_of_pair_symm hpair0123)
      | exact inter_mem_of_pair_comm_left (inter_mem_of_pair_symm hpair0123)
      | exact inter_mem_of_pair_comm_left
          (inter_mem_of_pair_comm_right (inter_mem_of_pair_symm hpair0123))
      | exact hpair1230
      | exact inter_mem_of_pair_comm_right hpair1230
      | exact inter_mem_of_pair_comm_left hpair1230
      | exact inter_mem_of_pair_comm_left (inter_mem_of_pair_comm_right hpair1230)
      | exact inter_mem_of_pair_symm hpair1230
      | exact inter_mem_of_pair_comm_right (inter_mem_of_pair_symm hpair1230)
      | exact inter_mem_of_pair_comm_left (inter_mem_of_pair_symm hpair1230)
      | exact inter_mem_of_pair_comm_left
          (inter_mem_of_pair_comm_right (inter_mem_of_pair_symm hpair1230))
      | exact hpair0213
      | exact inter_mem_of_pair_comm_right hpair0213
      | exact inter_mem_of_pair_comm_left hpair0213
      | exact inter_mem_of_pair_comm_left (inter_mem_of_pair_comm_right hpair0213)
      | exact inter_mem_of_pair_symm hpair0213
      | exact inter_mem_of_pair_comm_right (inter_mem_of_pair_symm hpair0213)
      | exact inter_mem_of_pair_comm_left (inter_mem_of_pair_symm hpair0213)
      | exact inter_mem_of_pair_comm_left
          (inter_mem_of_pair_comm_right (inter_mem_of_pair_symm hpair0213))

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the strictly convex (hyperbolic) regime of Minthorn's nine-point conic
theorem, realized by the standard quadrilateral `stdQuad (2, 2)`. -/
theorem theorem_2_nonvacuous_strictlyConvex :
    ∃ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      Q.IsSimple ℝ ∧ ¬ IsTrapezoid Q ∧ ¬ HasParallelDiagonals Q ∧
        NoThreeCollinear Q ∧ IsStrictlyConvexQuad Q := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
  have hsc : IsStrictlyConvexQuad (stdQuad p) := by
    rw [isStrictlyConvexQuad_stdQuad_iff]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnc : NoThreeCollinear (stdQuad p) := by
    rw [noThreeCollinear_stdQuad_iff]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnt : ¬ IsTrapezoid (stdQuad p) := by
    rw [isTrapezoid_stdQuad_iff hnc]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnd : ¬ HasParallelDiagonals (stdQuad p) := by
    rw [hasParallelDiagonals_stdQuad_iff hnc]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨stdQuad p, isSimple_stdQuad_of_strictlyConvex hsc, hnt, hnd, hnc, hsc⟩

/-- Non-vacuity witness for the simple non-convex (elliptic) regime of Minthorn's nine-point conic
theorem, realized by the dart quadrilateral `stdQuad (1/4, 1/4)`. -/
theorem theorem_2_nonvacuous_nonConvex_simple :
    ∃ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      Q.IsSimple ℝ ∧ ¬ IsTrapezoid Q ∧ ¬ HasParallelDiagonals Q ∧
        NoThreeCollinear Q ∧ ¬ IsStrictlyConvexQuad Q := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 4 : ℝ), 1 / 4]
  have hnc : NoThreeCollinear (stdQuad p) := by
    rw [noThreeCollinear_stdQuad_iff]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnt : ¬ IsTrapezoid (stdQuad p) := by
    rw [isTrapezoid_stdQuad_iff hnc]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnd : ¬ HasParallelDiagonals (stdQuad p) := by
    rw [hasParallelDiagonals_stdQuad_iff hnc]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnsc : ¬ IsStrictlyConvexQuad (stdQuad p) := by
    rw [isStrictlyConvexQuad_stdQuad_iff]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨stdQuad p, isSimple_stdQuad_dart, hnt, hnd, hnc, hnsc⟩

end Papers.arxiv_2211_09764

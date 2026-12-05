module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import Papers.arxiv_2209_09800.Defs

/-!
# Polygonal Face Decompositions, Euler's Formula, and Area Bounds for 2-Connected Matchstick Graphs

For every finite $2$-vertex-connected simple graph $G$ equipped with a matchstick drawing $p$ in
the Euclidean plane, all faces are bounded by simple unit-edge polygons (`main.tex:181`). This
module defines the polygonal face decomposition structure `MatchstickFaceDecomp G p` and establishes
Euler's formula, edge-face double counting, the basic edge identity $e = 3n - 3 - b - F$, the area
decomposition and equilateral-triangle lower bound, and incident vertex-face counts.

## Main declarations

- **Polygonal cycle bridge**: `cyclePolygon`, `three_le_length_of_isSimpleCycle`,
  `neZero_length_of_isSimpleCycle`, `IsMatchstickDrawing.isSimple_cyclePolygon`,
  `IsMatchstickDrawing.edgeLength_cyclePolygon`,
  `IsMatchstickDrawing.isEquilateral_cyclePolygon`, `IsMatchstickDrawing.perimeter_cyclePolygon`,
  `IsMatchstickDrawing.image_planeToComplexL2_boundary_cyclePolygon`,
  `IsMatchstickDrawing.enclosedRegion_cyclePolygon`,
  `IsMatchstickDrawing.openEnclosedRegion_cyclePolygon`,
  `IsMatchstickDrawing.measureReal_enclosedRegion_cyclePolygon_of_length_eq_three`.
- **2-connected face decomposition and identities**: `MatchstickFaceDecomp`,
  `MatchstickFaceDecomp.outerLength`, `MatchstickFaceDecomp.faceCount`,
  `MatchstickFaceDecomp.faceExcess`, `MatchstickFaceDecomp.two_mul_ncard_edgeSet`,
  `MatchstickFaceDecomp.ncard_edgeSet_add_outerLength_add_faceExcess`,
  `MatchstickFaceDecomp.cast_ncard_edgeSet_eq`,
  `MatchstickFaceDecomp.ncard_edgeSet_add_one_le_faceCount_three_add`,
  `MatchstickFaceDecomp.measureReal_enclosedRegion_outerCycle`,
  `MatchstickFaceDecomp.sqrt_three_div_four_mul_faceCount_three_le_area`,
  `MatchstickFaceDecomp.sqrt_three_div_four_mul_faceCount_three_lt_area`,
  `MatchstickFaceDecomp.card_innerFaces_filter_mem_of_notMem_outerCycle`,
  `MatchstickFaceDecomp.card_innerFaces_filter_mem_of_mem_outerCycle`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 2.2 (`main.tex:180–196`): polygonal faces of 2-connected matchstick drawings,
  `\eqref{Euler}`, `\eqref{double-counting}`, and `\eqref{basic-identity}`.
- Section 2.3 (`main.tex:204–226, 303–305`): triangular-face count `\label{f3bound}`, equilateral
  triangle area $\sqrt{3}/4$, area lower bound $A > (\sqrt{3}/4) f_3$, and interior vs. boundary
  vertex incident-face counts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph
open scoped unitInterval

/-! ### 1. Planar polygonal cycle bridge `cyclePolygon` -/

section CyclePolygon

variable {V : Type*}

/-- Planar polygon in `EuclideanSpace ℝ (Fin 2)` traced by a vertex list `C : List V` under
placement `p`. -/
def cyclePolygon (p : V → EuclideanSpace ℝ (Fin 2)) (C : List V) :
    Polygon (EuclideanSpace ℝ (Fin 2)) C.length := ⟨fun i ↦ p C[i.1]⟩

/-- Explicit unfolding of `cyclePolygon`. -/
theorem cyclePolygon_def (p : V → EuclideanSpace ℝ (Fin 2)) (C : List V) :
    cyclePolygon p C = ⟨fun i ↦ p C[i.1]⟩ := by rfl

/-- Vertex evaluation of `cyclePolygon` at index `i : Fin C.length`. -/
@[simp, grind =]
theorem cyclePolygon_apply (p : V → EuclideanSpace ℝ (Fin 2)) (C : List V) (i : Fin C.length) :
    cyclePolygon p C i = p C[i.1] := by rfl

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

/-- Every simple cycle `C` in `G` has length at least `3`. -/
theorem three_le_length_of_isSimpleCycle {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : 3 ≤ C.length := hC.2.1

/-- `NeZero C.length` for any simple cycle `C` in `G`. -/
theorem neZero_length_of_isSimpleCycle {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : NeZero C.length := ⟨by have := hC.2.1; omega⟩

private lemma adj_cyclePolygon_step {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) :
    G.Adj C[i.1] (C[(finRotate C.length i).1]'(finRotate C.length i).2) := by
  simpa only [val_finRotate_eq_mod hC.length_pos i] using hC.2.2 i.1 i.2

private lemma sym2_cycle_step_injective {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    Function.Injective (fun i : Fin C.length ↦
      s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)) := by
  intro i j heq
  have hn : 3 ≤ C.length := hC.2.1
  have hmod_i := val_finRotate_eq_mod hC.length_pos i
  have hmod_j := val_finRotate_eq_mod hC.length_pos j
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
  · exfalso
    have hi : i.1 = (j.1 + 1) % C.length :=
      ((List.Nodup.getElem_inj_iff hC.1).mp h1).trans hmod_j
    have hj : (i.1 + 1) % C.length = j.1 :=
      hmod_i.symm.trans ((List.Nodup.getElem_inj_iff hC.1).mp h2)
    by_cases hij1 : i.1 + 1 < C.length <;> by_cases hjj1 : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hij1] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      rw [Nat.mod_eq_of_lt hij1] at hj; rw [hj_eq, Nat.mod_self] at hi; omega
    · have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hi_eq, Nat.mod_self] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hj_eq, Nat.mod_self] at hi; omega

/-- In a matchstick drawing, every simple cycle `C` of `G` traces a simple planar polygon. -/
theorem IsMatchstickDrawing.isSimple_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : (cyclePolygon p C).IsSimple ℝ := by
  refine ⟨fun i ↦ ?_, fun i j x hij hxi hxj ↦ ?_⟩
  · simp only [cyclePolygon_apply]; exact hD.injective.ne (adj_cyclePolygon_step hC i).ne
  · rw [Polygon.edgeSet, affineSegment_eq_segment] at hxi hxj
    simp only [cyclePolygon_apply] at hxi hxj ⊢
    obtain ⟨w, ⟨hw_i, hw_j⟩, rfl⟩ := hD.segment_inter_subset (adj_cyclePolygon_step hC i)
      (adj_cyclePolygon_step hC j) ((sym2_cycle_step_injective hC).ne hij) ⟨hxi, hxj⟩
    have hidx : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
        C[a]'ha = C[b]'hb → a = b := fun _ _ h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
    rcases hw_i with rfl | rfl <;> rcases hw_j with hEq | hEq
    · exact (hij (Fin.ext (hidx i.2 j.2 hEq))).elim
    · exact Or.inr ⟨Fin.ext (hidx i.2 _ hEq), rfl⟩
    · exact Or.inl ⟨(Fin.ext (hidx _ j.2 hEq)).symm, congrArg p hEq⟩
    · exact (hij ((finRotate C.length).injective (Fin.ext (hidx _ _ hEq)))).elim

/-- Every edge of `cyclePolygon p C` in a matchstick drawing has length `1`. -/
theorem IsMatchstickDrawing.edgeLength_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (i : Fin C.length) :
    (cyclePolygon p C).edgeLength i = 1 := by
  rw [Polygon.edgeLength_def, cyclePolygon_apply, cyclePolygon_apply]
  exact hD.dist_eq_one (adj_cyclePolygon_step hC i)

/-- `cyclePolygon p C` is equilateral for any simple cycle `C` in a matchstick drawing. -/
theorem IsMatchstickDrawing.isEquilateral_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : (cyclePolygon p C).IsEquilateral :=
  Polygon.isEquilateral_iff.mpr fun i j ↦ by
    rw [hD.edgeLength_cyclePolygon hC i, hD.edgeLength_cyclePolygon hC j]

/-- The perimeter of `cyclePolygon p C` in a matchstick drawing equals `(C.length : ℝ)`. -/
theorem IsMatchstickDrawing.perimeter_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : (cyclePolygon p C).perimeter = (C.length : ℝ) := by
  rw [Polygon.perimeter_def]; simp [hD.edgeLength_cyclePolygon hC]

/-- Pushing `(cyclePolygon p C).boundary ℝ` to `ℂ` via `planeToComplexL2` recovers the planar
Jordan curve `ChenYuPlanar.cycleCurve` of `C`. -/
theorem IsMatchstickDrawing.image_planeToComplexL2_boundary_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (_hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    planeToComplexL2 '' (cyclePolygon p C).boundary ℝ =
      ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) C := by
  ext z; rw [ChenYuPlanar.mem_cycleCurve_iff]
  simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment, cyclePolygon_apply,
    image_iUnion, mem_iUnion]
  constructor
  · rintro ⟨i, hz⟩
    refine ⟨C[i.1], C[(finRotate C.length i).1], adj_cyclePolygon_step hC i, ⟨i.1, i.2, ?_⟩, ?_⟩
    · simp only [val_finRotate_eq_mod hC.length_pos i]
    · rwa [range_straightLineArc]
  · rintro ⟨u, v, _, ⟨k, hk, heq⟩, hz⟩
    rw [range_straightLineArc] at hz
    let i : Fin C.length := ⟨k, hk⟩
    have heq' : s(u, v) = s(C[i.1], C[(finRotate C.length i).1]) := by
      simpa only [i, val_finRotate_eq_mod hC.length_pos i] using heq
    rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, hz⟩
    · exact ⟨i, by rwa [segment_symm] at hz⟩

/-- `(cyclePolygon p C).enclosedRegion` is the `planeToComplexL2` preimage of
`TauCeti.filledHull (cycleCurve ...)`. -/
theorem IsMatchstickDrawing.enclosedRegion_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    (cyclePolygon p C).enclosedRegion =
      planeToComplexL2 ⁻¹'
        TauCeti.filledHull (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
          (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) C) := by
  rw [Polygon.enclosedRegion_eq_preimage_filledHull, ← Polygon.image_planeToComplexL2_boundary,
    hD.image_planeToComplexL2_boundary_cyclePolygon hC]

/-- `(cyclePolygon p C).openEnclosedRegion` is the `planeToComplexL2` preimage of
`TauCeti.jordanInside (cycleCurve ...)`. -/
theorem IsMatchstickDrawing.openEnclosedRegion_cyclePolygon {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    (cyclePolygon p C).openEnclosedRegion =
      planeToComplexL2 ⁻¹'
        TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
          (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) C) := by
  rw [Polygon.openEnclosedRegion_def, Polygon.interiorRegion_def,
    ← Polygon.image_planeToComplexL2_boundary,
    hD.image_planeToComplexL2_boundary_cyclePolygon hC, TauCeti.jordanInside_def]

/-- Every triangular simple cycle (`C.length = 3`) in a matchstick drawing bounds a region of
planar Lebesgue area `√3 / 4` (`main.tex:304`). -/
theorem IsMatchstickDrawing.measureReal_enclosedRegion_cyclePolygon_of_length_eq_three
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) (hlen : C.length = 3) :
    volume.real (cyclePolygon p C).enclosedRegion = Real.sqrt 3 / 4 := by
  have : NeZero C.length := neZero_length_of_isSimpleCycle hC
  rw [(hD.isSimple_cyclePolygon hC).measureReal_enclosedRegion_eq_abs_signedArea,
    Polygon.signedArea_stdPlaneOrientation_eq_complex_shoelace]
  let e : Fin 3 ≃ Fin C.length := (finCongr hlen).symm
  have he_val : ∀ j : Fin 3, (e j).1 = j.1 := fun _ ↦ rfl
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  have hrot : ∀ j : Fin 3, finRotate C.length (e j) = e (finRotate 3 j) := fun j ↦ by
    apply Fin.ext
    rw [val_finRotate_eq_mod hC.length_pos, he_val, he_val, hlen]; fin_cases j <;> decide
  simp only [hrot, cyclePolygon_apply, planeToComplexL2_re, planeToComplexL2_im, he_val]
  set p₀ := p (C[0]'(by omega)); set p₁ := p (C[1]'(by omega)); set p₂ := p (C[2]'(by omega))
  change |((p₀ 0 * p₁ 1 - p₁ 0 * p₀ 1) + (p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1) +
    (p₂ 0 * p₀ 1 - p₀ 0 * p₂ 1)) / 2| = Real.sqrt 3 / 4
  have hsq : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      Dist.dist a b = 1 → (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := fun {a b} hd ↦ by
    have h1 : ‖b - a‖ ^ 2 = 1 := by rw [← dist_eq_norm, _root_.dist_comm, hd, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h1; exact h1
  have hs01 := hsq (show Dist.dist p₀ p₁ = 1 by
    simpa only [p₀, p₁, hlen, show (0 + 1) % 3 = 1 by decide] using
      hD.dist_eq_one (hC.2.2 0 (by omega)))
  have hs12 := hsq (show Dist.dist p₁ p₂ = 1 by
    simpa only [p₁, p₂, hlen, show (1 + 1) % 3 = 2 by decide] using
      hD.dist_eq_one (hC.2.2 1 (by omega)))
  have hs02 := hsq (show Dist.dist p₀ p₂ = 1 by
    rw [_root_.dist_comm]
    simpa only [p₀, p₂, hlen, show (2 + 1) % 3 = 0 by decide] using
      hD.dist_eq_one (hC.2.2 2 (by omega)))
  set u₀ := p₁ 0 - p₀ 0; set u₁ := p₁ 1 - p₀ 1
  set v₀ := p₂ 0 - p₀ 0; set v₁ := p₂ 1 - p₀ 1
  have hdot : 2 * (u₀ * v₀ + u₁ * v₁) = 1 := by
    have hd : (v₀ - u₀) ^ 2 + (v₁ - u₁) ^ 2 = 1 := by
      simpa [u₀, u₁, v₀, v₁, sub_sub_sub_cancel_right] using hs12
    linear_combination hs01 + hs02 - hd
  have hdet_sq : (u₀ * v₁ - u₁ * v₀) ^ 2 = 3 / 4 := by
    have hlag : (u₀ * v₁ - u₁ * v₀) ^ 2 + (u₀ * v₀ + u₁ * v₁) ^ 2 =
        (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by ring
    rw [hs01, hs02, one_mul] at hlag; nlinarith
  have hsum_eq : (p₀ 0 * p₁ 1 - p₁ 0 * p₀ 1 + (p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1) +
      (p₂ 0 * p₀ 1 - p₀ 0 * p₂ 1)) / 2 = (u₀ * v₁ - u₁ * v₀) / 2 := by
    dsimp [u₀, u₁, v₀, v₁]; ring
  rw [hsum_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have habs_sq : |u₀ * v₁ - u₁ * v₀| ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [sq_abs, hdet_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have habs : |u₀ * v₁ - u₁ * v₀| = Real.sqrt 3 / 2 := by
    nlinarith [abs_nonneg (u₀ * v₁ - u₁ * v₀), Real.sqrt_nonneg 3]
  rw [habs]; ring

end CyclePolygon

/-! ### 2. `MatchstickFaceDecomp` and Euler / double-counting / area / degree identities -/

section FaceDecompIdentities

variable {V : Type*}

/-- Polygonal face decomposition of a finite $2$-connected matchstick drawing `(G, p)`, bundling
the outer boundary cycle `outerCycle` and the finite set of bounded polygonal faces `innerFaces`
together with disjointness, covering, edge-face incidence multiplicities, local vertex-fan chains,
global inner-face edge-connectedness, and Euler's formula (`main.tex:181–195`). -/
structure MatchstickFaceDecomp (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) where
  /-- Underlying matchstick drawing of `G`. -/
  matchstick : IsMatchstickDrawing G p
  /-- Outer boundary cycle of `(G, p)`. -/
  outerCycle : List V
  /-- `outerCycle` encloses all vertices and edges of `G`. -/
  outer_isOuterCycle :
    ChenYuPlanar.IsOuterCycleDrawing G (planeToComplexL2 ∘ p)
      (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) outerCycle
  /-- Bounded polygonal inner faces of `(G, p)`. -/
  innerFaces : Finset (List V)
  /-- Every inner face is a simple cycle of `G`. -/
  inner_isSimpleCycle : ∀ C ∈ innerFaces, ChenYuPlanar.IsSimpleCycle G C
  /-- No placed vertex lies in the open enclosed region of any inner face. -/
  inner_open_vertex_notMem :
    ∀ C ∈ innerFaces, ∀ v : V, p v ∉ (cyclePolygon p C).openEnclosedRegion
  /-- No closed edge segment intersects the open enclosed region of any inner face. -/
  inner_open_disjoint_segment :
    ∀ C ∈ innerFaces, ∀ ⦃u v : V⦄, G.Adj u v →
      Disjoint (cyclePolygon p C).openEnclosedRegion (segment ℝ (p u) (p v))
  /-- Distinct inner faces have pairwise disjoint open enclosed regions. -/
  inner_open_pairwise_disjoint :
    ∀ C₁ ∈ innerFaces, ∀ C₂ ∈ innerFaces, C₁ ≠ C₂ →
      Disjoint (cyclePolygon p C₁).openEnclosedRegion (cyclePolygon p C₂).openEnclosedRegion
  /-- Every inner face's closed enclosed region lies inside the outer enclosed region. -/
  inner_enclosed_subset_outer :
    ∀ C ∈ innerFaces,
      (cyclePolygon p C).enclosedRegion ⊆ (cyclePolygon p outerCycle).enclosedRegion
  /-- The closed outer enclosed region is the union of the closed inner-face enclosed regions. -/
  enclosed_eq_biUnion :
    (cyclePolygon p outerCycle).enclosedRegion =
      ⋃ C ∈ innerFaces, (cyclePolygon p C).enclosedRegion
  /-- Every edge on `outerCycle` belongs to a unique inner face. -/
  outer_edge_unique_inner :
    ∀ (e : Sym2 V) [DecidablePred (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)],
      e ∈ G.edgeSet → e ∈ ChenYuPlanar.cycleEdgeSet outerCycle →
        (innerFaces.filter (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)).card = 1
  /-- Every interior edge of `G` belongs to exactly two inner faces. -/
  interior_edge_two_inner :
    ∀ (e : Sym2 V) [DecidablePred (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)],
      e ∈ G.edgeSet → e ∉ ChenYuPlanar.cycleEdgeSet outerCycle →
        (innerFaces.filter (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)).card = 2
  /-- Any two edges incident to a vertex `v` are linked by a chain of inner faces containing `v`. -/
  vertex_innerFaces_chain :
    ∀ (v : V) ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → v ∈ e₁ → v ∈ e₂ →
      Relation.ReflTransGen
        (fun f₁ f₂ ↦ ∃ C ∈ innerFaces,
          v ∈ C ∧ v ∈ f₁ ∧ v ∈ f₂ ∧
          f₁ ∈ ChenYuPlanar.cycleEdgeSet C ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet C)
        e₁ e₂
  /-- Any two inner faces are connected by a chain of edge-sharing inner faces. -/
  innerFaces_connected :
    ∀ ⦃C₁ C₂ : List V⦄, C₁ ∈ innerFaces → C₂ ∈ innerFaces →
      Relation.ReflTransGen
        (fun A B ↦ A ∈ innerFaces ∧ B ∈ innerFaces ∧
          ∃ e, e ∈ ChenYuPlanar.cycleEdgeSet A ∧ e ∈ ChenYuPlanar.cycleEdgeSet B)
        C₁ C₂
  /-- Euler's formula `|V| + |innerFaces| = |E| + 1` (`\eqref{Euler}`, `main.tex:185`). -/
  euler_formula : Nat.card V + innerFaces.card = G.edgeSet.ncard + 1

namespace MatchstickFaceDecomp

variable {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}

/-- Combined vertex-avoidance and edge-disjointness of `(cyclePolygon p C).openEnclosedRegion`
for every `C ∈ D.innerFaces`. -/
theorem inner_open_disjoint_drawing (D : MatchstickFaceDecomp G p) {C : List V}
    (hC : C ∈ D.innerFaces) :
    (∀ v : V, p v ∉ (cyclePolygon p C).openEnclosedRegion) ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        Disjoint (cyclePolygon p C).openEnclosedRegion (segment ℝ (p u) (p v)) :=
  ⟨D.inner_open_vertex_notMem C hC, D.inner_open_disjoint_segment C hC⟩

/-- Length `b` of the outer boundary cycle (`main.tex:182`). -/
def outerLength (D : MatchstickFaceDecomp G p) : ℕ := D.outerCycle.length

/-- Explicit unfolding of `MatchstickFaceDecomp.outerLength`. -/
theorem outerLength_def (D : MatchstickFaceDecomp G p) :
    D.outerLength = D.outerCycle.length := by rfl

/-- Number `f_i` of inner faces bounded by a cycle of length `i` (`main.tex:182`). -/
def faceCount (D : MatchstickFaceDecomp G p) (i : ℕ) : ℕ :=
  (D.innerFaces.filter (fun C ↦ C.length = i)).card

/-- Explicit unfolding of `MatchstickFaceDecomp.faceCount`. -/
theorem faceCount_def (D : MatchstickFaceDecomp G p) :
    D.faceCount = fun i : ℕ ↦ (D.innerFaces.filter (fun C ↦ C.length = i)).card := by rfl

/-- Evaluation of `MatchstickFaceDecomp.faceCount` at `i`. -/
@[simp, grind =]
theorem faceCount_apply (D : MatchstickFaceDecomp G p) (i : ℕ) :
    D.faceCount i = (D.innerFaces.filter (fun C ↦ C.length = i)).card := by rfl

/-- Total inner-face excess `F = ∑_{C ∈ innerFaces} (|C| - 3)` (`main.tex:191`). -/
def faceExcess (D : MatchstickFaceDecomp G p) : ℕ := ∑ C ∈ D.innerFaces, (C.length - 3)

/-- Explicit unfolding of `MatchstickFaceDecomp.faceExcess`. -/
theorem faceExcess_def (D : MatchstickFaceDecomp G p) :
    D.faceExcess = ∑ C ∈ D.innerFaces, (C.length - 3) := by rfl

/-- The outer boundary cycle has length at least `3`. -/
theorem three_le_outerLength (D : MatchstickFaceDecomp G p) : 3 ≤ D.outerLength :=
  D.outer_isOuterCycle.cycle.2.1

/-- Every inner face has length at least `3`. -/
theorem three_le_length_innerFace (D : MatchstickFaceDecomp G p) {C : List V}
    (hC : C ∈ D.innerFaces) : 3 ≤ C.length := (D.inner_isSimpleCycle C hC).2.1

/-- `(cyclePolygon p D.outerCycle)` is a simple planar polygon. -/
theorem isSimple_outerCycle (D : MatchstickFaceDecomp G p) :
    (cyclePolygon p D.outerCycle).IsSimple ℝ :=
  D.matchstick.isSimple_cyclePolygon D.outer_isOuterCycle.cycle

/-- Every inner face polygon `cyclePolygon p C` is simple. -/
theorem isSimple_innerFace (D : MatchstickFaceDecomp G p) {C : List V} (hC : C ∈ D.innerFaces) :
    (cyclePolygon p C).IsSimple ℝ :=
  D.matchstick.isSimple_cyclePolygon (D.inner_isSimpleCycle C hC)

/-- Perimeter of `cyclePolygon p D.outerCycle` equals `(D.outerLength : ℝ)`. -/
@[simp, grind =]
theorem perimeter_outerCycle (D : MatchstickFaceDecomp G p) :
    (cyclePolygon p D.outerCycle).perimeter = (D.outerLength : ℝ) :=
  D.matchstick.perimeter_cyclePolygon D.outer_isOuterCycle.cycle

/-- Every matchstick face decomposition has at least one inner face. -/
theorem innerFaces_nonempty (D : MatchstickFaceDecomp G p) : D.innerFaces.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have henc := D.enclosed_eq_biUnion
  rw [hemp] at henc; simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at henc
  have : NeZero D.outerCycle.length := neZero_length_of_isSimpleCycle D.outer_isOuterCycle.cycle
  have hpos := D.isSimple_outerCycle.measureReal_enclosedRegion_pos
  rw [henc, measureReal_empty] at hpos; exact lt_irrefl 0 hpos

/-- `D.faceExcess = 0` iff every inner face is a triangle (`C.length = 3`). -/
theorem faceExcess_eq_zero_iff (D : MatchstickFaceDecomp G p) :
    D.faceExcess = 0 ↔ ∀ C ∈ D.innerFaces, C.length = 3 := by
  rw [faceExcess_def, Finset.sum_eq_zero_iff]
  exact forall_congr' fun C ↦ imp_congr_right fun hC ↦ by
    have := D.three_le_length_innerFace hC; omega

/-- `D.faceExcess = 1` iff `D` has one quadrilateral inner face and all other inner faces are
triangles (`main.tex:223`). -/
theorem faceExcess_eq_one_iff (D : MatchstickFaceDecomp G p) :
    D.faceExcess = 1 ↔
      ∃ C₄ ∈ D.innerFaces, C₄.length = 4 ∧ ∀ C ∈ D.innerFaces, C ≠ C₄ → C.length = 3 := by
  classical
  rw [faceExcess_def]; constructor
  · intro hsum
    obtain ⟨C₄, hC₄, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ C ∈ D.innerFaces, (C.length - 3) ≠ 0)
    rw [← Finset.add_sum_erase _ _ hC₄] at hsum
    have := D.three_le_length_innerFace hC₄
    have h0 : ∑ C ∈ D.innerFaces.erase C₄, (C.length - 3) = 0 := by omega
    refine ⟨C₄, hC₄, by omega, fun C hC hne ↦ ?_⟩
    have hz := Finset.sum_eq_zero_iff.mp h0 C (Finset.mem_erase.mpr ⟨hne, hC⟩)
    have := D.three_le_length_innerFace hC; omega
  · rintro ⟨C₄, hC₄, hlen4, hrest⟩
    rw [← Finset.add_sum_erase _ _ hC₄, hlen4]
    have h0 : ∑ C ∈ D.innerFaces.erase C₄, (C.length - 3) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        rw [hrest C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1]; rfl
    rw [h0]

private lemma ncard_cycleEdgeSet {H : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle H C) :
    (ChenYuPlanar.cycleEdgeSet C).ncard = C.length := by
  let f : Fin C.length → Sym2 V :=
    fun i ↦ s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)
  have hrange : range f = ChenYuPlanar.cycleEdgeSet C := by
    ext e
    refine ⟨fun ⟨i, he⟩ ↦ ⟨i.1, i.2, ?_⟩, fun ⟨k, hk, he⟩ ↦ ⟨⟨k, hk⟩, ?_⟩⟩
    · have hf : f i = s(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos i]
      exact hf ▸ he.symm
    · have hf :
          f ⟨k, hk⟩ = s(C[k], C[(k + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos ⟨k, hk⟩]
      exact hf.symm ▸ he.symm
  rw [← hrange, Set.ncard_range_of_injective (sym2_cycle_step_injective hC), Nat.card_fin]

private lemma length_mem_Icc_of_inner [Finite V] (D : MatchstickFaceDecomp G p) {C : List V}
    (hC : C ∈ D.innerFaces) : C.length ∈ Finset.Icc 3 (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine Finset.mem_Icc.mpr ⟨D.three_le_length_innerFace hC, ?_⟩
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup (D.inner_isSimpleCycle C hC).1]
  exact C.toFinset.card_le_univ

/-- Decomposition of `D.innerFaces.card` into `∑_{i = 3}^{|V|} f_i` (`main.tex:185`). -/
theorem card_innerFaces_eq_sum_faceCount [Finite V] (D : MatchstickFaceDecomp G p) :
    D.innerFaces.card = ∑ i ∈ Finset.Icc 3 (Nat.card V), D.faceCount i :=
  Finset.card_eq_sum_card_fiberwise fun _ hC ↦ D.length_mem_Icc_of_inner hC

/-- Decomposition of `∑_{C ∈ innerFaces} |C|` into `∑_{i = 3}^{|V|} i * f_i` (`main.tex:189`). -/
theorem sum_length_innerFaces_eq_sum_faceCount [Finite V] (D : MatchstickFaceDecomp G p) :
    ∑ C ∈ D.innerFaces, C.length = ∑ i ∈ Finset.Icc 3 (Nat.card V), i * D.faceCount i := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ hC ↦ D.length_mem_Icc_of_inner hC)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const_nat (fun C hC ↦ (Finset.mem_filter.mp hC).2), mul_comm, faceCount_apply]

/-- Decomposition of `D.faceExcess` into `∑_{i = 4}^{|V|} (i - 3) * f_i` (`main.tex:191`). -/
theorem faceExcess_eq_sum_faceCount [Finite V] (D : MatchstickFaceDecomp G p) :
    D.faceExcess = ∑ i ∈ Finset.Icc 4 (Nat.card V), (i - 3) * D.faceCount i := by
  rw [faceExcess_def,
    ← Finset.sum_fiberwise_of_maps_to (fun _ hC ↦ D.length_mem_Icc_of_inner hC),
    ← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 3 ≤ 4))]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const_nat (fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]), mul_comm,
      faceCount_apply]
  · intro i hi hnot
    rw [Finset.mem_Icc] at hi hnot
    have hi3 : i = 3 := by omega
    subst hi3
    exact Finset.sum_eq_zero fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]; rfl

/-- Euler's formula indexed by face lengths `f_i` (`\eqref{Euler}`, `main.tex:185`). -/
theorem euler_sum_faceCount [Finite V] (D : MatchstickFaceDecomp G p) :
    Nat.card V + ∑ i ∈ Finset.Icc 3 (Nat.card V), D.faceCount i = G.edgeSet.ncard + 1 := by
  rw [← D.card_innerFaces_eq_sum_faceCount, D.euler_formula]

private lemma sum_ncard_inter_cycleEdgeSet [Finite V] (D : MatchstickFaceDecomp G p)
    {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (S ∩ ChenYuPlanar.cycleEdgeSet D.outerCycle).ncard +
      ∑ C ∈ D.innerFaces, (S ∩ ChenYuPlanar.cycleEdgeSet C).ncard = 2 * S.ncard := by
  classical
  let hSfin := Set.toFinite S
  let E : Finset (Sym2 V) := hSfin.toFinset
  have hinter : ∀ C : List V, (S ∩ ChenYuPlanar.cycleEdgeSet C).ncard =
      (E.filter (· ∈ ChenYuPlanar.cycleEdgeSet C)).card := fun C ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp [E, hSfin.mem_toFinset]
  rw [hinter D.outerCycle, Finset.sum_congr rfl fun C _ ↦ hinter C]
  have hswap : ∑ C ∈ D.innerFaces, (E.filter (· ∈ ChenYuPlanar.cycleEdgeSet C)).card =
      ∑ e ∈ E, (D.innerFaces.filter (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, Finset.card_filter, ← Finset.sum_add_distrib]
  have htwo : ∀ e ∈ E, (if e ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle then 1 else 0) +
      (D.innerFaces.filter (fun C ↦ e ∈ ChenYuPlanar.cycleEdgeSet C)).card = 2 := by
    intro e he
    have heG : e ∈ G.edgeSet := hS (hSfin.mem_toFinset.mp he)
    split_ifs with hmem
    · rw [D.outer_edge_unique_inner e heG hmem]
    · rw [D.interior_edge_two_inner e heG hmem]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset E, hSfin.coe_toFinset]

/-- **Edge-face double counting (`\eqref{double-counting}`, `main.tex:189`)**:
`2 * |E(G)| = b + ∑_{C ∈ innerFaces} |C|`. -/
theorem two_mul_ncard_edgeSet [Finite V] (D : MatchstickFaceDecomp G p) :
    2 * G.edgeSet.ncard = D.outerLength + ∑ C ∈ D.innerFaces, C.length := by
  have hsub : ∀ {C : List V}, ChenYuPlanar.IsSimpleCycle G C →
      G.edgeSet ∩ ChenYuPlanar.cycleEdgeSet C = ChenYuPlanar.cycleEdgeSet C := fun hC ↦
    inter_eq_self_of_subset_right fun e he ↦
      Sym2.ind (fun _ _ he ↦ G.mem_edgeSet.mpr (hC.adj_of_mem_cycleEdgeSet he)) e he
  rw [← D.sum_ncard_inter_cycleEdgeSet Subset.rfl, hsub D.outer_isOuterCycle.cycle,
    ncard_cycleEdgeSet D.outer_isOuterCycle.cycle, outerLength_def]
  exact congrArg (D.outerCycle.length + ·) (Finset.sum_congr rfl fun C hC ↦ by
    rw [hsub (D.inner_isSimpleCycle C hC), ncard_cycleEdgeSet (D.inner_isSimpleCycle C hC)])

/-- Edge-face double counting indexed by `f_i` (`\eqref{double-counting}`, `main.tex:189`). -/
theorem two_mul_ncard_edgeSet_eq_sum_faceCount [Finite V] (D : MatchstickFaceDecomp G p) :
    2 * G.edgeSet.ncard = D.outerLength + ∑ i ∈ Finset.Icc 3 (Nat.card V), i * D.faceCount i := by
  rw [← D.sum_length_innerFaces_eq_sum_faceCount, D.two_mul_ncard_edgeSet]

/-- **Basic identity (`\eqref{basic-identity}`, `main.tex:194`, `ℕ` form)**:
`e + 3 + b + F = 3n`. -/
theorem ncard_edgeSet_add_outerLength_add_faceExcess [Finite V] (D : MatchstickFaceDecomp G p) :
    G.edgeSet.ncard + 3 + D.outerLength + D.faceExcess = 3 * Nat.card V := by
  have hex : D.faceExcess + 3 * D.innerFaces.card = ∑ C ∈ D.innerFaces, C.length := by
    have h3 : 3 * D.innerFaces.card = ∑ _C ∈ D.innerFaces, 3 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [faceExcess_def, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have := D.three_le_length_innerFace hC; omega
  have := D.euler_formula; have := D.two_mul_ncard_edgeSet; omega

/-- **Basic identity (`\eqref{basic-identity}`, `main.tex:194`, `ℝ` form)**:
`e = 3n - 3 - b - F`. -/
theorem cast_ncard_edgeSet_eq [Finite V] (D : MatchstickFaceDecomp G p) :
    (G.edgeSet.ncard : ℝ) =
      3 * (Nat.card V : ℝ) - 3 - (D.outerLength : ℝ) - (D.faceExcess : ℝ) := by
  have h : ((G.edgeSet.ncard + 3 + D.outerLength + D.faceExcess : ℕ) : ℝ) =
      ((3 * Nat.card V : ℕ) : ℝ) :=
    congrArg Nat.cast D.ncard_edgeSet_add_outerLength_add_faceExcess
  push_cast at h; linarith

/-- Triangular-face lower bound identity `e + 1 ≤ f_3 + F + n` (`\label{f3bound}`,
`main.tex:210`). -/
theorem ncard_edgeSet_add_one_le_faceCount_three_add (D : MatchstickFaceDecomp G p) :
    G.edgeSet.ncard + 1 ≤ D.faceCount 3 + D.faceExcess + Nat.card V := by
  have hcard_le : D.innerFaces.card ≤ D.faceCount 3 + D.faceExcess := by
    rw [faceCount_apply, Finset.card_filter, faceExcess_def, ← Finset.sum_add_distrib,
      Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun C hC ↦ ?_
    have := D.three_le_length_innerFace hC; split_ifs <;> omega
  have := D.euler_formula; omega

/-- **Area additivity**: the planar Lebesgue area enclosed by `D.outerCycle` equals the sum of the
areas enclosed by the inner faces `C ∈ D.innerFaces`. -/
theorem measureReal_enclosedRegion_outerCycle (D : MatchstickFaceDecomp G p) :
    volume.real (cyclePolygon p D.outerCycle).enclosedRegion =
      ∑ C ∈ D.innerFaces, volume.real (cyclePolygon p C).enclosedRegion := by
  have hbd_null : volume (⋃ C ∈ D.innerFaces, (cyclePolygon p C).boundary ℝ) = 0 :=
    (measure_biUnion_null_iff D.innerFaces.countable_toSet).mpr fun C _ ↦
      (cyclePolygon p C).volume_boundary_eq_zero
  have hopen_union :
      (cyclePolygon p D.outerCycle).enclosedRegion =
        (⋃ C ∈ D.innerFaces, (cyclePolygon p C).openEnclosedRegion) ∪
          (⋃ C ∈ D.innerFaces, (cyclePolygon p C).boundary ℝ) := by
    rw [D.enclosed_eq_biUnion]
    ext x; simp only [Polygon.enclosedRegion_def, mem_union, mem_iUnion]
    exact ⟨fun ⟨C, hC, hx⟩ ↦ hx.elim (fun h ↦ .inl ⟨C, hC, h⟩) (fun h ↦ .inr ⟨C, hC, h⟩),
      fun h ↦ h.elim (fun ⟨C, hC, hx⟩ ↦ ⟨C, hC, .inl hx⟩) (fun ⟨C, hC, hx⟩ ↦ ⟨C, hC, .inr hx⟩)⟩
  have hvol_eq :
      volume (cyclePolygon p D.outerCycle).enclosedRegion =
        volume (⋃ C ∈ D.innerFaces, (cyclePolygon p C).openEnclosedRegion) := by
    refine le_antisymm ?_ (measure_mono (by rw [hopen_union]; exact subset_union_left))
    calc
      volume (cyclePolygon p D.outerCycle).enclosedRegion
          ≤ volume (⋃ C ∈ D.innerFaces, (cyclePolygon p C).openEnclosedRegion) +
              volume (⋃ C ∈ D.innerFaces, (cyclePolygon p C).boundary ℝ) := by
            rw [hopen_union]; exact measure_union_le _ _
      _ = volume (⋃ C ∈ D.innerFaces, (cyclePolygon p C).openEnclosedRegion) := by
            rw [hbd_null, add_zero]
  have hpwd :
      (D.innerFaces : Set (List V)).PairwiseDisjoint
        (fun C ↦ (cyclePolygon p C).openEnclosedRegion) :=
    fun C₁ h₁ C₂ h₂ hne ↦ D.inner_open_pairwise_disjoint C₁ h₁ C₂ h₂ hne
  have hfin : ∀ C ∈ D.innerFaces, volume (cyclePolygon p C).openEnclosedRegion ≠ ⊤ := by
    intro C _
    have hbdC := TauCeti.isBounded_filledHull.mpr
      ((cyclePolygon p C).map planeToComplexL2).isBounded_boundary
    have hbd : Bornology.IsBounded (cyclePolygon p C).enclosedRegion := by
      rw [Polygon.enclosedRegion_eq_preimage_filledHull,
        show planeToComplexL2 ⁻¹'
          TauCeti.filledHull (((cyclePolygon p C).map planeToComplexL2).boundary ℝ) =
          planeToComplexL2.symm ''
            TauCeti.filledHull (((cyclePolygon p C).map planeToComplexL2).boundary ℝ) by
          ext x; constructor
          · intro hx; exact ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩
          · rintro ⟨z, hz, rfl⟩; simpa using hz]
      exact planeToComplexL2.symm.lipschitzWith.isBounded_image hbdC
    have hsub : (cyclePolygon p C).openEnclosedRegion ⊆ (cyclePolygon p C).enclosedRegion := by
      rw [Polygon.enclosedRegion_def]; exact subset_union_left
    exact (hbd.subset hsub).measure_lt_top.ne
  rw [measureReal_def, hvol_eq,
    measure_biUnion_finset hpwd
      (fun C _ ↦ (cyclePolygon p C).isOpen_openEnclosedRegion.measurableSet),
    ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [← measureReal_def, ← Polygon.measureReal_enclosedRegion_eq_open]

private lemma sum_area_filter_three (D : MatchstickFaceDecomp G p) :
    ∑ C ∈ D.innerFaces.filter (fun C ↦ C.length = 3),
        volume.real (cyclePolygon p C).enclosedRegion =
      (Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ) := by
  have hcongr : ∑ C ∈ D.innerFaces.filter (fun C ↦ C.length = 3),
      volume.real (cyclePolygon p C).enclosedRegion =
        ∑ _C ∈ D.innerFaces.filter (fun C ↦ C.length = 3), (Real.sqrt 3 / 4) :=
    Finset.sum_congr rfl fun C hC ↦
      D.matchstick.measureReal_enclosedRegion_cyclePolygon_of_length_eq_three
        (D.inner_isSimpleCycle C (Finset.mem_filter.mp hC).1) (Finset.mem_filter.mp hC).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm, faceCount_apply]

/-- **Equilateral-triangle area lower bound (`≤` form, `main.tex:304`)**:
`(√3 / 4) * f_3 ≤ volume.real (cyclePolygon p D.outerCycle).enclosedRegion`. -/
theorem sqrt_three_div_four_mul_faceCount_three_le_area (D : MatchstickFaceDecomp G p) :
    (Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ) ≤
      volume.real (cyclePolygon p D.outerCycle).enclosedRegion := by
  rw [D.measureReal_enclosedRegion_outerCycle,
    ← Finset.sum_filter_add_sum_filter_not D.innerFaces (fun C : List V ↦ C.length = 3),
    sum_area_filter_three]
  linarith [Finset.sum_nonneg (s := D.innerFaces.filter (fun C ↦ ¬C.length = 3))
    (f := fun C ↦ volume.real (cyclePolygon p C).enclosedRegion) (fun _ _ ↦ measureReal_nonneg)]

/-- **Strict equilateral-triangle area lower bound (`main.tex:304`)**: when `1 ≤ D.faceExcess`,
at least one inner face has positive area and length `≥ 4`, so
`(√3 / 4) * f_3 < volume.real (cyclePolygon p D.outerCycle).enclosedRegion`. -/
theorem sqrt_three_div_four_mul_faceCount_three_lt_area (D : MatchstickFaceDecomp G p)
    (hF : 1 ≤ D.faceExcess) :
    (Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ) <
      volume.real (cyclePolygon p D.outerCycle).enclosedRegion := by
  rw [D.measureReal_enclosedRegion_outerCycle,
    ← Finset.sum_filter_add_sum_filter_not D.innerFaces (fun C : List V ↦ C.length = 3),
    sum_area_filter_three]
  have hex_not3 : ∃ C₀ ∈ D.innerFaces, C₀.length ≠ 3 := by
    by_contra hall; push Not at hall
    have := D.faceExcess_eq_zero_iff.mpr hall; omega
  obtain ⟨C₀, hC₀, hne3⟩ := hex_not3
  have : NeZero C₀.length := neZero_length_of_isSimpleCycle (D.inner_isSimpleCycle C₀ hC₀)
  have hpos₀ : 0 < volume.real (cyclePolygon p C₀).enclosedRegion :=
    (D.isSimple_innerFace hC₀).measureReal_enclosedRegion_pos
  have hC₀_mem : C₀ ∈ D.innerFaces.filter (fun C ↦ ¬C.length = 3) :=
    Finset.mem_filter.mpr ⟨hC₀, hne3⟩
  have hle := Finset.single_le_sum (f := fun C ↦ volume.real (cyclePolygon p C).enclosedRegion)
    (fun _ _ ↦ measureReal_nonneg) hC₀_mem
  linarith

private lemma ncard_cycleEdgeSet_incident_vertex {H : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle H C) (v : V) [Decidable (v ∈ C)] :
    ({e ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ e}).ncard = if v ∈ C then 2 else 0 := by
  classical
  split_ifs with hv
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hn : 3 ≤ C.length := hC.2.1
    let kp : ℕ := if k = 0 then C.length - 1 else k - 1
    let kn : ℕ := if k + 1 = C.length then 0 else k + 1
    have hkp : kp < C.length := by dsimp [kp]; split_ifs <;> omega
    have hkn : kn < C.length := by dsimp [kn]; split_ifs <;> omega
    have hkn_mod : (k + 1) % C.length = kn := by
      dsimp [kn]; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hkp_succ : (kp + 1) % C.length = k := by
      dsimp [kp]; split_ifs with h
      · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]
    let e₁ : Sym2 V := s(C[k], C[kn])
    let e₂ : Sym2 V := s(C[kp], C[k])
    have hidx : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
        C[a]'ha = C[b]'hb → a = b := fun _ _ h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
    have hne : e₁ ≠ e₂ := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hidx hk hkp h1; dsimp [kp] at this; split_ifs at this <;> omega
      · have := hidx hkn hkp h2; dsimp [kn, kp] at this; split_ifs at this <;> omega
    have hset : {e ∈ ChenYuPlanar.cycleEdgeSet C | C[k] ∈ e} = {e₁, e₂} := by
      ext e; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hmem⟩
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · have hik : i = k := (hidx hk hi h1).symm; subst hik; left; simp only [e₁, hkn_mod]
        · have hi1 : (i + 1) % C.length = k := (hidx hk _ h2).symm
          have hikp : i = kp := by
            dsimp [kp]; by_cases hi_end : i + 1 = C.length
            · rw [hi_end, Nat.mod_self] at hi1; subst hi1; simp; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hi1; subst hi1; simp
          subst hikp; right; simp only [e₂, hkp_succ]
      · rintro (rfl | rfl)
        · refine ⟨⟨k, hk, ?_⟩, Sym2.mem_mk_left _ _⟩; simp only [e₁, hkn_mod]
        · refine ⟨⟨kp, hkp, ?_⟩, Sym2.mem_mk_right _ _⟩; simp only [e₂, hkp_succ]
    rw [hset, Set.ncard_pair hne]
  · have hemp : {e ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ e} = ∅ := by
      ext e; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun he hve ↦ Sym2.ind (fun x y he hve ↦ by
        obtain ⟨hx, hy⟩ := ChenYuPlanar.mem_of_mem_cycleEdgeSet he
        rcases Sym2.mem_iff.mp hve with rfl | rfl <;> [exact hv hx; exact hv hy]) e he hve
    rw [hemp, Set.ncard_empty]

private lemma two_mul_card_innerFaces_filter_mem_add [Finite V]
    (D : MatchstickFaceDecomp G p) (v : V) [inst : DecidablePred (fun C : List V ↦ v ∈ C)] :
    (if v ∈ D.outerCycle then 2 else 0) + 2 * (D.innerFaces.filter (v ∈ ·)).card =
      2 * (G.neighborSet v).ncard := by
  let S : Set (Sym2 V) := {e ∈ G.edgeSet | v ∈ e}
  have hS_ncard : S.ncard = (G.neighborSet v).ncard := by
    have himg : (fun w : V ↦ s(v, w)) '' G.neighborSet v = S := by
      ext e; simp only [mem_image, mem_neighborSet, S, mem_ofPred_eq]
      refine ⟨fun ⟨w, hvw, he⟩ ↦ he ▸ ⟨G.mem_edgeSet.mpr hvw, Sym2.mem_mk_left v w⟩,
        fun ⟨heG, hve⟩ ↦ Sym2.ind (fun x y heG hve ↦ ?_) e heG hve⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, G.mem_edgeSet.mp heG, rfl⟩
      · exact ⟨x, (G.mem_edgeSet.mp heG).symm, Sym2.eq_swap⟩
    have hinj : Function.Injective (fun w : V ↦ s(v, w)) := fun _ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [← himg, Set.ncard_image_of_injective _ hinj]
  have hS_inter : ∀ {C : List V}, ChenYuPlanar.IsSimpleCycle G C →
      (S ∩ ChenYuPlanar.cycleEdgeSet C).ncard = if v ∈ C then 2 else 0 := fun {C} hC ↦ by
    have hsub : ChenYuPlanar.cycleEdgeSet C ⊆ G.edgeSet := fun e he ↦
      Sym2.ind (fun _ _ he ↦ G.mem_edgeSet.mpr (hC.adj_of_mem_cycleEdgeSet he)) e he
    have hEq : S ∩ ChenYuPlanar.cycleEdgeSet C = {e ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ e} := by
      ext e; simp only [mem_inter_iff, S, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hv⟩, he⟩ ↦ ⟨he, hv⟩, fun ⟨he, hv⟩ ↦ ⟨⟨hsub he, hv⟩, he⟩⟩
    rw [hEq, ncard_cycleEdgeSet_incident_vertex hC v]
  rw [← hS_ncard, ← D.sum_ncard_inter_cycleEdgeSet (S := S) (fun _ h ↦ h.1),
    hS_inter D.outer_isOuterCycle.cycle]
  refine congrArg ((if v ∈ D.outerCycle then 2 else 0) + ·) ?_
  have hconv : @Finset.filter (List V) (fun C ↦ v ∈ C) inst D.innerFaces =
      @Finset.filter (List V) (fun C ↦ v ∈ C) (Classical.decPred _) D.innerFaces :=
    @Finset.filter_congr _ _ _ inst (Classical.decPred _) D.innerFaces fun _ _ ↦ Iff.rfl
  rw [hconv, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  rw [hS_inter (D.inner_isSimpleCycle C hC)]
  split_ifs <;> rfl

/-- **Interior-vertex incident-face count (`main.tex:224, 577`)**: for an interior vertex
`v ∉ D.outerCycle`, the number of inner faces containing `v` equals the degree of `v` in `G`. -/
theorem card_innerFaces_filter_mem_of_notMem_outerCycle [Finite V] (D : MatchstickFaceDecomp G p)
    {v : V} [DecidablePred (fun C : List V ↦ v ∈ C)] (hv : v ∉ D.outerCycle) :
    (D.innerFaces.filter (v ∈ ·)).card = (G.neighborSet v).ncard := by
  have h := two_mul_card_innerFaces_filter_mem_add D v; split_ifs at h; omega

/-- **Boundary-vertex incident-face count (`main.tex:577`)**: for an outer-boundary vertex
`v ∈ D.outerCycle`, the number of inner faces containing `v` plus `1` equals the degree of `v` in
`G`. -/
theorem card_innerFaces_filter_mem_of_mem_outerCycle [Finite V] (D : MatchstickFaceDecomp G p)
    {v : V} [DecidablePred (fun C : List V ↦ v ∈ C)] (hv : v ∈ D.outerCycle) :
    (D.innerFaces.filter (v ∈ ·)).card + 1 = (G.neighborSet v).ncard := by
  have h := two_mul_card_innerFaces_filter_mem_add D v; split_ifs at h; omega

end MatchstickFaceDecomp

end FaceDecompIdentities

end Papers.arxiv_2209_09800

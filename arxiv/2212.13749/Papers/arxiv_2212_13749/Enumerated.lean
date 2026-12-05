module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, "On a matching
   arrangement of a graph and LP-orientations of a matching polyhedron", arXiv:2212.13749,
   https://arxiv.org/abs/2212.13749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13749.MainResult

/-!
# Enumerated `ℝ^n` Statements and Concrete Witnesses

This module transports the results of `Papers.«arxiv-2212.13749».MainResult` to `Fin n → ℝ`
along an arbitrary edge enumeration `N : G.edgeSet ≃ Fin n` (matching the explicit `ℝ^n` notation
of `MA(G, N)` and `P(G)` in `main.tex`), and proves concrete
non-vacuity witnesses on `K₂` and `K₃`.

## Main Results

* `matchingArrangementEnum_central`: `MA(G, N)` is central in `Fin n → ℝ`.
* `matchingIndicatorEnum_equiv`, `edmonds_vertex_theorem_enum`: Theorem 1 (`main.tex:68-72`)
  in `Fin n → ℝ`.
* `lpOrientationRegionMapEnum_isRegion`, `lpOrientationToRegionEnum_bijective`,
  `lpOrientationRegionEquivEnum`: Main Theorem (`main.tex:80-91`) in `Fin n → ℝ`.
* `natCard_lpOrientationEnum_eq_regionCount`,
  `natCard_lpOrientationEnum_eq_neg_one_pow_mul_charPoly_eval_neg_one`: characteristic polynomial
  formula (`main.tex:40`) in `Fin n → ℝ`.
* `completeGraph_fin_two_lpOrientation_card`, `completeGraph_fin_three_lpOrientation_witness`:
  concrete non-vacuity witnesses on `K₂` and `K₃`.
-/

namespace Papers.arxiv_2212_13749

open HyperplaneArrangement Convex SimpleGraph

public section

/-! ### Private Helper for Linear Images of Extreme Points -/

/-- Image of `extremePoints` under a linear equivalence `e : E ≃ₗ[ℝ] E'`. -/
private lemma image_extremePoints_linearEquiv {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (e : E ≃ₗ[ℝ] E') (P : Set E) :
    (e '' P).extremePoints ℝ = e '' P.extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨⟨x, hxP, rfl⟩, hmem⟩
    refine ⟨x, ⟨hxP, fun a ha b hb hseg ↦ ?_⟩, rfl⟩
    have hseg' : e x ∈ openSegment ℝ (e a) (e b) := by
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      exact ⟨s, t, hs, ht, hst, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩
    exact e.injective (hmem ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hseg')
  · rintro ⟨x, ⟨hxP, hmem⟩, rfl⟩
    refine ⟨⟨x, hxP, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
    have hseg' : x ∈ openSegment ℝ a b := by
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      refine ⟨s, t, hs, ht, hst, e.injective ?_⟩
      simpa only [map_add, map_smul] using hcomb
    exact congrArg e (hmem ha hb hseg')

/-! ### Centrality and Edmonds' Vertex Theorem in `Fin n → ℝ` -/

section EnumeratedEdmonds

variable {V : Type*}

/-- The enumerated matching arrangement `MA(G, N)` in `Fin n → ℝ` is central. -/
theorem matchingArrangementEnum_central [Finite V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) :
    IsCentralArrangement (matchingArrangementEnum G N) := by
  rw [isCentralArrangement_iff, matchingArrangementEnum_def]
  refine ⟨0, fun H hH ↦ ?_⟩
  obtain ⟨H₀, hH₀, rfl⟩ := (mem_mapAffine_iff_exists (edgeCoordAffineEquiv G N)).mp hH
  rw [AffineHyperplane.mem_map_iff]
  have hzero : (edgeCoordAffineEquiv G N).symm 0 = 0 := by
    ext e; simp
  rw [hzero]
  obtain ⟨_, _, hr, rfl⟩ := (mem_matchingArrangement_iff G).mp hH₀
  exact zero_mem_alternatingHyperplane G hr

/-- Bijection between the matchings of `G` and the matching indicator vertex set `D ⊆ ℝ^n`
(`main.tex:68-69`). -/
noncomputable def matchingIndicatorEnum_equiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (N : G.edgeSet ≃ Fin n) :
    G.matchingFinsets ≃ matchingIndicatorSetEnum G N where
  toFun M := ⟨matchingIndicatorEnum G N M.1,
    (mem_matchingIndicatorSetEnum_iff G N).mpr ⟨M.1, M.2, rfl⟩⟩
  invFun y :=
    G.matchingIndicatorEquiv.symm ⟨(edgeCoordEquiv G N).symm y.1, by
      obtain ⟨M, hM, hMy⟩ := (mem_matchingIndicatorSetEnum_iff G N).mp y.2
      rw [G.mem_matchingIndicatorSet_iff]
      refine ⟨M, hM, ?_⟩
      rw [← hMy, matchingIndicatorEnum_def, LinearEquiv.symm_apply_apply]⟩
  left_inv M := by
    apply G.matchingIndicatorEquiv.injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, G.matchingIndicatorEquiv_apply, matchingIndicatorEnum_def,
      LinearEquiv.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    have h := G.matchingIndicatorEquiv_apply (G.matchingIndicatorEquiv.symm
      ⟨(edgeCoordEquiv G N).symm y.1, by
        obtain ⟨M, hM, hMy⟩ := (mem_matchingIndicatorSetEnum_iff G N).mp y.2
        rw [G.mem_matchingIndicatorSet_iff]
        exact ⟨M, hM, by rw [← hMy, matchingIndicatorEnum_def, LinearEquiv.symm_apply_apply]⟩⟩)
    rw [Equiv.apply_symm_apply] at h
    change matchingIndicatorEnum G N _ = y.1
    rw [matchingIndicatorEnum_def, ← h, LinearEquiv.apply_symm_apply]

/-- Theorem 1 (`main.tex:71-72`, Edmonds 1965), enumerated `ℝ^n` form: `D` is the set of vertices
of the matching polyhedron `P(G) ⊆ Fin n → ℝ`. -/
theorem edmonds_vertex_theorem_enum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (N : G.edgeSet ≃ Fin n) :
    (matchingPolytopeEnum G N).extremePoints ℝ = matchingIndicatorSetEnum G N := by
  rw [matchingPolytopeEnum_def, image_extremePoints_linearEquiv, G.extremePoints_matchingPolytope,
    matchingIndicatorSetEnum_def]

end EnumeratedEdmonds

/-! ### Main Theorem and Characteristic Polynomial Formula in `Fin n → ℝ` (`MA(G, N)`) -/

section MainTheoremEnum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (N : G.edgeSet ≃ Fin n)

/-- Coordinate permutation `edgeCoordEquiv G N` preserves vertex adjacency on the matching
polytope. -/
private lemma isAdjacentVertex_matchingPolytopeEnum_iff {u v : G.edgeSet → ℝ} :
    Convex.IsAdjacentVertex (matchingPolytopeEnum G N)
        (edgeCoordEquiv G N u) (edgeCoordEquiv G N v) ↔
      Convex.IsAdjacentVertex G.matchingPolytope u v := by
  have hcoe_img : edgeCoordAffineEquiv G N '' G.matchingPolytope = matchingPolytopeEnum G N := by
    rw [matchingPolytopeEnum_def]
    ext y
    simp only [Set.mem_image, edgeCoordAffineEquiv_apply]
  constructor
  · intro h
    have h' := h.image_affineEquiv (edgeCoordAffineEquiv G N).symm
    have hset : (edgeCoordAffineEquiv G N).symm '' matchingPolytopeEnum G N =
        G.matchingPolytope := by
      rw [matchingPolytopeEnum_def]
      ext x
      simp only [Set.mem_image, edgeCoordAffineEquiv_symm_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨edgeCoordEquiv G N x, ⟨x, hx, rfl⟩, by simp⟩
    have hu : (edgeCoordAffineEquiv G N).symm (edgeCoordEquiv G N u) = u := by simp
    have hv : (edgeCoordAffineEquiv G N).symm (edgeCoordEquiv G N v) = v := by simp
    rwa [hset, hu, hv] at h'
  · intro h
    have h' := h.image_affineEquiv (edgeCoordAffineEquiv G N)
    rwa [hcoe_img, edgeCoordAffineEquiv_apply, edgeCoordAffineEquiv_apply] at h'

/-- Equivalence between extreme points of `G.matchingPolytope` and `matchingPolytopeEnum G N`. -/
private def extremePointsEquivEnum :
    G.matchingPolytope.extremePoints ℝ ≃ (matchingPolytopeEnum G N).extremePoints ℝ where
  toFun u := ⟨edgeCoordEquiv G N u.1, by
    rw [matchingPolytopeEnum_def, image_extremePoints_linearEquiv]
    exact ⟨u.1, u.2, rfl⟩⟩
  invFun y := ⟨(edgeCoordEquiv G N).symm y.1, by
    have hy : y.1 ∈ edgeCoordEquiv G N '' G.matchingPolytope.extremePoints ℝ := by
      rw [← image_extremePoints_linearEquiv, ← matchingPolytopeEnum_def]
      exact y.2
    rcases hy with ⟨x, hx, hxy⟩
    have : (edgeCoordEquiv G N).symm y.1 = x := by rw [← hxy]; simp
    rwa [this]⟩
  left_inv u := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- Transport of LP-orientations from `G.matchingPolytope` to `matchingPolytopeEnum G N`. -/
private def lpOrientationEquivEnum :
    LPOrientation G.matchingPolytope ≃ LPOrientation (matchingPolytopeEnum G N) where
  toFun O :=
    ⟨fun u v ↦ O.1 ((extremePointsEquivEnum G N).symm u) ((extremePointsEquivEnum G N).symm v), by
      rw [isLPOrientation_iff]
      obtain ⟨φ, hadm, hO⟩ := isLPOrientation_iff.mp O.2
      refine ⟨φ.comp (edgeCoordEquiv G N).symm.toLinearMap, ?_, ?_⟩
      · rw [isAdmissibleLinearFunctional_iff]
        intro u v hadj
        have hadj' : Convex.IsAdjacentVertex G.matchingPolytope
            ((edgeCoordEquiv G N).symm u) ((edgeCoordEquiv G N).symm v) := by
          rw [← isAdjacentVertex_matchingPolytopeEnum_iff G N]
          simpa using hadj
        exact (isAdmissibleLinearFunctional_iff.mp hadm) hadj'
      · funext u v
        rw [← hO]
        apply propext
        simp only [inducedOrientation_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          extremePointsEquivEnum, Equiv.coe_fn_symm_mk]
        constructor <;> rintro ⟨hadj, hlt⟩ <;> refine ⟨?_, hlt⟩
        · rw [← isAdjacentVertex_matchingPolytopeEnum_iff G N]; simpa using hadj
        · rw [← isAdjacentVertex_matchingPolytopeEnum_iff G N] at hadj; simpa using hadj⟩
  invFun O :=
    ⟨fun u v ↦ O.1 (extremePointsEquivEnum G N u) (extremePointsEquivEnum G N v), by
      rw [isLPOrientation_iff]
      obtain ⟨ψ, hadm, hO⟩ := isLPOrientation_iff.mp O.2
      refine ⟨ψ.comp (edgeCoordEquiv G N).toLinearMap, ?_, ?_⟩
      · rw [isAdmissibleLinearFunctional_iff]
        intro u v hadj
        exact (isAdmissibleLinearFunctional_iff.mp hadm)
          ((isAdjacentVertex_matchingPolytopeEnum_iff G N).mpr hadj)
      · funext u v
        rw [← hO]
        apply propext
        simp only [inducedOrientation_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          extremePointsEquivEnum, Equiv.coe_fn_mk]
        constructor <;> rintro ⟨hadj, hlt⟩ <;> refine ⟨?_, hlt⟩
        · exact (isAdjacentVertex_matchingPolytopeEnum_iff G N).mpr hadj
        · exact (isAdjacentVertex_matchingPolytopeEnum_iff G N).mp hadj⟩
  left_inv O := by
    apply Subtype.ext; funext u v; simp
  right_inv O := by
    apply Subtype.ext; funext u v; simp

/-- Compatibility of `lpOrientationRegionMapEnum` with coordinate permutation `edgeCoordEquiv`. -/
private lemma lpOrientationRegionMapEnum_eq_image (O : LPOrientation (matchingPolytopeEnum G N)) :
    lpOrientationRegionMapEnum G N O =
      edgeCoordAffineEquiv G N ''
        lpOrientationRegionMap G ((lpOrientationEquivEnum G N).symm O) := by
  ext β
  have hcomp_eq :
      linearFunctionalOfVec ((edgeCoordEquiv G N).symm β) =
        (linearFunctionalOfVec β).comp (edgeCoordEquiv G N).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    have h := linearFunctionalOfVec_edgeCoordEquiv G N ((edgeCoordEquiv G N).symm β) x
    simpa using h.symm
  rw [mem_lpOrientationRegionMapEnum_iff]
  constructor
  · rintro ⟨hadm, hO⟩
    refine ⟨(edgeCoordEquiv G N).symm β, ?_, by simp⟩
    rw [mem_lpOrientationRegionMap_iff, hcomp_eq]
    refine ⟨?_, ?_⟩
    · rw [isAdmissibleLinearFunctional_iff]
      intro u v hadj
      exact (isAdmissibleLinearFunctional_iff.mp hadm)
        ((isAdjacentVertex_matchingPolytopeEnum_iff G N).mpr hadj)
    · funext u v
      change inducedOrientation G.matchingPolytope
          ((linearFunctionalOfVec β).comp (edgeCoordEquiv G N).toLinearMap) u v =
        O.1 (extremePointsEquivEnum G N u) (extremePointsEquivEnum G N v)
      rw [← hO]
      apply propext
      simp only [inducedOrientation_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        extremePointsEquivEnum, Equiv.coe_fn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(isAdjacentVertex_matchingPolytopeEnum_iff G N).mpr h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(isAdjacentVertex_matchingPolytopeEnum_iff G N).mp h1, h2⟩⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨hadm, hO⟩ := (mem_lpOrientationRegionMap_iff G).mp hα
    rw [edgeCoordAffineEquiv_apply]
    have hcomp_α :
        linearFunctionalOfVec α =
          (linearFunctionalOfVec (edgeCoordEquiv G N α)).comp (edgeCoordEquiv G N).toLinearMap := by
      refine LinearMap.ext fun x ↦ ?_
      simpa using (linearFunctionalOfVec_edgeCoordEquiv G N α x).symm
    refine ⟨?_, ?_⟩
    · rw [isAdmissibleLinearFunctional_iff]
      intro u v hadj
      have hadj' : Convex.IsAdjacentVertex G.matchingPolytope
          ((edgeCoordEquiv G N).symm u) ((edgeCoordEquiv G N).symm v) := by
        rw [← isAdjacentVertex_matchingPolytopeEnum_iff G N]; simpa using hadj
      have hne := (isAdmissibleLinearFunctional_iff.mp hadm) hadj'
      rw [hcomp_α] at hne
      simpa using hne
    · funext u v
      have huv :
          inducedOrientation G.matchingPolytope (linearFunctionalOfVec α)
              ((extremePointsEquivEnum G N).symm u) ((extremePointsEquivEnum G N).symm v) =
            O.1 u v := by
        have h' := congrFun (congrFun hO ((extremePointsEquivEnum G N).symm u))
          ((extremePointsEquivEnum G N).symm v)
        simpa [lpOrientationEquivEnum] using h'
      rw [← huv, hcomp_α]
      apply propext
      simp only [inducedOrientation_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        extremePointsEquivEnum, Equiv.coe_fn_symm_mk, LinearEquiv.apply_symm_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
      · rw [← isAdjacentVertex_matchingPolytopeEnum_iff G N]; simpa using h1
      · rw [← isAdjacentVertex_matchingPolytopeEnum_iff G N] at h1; simpa using h1

/-- Main Theorem, Part 1 (`main.tex:88`), enumerated `ℝ^n` form: for every LP-orientation `O` of
`P(G) ⊆ Fin n → ℝ`, `F(O)` is a region of `MA(G, N)`. -/
theorem lpOrientationRegionMapEnum_isRegion (O : LPOrientation (matchingPolytopeEnum G N)) :
    IsRegion (matchingArrangementEnum G N) (lpOrientationRegionMapEnum G N O) := by
  rw [matchingArrangementEnum_def, lpOrientationRegionMapEnum_eq_image G N O]
  let R := lpOrientationToRegion G ((lpOrientationEquivEnum G N).symm O)
  let R' := regionEquivMapAffine (edgeCoordAffineEquiv G N) (matchingArrangement G) R
  have hcoe : (R' : Set (Fin n → ℝ)) =
      edgeCoordAffineEquiv G N ''
        lpOrientationRegionMap G ((lpOrientationEquivEnum G N).symm O) := by
    simp [R', R, coe_lpOrientationToRegion, coe_regionEquivMapAffine]
  rw [← hcoe]
  exact R'.2

/-- The map `F : L(P(G)) → RG(MA(G, N))` in `Fin n → ℝ` (`main.tex:88-89`). -/
noncomputable def lpOrientationToRegionEnum (O : LPOrientation (matchingPolytopeEnum G N)) :
    Region (matchingArrangementEnum G N) :=
  ⟨lpOrientationRegionMapEnum G N O, lpOrientationRegionMapEnum_isRegion G N O⟩

/-- Underlying set of `lpOrientationToRegionEnum`. -/
@[simp]
theorem coe_lpOrientationToRegionEnum (O : LPOrientation (matchingPolytopeEnum G N)) :
    (lpOrientationToRegionEnum G N O : Set (Fin n → ℝ)) = lpOrientationRegionMapEnum G N O := by
  rfl

/-- Main Theorem, Part 2 (`main.tex:89`), enumerated `ℝ^n` form: `F : L(P(G)) → RG(MA(G, N))`
is a bijection. -/
theorem lpOrientationToRegionEnum_bijective :
    Function.Bijective (lpOrientationToRegionEnum G N) := by
  constructor
  · intro O₁ O₂ heq
    have hset : lpOrientationRegionMapEnum G N O₁ = lpOrientationRegionMapEnum G N O₂ := by
      simpa only [coe_lpOrientationToRegionEnum] using congrArg SetLike.coe heq
    rw [lpOrientationRegionMapEnum_eq_image G N O₁,
      lpOrientationRegionMapEnum_eq_image G N O₂] at hset
    have hset' :
        lpOrientationRegionMap G ((lpOrientationEquivEnum G N).symm O₁) =
          lpOrientationRegionMap G ((lpOrientationEquivEnum G N).symm O₂) :=
      (edgeCoordAffineEquiv G N).injective.image_injective hset
    have hR : lpOrientationToRegion G ((lpOrientationEquivEnum G N).symm O₁) =
        lpOrientationToRegion G ((lpOrientationEquivEnum G N).symm O₂) :=
      SetLike.ext' (by simpa only [coe_lpOrientationToRegion] using hset')
    exact (lpOrientationEquivEnum G N).symm.injective ((lpOrientationToRegion_bijective G).1 hR)
  · intro R'
    have hR'_map : IsRegion (mapAffine (edgeCoordAffineEquiv G N) (matchingArrangement G))
        (R' : Set (Fin n → ℝ)) := by
      rw [← matchingArrangementEnum_def G N]; exact R'.2
    let R₀ : Region (mapAffine (edgeCoordAffineEquiv G N) (matchingArrangement G)) :=
      ⟨(R' : Set (Fin n → ℝ)), hR'_map⟩
    let R := (regionEquivMapAffine (edgeCoordAffineEquiv G N) (matchingArrangement G)).symm R₀
    obtain ⟨O₀, hO₀⟩ := (lpOrientationToRegion_bijective G).2 R
    refine ⟨lpOrientationEquivEnum G N O₀, SetLike.ext' ?_⟩
    rw [coe_lpOrientationToRegionEnum, lpOrientationRegionMapEnum_eq_image, Equiv.symm_apply_apply]
    have h1 : lpOrientationRegionMap G O₀ = (R : Set (G.edgeSet → ℝ)) := by
      rw [← coe_lpOrientationToRegion, hO₀]
    rw [h1, show (R : Set (G.edgeSet → ℝ)) =
        (edgeCoordAffineEquiv G N).symm '' (R₀ : Set (Fin n → ℝ)) from
      coe_regionEquivMapAffine_symm (edgeCoordAffineEquiv G N) (matchingArrangement G) R₀]
    ext y
    change y ∈ edgeCoordAffineEquiv G N ''
        ((edgeCoordAffineEquiv G N).symm '' (R' : Set (Fin n → ℝ))) ↔ y ∈ R'
    simp

/-- Explicit equivalence `L(P(G)) ≃ RG(MA(G, N))` in `Fin n → ℝ` (`main.tex:80-91`). -/
noncomputable def lpOrientationRegionEquivEnum :
    LPOrientation (matchingPolytopeEnum G N) ≃ Region (matchingArrangementEnum G N) :=
  Equiv.ofBijective (lpOrientationToRegionEnum G N) (lpOrientationToRegionEnum_bijective G N)

/-- Cardinality of `L(P(G))` equals the region count of `MA(G, N)` in `Fin n → ℝ`
(`main.tex:40`). -/
theorem natCard_lpOrientationEnum_eq_regionCount :
    Nat.card (LPOrientation (matchingPolytopeEnum G N)) =
      regionCount (matchingArrangementEnum G N) := by
  rw [regionCount_def]
  exact Nat.card_congr (lpOrientationRegionEquivEnum G N)

/-- Characteristic polynomial formula in `Fin n → ℝ` (`main.tex:40`):
`|L(P(G))| = (-1)^n * χ_{MA(G, N)}(-1)`. -/
theorem natCard_lpOrientationEnum_eq_neg_one_pow_mul_charPoly_eval_neg_one :
    (Nat.card (LPOrientation (matchingPolytopeEnum G N)) : ℤ) =
      (-1) ^ n * (charPolySet (matchingArrangementEnum G N)).eval (-1) := by
  rw [natCard_lpOrientationEnum_eq_regionCount G N,
    regionCount_cast_eq_neg_one_pow_mul_eval_neg_one (matchingArrangementEnum G N),
    Module.finrank_pi ℝ, Fintype.card_fin]

end MainTheoremEnum

/-! ### Non-Vacuity Witnesses on `K₂` and `K₃` -/

section ConcreteWitnesses

/-- On `K₂`, the matching arrangement has exactly one hyperplane `{x | x e = 0}` and `2` regions,
so `K₂.matchingPolytope` has exactly `2` LP-orientations. -/
theorem completeGraph_fin_two_lpOrientation_card :
    Nat.card (LPOrientation (⊤ : SimpleGraph (Fin 2)).matchingPolytope) = 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let e₀ : G.edgeSet := ⟨s((0 : Fin 2), 1), by simp [G]⟩
  have he_uniq : ∀ e : G.edgeSet, e = e₀ := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [G] using he
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim
  let r₀ : Fin 1 → Sym2 (Fin 2) := fun _ ↦ e₀.1
  have hr₀ : G.IsSimpleEdgePath r₀ ∨ G.IsSimpleEvenEdgeCycle r₀ := by
    left
    rw [isSimpleEdgePath_iff]
    refine ⟨Nat.one_pos, ⟨![0, 1], by decide⟩, fun i ↦ ?_⟩
    fin_cases i
    exact ⟨by simp [G], rfl⟩
  let H₀ := alternatingHyperplane G hr₀
  have hMA : matchingArrangement G = {H₀} := by
    ext H
    rw [mem_matchingArrangement_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨k, r, hr, rfl⟩
      have hk_pos : 0 < k := by
        rcases hr with hp | hc
        · exact (isSimpleEdgePath_iff.mp hp).1
        · have := (isSimpleEvenEdgeCycle_iff.mp hc).1; omega
      have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
      have hmem : ∀ i : Fin k, r i ∈ G.edgeSet := hr.elim (·.mem_edgeSet) (·.mem_edgeSet)
      have hk_le : k ≤ 1 := by
        by_contra hk2
        have h0 : (⟨r ⟨0, hk_pos⟩, hmem ⟨0, hk_pos⟩⟩ : G.edgeSet) = e₀ := he_uniq _
        have h1 : (⟨r ⟨1, by omega⟩, hmem ⟨1, by omega⟩⟩ : G.edgeSet) = e₀ := he_uniq _
        have hEq := congrArg Fin.val (hinj (congrArg Subtype.val (h0.trans h1.symm)))
        simp at hEq
      have hk1 : k = 1 := by omega
      subst hk1
      apply AffineHyperplane.ext
      intro x
      simp only [H₀, mem_alternatingHyperplane_iff, alternatingFunctional_apply,
        Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
      have hre : (⟨r 0, hmem 0⟩ : G.edgeSet) = e₀ := he_uniq _
      have hr0e : (⟨r₀ 0, hr₀.elim (·.mem_edgeSet 0) (·.mem_edgeSet 0)⟩ : G.edgeSet) = e₀ :=
        he_uniq _
      rw [hre, hr0e]
    · rintro rfl
      exact ⟨1, r₀, hr₀, rfl⟩
  rw [natCard_lpOrientation_eq_regionCount G, hMA, regionCount_def]
  have hbij : Nat.card (Region ({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ)))) =
      Nat.card {σ : ↥({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) → Bool //
        (openSignChamber ({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) σ).Nonempty} :=
    Nat.card_congr (regionEquivSignChamber _)
  rw [hbij]
  have hne : ∀ σ : ↥({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) → Bool,
      (openSignChamber ({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) σ).Nonempty := by
    intro σ
    have hmk : AffineHyperplane.mkOfDual H₀.toDualPair_fst_ne_zero H₀.toDualPair.2 =
        AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr₀) 0 := by
      rw [← alternatingHyperplane_def]; exact H₀.mkOfDual_toDualPair
    obtain ⟨u, hfu, hcu⟩ := (AffineHyperplane.mkOfDual_eq_mkOfDual_iff
      H₀.toDualPair_fst_ne_zero (alternatingFunctional_ne_zero G hr₀) _ _).mp hmk
    have hc0 : H₀.toDualPair.2 = 0 := by simpa using hcu
    let c : ℝ := if σ ⟨H₀, Finset.mem_singleton_self H₀⟩ then (u : ℝ)⁻¹ else -(u : ℝ)⁻¹
    refine ⟨fun _ ↦ c, ?_⟩
    rw [mem_openSignChamber_iff]
    rintro ⟨H, hH⟩
    have hHeq : H = H₀ := Finset.mem_singleton.mp hH
    subst hHeq
    have heval : H₀.toDualPair.1 (fun _ ↦ c) = (u : ℝ) * c := by
      rw [hfu]
      simp [alternatingFunctional_apply]
    rw [hc0, heval]
    by_cases hs : σ ⟨H₀, Finset.mem_singleton_self H₀⟩ = true
    · simp only [hs, ↓reduceIte, c, mul_inv_cancel₀ u.ne_zero]; norm_num
    · have hsf : σ ⟨H₀, Finset.mem_singleton_self H₀⟩ = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, c, mul_neg, mul_inv_cancel₀ u.ne_zero]
      norm_num
  have heq_all :
      Nat.card {σ : ↥({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) → Bool //
        (openSignChamber ({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) σ).Nonempty} =
      Nat.card (↥({H₀} : Finset (AffineHyperplane ℝ (G.edgeSet → ℝ))) → Bool) :=
    Nat.card_congr ⟨fun x ↦ x.1, fun σ ↦ ⟨σ, hne σ⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq_all, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Finset.card_singleton, pow_one]

/-- Non-vacuity witness on the non-bipartite complete graph `K₃`: the explicit weight vector
assigning weights `1, 2, 4` to the three edges `{0,1}, {0,2}, {1,2}` lies in the complement of
`MA(K₃)`, hence defines an LP-orientation `O` of `K₃.matchingPolytope` whose image `F(O)` is a
nonempty region of `MA(K₃)` containing that weight vector. -/
theorem completeGraph_fin_three_lpOrientation_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    ∃ (O : LPOrientation G.matchingPolytope) (α : G.edgeSet → ℝ),
      α ∈ lpOrientationRegionMap G O ∧
      IsRegion (matchingArrangement G) (lpOrientationRegionMap G O) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let wNat : Sym2 (Fin 3) → ℕ := fun e ↦
    if e = s((0 : Fin 3), 1) then 1 else if e = s((0 : Fin 3), 2) then 2 else 4
  have hw_pos : ∀ e : Sym2 (Fin 3), 0 < wNat e := fun e ↦ by
    dsimp only [wNat]; split_ifs <;> omega
  have hw_ne : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → wNat s(a, b) ≠ wNat s(b, c) := by
    decide
  let α : G.edgeSet → ℝ := fun e ↦ (wNat e.1 : ℝ)
  have hα_comp : α ∈ setAffineComplement (matchingArrangement G) := by
    rw [mem_setAffineComplement_iff]
    intro H hH hmem
    obtain ⟨k, r, hr, rfl⟩ := (mem_matchingArrangement_iff G).mp hH
    rw [mem_alternatingHyperplane_iff, alternatingFunctional_apply] at hmem
    rcases hr with hp | hc
    · obtain ⟨hk_pos, v, hv⟩ := isSimpleEdgePath_iff.mp hp
      have hk_le : k + 1 ≤ 3 := by
        simpa using Fintype.card_le_of_injective v v.injective
      have hk_le2 : k ≤ 2 := by omega
      have hvals : ∀ i : Fin k,
          α ⟨r i, hp.mem_edgeSet i⟩ = (wNat (s(v i.castSucc, v i.succ)) : ℝ) :=
        fun i ↦ by simp only [α, (hv i).2]
      interval_cases k
      · simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, hvals] at hmem
        exact Nat.cast_ne_zero.mpr (hw_pos _).ne' hmem
      · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
          neg_one_mul, hvals] at hmem
        have h01 : v 0 ≠ v 1 := fun h ↦ by have := v.injective h; simp at this
        have h12 : v 1 ≠ v 2 := fun h ↦ by have := v.injective h; simp at this
        have h02 : v 0 ≠ v 2 := fun h ↦ by have := v.injective h; simp at this
        have hdiff : (wNat s(v 0, v 1) : ℝ) ≠ (wNat s(v 1, v 2) : ℝ) :=
          Nat.cast_injective.ne (hw_ne (v 0) (v 1) (v 2) h01 h12 h02)
        change (wNat s(v 0, v 1) : ℝ) + -(wNat s(v 1, v 2) : ℝ) = 0 at hmem
        exact hdiff (by linarith)
    · obtain ⟨hk4, _, v, _⟩ := isSimpleEvenEdgeCycle_iff.mp hc
      have hk_le : k ≤ 3 := by simpa using Fintype.card_le_of_injective v v.injective
      omega
  have hα_adm : IsAdmissibleLinearFunctional G.matchingPolytope (linearFunctionalOfVec α) :=
    (mem_setAffineComplement_matchingArrangement_iff G).mp hα_comp
  let O : LPOrientation G.matchingPolytope :=
    ⟨inducedOrientation G.matchingPolytope (linearFunctionalOfVec α),
      isLPOrientation_iff.mpr ⟨linearFunctionalOfVec α, hα_adm, rfl⟩⟩
  exact ⟨O, α, (mem_lpOrientationRegionMap_iff G).mpr ⟨hα_adm, rfl⟩,
    lpOrientationRegionMap_isRegion G O⟩

end ConcreteWitnesses

end

end Papers.arxiv_2212_13749

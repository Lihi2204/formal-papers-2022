module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2206_00986.Circle
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Circle Algebra Equivalences and Strictly Convex Closed Curves

Banach `ℂ`-algebra isomorphisms between `BV(𝕋)`, `AC(𝕋)` and the Berkson--Gillespie algebras
`BV_{BG}(𝕋)`, `AC_{BG}(𝕋)`, interval absolute continuity of elements of `AC_{BG}(𝕋)`, and the
isometric Banach algebra isomorphism `BV(𝕋) ≃ BV(σ)` for every strictly convex closed curve
`σ ⊆ ℂ` (`arXiv:2206.00986v1`), under standard Lean axioms.

## Main declarations

* `circleBVAlgEquiv`, `circleBVCLE`, `norm_circleBVCLE_bounds`, `circleCoordId`,
  `circleCoordConj`, `trigPolySubalgebra`, `circleACBG`, `map_polySubalgebra_circleBVAlgEquiv`,
  `map_planarAC_circleBVAlgEquiv`, `circleACAlgEquiv`, `circleACCLE`,
  `absolutelyContinuousOnInterval_of_mem_circleACBG`:
  Banach `ℂ`-algebra isomorphisms `BV(𝕋) ≃ BV_{BG}(𝕋)` and `AC(𝕋) ≃ AC_{BG}(𝕋)`, two-sided norm
  bounds, and interval absolute continuity of `θ ↦ f(e^{iθ})` for `f ∈ AC_{BG}(𝕋)`.
* `isStrictlyConvexClosedCurve_unitCircle`, `IsStrictlyConvexClosedCurve.isCompact`,
  `IsStrictlyConvexClosedCurve.isBounded`, `IsStrictlyConvexClosedCurve.nonempty`:
  non-vacuity witness on `𝕋` and topological accessors for strictly convex closed curves.
* `strictlyConvexCurveHomeo`, `vf_map_strictlyConvexCurveHomeo`,
  `ePlanarVar_comp_strictlyConvexCurveHomeo`, `strictlyConvexCurveBVAlgEquiv`,
  `strictlyConvexCurveBVLIE`:
  radial homeomorphism `𝕋 ≃ₜ σ`, variation-factor invariance, and isometric Banach `ℂ`-algebra
  isomorphism `BV(𝕋) ≃ BV(σ)` for every strictly convex closed curve `σ ⊆ ℂ`.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * Section 2.6 (`bg-bv`): `circleBVAlgEquiv`, `circleBVCLE`, `norm_circleBVCLE_bounds`.
  * Section 2.6 (`conv-curve`): `isStrictlyConvexClosedCurve_unitCircle`,
    `strictlyConvexCurveHomeo`, `vf_map_strictlyConvexCurveHomeo`,
    `strictlyConvexCurveBVAlgEquiv`, `strictlyConvexCurveBVLIE`.
  * Section 3.1 (`AC(𝕋) ≃ AC_{BG}`): `trigPolySubalgebra`, `circleACBG`,
    `map_polySubalgebra_circleBVAlgEquiv`, `map_planarAC_circleBVAlgEquiv`,
    `circleACAlgEquiv`, `circleACCLE`, `absolutelyContinuousOnInterval_of_mem_circleACBG`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Banach algebra isomorphisms `BV(𝕋) ≃ BV_{BG}(𝕋)` and `AC(𝕋) ≃ AC_{BG}(𝕋)` -/

/-- Canonical `ℂ`-algebra isomorphism `BV(𝕋) ≃ₐ[ℂ] BV_{BG}(𝕋)`. -/
def circleBVAlgEquiv : PlanarBV unitCircle ≃ₐ[ℂ] CircleBVBG :=
  AlgEquiv.ofAlgHom PlanarBV.toCircleBVBG CircleBVBG.toPlanarBV
    (AlgHom.ext fun g ↦ CircleBVBG.ext fun z ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, PlanarBV.toCircleBVBG_apply,
        CircleBVBG.toPlanarBV_apply])
    (AlgHom.ext fun f ↦ PlanarBV.ext fun z ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, CircleBVBG.toPlanarBV_apply,
        PlanarBV.toCircleBVBG_apply])

@[simp, grind =] theorem circleBVAlgEquiv_apply (f : PlanarBV unitCircle) (z : unitCircle) :
    circleBVAlgEquiv f z = f z := by
  change f.toCircleBVBG z = f z; rw [PlanarBV.toCircleBVBG_apply]

@[simp, grind =] theorem circleBVAlgEquiv_symm_apply (g : CircleBVBG) (z : unitCircle) :
    circleBVAlgEquiv.symm g z = g z := by
  change g.toPlanarBV z = g z; rw [CircleBVBG.toPlanarBV_apply]

/-- Canonical continuous linear equivalence `BV(𝕋) ≃L[ℂ] BV_{BG}(𝕋)` of Banach algebras. -/
def circleBVCLE : PlanarBV unitCircle ≃L[ℂ] CircleBVBG :=
  ContinuousLinearEquiv.mk circleBVAlgEquiv.toLinearEquiv
    ((PlanarBV.toCircleBVBG.toLinearMap.mkContinuous 2
        PlanarBV.norm_toCircleBVBG_le).continuous.congr fun f ↦
      CircleBVBG.ext fun z ↦ by
        change f.toCircleBVBG z = circleBVAlgEquiv f z
        rw [PlanarBV.toCircleBVBG_apply, circleBVAlgEquiv_apply])
    ((CircleBVBG.toPlanarBV.toLinearMap.mkContinuous 1
        fun g ↦ by simpa using g.norm_toPlanarBV_le).continuous.congr fun g ↦
      PlanarBV.ext fun z ↦ by
        change g.toPlanarBV z = circleBVAlgEquiv.symm g z
        rw [CircleBVBG.toPlanarBV_apply, circleBVAlgEquiv_symm_apply])

@[simp, grind =] theorem circleBVCLE_apply (f : PlanarBV unitCircle) :
    circleBVCLE f = circleBVAlgEquiv f := by rfl

@[simp, grind =] theorem circleBVCLE_symm_apply (g : CircleBVBG) :
    circleBVCLE.symm g = circleBVAlgEquiv.symm g := by rfl

/-- Sharp two-sided norm equivalence `‖f‖ ≤ ‖circleBVCLE f‖ ≤ 2 * ‖f‖` between `BV(𝕋)` and
`BV_{BG}(𝕋)`. -/
theorem norm_circleBVCLE_bounds (f : PlanarBV unitCircle) :
    ‖f‖ ≤ ‖circleBVCLE f‖ ∧ ‖circleBVCLE f‖ ≤ 2 * ‖f‖ := by
  have h1 : (circleBVCLE f).toPlanarBV = f := PlanarBV.ext fun z ↦ by
    rw [CircleBVBG.toPlanarBV_apply, circleBVCLE_apply, circleBVAlgEquiv_apply]
  have h2 : circleBVCLE f = f.toCircleBVBG := CircleBVBG.ext fun z ↦ by
    rw [circleBVCLE_apply, circleBVAlgEquiv_apply, PlanarBV.toCircleBVBG_apply]
  exact ⟨by have hle := (circleBVCLE f).norm_toPlanarBV_le; rwa [h1] at hle,
    by rw [h2]; exact f.norm_toCircleBVBG_le⟩

/-- The coordinate generator `z ↦ z` inside `BV_{BG}(𝕋)`. -/
def circleCoordId : CircleBVBG := circleBVAlgEquiv (coordId unitCircle isBounded_unitCircle)

@[simp, grind =] theorem circleCoordId_apply (z : unitCircle) : circleCoordId z = (z : ℂ) := by
  rw [circleCoordId, circleBVAlgEquiv_apply, coordId_apply]

/-- The conjugate coordinate generator `z ↦ z̄` inside `BV_{BG}(𝕋)`. -/
def circleCoordConj : CircleBVBG :=
  circleBVAlgEquiv (star (coordId unitCircle isBounded_unitCircle))

@[simp, grind =] theorem circleCoordConj_apply (z : unitCircle) :
    circleCoordConj z = star (z : ℂ) := by
  rw [circleCoordConj, circleBVAlgEquiv_apply, PlanarBV.star_apply, coordId_apply]; rfl

/-- The trigonometric polynomial subalgebra of `BV_{BG}(𝕋)` generated by `z` and `z̄`. -/
def trigPolySubalgebra : Subalgebra ℂ CircleBVBG :=
  Algebra.adjoin ℂ {circleCoordId, circleCoordConj}

theorem trigPolySubalgebra_def :
    trigPolySubalgebra = Algebra.adjoin ℂ {circleCoordId, circleCoordConj} := by rfl

/-- The Berkson--Gillespie algebra `AC_{BG}(𝕋)` defined as the closure of trigonometric
polynomials inside `BV_{BG}(𝕋)`. -/
def circleACBG : Subalgebra ℂ CircleBVBG := trigPolySubalgebra.topologicalClosure

theorem circleACBG_def : circleACBG = trigPolySubalgebra.topologicalClosure := by rfl

theorem isClosed_circleACBG : IsClosed (circleACBG : Set CircleBVBG) :=
  Subalgebra.isClosed_topologicalClosure _

instance instCompleteSpaceCircleACBG : CompleteSpace circleACBG :=
  isClosed_circleACBG.completeSpace_coe

/-- `circleBVAlgEquiv` identifies `𝒫₂(𝕋)` with `trigPolySubalgebra`. -/
theorem map_polySubalgebra_circleBVAlgEquiv :
    (polySubalgebra unitCircle isBounded_unitCircle).map circleBVAlgEquiv.toAlgHom =
      trigPolySubalgebra := by
  apply le_antisymm
  · rw [Subalgebra.map_le]
    change Algebra.adjoin ℂ
        {coordRe unitCircle isBounded_unitCircle, coordIm unitCircle isBounded_unitCircle} ≤
      trigPolySubalgebra.comap circleBVAlgEquiv.toAlgHom
    refine Algebra.adjoin_le ?_; rintro f (rfl | rfl)
    · change circleBVAlgEquiv (coordRe unitCircle isBounded_unitCircle) ∈ trigPolySubalgebra
      have heq : circleBVAlgEquiv (coordRe unitCircle isBounded_unitCircle) =
          (1 / 2 : ℂ) • (circleCoordId + circleCoordConj) := by
        ext z; simp only [circleBVAlgEquiv_apply, coordRe_apply, CircleBVBG.smul_apply,
          CircleBVBG.add_apply, circleCoordId_apply, circleCoordConj_apply, RCLike.star_def]
        apply Complex.ext <;> simp; ring
      exact heq ▸ trigPolySubalgebra.smul_mem (trigPolySubalgebra.add_mem
        (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))) _
    · change circleBVAlgEquiv (coordIm unitCircle isBounded_unitCircle) ∈ trigPolySubalgebra
      have heq : circleBVAlgEquiv (coordIm unitCircle isBounded_unitCircle) =
          (-Complex.I / 2 : ℂ) • (circleCoordId - circleCoordConj) := by
        ext z; simp only [circleBVAlgEquiv_apply, coordIm_apply, CircleBVBG.smul_apply,
          CircleBVBG.sub_apply, circleCoordId_apply, circleCoordConj_apply, RCLike.star_def]
        apply Complex.ext <;> simp; ring
      exact heq ▸ trigPolySubalgebra.smul_mem (trigPolySubalgebra.sub_mem
        (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))) _
  · rw [trigPolySubalgebra_def]; refine Algebra.adjoin_le ?_; rintro g (rfl | rfl)
    · exact ⟨coordId unitCircle isBounded_unitCircle,
        coordId_mem_polySubalgebra unitCircle isBounded_unitCircle, rfl⟩
    · exact ⟨star (coordId unitCircle isBounded_unitCircle),
        star_mem_polySubalgebra (coordId_mem_polySubalgebra unitCircle isBounded_unitCircle), rfl⟩

/-- `circleBVAlgEquiv` identifies `AC(𝕋)` with `AC_{BG}(𝕋)`. -/
theorem map_planarAC_circleBVAlgEquiv :
    (planarAC unitCircle isBounded_unitCircle).map circleBVAlgEquiv.toAlgHom = circleACBG := by
  apply SetLike.coe_injective
  have hfn : (⇑circleBVAlgEquiv.toAlgHom : PlanarBV unitCircle → CircleBVBG) =
      ⇑circleBVCLE.toHomeomorph := rfl
  change ⇑circleBVAlgEquiv.toAlgHom ''
      ((polySubalgebra unitCircle isBounded_unitCircle).topologicalClosure :
        Set (PlanarBV unitCircle)) = (trigPolySubalgebra.topologicalClosure : Set CircleBVBG)
  rw [Subalgebra.topologicalClosure_coe, Subalgebra.topologicalClosure_coe, hfn,
    circleBVCLE.toHomeomorph.image_closure, ← hfn, ← map_polySubalgebra_circleBVAlgEquiv]; rfl

/-- Canonical `ℂ`-algebra isomorphism `AC(𝕋) ≃ₐ[ℂ] AC_{BG}(𝕋)`. -/
def circleACAlgEquiv : planarAC unitCircle isBounded_unitCircle ≃ₐ[ℂ] circleACBG :=
  (circleBVAlgEquiv.subalgebraMap (planarAC unitCircle isBounded_unitCircle)).trans
    (Subalgebra.equivOfEq _ _ map_planarAC_circleBVAlgEquiv)

@[simp, grind =] theorem circleACAlgEquiv_apply
    (f : planarAC unitCircle isBounded_unitCircle) (z : unitCircle) :
    (circleACAlgEquiv f : CircleBVBG) z = (f : PlanarBV unitCircle) z := by
  change circleBVAlgEquiv (f : PlanarBV unitCircle) z = (f : PlanarBV unitCircle) z
  rw [circleBVAlgEquiv_apply]

@[simp, grind =] theorem circleACAlgEquiv_symm_apply (g : circleACBG) (z : unitCircle) :
    (circleACAlgEquiv.symm g : PlanarBV unitCircle) z = (g : CircleBVBG) z := by
  change circleBVAlgEquiv.symm (g : CircleBVBG) z = (g : CircleBVBG) z
  rw [circleBVAlgEquiv_symm_apply]

/-- Canonical continuous linear equivalence `AC(𝕋) ≃L[ℂ] AC_{BG}(𝕋)` of Banach algebras. -/
def circleACCLE : planarAC unitCircle isBounded_unitCircle ≃L[ℂ] circleACBG :=
  ContinuousLinearEquiv.mk circleACAlgEquiv.toLinearEquiv
    (Continuous.subtype_mk (circleBVCLE.continuous.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (circleBVCLE.symm.continuous.comp continuous_subtype_val) _)

@[simp, grind =] theorem circleACCLE_apply (f : planarAC unitCircle isBounded_unitCircle) :
    circleACCLE f = circleACAlgEquiv f := by rfl

@[simp, grind =] theorem circleACCLE_symm_apply (g : circleACBG) :
    circleACCLE.symm g = circleACAlgEquiv.symm g := by rfl

private lemma sum_eVariationOn_le_of_pairwiseDisjoint {g : ℝ → ℂ} {l r : ℕ → ℝ} {a : ℝ}
    (s : Finset ℕ) : ∀ {b : ℝ}, (∀ i ∈ s, a ≤ l i ∧ l i < r i ∧ r i ≤ b) →
    (s : Set ℕ).PairwiseDisjoint (fun i ↦ Set.Ioc (l i) (r i)) →
    (∑ i ∈ s, eVariationOn g (Set.Icc (l i) (r i))) ≤ eVariationOn g (Set.Icc a b) := by
  classical
  refine s.strongInduction (p := fun s ↦ ∀ {b : ℝ}, (∀ i ∈ s, a ≤ l i ∧ l i < r i ∧ r i ≤ b) →
    (s : Set ℕ).PairwiseDisjoint (fun i ↦ Set.Ioc (l i) (r i)) →
    (∑ i ∈ s, eVariationOn g (Set.Icc (l i) (r i))) ≤ eVariationOn g (Set.Icc a b))
    fun s ih b hlr hdisj ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image l hs
    have herase : ∀ j ∈ s.erase i₀, a ≤ l j ∧ l j < r j ∧ r j ≤ l i₀ := fun j hj ↦ by
      obtain ⟨hjne, hjs⟩ := Finset.mem_erase.mp hj
      refine ⟨(hlr j hjs).1, (hlr j hjs).2.1, by_contra fun hgt ↦ ?_⟩
      have hlj := hmax j hjs
      exact Set.disjoint_left.mp (hdisj hjs hi₀ hjne)
        ⟨lt_min (hlj.trans_lt (not_le.mp hgt)) (hlj.trans_lt (hlr i₀ hi₀).2.1), min_le_left _ _⟩
        ⟨lt_min (not_le.mp hgt) (hlr i₀ hi₀).2.1, min_le_right _ _⟩
    have h1 := ih (s.erase i₀) (Finset.erase_ssubset hi₀) herase
      (hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset i₀ s)))
    have h2 : eVariationOn g (Set.Icc (l i₀) (r i₀)) ≤ eVariationOn g (Set.Icc (l i₀) b) :=
      eVariationOn.mono g (Set.Icc_subset_Icc_right (hlr i₀ hi₀).2.2)
    have hsplit := eVariationOn.Icc_add_Icc g (s := Set.univ) (hlr i₀ hi₀).1
      ((hlr i₀ hi₀).2.1.le.trans (hlr i₀ hi₀).2.2) (Set.mem_univ (l i₀))
    simp only [Set.univ_inter] at hsplit
    rw [← Finset.add_sum_erase s _ hi₀, add_comm]; exact (add_le_add h1 h2).trans_eq hsplit

private lemma sum_dist_le_variation_of_mem_disjWithin (h : CircleBVBG) {n : ℕ} {I : ℕ → ℝ × ℝ}
    (hnI : (n, I) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 (2 * Real.pi)) :
    (∑ i ∈ Finset.range n, dist (h (circleExp (I i).1)) (h (circleExp (I i).2))) ≤ h.variation := by
  classical
  set g : ℝ → ℂ := fun θ ↦ h (circleExp θ)
  let s : Finset ℕ := (Finset.range n).filter fun i ↦ (I i).1 ≠ (I i).2
  let l : ℕ → ℝ := fun i ↦ min (I i).1 (I i).2; let r : ℕ → ℝ := fun i ↦ max (I i).1 (I i).2
  have hlr : ∀ i ∈ s, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 2 * Real.pi := fun i hi ↦ by
    obtain ⟨hi_r, hne⟩ := Finset.mem_filter.mp hi; obtain ⟨h1, h2⟩ := hnI.1 i hi_r
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at h1 h2
    exact ⟨le_min h1.1 h2.1, min_lt_max.mpr hne, max_le h1.2 h2.2⟩
  have hed : (∑ i ∈ Finset.range n, edist (g (I i).1) (g (I i).2)) ≤ eCircleBGVar h := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ (I i).1 ≠ (I i).2),
      Finset.sum_eq_zero (s := (Finset.range n).filter fun i ↦ ¬ (I i).1 ≠ (I i).2) fun i hi ↦ by
        simp [not_not.mp (Finset.mem_filter.mp hi).2], add_zero, eCircleBGVar_def]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_eVariationOn_le_of_pairwiseDisjoint s hlr
      (hnI.2.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))))
    rcases le_total (I i).1 (I i).2 with hle | hle
    · exact eVariationOn.edist_le g ⟨min_le_of_left_le le_rfl, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_of_le_right le_rfl⟩
    · exact eVariationOn.edist_le g ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_right _ _⟩
  rw [← ENNReal.ofReal_le_ofReal_iff h.variation_nonneg, h.ofReal_variation,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
  exact (Finset.sum_congr rfl fun _ _ ↦ (edist_dist _ _).symm).le.trans hed

/-- Every function `f ∈ AC_{BG}(𝕋)` has an absolutely continuous angular parametrization
`θ ↦ f(e^{iθ})` on `[0, 2π]`. -/
theorem absolutelyContinuousOnInterval_of_mem_circleACBG {f : CircleBVBG} (hf : f ∈ circleACBG) :
    AbsolutelyContinuousOnInterval (fun θ ↦ f (circleExp θ)) 0 (2 * Real.pi) := by
  have htrig : ∀ p ∈ trigPolySubalgebra, ContDiff ℝ 1 (fun θ : ℝ ↦ p (circleExp θ)) :=
    fun p hp ↦ by
      rw [trigPolySubalgebra_def] at hp; refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
      · rintro x (rfl | rfl)
        · simp only [circleCoordId_apply, coe_circleExp]
          exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)
        · simp only [circleCoordConj_apply, coe_circleExp, RCLike.star_def,
            ← Complex.conjCLE_apply]
          exact Complex.conjCLE.contDiff.comp
            (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const))
      · exact fun _ ↦ contDiff_const
      · exact fun _ _ _ _ hx hy ↦ hx.add hy
      · exact fun _ _ _ _ hx hy ↦ hx.mul hy
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε
  have hcl : f ∈ closure (trigPolySubalgebra : Set CircleBVBG) := by
    change f ∈ (circleACBG : Set CircleBVBG) at hf
    rwa [circleACBG_def, Subalgebra.topologicalClosure_coe] at hf
  obtain ⟨p, hp_mem, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδ_ac⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp
    (htrig p hp_mem).contDiffOn.absolutelyContinuousOnInterval (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun (n, I) hnI hlen ↦ ?_⟩
  have htri : (∑ i ∈ Finset.range n, dist (f (circleExp (I i).1)) (f (circleExp (I i).2))) ≤
      (∑ i ∈ Finset.range n, dist ((f - p) (circleExp (I i).1)) ((f - p) (circleExp (I i).2))) +
        ∑ i ∈ Finset.range n, dist (p (circleExp (I i).1)) (p (circleExp (I i).2)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [dist_eq_norm, CircleBVBG.sub_apply, show f (circleExp (I i).1) -
      f (circleExp (I i).2) = ((f (circleExp (I i).1) - p (circleExp (I i).1)) -
      (f (circleExp (I i).2) - p (circleExp (I i).2))) +
      (p (circleExp (I i).1) - p (circleExp (I i).2)) by ring] using norm_add_le _ _
  have hvar_lt : (f - p).variation < ε / 2 :=
    (f - p).variation_le_norm.trans_lt (by simpa [dist_eq_norm] using hdist)
  linarith [sum_dist_le_variation_of_mem_disjWithin (f - p) hnI, hδ_ac (n, I) hnI hlen]

/-! ### Strictly convex closed curves and Theorem `conv-curve` -/

private lemma strictConvex_closedBall_zero_one :
    ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ y ∈ Metric.closedBall (0 : ℂ) 1, x ≠ y →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        a • x + b • y ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
  intro x hx y hy hxy a b ha hb hab
  rw [interior_closedBall 0 one_ne_zero, mem_ball_zero_iff]
  rw [mem_closedBall_zero_iff] at hx hy
  have hsq : ‖a • x + b • y‖ ^ 2 < 1 := by
    have hsub_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hid : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      have h1 : a ^ 2 + a * b = a := by nlinarith
      have h2 : b ^ 2 + a * b = b := by nlinarith
      nlinarith
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hab_pos : 0 < a * b * ‖x - y‖ ^ 2 := by positivity
    nlinarith
  nlinarith [norm_nonneg (a • x + b • y)]

/-- The unit circle `𝕋` is a strictly convex closed curve, witnessed by the closed unit disk. -/
theorem isStrictlyConvexClosedCurve_unitCircle : IsStrictlyConvexClosedCurve unitCircle := by
  refine ⟨Metric.closedBall (0 : ℂ) 1, isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, ?_⟩, strictConvex_closedBall_zero_one, ?_⟩
  · rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one
  · rw [unitCircle_def, frontier_closedBall 0 one_ne_zero]

namespace IsStrictlyConvexClosedCurve

/-- Every strictly convex closed curve is compact. -/
theorem isCompact {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) : IsCompact σ := by
  obtain ⟨K, hK_comp, _, _, _, rfl⟩ := hσ
  exact hK_comp.of_isClosed_subset isClosed_frontier
    (frontier_subset_iff_isClosed.mpr hK_comp.isClosed)

/-- Every strictly convex closed curve is bounded. -/
theorem isBounded {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) : Bornology.IsBounded σ :=
  hσ.isCompact.isBounded

/-- Every strictly convex closed curve is nonempty. -/
theorem nonempty {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) : σ.Nonempty := by
  obtain ⟨K, hK_comp, hK_conv, ⟨c, hc⟩, _, rfl⟩ := hσ
  set K₀ : Set ℂ := (fun z ↦ z - c) '' K
  have hK_nhds : K₀ ∈ 𝓝 (0 : ℂ) := by
    refine mem_interior_iff_mem_nhds.mp ?_
    have hopen : IsOpen ((fun z ↦ z - c) '' interior K) :=
      (Homeomorph.subRight c).isOpenMap _ isOpen_interior
    exact interior_maximal (Set.image_mono interior_subset) hopen ⟨c, hc, sub_self c⟩
  have hK_conv' : Convex ℝ K₀ :=
    hK_conv.translate (-c) |> fun h ↦ by
      simpa [K₀, Set.image_image, sub_eq_add_neg, add_comm] using h
  have hK_comp' : IsCompact K₀ := hK_comp.image (continuous_id.sub continuous_const)
  have hg_pos : 0 < gauge K₀ (1 : ℂ) :=
    (gauge_pos (absorbent_nhds_zero hK_nhds) (hK_comp'.isVonNBounded ℝ)).mpr one_ne_zero
  have hg_one : gauge K₀ ((gauge K₀ 1)⁻¹ • (1 : ℂ)) = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul, inv_mul_cancel₀ hg_pos.ne']
  have hfr : (gauge K₀ 1)⁻¹ • (1 : ℂ) ∈ frontier K₀ :=
    (gauge_eq_one_iff_mem_frontier hK_conv' hK_nhds).mp hg_one
  have hfr_eq : frontier K₀ = (fun z ↦ z - c) '' frontier K := by
    simpa [K₀] using (Homeomorph.subRight c).image_frontier K |>.symm
  rw [hfr_eq] at hfr
  obtain ⟨w, hw, _⟩ := hfr; exact ⟨w, hw⟩

end IsStrictlyConvexClosedCurve

/-! ### Centered strictly convex body geometry and radial homeomorphism -/

private structure CenteredSCBody where
  K : Set ℂ
  isCompact : IsCompact K
  convex : Convex ℝ K
  zero_mem_interior : (0 : ℂ) ∈ interior K
  strict : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    a • x + b • y ∈ interior K

namespace CenteredSCBody

private lemma mem_nhds_zero (B : CenteredSCBody) : B.K ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.mp B.zero_mem_interior
private lemma isClosed (B : CenteredSCBody) : IsClosed B.K := B.isCompact.isClosed
private lemma frontier_subset (B : CenteredSCBody) : frontier B.K ⊆ B.K :=
  frontier_subset_iff_isClosed.mpr B.isClosed
private lemma gauge_pos (B : CenteredSCBody) {z : ℂ} (hz : z ≠ 0) : 0 < gauge B.K z :=
  (_root_.gauge_pos (absorbent_nhds_zero B.mem_nhds_zero) (B.isCompact.isVonNBounded ℝ)).mpr hz
private lemma gauge_eq_one_iff (B : CenteredSCBody) {z : ℂ} :
    gauge B.K z = 1 ↔ z ∈ frontier B.K :=
  gauge_eq_one_iff_mem_frontier B.convex B.mem_nhds_zero
private lemma gauge_lt_one_iff (B : CenteredSCBody) {z : ℂ} :
    gauge B.K z < 1 ↔ z ∈ interior B.K :=
  gauge_lt_one_iff_mem_interior B.convex B.mem_nhds_zero

private def unitDisk : CenteredSCBody where
  K := Metric.closedBall (0 : ℂ) 1
  isCompact := isCompact_closedBall 0 1
  convex := convex_closedBall 0 1
  zero_mem_interior := by
    rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one
  strict := strictConvex_closedBall_zero_one

private def rad (B : CenteredSCBody) (u : unitCircle) : ℝ := (gauge B.K (u : ℂ))⁻¹
private lemma rad_unitDisk (u : unitCircle) : unitDisk.rad u = 1 := by
  rw [rad, unitDisk, gauge_closedBall zero_le_one, mem_unitCircle.mp u.2, div_one, inv_one]
private lemma rad_pos (B : CenteredSCBody) (u : unitCircle) : 0 < B.rad u := by
  refine inv_pos.mpr (B.gauge_pos fun h ↦ ?_)
  have h1 : ‖(u : ℂ)‖ = 1 := mem_unitCircle.mp u.2
  rw [h, norm_zero] at h1; norm_num at h1
private lemma continuous_rad (B : CenteredSCBody) : Continuous B.rad :=
  ((continuous_gauge B.convex B.mem_nhds_zero).comp continuous_subtype_val).inv₀ fun u ↦
    (B.gauge_pos fun h ↦ by
      have h1 : ‖(u : ℂ)‖ = 1 := mem_unitCircle.mp u.2
      rw [h, norm_zero] at h1; norm_num at h1).ne'
private def radialFun (B : CenteredSCBody) (u : unitCircle) : frontier B.K :=
  ⟨B.rad u • (u : ℂ), by
    rw [← B.gauge_eq_one_iff, gauge_smul_of_nonneg (B.rad_pos u).le, smul_eq_mul, rad,
      inv_mul_cancel₀ (B.gauge_pos fun h ↦ by
        have h1 : ‖(u : ℂ)‖ = 1 := mem_unitCircle.mp u.2
        rw [h, norm_zero] at h1; norm_num at h1).ne']⟩
private lemma coe_radialFun (B : CenteredSCBody) (u : unitCircle) :
    (B.radialFun u : ℂ) = B.rad u • (u : ℂ) := rfl
private lemma norm_radialFun (B : CenteredSCBody) (u : unitCircle) :
    ‖(B.radialFun u : ℂ)‖ = B.rad u := by
  rw [coe_radialFun, norm_smul, Real.norm_of_nonneg (B.rad_pos u).le, mem_unitCircle.mp u.2,
    mul_one]

private def radialInv (B : CenteredSCBody) (w : frontier B.K) : unitCircle :=
  ⟨‖(w : ℂ)‖⁻¹ • (w : ℂ), by
    have hw0 : (w : ℂ) ≠ 0 := fun h ↦ by
      have h1 : gauge B.K (w : ℂ) = 1 := B.gauge_eq_one_iff.mpr w.2
      rw [h, gauge_zero] at h1; norm_num at h1
    rw [mem_unitCircle, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩

private lemma radialInv_radialFun (B : CenteredSCBody) (u : unitCircle) :
    B.radialInv (B.radialFun u) = u := by
  ext1
  change ‖(B.radialFun u : ℂ)‖⁻¹ • (B.radialFun u : ℂ) = (u : ℂ)
  rw [B.norm_radialFun u, coe_radialFun, inv_smul_smul₀ (B.rad_pos u).ne']

private lemma radialFun_radialInv (B : CenteredSCBody) (w : frontier B.K) :
    B.radialFun (B.radialInv w) = w := by
  have hw0 : (w : ℂ) ≠ 0 := fun h ↦ by
    have h1 : gauge B.K (w : ℂ) = 1 := B.gauge_eq_one_iff.mpr w.2
    rw [h, gauge_zero] at h1; norm_num at h1
  have hnorm_pos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  have hrad : B.rad (B.radialInv w) = ‖(w : ℂ)‖ := by
    rw [rad]
    change (gauge B.K (‖(w : ℂ)‖⁻¹ • (w : ℂ)))⁻¹ = ‖(w : ℂ)‖
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hnorm_pos.le), smul_eq_mul,
      B.gauge_eq_one_iff.mpr w.2, mul_one, inv_inv]
  ext1
  rw [coe_radialFun, hrad]
  change ‖(w : ℂ)‖ • (‖(w : ℂ)‖⁻¹ • (w : ℂ)) = (w : ℂ)
  rw [smul_inv_smul₀ hnorm_pos.ne']

private def radialHomeo (B : CenteredSCBody) : unitCircle ≃ₜ frontier B.K :=
  { toFun := B.radialFun
    invFun := B.radialInv
    left_inv := B.radialInv_radialFun
    right_inv := B.radialFun_radialInv
    continuous_toFun := Continuous.subtype_mk
      (B.continuous_rad.smul continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀ fun w ↦ by
        refine norm_ne_zero_iff.mpr fun h ↦ ?_
        have h1 : gauge B.K (w : ℂ) = 1 := B.gauge_eq_one_iff.mpr w.2
        rw [h, gauge_zero] at h1; norm_num at h1).smul continuous_subtype_val) _ }

private lemma radialHomeo_apply (B : CenteredSCBody) (u : unitCircle) :
    (B.radialHomeo u : ℂ) = B.rad u • (u : ℂ) := rfl

private lemma radialHomeo_unitDisk_apply (u : unitCircle) :
    (unitDisk.radialHomeo u : ℂ) = (u : ℂ) := by
  rw [radialHomeo_apply, rad_unitDisk, one_smul]

/-- A line `ℓ` meets `frontier B.K` in at most two points. -/
private lemma line_inter_frontier_le_two (B : CenteredSCBody) (ℓ : PlanarLine) {z₁ z₂ z₃ : ℂ}
    (h₁ : z₁ ∈ (ℓ : Set ℂ) ∧ z₁ ∈ frontier B.K) (h₂ : z₂ ∈ (ℓ : Set ℂ) ∧ z₂ ∈ frontier B.K)
    (h₃ : z₃ ∈ (ℓ : Set ℂ) ∧ z₃ ∈ frontier B.K) : z₁ = z₂ ∨ z₂ = z₃ ∨ z₁ = z₃ := by
  obtain ⟨p, v, _, hv, hmem⟩ := ℓ.exists_mem_and_dir
  obtain ⟨t₁, rfl⟩ := (hmem z₁).mp h₁.1; obtain ⟨t₂, rfl⟩ := (hmem z₂).mp h₂.1
  obtain ⟨t₃, rfl⟩ := (hmem z₃).mp h₃.1
  by_contra hne; push Not at hne; obtain ⟨h12, h23, h13⟩ := hne
  have ht12 : t₁ ≠ t₂ := fun h ↦ h12 (by rw [h])
  have ht23 : t₂ ≠ t₃ := fun h ↦ h23 (by rw [h])
  have ht13 : t₁ ≠ t₃ := fun h ↦ h13 (by rw [h])
  have hmid : ∀ a b c : ℝ, a < b → b < c →
      p + a • v ∈ frontier B.K → p + b • v ∈ frontier B.K → p + c • v ∈ frontier B.K → False := by
    intro a b c hab hbc ha hb hc
    have hα : 0 < (c - b) / (c - a) := div_pos (by linarith) (by linarith)
    have hβ : 0 < (b - a) / (c - a) := div_pos (by linarith) (by linarith)
    have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
      rw [← add_div, show c - b + (b - a) = c - a by ring, div_self (by linarith)]
    have hcomb : ((c - b) / (c - a)) • (p + a • v) + ((b - a) / (c - a)) • (p + c • v) =
        p + b • v := by
      have hca : c - a ≠ 0 := by linarith
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
        field_simp [hca] <;> ring
    have hne_ac : p + a • v ≠ p + c • v := fun h ↦ by
      have h0 : (c - a) • v = 0 := by
        rw [sub_smul, sub_eq_zero]; exact (add_left_cancel h).symm
      exact hv ((smul_eq_zero.mp h0).resolve_left (by linarith))
    exact hb.2 (hcomb ▸
      B.strict _ (B.frontier_subset ha) _ (B.frontier_subset hc) hne_ac _ _ hα hβ hsum)
  rcases lt_or_gt_of_ne ht12 with h12' | h12'
  · rcases lt_or_gt_of_ne ht23 with h23' | h23'
    · exact hmid t₁ t₂ t₃ h12' h23' h₁.2 h₂.2 h₃.2
    · rcases lt_or_gt_of_ne ht13 with h13' | h13'
      · exact hmid t₁ t₃ t₂ h13' h23' h₁.2 h₃.2 h₂.2
      · exact hmid t₃ t₁ t₂ h13' h12' h₃.2 h₁.2 h₂.2
  · rcases lt_or_gt_of_ne ht23 with h23' | h23'
    · rcases lt_or_gt_of_ne ht13 with h13' | h13'
      · exact hmid t₂ t₁ t₃ h12' h13' h₂.2 h₁.2 h₃.2
      · exact hmid t₂ t₃ t₁ h23' h13' h₂.2 h₃.2 h₁.2
    · exact hmid t₃ t₂ t₁ h23' h12' h₃.2 h₂.2 h₁.2

private lemma det_ne_zero_of_unitCircle_ne_neg {x y : unitCircle} (hxy : x ≠ y)
    (hneg : (y : ℂ) ≠ -(x : ℂ)) : (x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re ≠ 0 := by
  intro hd0
  have hmul : (starRingEnd ℂ (x : ℂ) * (y : ℂ)).im = 0 := by simp [Complex.mul_im]; linarith
  have hnorm : ‖starRingEnd ℂ (x : ℂ) * (y : ℂ)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, mem_unitCircle.mp x.2, mem_unitCircle.mp y.2, mul_one]
  have hre_sq : (starRingEnd ℂ (x : ℂ) * (y : ℂ)).re ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq (starRingEnd ℂ (x : ℂ) * (y : ℂ))
    rw [hnorm, one_pow, Complex.normSq_apply, hmul] at hns; nlinarith
  have hx_mul : (x : ℂ) * starRingEnd ℂ (x : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_unitCircle.mp x.2, one_pow,
      Complex.ofReal_one]
  rcases sq_eq_one_iff.mp hre_sq with hr | hr
  · have h1 : starRingEnd ℂ (x : ℂ) * (y : ℂ) = 1 := Complex.ext hr (by simpa using hmul)
    exact hxy (Subtype.ext (by
      calc (x : ℂ) = (x : ℂ) * (starRingEnd ℂ (x : ℂ) * (y : ℂ)) := by rw [h1, mul_one]
        _ = (x : ℂ) * starRingEnd ℂ (x : ℂ) * (y : ℂ) := by ring
        _ = (y : ℂ) := by rw [hx_mul, one_mul]))
  · have h1 : starRingEnd ℂ (x : ℂ) * (y : ℂ) = -1 := Complex.ext hr (by simpa using hmul)
    exact hneg (by
      calc (y : ℂ) = (x : ℂ) * starRingEnd ℂ (x : ℂ) * (y : ℂ) := by rw [hx_mul, one_mul]
        _ = (x : ℂ) * (starRingEnd ℂ (x : ℂ) * (y : ℂ)) := by ring
        _ = -(x : ℂ) := by rw [h1]; ring)

private lemma mem_throughPair_iff {a b z : ℂ} (hab : a ≠ b) :
    z ∈ PlanarLine.throughPair hab ↔ ∃ t : ℝ, z = a + t • (b - a) := by
  obtain ⟨p, dir, _, hdir_ne, hpdir⟩ := (PlanarLine.throughPair hab).exists_mem_and_dir
  obtain ⟨ta, hta⟩ := (hpdir a).mp (PlanarLine.left_mem_throughPair hab)
  obtain ⟨tb, htb⟩ := (hpdir b).mp (PlanarLine.right_mem_throughPair hab)
  have htab : tb - ta ≠ 0 := fun h ↦ hab (by rw [hta, htb, sub_eq_zero.mp h])
  rw [hpdir z]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - ta) / (tb - ta), ?_⟩
    rw [hta, htb, show p + tb • dir - (p + ta • dir) = (tb - ta) • dir by rw [sub_smul]; abel,
      smul_smul, div_mul_cancel₀ _ htab, sub_smul]; abel
  · rintro ⟨t, rfl⟩
    refine ⟨ta + t * (tb - ta), ?_⟩
    rw [hta, htb, show p + tb • dir - (p + ta • dir) = (tb - ta) • dir by rw [sub_smul]; abel,
      smul_smul, add_smul]; abel

private lemma planarLine_eq_throughPair {ℓ : PlanarLine} {a b : ℂ} (hab : a ≠ b)
    (ha : a ∈ ℓ) (hb : b ∈ ℓ) : ℓ = PlanarLine.throughPair hab := by
  obtain ⟨p, dir, _, _, hpdir⟩ := ℓ.exists_mem_and_dir
  obtain ⟨ta, hta⟩ := (hpdir a).mp ha
  obtain ⟨tb, htb⟩ := (hpdir b).mp hb
  have htab : tb - ta ≠ 0 := fun h ↦ hab (by rw [hta, htb, sub_eq_zero.mp h])
  refine PlanarLine.ext ?_; ext q
  rw [PlanarLine.mem_toAffineSubspace, PlanarLine.mem_toAffineSubspace, hpdir q,
    mem_throughPair_iff hab]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - ta) / (tb - ta), ?_⟩
    rw [hta, htb, show p + tb • dir - (p + ta • dir) = (tb - ta) • dir by rw [sub_smul]; abel,
      smul_smul, div_mul_cancel₀ _ htab, sub_smul]; abel
  · rintro ⟨t, rfl⟩
    refine ⟨ta + t * (tb - ta), ?_⟩
    rw [hta, htb, show p + tb • dir - (p + ta • dir) = (tb - ta) • dir by rw [sub_smul]; abel,
      smul_smul, add_smul]; abel

/-- Strict-convexity sign characterization for any centered strictly convex body `C`. -/
private lemma secant_sign_of_body (C : CenteredSCBody) {x y : unitCircle} (hxy : x ≠ y)
    (hneg : (y : ℂ) ≠ -(x : ℂ)) (u : unitCircle) {α β : ℝ}
    (hu : (u : ℂ) = α • (x : ℂ) + β • (y : ℂ)) :
    (0 < C.rad u * (α / C.rad x + β / C.rad y) - 1 ↔ 0 < α ∧ 0 < β) ∧
      (C.rad u * (α / C.rad x + β / C.rad y) - 1 = 0 ↔ u = x ∨ u = y) := by
  have hcx : 0 < C.rad x := C.rad_pos x
  have hcy : 0 < C.rad y := C.rad_pos y
  have hcu : 0 < C.rad u := C.rad_pos u
  have hx1 : ‖(x : ℂ)‖ = 1 := mem_unitCircle.mp x.2
  have hy1 : ‖(y : ℂ)‖ = 1 := mem_unitCircle.mp y.2
  set a' : ℝ := C.rad u * (α / C.rad x)
  set b' : ℝ := C.rad u * (β / C.rad y)
  have hcomb : (C.radialFun u : ℂ) = a' • (C.radialFun x : ℂ) + b' • (C.radialFun y : ℂ) := by
    rw [C.coe_radialFun u, C.coe_radialFun x, C.coe_radialFun y, hu, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1
    · dsimp [a']; field_simp [hcx.ne']
    · dsimp [b']; field_simp [hcy.ne']
  have hsum_eq : C.rad u * (α / C.rad x + β / C.rad y) = a' + b' := by dsimp [a', b']; ring
  have ha'_pos : 0 < a' ↔ 0 < α := by
    dsimp [a']; rw [mul_pos_iff_of_pos_left hcu, div_pos_iff_of_pos_right hcx]
  have hb'_pos : 0 < b' ↔ 0 < β := by
    dsimp [b']; rw [mul_pos_iff_of_pos_left hcu, div_pos_iff_of_pos_right hcy]
  have hxy_C : (C.radialFun x : ℂ) ≠ (C.radialFun y : ℂ) := fun h ↦
    hxy (C.radialHomeo.injective (Subtype.ext h))
  have hgt_imp : 0 < a' → 0 < b' → 1 < a' + b' := by
    intro ha' hb'
    have hs : 0 < a' + b' := add_pos ha' hb'
    have hmem_int : (a' / (a' + b')) • (C.radialFun x : ℂ) +
        (b' / (a' + b')) • (C.radialFun y : ℂ) ∈ interior C.K :=
      C.strict _ (C.frontier_subset (C.radialFun x).2) _ (C.frontier_subset (C.radialFun y).2)
        hxy_C _ _ (div_pos ha' hs) (div_pos hb' hs) (by rw [← add_div, div_self hs.ne'])
    have hsmul : (a' + b')⁻¹ • (C.radialFun u : ℂ) ∈ interior C.K := by
      convert hmem_int using 1
      rw [hcomb, smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
    have hlt : gauge C.K ((a' + b')⁻¹ • (C.radialFun u : ℂ)) < 1 := C.gauge_lt_one_iff.mpr hsmul
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hs.le), smul_eq_mul,
      C.gauge_eq_one_iff.mpr (C.radialFun u).2, mul_one] at hlt
    exact (inv_lt_one_iff₀.mp hlt).resolve_left (not_le.mpr hs)
  have hd := det_ne_zero_of_unitCircle_ne_neg hxy hneg
  have hux_iff : u = x → a' = 1 ∧ b' = 0 := by
    intro hux
    have hu' : (x : ℂ) = α • (x : ℂ) + β • (y : ℂ) := hux ▸ hu
    have hre := congrArg Complex.re hu'; have him := congrArg Complex.im hu'
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    have hα_d : (α - 1) * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) = 0 := by
      have hid : (α - 1) * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) =
          (α * (x : ℂ).re + β * (y : ℂ).re - (x : ℂ).re) * (y : ℂ).im -
            (α * (x : ℂ).im + β * (y : ℂ).im - (x : ℂ).im) * (y : ℂ).re := by ring
      rw [← hre, ← him] at hid; linarith
    have hβ_d : β * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) = 0 := by
      have hid : β * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) =
          (x : ℂ).re * (α * (x : ℂ).im + β * (y : ℂ).im - (x : ℂ).im) -
            (x : ℂ).im * (α * (x : ℂ).re + β * (y : ℂ).re - (x : ℂ).re) := by ring
      rw [← hre, ← him] at hid; linarith
    have hα1 : α = 1 := by linarith [(mul_eq_zero.mp hα_d).resolve_right hd]
    have hβ0 : β = 0 := (mul_eq_zero.mp hβ_d).resolve_right hd
    refine ⟨?_, ?_⟩
    · dsimp [a']; rw [hux, hα1]; field_simp [hcx.ne']
    · dsimp [b']; rw [hβ0]; simp
  have huy_iff : u = y → a' = 0 ∧ b' = 1 := by
    intro huy
    have hu' : (y : ℂ) = α • (x : ℂ) + β • (y : ℂ) := huy ▸ hu
    have hre := congrArg Complex.re hu'; have him := congrArg Complex.im hu'
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    have hα_d : α * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) = 0 := by
      have hid : α * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) =
          (α * (x : ℂ).re + β * (y : ℂ).re - (y : ℂ).re) * (y : ℂ).im -
            (α * (x : ℂ).im + β * (y : ℂ).im - (y : ℂ).im) * (y : ℂ).re := by ring
      rw [← hre, ← him] at hid; linarith
    have hβ_d : (β - 1) * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) = 0 := by
      have hid : (β - 1) * ((x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re) =
          (x : ℂ).re * (α * (x : ℂ).im + β * (y : ℂ).im - (y : ℂ).im) -
            (x : ℂ).im * (α * (x : ℂ).re + β * (y : ℂ).re - (y : ℂ).re) := by ring
      rw [← hre, ← him] at hid; linarith
    have hα0 : α = 0 := (mul_eq_zero.mp hα_d).resolve_right hd
    have hβ1 : β = 1 := by linarith [(mul_eq_zero.mp hβ_d).resolve_right hd]
    refine ⟨?_, ?_⟩
    · dsimp [a']; rw [hα0]; simp
    · dsimp [b']; rw [huy, hβ1]; field_simp [hcy.ne']
  have hle_of_nonpos : (a' ≤ 0 ∨ b' ≤ 0) → u ≠ x → u ≠ y → a' + b' < 1 := by
    intro hle hne_x hne_y
    rcases hle with ha' | hb'
    · rcases le_or_gt b' 0 with hb' | hb'
      · linarith
      · have ha'_neg : a' < 0 := lt_of_le_of_ne ha' fun ha0 ↦ by
          rw [ha0, zero_smul, zero_add] at hcomb
          have h1 : gauge C.K (C.radialFun u : ℂ) = b' := by
            rw [hcomb, gauge_smul_of_nonneg hb'.le, smul_eq_mul,
              C.gauge_eq_one_iff.mpr (C.radialFun y).2, mul_one]
          have hb1 : b' = 1 := h1.symm.trans (C.gauge_eq_one_iff.mpr (C.radialFun u).2)
          rw [hb1, one_smul] at hcomb
          exact hne_y (C.radialHomeo.injective (Subtype.ext hcomb))
        have hux_C : (C.radialFun u : ℂ) ≠ (C.radialFun x : ℂ) := fun h ↦
          hne_x (C.radialHomeo.injective (Subtype.ext h))
        have hmem_int : (1 / (1 - a')) • (C.radialFun u : ℂ) +
            ((-a') / (1 - a')) • (C.radialFun x : ℂ) ∈ interior C.K :=
          C.strict _ (C.frontier_subset (C.radialFun u).2) _
            (C.frontier_subset (C.radialFun x).2) hux_C _ _
            (div_pos one_pos (by linarith)) (div_pos (by linarith) (by linarith))
            (by rw [← add_div, show 1 + -a' = 1 - a' by ring, div_self (by linarith)])
        have hsmul : (b' / (1 - a')) • (C.radialFun y : ℂ) ∈ interior C.K := by
          convert hmem_int using 1
          have hy_comb : b' • (C.radialFun y : ℂ) =
              (C.radialFun u : ℂ) + (-a') • (C.radialFun x : ℂ) := by
            rw [hcomb, neg_smul]; abel
          rw [div_eq_inv_mul, mul_smul, hy_comb, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
        have hlt : gauge C.K ((b' / (1 - a')) • (C.radialFun y : ℂ)) < 1 :=
          C.gauge_lt_one_iff.mpr hsmul
        rw [gauge_smul_of_nonneg (div_nonneg hb'.le (by linarith)), smul_eq_mul,
          C.gauge_eq_one_iff.mpr (C.radialFun y).2, mul_one] at hlt
        linarith [(div_lt_one (by linarith)).mp hlt]
    · rcases le_or_gt a' 0 with ha' | ha'
      · linarith
      · have hb'_neg : b' < 0 := lt_of_le_of_ne hb' fun hb0 ↦ by
          rw [hb0, zero_smul, add_zero] at hcomb
          have h1 : gauge C.K (C.radialFun u : ℂ) = a' := by
            rw [hcomb, gauge_smul_of_nonneg ha'.le, smul_eq_mul,
              C.gauge_eq_one_iff.mpr (C.radialFun x).2, mul_one]
          have ha1 : a' = 1 := h1.symm.trans (C.gauge_eq_one_iff.mpr (C.radialFun u).2)
          rw [ha1, one_smul] at hcomb
          exact hne_x (C.radialHomeo.injective (Subtype.ext hcomb))
        have huy_C : (C.radialFun u : ℂ) ≠ (C.radialFun y : ℂ) := fun h ↦
          hne_y (C.radialHomeo.injective (Subtype.ext h))
        have hmem_int : (1 / (1 - b')) • (C.radialFun u : ℂ) +
            ((-b') / (1 - b')) • (C.radialFun y : ℂ) ∈ interior C.K :=
          C.strict _ (C.frontier_subset (C.radialFun u).2) _
            (C.frontier_subset (C.radialFun y).2) huy_C _ _
            (div_pos one_pos (by linarith)) (div_pos (by linarith) (by linarith))
            (by rw [← add_div, show 1 + -b' = 1 - b' by ring, div_self (by linarith)])
        have hsmul : (a' / (1 - b')) • (C.radialFun x : ℂ) ∈ interior C.K := by
          convert hmem_int using 1
          have hx_comb : a' • (C.radialFun x : ℂ) =
              (C.radialFun u : ℂ) + (-b') • (C.radialFun y : ℂ) := by
            rw [hcomb, neg_smul]; abel
          rw [div_eq_inv_mul, mul_smul, hx_comb, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
        have hlt : gauge C.K ((a' / (1 - b')) • (C.radialFun x : ℂ)) < 1 :=
          C.gauge_lt_one_iff.mpr hsmul
        rw [gauge_smul_of_nonneg (div_nonneg ha'.le (by linarith)), smul_eq_mul,
          C.gauge_eq_one_iff.mpr (C.radialFun x).2, mul_one] at hlt
        linarith [(div_lt_one (by linarith)).mp hlt]
  rw [hsum_eq]
  constructor
  · refine ⟨fun hpos ↦ ?_, fun ⟨hα, hβ⟩ ↦ by linarith [hgt_imp (ha'_pos.mpr hα) (hb'_pos.mpr hβ)]⟩
    by_contra hnot
    have hor : a' ≤ 0 ∨ b' ≤ 0 := by
      rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hα | hβ
      · exact Or.inl (not_lt.mp (ha'_pos.not.mpr (not_lt.mpr hα)))
      · exact Or.inr (not_lt.mp (hb'_pos.not.mpr (not_lt.mpr hβ)))
    by_cases hux : u = x
    · obtain ⟨h1, h2⟩ := hux_iff hux; linarith
    · by_cases huy : u = y
      · obtain ⟨h1, h2⟩ := huy_iff huy; linarith
      · linarith [hle_of_nonpos hor hux huy]
  · constructor
    · intro heq; by_contra hne; push Not at hne
      rcases lt_or_ge 0 a' with ha' | ha'
      · rcases lt_or_ge 0 b' with hb' | hb'
        · linarith [hgt_imp ha' hb']
        · linarith [hle_of_nonpos (Or.inr hb') hne.1 hne.2]
      · linarith [hle_of_nonpos (Or.inl ha') hne.1 hne.2]
    · rintro (rfl | rfl)
      · obtain ⟨h1, h2⟩ := hux_iff rfl; linarith
      · obtain ⟨h1, h2⟩ := huy_iff rfl; linarith

/-- Characterization of `ℓ.SOppSide` via any nonzero real-linear functional vanishing on `ℓ`. -/
private lemma sOppSide_iff_of_affine_zero {ℓ : PlanarLine} (L : ℂ → ℝ)
    (hL_lin : ∃ w : ℂ, w ≠ 0 ∧ ∃ c : ℝ, ∀ z : ℂ, L z = inner ℝ w z - c)
    (hL_mem : ∀ z : ℂ, z ∈ ℓ ↔ L z = 0) (z₁ z₂ : ℂ) :
    ℓ.SOppSide z₁ z₂ ↔ L z₁ * L z₂ < 0 := by
  obtain ⟨u, hu, c₀, hmem₀, hopp₀⟩ := ℓ.exists_unit_normal
  obtain ⟨w, hw, c₁, hL⟩ := hL_lin
  obtain ⟨p, v, hp, hv, hdir⟩ := ℓ.exists_mem_and_dir
  have hv_orth_u : inner ℝ u v = 0 := by
    have h1 := (hmem₀ (p + v)).mp ((hdir (p + v)).mpr ⟨1, by simp⟩)
    have h0 := (hmem₀ p).mp hp; rw [inner_add_right, h0] at h1; linarith
  have hv_orth_w : inner ℝ w v = 0 := by
    have h1 := (hL_mem (p + v)).mp ((hdir (p + v)).mpr ⟨1, by simp⟩)
    have h0 := (hL_mem p).mp hp; rw [hL, inner_add_right] at h1; rw [hL] at h0; linarith
  have h1 : u.re * v.re + u.im * v.im = 0 := by simpa [Complex.inner, mul_comm] using hv_orth_u
  have h2 : w.re * v.re + w.im * v.im = 0 := by simpa [Complex.inner, mul_comm] using hv_orth_w
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u; rw [hu, one_pow, Complex.normSq_apply] at hns
    nlinarith
  have hdet : u.re * v.im - u.im * v.re ≠ 0 := fun h0 ↦ by
    have hv2 : v.re ^ 2 + v.im ^ 2 = 0 := by
      have hid : (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) =
          (u.re * v.re + u.im * v.im) ^ 2 + (u.re * v.im - u.im * v.re) ^ 2 := by ring
      rw [hu2, one_mul, h1, h0] at hid; linarith
    exact hv (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
  let lam : ℝ := w.re * u.re + w.im * u.im
  have hw_eq : w = lam • u := by
    set dx : ℝ := w.re - lam * u.re
    set dy : ℝ := w.im - lam * u.im
    have hdu : dx * u.re + dy * u.im = 0 := by
      have hid : dx * u.re + dy * u.im =
          (w.re * u.re + w.im * u.im) * (1 - (u.re ^ 2 + u.im ^ 2)) := by dsimp [dx, dy, lam]; ring
      rw [hu2] at hid; linarith
    have hdv : dx * v.re + dy * v.im = 0 := by
      have hid : dx * v.re + dy * v.im =
          (w.re * v.re + w.im * v.im) - lam * (u.re * v.re + u.im * v.im) := by
        dsimp [dx, dy]; ring
      rw [h1, h2] at hid; linarith
    have hdx_det : dx * (u.re * v.im - u.im * v.re) = 0 := by
      have hid : dx * (u.re * v.im - u.im * v.re) =
          (dx * u.re + dy * u.im) * v.im - (dx * v.re + dy * v.im) * u.im := by ring
      rw [hdu, hdv] at hid; linarith
    have hdy_det : dy * (u.re * v.im - u.im * v.re) = 0 := by
      have hid : dy * (u.re * v.im - u.im * v.re) =
          (dx * v.re + dy * v.im) * u.re - (dx * u.re + dy * u.im) * v.re := by ring
      rw [hdu, hdv] at hid; linarith
    have hdx : dx = 0 := (mul_eq_zero.mp hdx_det).resolve_right hdet
    have hdy : dy = 0 := (mul_eq_zero.mp hdy_det).resolve_right hdet
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; linarith [show w.re - lam * u.re = 0 from hdx]
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]; linarith [show w.im - lam * u.im = 0 from hdy]
  have hlam_ne : lam ≠ 0 := fun h ↦ hw (by rw [hw_eq, h, zero_smul])
  have hc1 : c₁ = lam * c₀ := by
    have h0 := (hL_mem p).mp hp; rw [hL, hw_eq, real_inner_smul_left, (hmem₀ p).mp hp] at h0
    linarith
  have hLz : ∀ z : ℂ, L z = lam * (inner ℝ u z - c₀) := fun z ↦ by
    rw [hL, hw_eq, real_inner_smul_left, hc1]; ring
  rw [hopp₀, hLz z₁, hLz z₂,
    show lam * (inner ℝ u z₁ - c₀) * (lam * (inner ℝ u z₂ - c₀)) =
      lam ^ 2 * ((inner ℝ u z₁ - c₀) * (inner ℝ u z₂ - c₀)) by ring]
  have hsq : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam_ne
  exact ⟨fun h ↦ mul_neg_of_pos_of_neg hsq h,
    fun h ↦ (mul_neg_iff.mp h).elim (fun h ↦ h.2) (fun h ↦ by linarith)⟩

/-- Given a secant line `ℓ` through two distinct points `x, y ∈ 𝕋`, the corresponding secant
line `ℓ_σ` through `h(x), h(y) ∈ frontier B.K` satisfies identical incidence and strict
opposite-side relations on `𝕋` and `frontier B.K`. -/
private lemma secant_mem_and_sOppSide_iff (B : CenteredSCBody) {ℓ : PlanarLine} {x y : unitCircle}
    (hxy : x ≠ y) (hx : (x : ℂ) ∈ ℓ) (hy : (y : ℂ) ∈ ℓ) :
    let hne : (B.radialHomeo x : ℂ) ≠ (B.radialHomeo y : ℂ) :=
      fun h ↦ hxy (B.radialHomeo.injective (Subtype.ext h))
    let ℓσ : PlanarLine := PlanarLine.throughPair hne
    (∀ u : unitCircle, (u : ℂ) ∈ ℓ ↔ (B.radialHomeo u : ℂ) ∈ ℓσ) ∧
      (∀ u v : unitCircle, ℓ.SOppSide (u : ℂ) (v : ℂ) ↔
        ℓσ.SOppSide (B.radialHomeo u : ℂ) (B.radialHomeo v : ℂ)) := by
  intro hne ℓσ
  have hxσ : (B.radialHomeo x : ℂ) ∈ ℓσ := PlanarLine.left_mem_throughPair hne
  have hyσ : (B.radialHomeo y : ℂ) ∈ ℓσ := PlanarLine.right_mem_throughPair hne
  have hmem_iff : ∀ u : unitCircle, (u : ℂ) ∈ ℓ ↔ (B.radialHomeo u : ℂ) ∈ ℓσ := fun u ↦ by
    have h1 : (u : ℂ) ∈ ℓ ↔ u = x ∨ u = y := by
      refine ⟨fun hu ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
      rcases unitDisk.line_inter_frontier_le_two ℓ
          ⟨hu, by rw [unitDisk, frontier_closedBall 0 one_ne_zero]; exact u.2⟩
          ⟨hx, by rw [unitDisk, frontier_closedBall 0 one_ne_zero]; exact x.2⟩
          ⟨hy, by rw [unitDisk, frontier_closedBall 0 one_ne_zero]; exact y.2⟩ with h1 | h2 | h3
      · exact Or.inl (Subtype.ext h1)
      · exact absurd (Subtype.ext h2) hxy
      · exact Or.inr (Subtype.ext h3)
    have h2 : (B.radialHomeo u : ℂ) ∈ ℓσ ↔ u = x ∨ u = y := by
      refine ⟨fun hu ↦ ?_, by rintro (rfl | rfl); exacts [hxσ, hyσ]⟩
      rcases B.line_inter_frontier_le_two ℓσ ⟨hu, (B.radialHomeo u).2⟩
          ⟨hxσ, (B.radialHomeo x).2⟩ ⟨hyσ, (B.radialHomeo y).2⟩ with h1 | h2 | h3
      · exact Or.inl (B.radialHomeo.injective (Subtype.ext h1))
      · exact absurd h2 hne
      · exact Or.inr (B.radialHomeo.injective (Subtype.ext h3))
    rw [h1, h2]
  refine ⟨hmem_iff, fun u v ↦ ?_⟩
  by_cases hneg : (y : ℂ) = -(x : ℂ)
  · let w : ℂ := Complex.I * (x : ℂ)
    have hw_ne : w ≠ 0 := mul_ne_zero Complex.I_ne_zero (fun h ↦ by
      have h1 := mem_unitCircle.mp x.2; rw [h, norm_zero] at h1; norm_num at h1)
    have hw_orth_x : inner ℝ w (x : ℂ) = 0 := by simp [w, Complex.inner]; ring
    have hx1 : (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq (x : ℂ)
      rw [mem_unitCircle.mp x.2, one_pow, Complex.normSq_apply] at hns; nlinarith
    have hline_orth : ∀ z : ℂ, inner ℝ w z = 0 →
        z = ((x : ℂ).re * z.re + (x : ℂ).im * z.im) • (x : ℂ) := fun z h0 ↦ by
      have h0' : (x : ℂ).re * z.im - (x : ℂ).im * z.re = 0 := by
        simpa [w, Complex.inner, sub_eq_add_neg, mul_comm, mul_left_comm] using h0
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hid : ((x : ℂ).re * z.re + (x : ℂ).im * z.im) * (x : ℂ).re - z.re =
            z.re * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 - 1) +
              (x : ℂ).im * ((x : ℂ).re * z.im - (x : ℂ).im * z.re) := by ring
        rw [hx1, h0'] at hid; linarith
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        have hid : ((x : ℂ).re * z.re + (x : ℂ).im * z.im) * (x : ℂ).im - z.im =
            z.im * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 - 1) -
              (x : ℂ).re * ((x : ℂ).re * z.im - (x : ℂ).im * z.re) := by ring
        rw [hx1, h0'] at hid; linarith
    have hmem_L : ∀ z : ℂ, z ∈ ℓ ↔ inner ℝ w z - 0 = 0 := fun z ↦ by
      rw [planarLine_eq_throughPair (show (x : ℂ) ≠ (y : ℂ) from fun h ↦ hxy (Subtype.ext h))
        hx hy, mem_throughPair_iff, sub_zero]
      have hdir_eq : (y : ℂ) - (x : ℂ) = (-2 : ℝ) • (x : ℂ) := by
        rw [hneg, neg_smul, two_smul]; abel
      constructor
      · rintro ⟨t, rfl⟩
        rw [hdir_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hw_orth_x]; ring
      · intro h0
        refine ⟨(1 - ((x : ℂ).re * z.re + (x : ℂ).im * z.im)) / 2, ?_⟩
        rw [hdir_eq, smul_smul]
        have hc : 1 + (1 - ((x : ℂ).re * z.re + (x : ℂ).im * z.im)) / 2 * (-2 : ℝ) =
            (x : ℂ).re * z.re + (x : ℂ).im * z.im := by ring
        calc z = ((x : ℂ).re * z.re + (x : ℂ).im * z.im) • (x : ℂ) := hline_orth z h0
          _ = (1 + (1 - ((x : ℂ).re * z.re + (x : ℂ).im * z.im)) / 2 * (-2 : ℝ)) • (x : ℂ) := by
              rw [hc]
          _ = (x : ℂ) +
              ((1 - ((x : ℂ).re * z.re + (x : ℂ).im * z.im)) / 2 * (-2 : ℝ)) • (x : ℂ) := by
              rw [add_smul, one_smul]
    have hmem_Lσ : ∀ z : ℂ, z ∈ ℓσ ↔ inner ℝ w z - 0 = 0 := fun z ↦ by
      rw [show ℓσ = PlanarLine.throughPair hne from rfl, mem_throughPair_iff, sub_zero]
      have hdir_eq : (B.radialHomeo y : ℂ) - (B.radialHomeo x : ℂ) =
          (-(B.rad y + B.rad x)) • (x : ℂ) := by
        rw [B.radialHomeo_apply, B.radialHomeo_apply, hneg, smul_neg, neg_smul, add_smul]; abel
      constructor
      · rintro ⟨t, rfl⟩
        rw [hdir_eq, B.radialHomeo_apply, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, hw_orth_x]; ring
      · intro h0
        have hsum_pos : 0 < B.rad y + B.rad x := add_pos (B.rad_pos y) (B.rad_pos x)
        refine ⟨(B.rad x - ((x : ℂ).re * z.re + (x : ℂ).im * z.im)) / (B.rad y + B.rad x), ?_⟩
        rw [hdir_eq, B.radialHomeo_apply, smul_smul, ← add_smul]
        have hcoeff : B.rad x + (B.rad x - ((x : ℂ).re * z.re + (x : ℂ).im * z.im)) /
            (B.rad y + B.rad x) * -(B.rad y + B.rad x) =
            (x : ℂ).re * z.re + (x : ℂ).im * z.im := by
          field_simp [hsum_pos.ne']; ring
        rw [hcoeff]; exact hline_orth z h0
    rw [sOppSide_iff_of_affine_zero (fun z ↦ inner ℝ w z - 0) ⟨w, hw_ne, 0, fun _ ↦ rfl⟩ hmem_L,
      sOppSide_iff_of_affine_zero (fun z ↦ inner ℝ w z - 0) ⟨w, hw_ne, 0, fun _ ↦ rfl⟩ hmem_Lσ,
      B.radialHomeo_apply u, B.radialHomeo_apply v, real_inner_smul_right, real_inner_smul_right]
    simp only [sub_zero]
    rw [show (B.rad u * inner ℝ w (u : ℂ)) * (B.rad v * inner ℝ w (v : ℂ)) =
      (B.rad u * B.rad v) * (inner ℝ w (u : ℂ) * inner ℝ w (v : ℂ)) by ring]
    have hrad_pos : 0 < B.rad u * B.rad v := mul_pos (B.rad_pos u) (B.rad_pos v)
    exact ⟨fun h ↦ mul_neg_of_pos_of_neg hrad_pos h,
      fun h ↦ (mul_neg_iff.mp h).elim (fun h ↦ h.2) (fun h ↦ by linarith)⟩
  · set d : ℝ := (x : ℂ).re * (y : ℂ).im - (x : ℂ).im * (y : ℂ).re
    have hd : d ≠ 0 := det_ne_zero_of_unitCircle_ne_neg hxy hneg
    let αFn : ℂ → ℝ := fun z ↦ (z.re * (y : ℂ).im - z.im * (y : ℂ).re) / d
    let βFn : ℂ → ℝ := fun z ↦ ((x : ℂ).re * z.im - (x : ℂ).im * z.re) / d
    have hdecomp : ∀ z : ℂ, z = αFn z • (x : ℂ) + βFn z • (y : ℂ) := fun z ↦ by
      apply Complex.ext <;> simp only [αFn, βFn, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im] <;> field_simp [hd] <;> dsimp [d] <;> ring
    have hα_smul : ∀ (r : ℝ) (z : ℂ), αFn (r • z) = r * αFn z := fun r z ↦ by
      simp only [αFn, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hβ_smul : ∀ (r : ℝ) (z : ℂ), βFn (r • z) = r * βFn z := fun r z ↦ by
      simp only [βFn, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    let L₁ : ℂ → ℝ := fun z ↦ αFn z + βFn z - 1
    let Lσ : ℂ → ℝ := fun z ↦ αFn z / B.rad x + βFn z / B.rad y - 1
    let w₁ : ℂ := ⟨((y : ℂ).im - (x : ℂ).im) / d, ((x : ℂ).re - (y : ℂ).re) / d⟩
    let wσ : ℂ := ⟨((y : ℂ).im / B.rad x - (x : ℂ).im / B.rad y) / d,
      ((x : ℂ).re / B.rad y - (y : ℂ).re / B.rad x) / d⟩
    have hL₁_eq : ∀ z : ℂ, L₁ z = inner ℝ w₁ z - 1 := fun z ↦ by
      simp only [L₁, αFn, βFn, w₁, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      field_simp [hd]; ring
    have hLσ_eq : ∀ z : ℂ, Lσ z = inner ℝ wσ z - 1 := fun z ↦ by
      simp only [Lσ, αFn, βFn, wσ, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      field_simp [hd, (B.rad_pos x).ne', (B.rad_pos y).ne']; ring
    have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
      have hre : ((y : ℂ).im - (x : ℂ).im) / d = 0 := by simpa [w₁] using congrArg Complex.re h
      have him : ((x : ℂ).re - (y : ℂ).re) / d = 0 := by simpa [w₁] using congrArg Complex.im h
      have h1 : (y : ℂ).im = (x : ℂ).im :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp hre).resolve_right hd)
      have h2 : (x : ℂ).re = (y : ℂ).re :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp him).resolve_right hd)
      exact hxy (Subtype.ext (Complex.ext h2 h1.symm))
    have hwσ_ne : wσ ≠ 0 := fun h ↦ by
      have hre : ((y : ℂ).im / B.rad x - (x : ℂ).im / B.rad y) / d = 0 := by
        simpa [wσ] using congrArg Complex.re h
      have him : ((x : ℂ).re / B.rad y - (y : ℂ).re / B.rad x) / d = 0 := by
        simpa [wσ] using congrArg Complex.im h
      have h1 : (y : ℂ).im / B.rad x = (x : ℂ).im / B.rad y :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp hre).resolve_right hd)
      have h2 : (x : ℂ).re / B.rad y = (y : ℂ).re / B.rad x :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp him).resolve_right hd)
      have hrx := (B.rad_pos x).ne'; have hry := (B.rad_pos y).ne'
      exact hne (by
        rw [B.radialHomeo_apply, B.radialHomeo_apply]
        apply Complex.ext <;> simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        · linarith [(div_eq_div_iff hry hrx).mp h2]
        · linarith [(div_eq_div_iff hrx hry).mp h1])
    have hL₁_mem : ∀ z : ℂ, z ∈ ℓ ↔ L₁ z = 0 := fun z ↦ by
      rw [planarLine_eq_throughPair (show (x : ℂ) ≠ (y : ℂ) from fun h ↦ hxy (Subtype.ext h))
        hx hy, mem_throughPair_iff]
      constructor
      · rintro ⟨t, rfl⟩
        rw [show (x : ℂ) + t • ((y : ℂ) - (x : ℂ)) = (1 - t) • (x : ℂ) + t • (y : ℂ) by
          rw [smul_sub, sub_smul, one_smul]; abel]
        simp only [L₁, αFn, βFn, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hd]; dsimp [d]; ring
      · intro h0; refine ⟨βFn z, ?_⟩
        have hα1 : αFn z = 1 - βFn z := by dsimp [L₁] at h0; linarith
        conv_lhs => rw [hdecomp z, hα1]
        rw [sub_smul, one_smul, smul_sub]; abel
    have hLσ_mem : ∀ z : ℂ, z ∈ ℓσ ↔ Lσ z = 0 := fun z ↦ by
      rw [show ℓσ = PlanarLine.throughPair hne from rfl, mem_throughPair_iff]
      have hrx := (B.rad_pos x).ne'; have hry := (B.rad_pos y).ne'
      constructor
      · rintro ⟨t, rfl⟩
        rw [B.radialHomeo_apply, B.radialHomeo_apply,
          show B.rad x • (x : ℂ) + t • (B.rad y • (y : ℂ) - B.rad x • (x : ℂ)) =
            ((1 - t) * B.rad x) • (x : ℂ) + (t * B.rad y) • (y : ℂ) by
          rw [smul_sub, sub_mul, one_mul, sub_smul, mul_smul, mul_smul]; abel]
        simp only [Lσ, αFn, βFn, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hd, hrx, hry]; dsimp [d]; ring
      · intro h0; refine ⟨βFn z / B.rad y, ?_⟩
        have hα1 : αFn z / B.rad x = 1 - βFn z / B.rad y := by dsimp [Lσ] at h0; linarith
        have hαeq : αFn z = (1 - βFn z / B.rad y) * B.rad x := (div_eq_iff hrx).mp hα1
        have hβeq : βFn z = (βFn z / B.rad y) * B.rad y := (div_mul_cancel₀ _ hry).symm
        calc z = αFn z • (x : ℂ) + βFn z • (y : ℂ) := hdecomp z
          _ = ((1 - βFn z / B.rad y) * B.rad x) • (x : ℂ) +
              ((βFn z / B.rad y) * B.rad y) • (y : ℂ) := by rw [← hαeq, ← hβeq]
          _ = (B.radialHomeo x : ℂ) +
              (βFn z / B.rad y) • ((B.radialHomeo y : ℂ) - (B.radialHomeo x : ℂ)) := by
            rw [B.radialHomeo_apply, B.radialHomeo_apply, sub_mul, one_mul, sub_smul, smul_sub,
              mul_smul, mul_smul]; abel
    rw [sOppSide_iff_of_affine_zero L₁ ⟨w₁, hw₁_ne, 1, hL₁_eq⟩ hL₁_mem,
      sOppSide_iff_of_affine_zero Lσ ⟨wσ, hwσ_ne, 1, hLσ_eq⟩ hLσ_mem]
    have hLu : Lσ (B.radialHomeo u : ℂ) = B.rad u * (αFn u / B.rad x + βFn u / B.rad y) - 1 := by
      dsimp [Lσ]; rw [B.radialHomeo_apply, hα_smul, hβ_smul]; ring
    have hLv : Lσ (B.radialHomeo v : ℂ) = B.rad v * (αFn v / B.rad x + βFn v / B.rad y) - 1 := by
      dsimp [Lσ]; rw [B.radialHomeo_apply, hα_smul, hβ_smul]; ring
    rw [hLu, hLv]
    have hsign_eq : ∀ q : unitCircle,
        (0 < L₁ q ↔ 0 < B.rad q * (αFn q / B.rad x + βFn q / B.rad y) - 1) ∧
        (L₁ q < 0 ↔ B.rad q * (αFn q / B.rad x + βFn q / B.rad y) - 1 < 0) := fun q ↦ by
      have hs1 := unitDisk.secant_sign_of_body hxy hneg q (hdecomp (q : ℂ))
      simp only [rad_unitDisk, one_mul, div_one] at hs1
      have hsB := B.secant_sign_of_body hxy hneg q (hdecomp (q : ℂ))
      have hpos : 0 < L₁ q ↔ 0 < B.rad q * (αFn q / B.rad x + βFn q / B.rad y) - 1 :=
        hs1.1.trans hsB.1.symm
      have hzero : L₁ q = 0 ↔ B.rad q * (αFn q / B.rad x + βFn q / B.rad y) - 1 = 0 :=
        hs1.2.trans hsB.2.symm
      refine ⟨hpos, ⟨fun h ↦ by_contra fun hge ↦ ?_, fun h ↦ by_contra fun hge ↦ ?_⟩⟩
      · rcases eq_or_lt_of_le (not_lt.mp hge) with he | hp
        · linarith [hzero.mpr he.symm]
        · linarith [hpos.mpr hp]
      · rcases eq_or_lt_of_le (not_lt.mp hge) with he | hp
        · linarith [hzero.mp he.symm]
        · linarith [hpos.mp hp]
    rw [mul_neg_iff, mul_neg_iff, (hsign_eq u).1, (hsign_eq u).2, (hsign_eq v).1, (hsign_eq v).2]

/-- If a line `ℓ` separates two points of `frontier B.K`, then `ℓ` intersects `frontier B.K` in
at least two distinct points. -/
private lemma exists_two_inter_frontier_of_sOppSide (B : CenteredSCBody) {ℓ : PlanarLine}
    {u v : unitCircle} (hopp : ℓ.SOppSide (B.radialHomeo u : ℂ) (B.radialHomeo v : ℂ)) :
    ∃ x₁ x₂ : unitCircle, x₁ ≠ x₂ ∧ (B.radialHomeo x₁ : ℂ) ∈ ℓ ∧ (B.radialHomeo x₂ : ℂ) ∈ ℓ := by
  obtain ⟨n, _, c, hmem, hsign⟩ := ℓ.exists_unit_normal
  have hprod := (hsign _ _).mp hopp
  let g : ℝ → ℝ := fun θ ↦ inner ℝ n (B.radialHomeo (circleExp θ) : ℂ) - c
  have hg_cont : Continuous g :=
    (continuous_const.inner (continuous_subtype_val.comp
      (B.radialHomeo.continuous.comp (Continuous.subtype_mk
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) _))))
      |>.sub continuous_const
  have hex_angle : ∀ z : unitCircle, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), circleExp θ = z := by
    intro z
    obtain ⟨θ₀, hθ₀⟩ := (Complex.norm_eq_one_iff z.1).mp (mem_unitCircle.mp z.2)
    let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
    have hk_le := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ₀ / (2 * Real.pi)))
    have hk_lt := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))
    refine ⟨θ₀ - k * (2 * Real.pi), ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
    rw [coe_circleExp, ← hθ₀, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by push_cast; ring⟩
  obtain ⟨α, hα, hu_eq⟩ := hex_angle u
  obtain ⟨β₀, hβ₀, hv_eq⟩ := hex_angle v
  let β : ℝ := if α ≤ β₀ then β₀ else β₀ + 2 * Real.pi
  have hv_β : circleExp β = v := by
    dsimp [β]; split_ifs
    · exact hv_eq
    · rw [← hv_eq]; exact Subtype.ext (by simp [coe_circleExp, add_mul, Complex.exp_add])
  have hα_le_β : α ≤ β := by dsimp [β]; split_ifs <;> linarith [hα.2, hβ₀.1]
  have hβ_lt : β < α + 2 * Real.pi := by dsimp [β]; split_ifs <;> linarith [hα.1, hβ₀.2]
  have hα_lt_β : α < β := lt_of_le_of_ne hα_le_β fun h ↦ by
    have huv : u = v := by rw [← hu_eq, ← hv_β, h]
    rw [huv] at hprod; nlinarith [mul_self_nonneg (inner ℝ n (B.radialHomeo v : ℂ) - c)]
  have hg_α : g α = inner ℝ n (B.radialHomeo u : ℂ) - c := by simp only [g, hu_eq]
  have hg_β : g β = inner ℝ n (B.radialHomeo v : ℂ) - c := by simp only [g, hv_β]
  have hg_α2 : g (α + 2 * Real.pi) = g α := by
    have hce : circleExp (α + 2 * Real.pi) = circleExp α :=
      Subtype.ext (by simp [coe_circleExp, add_mul, Complex.exp_add])
    simp only [g, hce]
  have hroot : ∀ {a b : ℝ}, a < b → g a * g b < 0 → ∃ t ∈ Set.Ioo a b, g t = 0 := by
    intro a b hab hneg
    rcases mul_neg_iff.mp hneg with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
    · obtain ⟨t, ht, hgt⟩ :=
        intermediate_value_Icc' hab.le hg_cont.continuousOn ⟨hb_neg.le, ha_pos.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h ↦ by rw [h, hgt] at ha_pos; exact lt_irrefl 0 ha_pos,
        lt_of_le_of_ne ht.2 fun h ↦ by rw [← h, hgt] at hb_neg; exact lt_irrefl 0 hb_neg⟩, hgt⟩
    · obtain ⟨t, ht, hgt⟩ :=
        intermediate_value_Icc hab.le hg_cont.continuousOn ⟨ha_neg.le, hb_pos.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h ↦ by rw [h, hgt] at ha_neg; exact lt_irrefl 0 ha_neg,
        lt_of_le_of_ne ht.2 fun h ↦ by rw [← h, hgt] at hb_pos; exact lt_irrefl 0 hb_pos⟩, hgt⟩
  obtain ⟨t₁, ht₁, hgt₁⟩ := hroot hα_lt_β (by rwa [hg_α, hg_β])
  obtain ⟨t₂, ht₂, hgt₂⟩ := hroot hβ_lt (by rw [hg_α2, hg_α, hg_β, mul_comm]; exact hprod)
  refine ⟨circleExp t₁, circleExp t₂, fun h ↦ ?_,
    (hmem _).mpr (sub_eq_zero.mp hgt₁), (hmem _).mpr (sub_eq_zero.mp hgt₂)⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val h)
  have hk_im : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk; simp [mul_assoc] at this; linarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos, ht₁.1, ht₂.2]
  have hk_lt : (k : ℝ) < 0 := by nlinarith [Real.two_pi_pos, ht₁.2, ht₂.1]
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  have hk2 : k < (0 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- Every boundary point of `B.K` admits a supporting line meeting `frontier B.K` uniquely at
that point. -/
private lemma exists_supporting_line_unique (B : CenteredSCBody) (u : unitCircle) :
    ∃ ℓ : PlanarLine, ∀ z : unitCircle, (B.radialHomeo z : ℂ) ∈ ℓ ↔ z = u := by
  let w : ℂ := (B.radialHomeo u : ℂ)
  have hw_not_int : w ∉ interior B.K := (B.radialHomeo u).2.2
  obtain ⟨f, hfs⟩ :=
    geometric_hahn_banach_open_point B.convex.interior isOpen_interior hw_not_int
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h0' := hfs 0 B.zero_mem_interior
    rw [h0, zero_apply, zero_apply] at h0'
    exact lt_irrefl 0 h0'
  let n : ℂ := ⟨f 1, f Complex.I⟩
  have hf_inner : ∀ z : ℂ, f z = inner ℝ n z := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [n, Complex.inner]
  have hn_ne : n ≠ 0 := fun hn0 ↦ hf_ne (ContinuousLinearMap.ext fun z ↦ by
    rw [hf_inner z, hn0, inner_zero_left, zero_apply])
  have hv_ne : Complex.I * n ≠ 0 := mul_ne_zero Complex.I_ne_zero hn_ne
  refine ⟨PlanarLine.mkOfPointDir w hv_ne, fun z ↦ ?_⟩
  have hmem_iff : ∀ q : ℂ, q ∈ PlanarLine.mkOfPointDir w hv_ne ↔ f q = f w := fun q ↦ by
    rw [PlanarLine.mem_mkOfPointDir, hf_inner q, hf_inner w]
    constructor
    · rintro ⟨t, rfl⟩
      rw [inner_add_right, real_inner_smul_right,
        show inner ℝ n (Complex.I * n) = 0 by simp [Complex.inner]; ring, mul_zero, add_zero]
    · intro heq
      have hsub : inner ℝ n (q - w) = 0 := by rw [inner_sub_right, heq, sub_self]
      have hn2 : 0 < n.re ^ 2 + n.im ^ 2 := by
        have hns := Complex.normSq_eq_norm_sq n; rw [Complex.normSq_apply] at hns
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn_ne)]
      have hsub' : n.re * (q.re - w.re) + n.im * (q.im - w.im) = 0 := by
        simpa [Complex.inner, Complex.sub_re, Complex.sub_im, mul_comm] using hsub
      set t : ℝ := (n.re * (q.im - w.im) - n.im * (q.re - w.re)) / (n.re ^ 2 + n.im ^ 2)
      refine ⟨t, Complex.ext ?_ ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, t]
        field_simp [hn2.ne']
        have hid : q.re * (n.re ^ 2 + n.im ^ 2) - (w.re * (n.re ^ 2 + n.im ^ 2) +
            ((n.re * (q.im - w.im) - n.im * (q.re - w.re)) * (0 * n.re - 1 * n.im) -
              (n.re ^ 2 + n.im ^ 2) * 0 * (0 * n.im + 1 * n.re))) =
            n.re * (n.re * (q.re - w.re) + n.im * (q.im - w.im)) := by ring
        rw [hsub', mul_zero] at hid; linarith
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, t]
        field_simp [hn2.ne']
        have hid : q.im * (n.re ^ 2 + n.im ^ 2) - (w.im * (n.re ^ 2 + n.im ^ 2) +
            ((n.re * (q.im - w.im) - n.im * (q.re - w.re)) * (0 * n.im + 1 * n.re) +
              (n.re ^ 2 + n.im ^ 2) * 0 * (0 * n.re - 1 * n.im))) =
            n.im * (n.re * (q.re - w.re) + n.im * (q.im - w.im)) := by ring
        rw [hsub', mul_zero] at hid; linarith
  rw [hmem_iff]
  refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hne_c : (B.radialHomeo z : ℂ) ≠ w := fun h ↦
    hne (B.radialHomeo.injective (Subtype.ext h))
  have hmid_int : ((1 / 2 : ℝ) • (B.radialHomeo z : ℂ) + (1 / 2 : ℝ) • w) ∈ interior B.K :=
    B.strict _ (B.frontier_subset (B.radialHomeo z).2) _ (B.frontier_subset (B.radialHomeo u).2)
      hne_c (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hlt := hfs _ hmid_int
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz] at hlt
  linarith

private lemma vfLine_le_of_mem_and_imp {σ₁ σ₂ : Set ℂ} {π : σ₁ → σ₂} {S : List σ₁}
    (hS : 2 ≤ S.length) {ℓ₁ ℓ₂ : PlanarLine}
    (hmem : ∀ z : σ₁, (z : ℂ) ∈ ℓ₁ ↔ (π z : ℂ) ∈ ℓ₂)
    (hopp : ∀ z w : σ₁, ℓ₁.SOppSide (z : ℂ) (w : ℂ) → ℓ₂.SOppSide (π z : ℂ) (π w : ℂ)) :
    vfLine (S.map Subtype.val) ℓ₁ ≤ vfLine ((S.map π).map Subtype.val) ℓ₂ := by
  classical
  set L := S.map Subtype.val; set L₂ := (S.map π).map Subtype.val
  rw [vfLine_eq_card_filter (by simp [L]; omega) ℓ₁,
    vfLine_eq_card_filter (by simp [L₂]; omega) ℓ₂]
  refine Finset.card_le_card_of_injOn
    (fun j ↦ ⟨j.val, by have := j.isLt; simp [L, L₂] at *; omega⟩)
    ?_ (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
  intro j hj; rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
  refine ⟨Finset.mem_univ _, (isCrossingSegment_iff L₂ ℓ₂ j.val).mpr ?_⟩
  obtain ⟨hj_lt, h1 | ⟨hj0, h2⟩ | ⟨h3, h4⟩⟩ := (isCrossingSegment_iff L ℓ₁ j.val).mp hj.2
  · simp only [L, L₂, List.length_map, List.getElem_map] at hj_lt h1 ⊢
    exact ⟨hj_lt, Or.inl (hopp _ _ h1)⟩
  · simp only [L, L₂, List.length_map, List.getElem_map] at hj_lt h2 ⊢
    exact ⟨hj_lt, Or.inr (Or.inl ⟨hj0, (hmem _).mp h2⟩)⟩
  · simp only [L, L₂, List.length_map, List.getElem_map] at hj_lt h3 h4 ⊢
    exact ⟨hj_lt, Or.inr (Or.inr ⟨(hmem _).not.mp h3, (hmem _).mp h4⟩)⟩

/-- Variation-factor invariance under the radial homeomorphism `B.radialHomeo`. -/
private lemma vf_map_radialHomeo (B : CenteredSCBody) (S : List unitCircle) :
    vf ((S.map B.radialHomeo).map Subtype.val) = vf (S.map Subtype.val) := by
  classical
  rcases S with _ | ⟨z₀, _ | ⟨z₁, rest⟩⟩
  · simp
  · simp
  · set S' : List unitCircle := z₀ :: z₁ :: rest
    have hS'_len : 2 ≤ S'.length := by simp [S']
    have hinv : (S'.map B.radialHomeo).map B.radialHomeo.symm = S' := by
      rw [List.map_map, show (⇑B.radialHomeo.symm ∘ ⇑B.radialHomeo) = id from
        funext B.radialHomeo.symm_apply_apply, List.map_id]
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨ℓ, rfl⟩
      by_cases hex1 : ∃ x₁ : unitCircle, (B.radialHomeo x₁ : ℂ) ∈ ℓ
      · obtain ⟨x₁, hx₁⟩ := hex1
        by_cases hex2 : ∃ x₂ : unitCircle, x₂ ≠ x₁ ∧ (B.radialHomeo x₂ : ℂ) ∈ ℓ
        · obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex2
          have hne_c : (x₁ : ℂ) ≠ (x₂ : ℂ) := fun h ↦ hx₂_ne.symm (Subtype.ext h)
          let ℓ₁ : PlanarLine := PlanarLine.throughPair hne_c
          have hsec := B.secant_mem_and_sOppSide_iff hx₂_ne.symm
            (PlanarLine.left_mem_throughPair hne_c) (PlanarLine.right_mem_throughPair hne_c)
          have hℓ_eq : ℓ = PlanarLine.throughPair (show (B.radialHomeo x₁ : ℂ) ≠
              (B.radialHomeo x₂ : ℂ) from
                fun h ↦ hx₂_ne.symm (B.radialHomeo.injective (Subtype.ext h))) :=
            planarLine_eq_throughPair _ hx₁ hx₂
          have hmem : ∀ w : frontier B.K, (w : ℂ) ∈ ℓ ↔ (B.radialHomeo.symm w : ℂ) ∈ ℓ₁ :=
            fun w ↦ by
              have h := hsec.1 (B.radialHomeo.symm w)
              rw [B.radialHomeo.apply_symm_apply] at h; rw [hℓ_eq]; exact h.symm
          have hopp : ∀ w₁ w₂ : frontier B.K, ℓ.SOppSide (w₁ : ℂ) (w₂ : ℂ) →
              ℓ₁.SOppSide (B.radialHomeo.symm w₁ : ℂ) (B.radialHomeo.symm w₂ : ℂ) :=
            fun w₁ w₂ h ↦ by
              have h' := hsec.2 (B.radialHomeo.symm w₁) (B.radialHomeo.symm w₂)
              rw [B.radialHomeo.apply_symm_apply, B.radialHomeo.apply_symm_apply] at h'
              rw [hℓ_eq] at h; exact h'.mpr h
          have hle := vfLine_le_of_mem_and_imp (S := S'.map B.radialHomeo)
            (by simp [S']) hmem hopp
          rw [hinv] at hle; exact hle.trans (vfLine_le_vf _ ℓ₁)
        · push Not at hex2
          obtain ⟨ℓ₁, hℓ₁⟩ := unitDisk.exists_supporting_line_unique x₁
          have hmem : ∀ w : frontier B.K, (w : ℂ) ∈ ℓ ↔ (B.radialHomeo.symm w : ℂ) ∈ ℓ₁ :=
            fun w ↦ by
              have h1 : (w : ℂ) ∈ ℓ ↔ B.radialHomeo.symm w = x₁ :=
                ⟨fun hw ↦ by_contra fun hne ↦ hex2 _ hne (by simpa using hw),
                 fun h ↦ by simpa [← h] using hx₁⟩
              have h2 := hℓ₁ (B.radialHomeo.symm w)
              rw [radialHomeo_unitDisk_apply] at h2; rw [h1, h2]
          have hopp : ∀ w₁ w₂ : frontier B.K, ℓ.SOppSide (w₁ : ℂ) (w₂ : ℂ) →
              ℓ₁.SOppSide (B.radialHomeo.symm w₁ : ℂ) (B.radialHomeo.symm w₂ : ℂ) :=
            fun w₁ w₂ h ↦ False.elim <| by
              have h' : ℓ.SOppSide (B.radialHomeo (B.radialHomeo.symm w₁) : ℂ)
                  (B.radialHomeo (B.radialHomeo.symm w₂) : ℂ) := by simpa using h
              obtain ⟨u₁, u₂, hu_ne, hu₁, hu₂⟩ := B.exists_two_inter_frontier_of_sOppSide h'
              by_cases hu : u₁ = x₁
              · exact hex2 u₂ (hu ▸ hu_ne.symm) hu₂
              · exact hex2 u₁ hu hu₁
          have hle := vfLine_le_of_mem_and_imp (S := S'.map B.radialHomeo)
            (by simp [S']) hmem hopp
          rw [hinv] at hle; exact hle.trans (vfLine_le_vf _ ℓ₁)
      · push Not at hex1
        have hzero : vfLine ((S'.map B.radialHomeo).map Subtype.val) ℓ = 0 := by
          rw [vfLine_eq_card_filter (by simp [S']) ℓ, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro j _ hj
          obtain ⟨_, hopp | ⟨_, hm0⟩ | ⟨_, hm1⟩⟩ := (isCrossingSegment_iff _ ℓ j.val).mp hj
          · simp only [List.getElem_map] at hopp
            obtain ⟨u₁, _, _, hu₁, _⟩ := B.exists_two_inter_frontier_of_sOppSide hopp
            exact hex1 u₁ hu₁
          · simp only [List.getElem_map] at hm0; exact hex1 _ hm0
          · simp only [List.getElem_map] at hm1; exact hex1 _ hm1
        rw [hzero]; exact Nat.zero_le _
    · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨ℓ, rfl⟩
      by_cases hex1 : ∃ x₁ : unitCircle, (x₁ : ℂ) ∈ ℓ
      · obtain ⟨x₁, hx₁⟩ := hex1
        by_cases hex2 : ∃ x₂ : unitCircle, x₂ ≠ x₁ ∧ (x₂ : ℂ) ∈ ℓ
        · obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex2
          have hne_σ : (B.radialHomeo x₁ : ℂ) ≠ (B.radialHomeo x₂ : ℂ) :=
            fun h ↦ hx₂_ne.symm (B.radialHomeo.injective (Subtype.ext h))
          let ℓσ : PlanarLine := PlanarLine.throughPair hne_σ
          have hsec := B.secant_mem_and_sOppSide_iff hx₂_ne.symm hx₁ hx₂
          exact (vfLine_le_of_mem_and_imp hS'_len hsec.1 (fun u v h ↦ (hsec.2 u v).mp h)).trans
            (vfLine_le_vf _ ℓσ)
        · push Not at hex2
          obtain ⟨ℓσ, hℓσ⟩ := B.exists_supporting_line_unique x₁
          have hmem : ∀ z : unitCircle, (z : ℂ) ∈ ℓ ↔ (B.radialHomeo z : ℂ) ∈ ℓσ := fun z ↦ by
            rw [hℓσ z]
            exact ⟨fun hz ↦ by_contra fun hne ↦ hex2 z hne hz, fun h ↦ h ▸ hx₁⟩
          have hopp : ∀ z w : unitCircle, ℓ.SOppSide (z : ℂ) (w : ℂ) →
              ℓσ.SOppSide (B.radialHomeo z : ℂ) (B.radialHomeo w : ℂ) :=
            fun z w h ↦ False.elim <| by
              have h' : ℓ.SOppSide (unitDisk.radialHomeo z : ℂ) (unitDisk.radialHomeo w : ℂ) := by
                rwa [radialHomeo_unitDisk_apply, radialHomeo_unitDisk_apply]
              obtain ⟨u₁, u₂, hu_ne, hu₁, hu₂⟩ :=
                unitDisk.exists_two_inter_frontier_of_sOppSide h'
              rw [radialHomeo_unitDisk_apply] at hu₁ hu₂
              by_cases hu : u₁ = x₁
              · exact hex2 u₂ (hu ▸ hu_ne.symm) hu₂
              · exact hex2 u₁ hu hu₁
          exact (vfLine_le_of_mem_and_imp hS'_len hmem hopp).trans (vfLine_le_vf _ ℓσ)
      · push Not at hex1
        have hzero : vfLine (S'.map Subtype.val) ℓ = 0 := by
          rw [vfLine_eq_card_filter (by simp [S']) ℓ, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro j _ hj
          obtain ⟨hj_lt, hopp | ⟨_, hm0⟩ | ⟨_, hm1⟩⟩ := (isCrossingSegment_iff _ ℓ j.val).mp hj
          · simp only [List.length_map, List.getElem_map] at hj_lt hopp
            have h' : ℓ.SOppSide (unitDisk.radialHomeo (S'[j.val]'(by omega)) : ℂ)
                (unitDisk.radialHomeo (S'[j.val + 1]'hj_lt) : ℂ) := by
              rwa [radialHomeo_unitDisk_apply, radialHomeo_unitDisk_apply]
            obtain ⟨u₁, _, _, hu₁, _⟩ := unitDisk.exists_two_inter_frontier_of_sOppSide h'
            rw [radialHomeo_unitDisk_apply] at hu₁; exact hex1 u₁ hu₁
          · simp only [List.getElem_map] at hm0; exact hex1 _ hm0
          · simp only [List.getElem_map] at hm1; exact hex1 _ hm1
        rw [hzero]; exact Nat.zero_le _

end CenteredSCBody

/-! ### General strictly convex closed curve homeomorphism and Theorem `conv-curve` -/

private structure CenteredSCData (σ : Set ℂ) where
  center : ℂ
  body : CenteredSCBody
  frontier_eq : (fun z ↦ z + center) '' frontier body.K = σ

private def centeredOfCurve {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) :
    CenteredSCData σ := by
  let K := Classical.choose hσ
  have hK := Classical.choose_spec hσ
  let c := Classical.choose hK.2.2.1
  have hc : c ∈ interior K := Classical.choose_spec hK.2.2.1
  let K₀ : Set ℂ := (fun z ↦ z - c) '' K
  have hK₀_int : interior K₀ = (fun z ↦ z - c) '' interior K :=
    (Homeomorph.subRight c).image_interior K |>.symm
  have hK₀_fr : frontier K₀ = (fun z ↦ z - c) '' frontier K :=
    (Homeomorph.subRight c).image_frontier K |>.symm
  refine ⟨c,
    { K := K₀
      isCompact := hK.1.image (continuous_id.sub continuous_const)
      convex := by
        simpa [K₀, Set.image_image, sub_eq_add_neg, add_comm] using hK.2.1.translate (-c)
      zero_mem_interior := by rw [hK₀_int]; exact ⟨c, hc, sub_self c⟩
      strict := fun x hx y hy hxy a b ha hb hab ↦ by
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
        have hxy' : x' ≠ y' := fun h ↦ hxy (by rw [h])
        rw [hK₀_int]
        refine ⟨a • x' + b • y', hK.2.2.2.1 x' hx' y' hy' hxy' a b ha hb hab, ?_⟩
        rw [smul_sub, smul_sub]
        have hc_eq : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
        calc a • x' + b • y' - c = a • x' + b • y' - (a • c + b • c) := by rw [hc_eq]
          _ = a • x' - a • c + (b • y' - b • c) := by abel }, ?_⟩
  rw [hK₀_fr, Set.image_image]
  simpa [sub_add_cancel] using hK.2.2.2.2.symm

private def CenteredSCData.homeo {σ : Set ℂ} (d : CenteredSCData σ) : unitCircle ≃ₜ σ :=
  d.body.radialHomeo.trans
    { toFun := fun w ↦ ⟨(w : ℂ) + d.center, d.frontier_eq.subset ⟨w.1, w.2, rfl⟩⟩
      invFun := fun z ↦ ⟨(z : ℂ) - d.center, by
        obtain ⟨w, hw, hwz⟩ := d.frontier_eq.superset z.2
        rwa [← hwz, add_sub_cancel_right]⟩
      left_inv := fun w ↦ Subtype.ext (add_sub_cancel_right (w : ℂ) d.center)
      right_inv := fun z ↦ Subtype.ext (sub_add_cancel (z : ℂ) d.center)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _ }

/-- Radial homeomorphism `𝕋 ≃ₜ σ` from the unit circle onto any strictly convex closed curve
`σ ⊆ ℂ`, obtained by projecting radially from an interior point of its convex hull. -/
def strictlyConvexCurveHomeo {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) :
    unitCircle ≃ₜ σ := (centeredOfCurve hσ).homeo

/-- Variation factors of finite point lists in `𝕋` are preserved by `strictlyConvexCurveHomeo`. -/
theorem vf_map_strictlyConvexCurveHomeo {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ)
    (S : List unitCircle) :
    vf ((S.map (strictlyConvexCurveHomeo hσ)).map Subtype.val) = vf (S.map Subtype.val) := by
  let d := centeredOfCurve hσ
  let ϕ : ℂ ≃ᵃ[ℝ] ℂ := complexAffineEquiv one_ne_zero d.center
  have hmap : (S.map (strictlyConvexCurveHomeo hσ)).map Subtype.val =
      ((S.map d.body.radialHomeo).map Subtype.val).map ϕ := by
    rw [List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun u _ ↦ ?_
    change (d.body.radialHomeo u : ℂ) + d.center = 1 * (d.body.radialHomeo u : ℂ) + d.center
    rw [one_mul]
  rw [hmap, vf_map ϕ, d.body.vf_map_radialHomeo S]

private lemma cvar_comp_homeo {σ₁ σ₂ : Set ℂ} (π : σ₁ → σ₂) (f : σ₂ → ℂ) (S : List σ₁) :
    cvar (f ∘ π) S = cvar f (S.map π) := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, rest⟩
    · simp
    · simp only [List.map_cons, cvar_cons_cons] at ih ⊢; rw [ih]; rfl

/-- Extended planar total variation is preserved by pullback along `strictlyConvexCurveHomeo`. -/
theorem ePlanarVar_comp_strictlyConvexCurveHomeo {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ)
    (g : σ → ℂ) : ePlanarVar (g ∘ strictlyConvexCurveHomeo hσ) = ePlanarVar g := by
  apply le_antisymm
  · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    rw [cvar_comp_homeo _ g S, ← vf_map_strictlyConvexCurveHomeo hσ S]
    exact ofReal_cvar_div_vf_le_ePlanarVar g fun h ↦ hS (List.map_eq_nil_iff.mp h)
  · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    let S₀ : List unitCircle := S.map (strictlyConvexCurveHomeo hσ).symm
    have hS₀_map : S₀.map (strictlyConvexCurveHomeo hσ) = S := by
      rw [List.map_map, show (⇑(strictlyConvexCurveHomeo hσ) ∘ ⇑(strictlyConvexCurveHomeo hσ).symm)
        = id from funext (strictlyConvexCurveHomeo hσ).apply_symm_apply, List.map_id]
    have hS₀_ne : S₀ ≠ [] := fun h ↦ hS (by rw [← hS₀_map, h]; rfl)
    rw [← hS₀_map, ← cvar_comp_homeo _ g S₀, vf_map_strictlyConvexCurveHomeo hσ S₀]
    exact ofReal_cvar_div_vf_le_ePlanarVar (g ∘ strictlyConvexCurveHomeo hσ) hS₀_ne

/-- Extended uniform supremum norm is preserved by pullback along `strictlyConvexCurveHomeo`. -/
theorem eSupNorm_comp_strictlyConvexCurveHomeo {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ)
    (g : σ → ℂ) : eSupNorm (g ∘ strictlyConvexCurveHomeo hσ) = eSupNorm g := by
  rw [eSupNorm_def, eSupNorm_def]
  exact Equiv.iSup_comp (strictlyConvexCurveHomeo hσ).toEquiv (g := fun z : σ ↦ (‖g z‖₊ : ℝ≥0∞))

/-- Extended BV norm is preserved by pullback along `strictlyConvexCurveHomeo`. -/
theorem eBVNorm_comp_strictlyConvexCurveHomeo {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ)
    (g : σ → ℂ) : eBVNorm (g ∘ strictlyConvexCurveHomeo hσ) = eBVNorm g := by
  rw [eBVNorm_def, eBVNorm_def, eSupNorm_comp_strictlyConvexCurveHomeo,
    ePlanarVar_comp_strictlyConvexCurveHomeo]

/-- Isometric `ℂ`-algebra isomorphism `BV(𝕋) ≃ₐ[ℂ] BV(σ)` for any strictly convex closed curve
`σ ⊆ ℂ`. -/
def strictlyConvexCurveBVAlgEquiv {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) :
    PlanarBV unitCircle ≃ₐ[ℂ] PlanarBV σ where
  toFun f := ⟨fun z ↦ f ((strictlyConvexCurveHomeo hσ).symm z), by
    rw [memPlanarBV_iff, ← eBVNorm_comp_strictlyConvexCurveHomeo hσ]
    have heq : (fun z : σ ↦ f ((strictlyConvexCurveHomeo hσ).symm z)) ∘
        strictlyConvexCurveHomeo hσ = ⇑f := funext fun u ↦ by
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    rw [heq]; exact memPlanarBV_iff.mp f.memPlanarBV⟩
  invFun g := ⟨fun u ↦ g (strictlyConvexCurveHomeo hσ u), by
    rw [memPlanarBV_iff]
    change eBVNorm (⇑g ∘ strictlyConvexCurveHomeo hσ) < ⊤
    rw [eBVNorm_comp_strictlyConvexCurveHomeo hσ]
    exact memPlanarBV_iff.mp g.memPlanarBV⟩
  left_inv f := PlanarBV.ext fun u ↦ by simp
  right_inv g := PlanarBV.ext fun z ↦ by simp
  map_mul' _ _ := PlanarBV.ext fun _ ↦ rfl
  map_add' _ _ := PlanarBV.ext fun _ ↦ rfl
  commutes' _ := PlanarBV.ext fun _ ↦ rfl

@[simp, grind =] theorem strictlyConvexCurveBVAlgEquiv_apply {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (f : PlanarBV unitCircle) (z : σ) :
    strictlyConvexCurveBVAlgEquiv hσ f z = f ((strictlyConvexCurveHomeo hσ).symm z) := by rfl

@[simp, grind =] theorem strictlyConvexCurveBVAlgEquiv_symm_apply {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (g : PlanarBV σ) (u : unitCircle) :
    (strictlyConvexCurveBVAlgEquiv hσ).symm g u = g (strictlyConvexCurveHomeo hσ u) := by rfl

@[simp, grind =] theorem supNorm_strictlyConvexCurveBVAlgEquiv {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (f : PlanarBV unitCircle) :
    (strictlyConvexCurveBVAlgEquiv hσ f).supNorm = f.supNorm := by
  rw [PlanarBV.supNorm_def, PlanarBV.supNorm_def, ← eSupNorm_comp_strictlyConvexCurveHomeo hσ]
  congr 1; exact congrArg eSupNorm (funext fun u ↦ by simp)

@[simp, grind =] theorem variation_strictlyConvexCurveBVAlgEquiv {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (f : PlanarBV unitCircle) :
    (strictlyConvexCurveBVAlgEquiv hσ f).variation = f.variation := by
  rw [PlanarBV.variation_def, PlanarBV.variation_def,
    ← ePlanarVar_comp_strictlyConvexCurveHomeo hσ]
  congr 1; exact congrArg ePlanarVar (funext fun u ↦ by simp)

@[simp, grind =] theorem norm_strictlyConvexCurveBVAlgEquiv {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (f : PlanarBV unitCircle) :
    ‖strictlyConvexCurveBVAlgEquiv hσ f‖ = ‖f‖ := by
  rw [PlanarBV.norm_def, PlanarBV.norm_def, supNorm_strictlyConvexCurveBVAlgEquiv,
    variation_strictlyConvexCurveBVAlgEquiv]

/-- Linear isometry equivalence `BV(𝕋) ≃ₗᵢ[ℂ] BV(σ)` for any strictly convex closed curve
`σ ⊆ ℂ`. -/
def strictlyConvexCurveBVLIE {σ : Set ℂ} (hσ : IsStrictlyConvexClosedCurve σ) :
    PlanarBV unitCircle ≃ₗᵢ[ℂ] PlanarBV σ :=
  LinearIsometryEquiv.ofBounds (strictlyConvexCurveBVAlgEquiv hσ).toLinearEquiv
    (fun f ↦ by simp) (fun g ↦ by
      have h := norm_strictlyConvexCurveBVAlgEquiv hσ ((strictlyConvexCurveBVAlgEquiv hσ).symm g)
      rw [AlgEquiv.apply_symm_apply] at h; exact le_of_eq h.symm)

@[simp, grind =] theorem coe_strictlyConvexCurveBVLIE {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (f : PlanarBV unitCircle) :
    strictlyConvexCurveBVLIE hσ f = strictlyConvexCurveBVAlgEquiv hσ f := by rfl

@[simp, grind =] theorem coe_strictlyConvexCurveBVLIE_symm {σ : Set ℂ}
    (hσ : IsStrictlyConvexClosedCurve σ) (g : PlanarBV σ) :
    (strictlyConvexCurveBVLIE hσ).symm g = (strictlyConvexCurveBVAlgEquiv hσ).symm g := by rfl

end

end Papers.arxiv_2206_00986

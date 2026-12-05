module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Topology.JordanCurve.Length

/-!
# Rigid-Motion Invariance, Homothety Scaling, and Optimal Perimeter-to-Area Ratio

Rigid-motion (`AffineIsometryEquiv` and translation) invariance of `planarAdmissibleSet` and
`penalizedAvgDistEnergy`, homothety scaling laws under positive dilations `r • Ω`, the variational
Euler–Lagrange scaling identity determining `perimeterAreaRatio Ω` for every energy minimizer, and
shrinking-disk non-minimizer witnesses (`ratio.tex`,
`arXiv:2201.10100`).

## Main declarations

- `affineIsometryEquiv_image_mem_planarAdmissibleSet`,
  `penalizedAvgDistEnergy_image_affineIsometryEquiv`, `penalizedAvgDistEnergy_vadd`,
  `symmDiffDist_vadd`, `isEnergyMinimizer_vadd_iff`
- `smul_mem_planarAdmissibleSet`, `averageDistTerm_smul`, `perimeterAreaRatio_smul`,
  `penalizedAvgDistEnergy_smul`
- `averageDistTerm_eq_of_isEnergyMinimizer`, `perimeterAreaRatio_eq_of_isEnergyMinimizer`
- `exists_mem_planarAdmissibleSet_not_isEnergyMinimizer`,
  `not_isMinimizingSeq_shrinking_closedBall`

## Source correspondence

- Section 1 (rigid-motion invariance, line 302; Theorem (3), lines 311–313)
- Section 4 (homothety scaling lemma proving Theorem (3), lines 1244–1278)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

section
variable {Ω Ω' Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))}

/-! ### 4. Rigid-Motion Invariance, Homothety Scaling & Optimal Ratio Identity -/

section RigidMotion

variable (g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
  (v : EuclideanSpace ℝ (Fin 2))

private lemma measurePreserving_affineIsometryEquiv : MeasurePreserving g volume volume := by
  let L := g.linearIsometryEquiv
  have hgx : (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (fun y ↦ y + g 0) ∘ L := by funext x; simpa using g.map_vadd 0 x
  rw [hgx]; exact (measurePreserving_add_right volume (g 0)).comp L.measurePreserving

private lemma frontier_image_affineIsometryEquiv (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    frontier (g '' Ω) = g '' frontier Ω :=
  show frontier (g.toHomeomorph '' Ω) = g.toHomeomorph '' frontier Ω from
    (g.toHomeomorph.image_frontier Ω).symm

private lemma infDist_image_affineIsometryEquiv (x : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) : Metric.infDist (g x) (g '' s) = Metric.infDist x s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_antisymm ((Metric.le_infDist hne).mpr fun y hy ↦
        (Metric.infDist_le_dist_of_mem (mem_image_of_mem g hy)).trans_eq (g.isometry.dist_eq x y))
      ((Metric.le_infDist (hne.image g)).mpr ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hy).trans_eq (g.isometry.dist_eq x y).symm

private lemma isConvexBody_image_affineIsometryEquiv (hΩ : IsConvexBody Ω) :
    IsConvexBody (g '' Ω) := by
  refine ⟨hΩ.convex.affine_image g.toAffineMap, hΩ.isCompact.image g.continuous, ?_⟩
  have himg : interior (g '' Ω) = g '' interior Ω :=
    show interior (g.toHomeomorph '' Ω) = g.toHomeomorph '' interior Ω from
      (g.toHomeomorph.image_interior Ω).symm
  rw [himg]; exact hΩ.nonempty_interior.image g

/-- `planarAdmissibleSet` is invariant under every planar affine isometry equivalence. -/
@[grind =]
theorem affineIsometryEquiv_image_mem_planarAdmissibleSet :
    g '' Ω ∈ planarAdmissibleSet ↔ Ω ∈ planarAdmissibleSet := by
  rw [mem_planarAdmissibleSet_iff_isConvexBody, mem_planarAdmissibleSet_iff_isConvexBody]
  refine ⟨fun h ↦ ?_, isConvexBody_image_affineIsometryEquiv g⟩
  have hsymm := isConvexBody_image_affineIsometryEquiv g.symm h
  have himg : (g.symm : _ → _) '' (g '' Ω) = Ω := by ext x; simp
  rwa [himg] at hsymm

/-- `averageDistTerm` is invariant under every planar affine isometry equivalence. -/
@[simp, grind =]
theorem averageDistTerm_image_affineIsometryEquiv (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    averageDistTerm p (g '' Ω) = averageDistTerm p Ω := by
  rw [averageDistTerm_def, averageDistTerm_def,
    (measurePreserving_affineIsometryEquiv g).setIntegral_image_emb
      g.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp_rw [frontier_image_affineIsometryEquiv, infDist_image_affineIsometryEquiv]

/-- `perimeterAreaRatio` is invariant under every planar affine isometry equivalence. -/
@[simp, grind =]
theorem perimeterAreaRatio_image_affineIsometryEquiv (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    perimeterAreaRatio (g '' Ω) = perimeterAreaRatio Ω := by
  rw [perimeterAreaRatio_def, perimeterAreaRatio_def, frontier_image_affineIsometryEquiv,
    g.isometry.euclideanHausdorffMeasure_image, g.isometry.euclideanHausdorffMeasure_image]

/-- `penalizedAvgDistEnergy` is invariant under every planar affine isometry equivalence. -/
@[simp, grind =]
theorem penalizedAvgDistEnergy_image_affineIsometryEquiv (p lam : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    penalizedAvgDistEnergy p lam (g '' Ω) = penalizedAvgDistEnergy p lam Ω := by
  rw [penalizedAvgDistEnergy_def, penalizedAvgDistEnergy_def,
    averageDistTerm_image_affineIsometryEquiv, perimeterAreaRatio_image_affineIsometryEquiv]

/-- `generalizedPenalizedEnergy` is invariant under every planar affine isometry equivalence. -/
@[simp, grind =]
theorem generalizedPenalizedEnergy_image_affineIsometryEquiv (p lam α β : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    generalizedPenalizedEnergy p lam α β (g '' Ω) = generalizedPenalizedEnergy p lam α β Ω := by
  rw [generalizedPenalizedEnergy_def, generalizedPenalizedEnergy_def,
    averageDistTerm_image_affineIsometryEquiv, frontier_image_affineIsometryEquiv,
    g.isometry.euclideanHausdorffMeasure_image, g.isometry.euclideanHausdorffMeasure_image]

/-- `symmDiffDist` is invariant under every planar affine isometry equivalence. -/
@[simp, grind =]
theorem symmDiffDist_image_affineIsometryEquiv (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    symmDiffDist (g '' Ω₁) (g '' Ω₂) = symmDiffDist Ω₁ Ω₂ := by
  have hsymm : symmDiff (g '' Ω₁) (g '' Ω₂) = g '' symmDiff Ω₁ Ω₂ := by
    ext y; obtain ⟨x, rfl⟩ := g.surjective y; simp only [mem_symmDiff, g.injective.mem_set_image]
  rw [symmDiffDist_def, symmDiffDist_def, hsymm, g.isometry.euclideanHausdorffMeasure_image]

/-- Energy minimizers are preserved under every planar affine isometry equivalence. -/
@[grind =]
theorem isEnergyMinimizer_image_affineIsometryEquiv_iff {p lam : ℝ} :
    IsEnergyMinimizer p lam (g '' Ω) ↔ IsEnergyMinimizer p lam Ω := by
  simp only [isEnergyMinimizer_iff, affineIsometryEquiv_image_mem_planarAdmissibleSet, isMinOn_iff,
    penalizedAvgDistEnergy_image_affineIsometryEquiv]

private lemma image_vaddConst_eq_vadd (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (AffineIsometryEquiv.vaddConst ℝ v) '' Ω = v +ᵥ Ω := by
  ext y; simp only [mem_image, AffineIsometryEquiv.coe_vaddConst, mem_vadd_set, vadd_eq_add,
    add_comm]

private lemma image_add_left_eq_vadd (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (v + ·) '' Ω = v +ᵥ Ω := by ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]

/-- `planarAdmissibleSet` is invariant under translations `v +ᵥ Ω`. -/
@[grind =]
theorem vadd_mem_planarAdmissibleSet : v +ᵥ Ω ∈ planarAdmissibleSet ↔ Ω ∈ planarAdmissibleSet := by
  rw [← image_vaddConst_eq_vadd, affineIsometryEquiv_image_mem_planarAdmissibleSet]

/-- `planarAdmissibleSet` is invariant under translations `(v + ·) '' Ω`. -/
@[grind =]
theorem image_add_left_mem_planarAdmissibleSet :
    (v + ·) '' Ω ∈ planarAdmissibleSet ↔ Ω ∈ planarAdmissibleSet := by
  rw [image_add_left_eq_vadd, vadd_mem_planarAdmissibleSet]

/-- `averageDistTerm` is invariant under translations `v +ᵥ Ω`. -/
@[simp, grind =]
theorem averageDistTerm_vadd (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    averageDistTerm p (v +ᵥ Ω) = averageDistTerm p Ω := by
  rw [← image_vaddConst_eq_vadd, averageDistTerm_image_affineIsometryEquiv]

/-- `averageDistTerm` is invariant under translations `(v + ·) '' Ω`. -/
@[grind =]
theorem averageDistTerm_image_add_left (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    averageDistTerm p ((v + ·) '' Ω) = averageDistTerm p Ω := by
  rw [image_add_left_eq_vadd, averageDistTerm_vadd]

/-- `perimeterAreaRatio` is invariant under translations `v +ᵥ Ω`. -/
@[simp, grind =]
theorem perimeterAreaRatio_vadd (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    perimeterAreaRatio (v +ᵥ Ω) = perimeterAreaRatio Ω := by
  rw [← image_vaddConst_eq_vadd, perimeterAreaRatio_image_affineIsometryEquiv]

/-- `perimeterAreaRatio` is invariant under translations `(v + ·) '' Ω`. -/
@[grind =]
theorem perimeterAreaRatio_image_add_left (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    perimeterAreaRatio ((v + ·) '' Ω) = perimeterAreaRatio Ω := by
  rw [image_add_left_eq_vadd, perimeterAreaRatio_vadd]

/-- `penalizedAvgDistEnergy` is invariant under translations `v +ᵥ Ω`. -/
@[simp, grind =]
theorem penalizedAvgDistEnergy_vadd (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    penalizedAvgDistEnergy p lam (v +ᵥ Ω) = penalizedAvgDistEnergy p lam Ω := by
  rw [← image_vaddConst_eq_vadd, penalizedAvgDistEnergy_image_affineIsometryEquiv]

/-- `penalizedAvgDistEnergy` is invariant under translations `(v + ·) '' Ω`. -/
@[grind =]
theorem penalizedAvgDistEnergy_image_add_left (p lam : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    penalizedAvgDistEnergy p lam ((v + ·) '' Ω) = penalizedAvgDistEnergy p lam Ω := by
  rw [image_add_left_eq_vadd, penalizedAvgDistEnergy_vadd]

/-- `symmDiffDist` is invariant under simultaneous translation `v +ᵥ ·`. -/
@[simp, grind =]
theorem symmDiffDist_vadd (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    symmDiffDist (v +ᵥ Ω₁) (v +ᵥ Ω₂) = symmDiffDist Ω₁ Ω₂ := by
  rw [← image_vaddConst_eq_vadd v Ω₁, ← image_vaddConst_eq_vadd v Ω₂,
    symmDiffDist_image_affineIsometryEquiv]

/-- Energy minimizers are invariant under translations `v +ᵥ Ω`. -/
@[grind =]
theorem isEnergyMinimizer_vadd_iff {p lam : ℝ} :
    IsEnergyMinimizer p lam (v +ᵥ Ω) ↔ IsEnergyMinimizer p lam Ω := by
  rw [← image_vaddConst_eq_vadd, isEnergyMinimizer_image_affineIsometryEquiv_iff]

end RigidMotion

/-- Positive scalar dilation `r • Ω` (`0 < r`) preserves `planarAdmissibleSet`. -/
theorem smul_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) {r : ℝ} (hr : 0 < r) :
    r • Ω ∈ planarAdmissibleSet :=
  mem_planarAdmissibleSet_iff_isConvexBody.mpr
    ((isConvexBody_of_mem_planarAdmissibleSet hΩ).smul hr.ne')

private lemma frontier_smul_of_ne_zero {r : ℝ} (hr : r ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    frontier (r • Ω) = r • frontier Ω := by
  simpa [image_smul] using ((Homeomorph.smulOfNeZero r hr).image_frontier Ω).symm

private lemma infDist_smul_of_pos {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Metric.infDist (r • x) (r • s) = r * Metric.infDist x s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hr]
      refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
      rw [inv_mul_le_iff₀ hr]
      calc Metric.infDist (r • x) (r • s) ≤ dist (r • x) (r • y) :=
            Metric.infDist_le_dist_of_mem (smul_mem_smul_set hy)
        _ = r * dist x y := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    · refine (Metric.le_infDist hne.smul_set).mpr ?_; rintro _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) hr.le

/-- Homothety scaling of the average boundary-distance term: for `0 < r`,
`averageDistTerm p (r • Ω) = r ^ (p + 2) * averageDistTerm p Ω`. -/
theorem averageDistTerm_smul {p r : ℝ} (hr : 0 < r) :
    averageDistTerm p (r • Ω) = r ^ (p + 2) * averageDistTerm p Ω := by
  rw [averageDistTerm_def, averageDistTerm_def]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Metric.infDist y (frontier (r • Ω)) ^ p
  have hcomp := Measure.setIntegral_comp_smul_of_pos volume f Ω hr
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hint_eq : ∫ y in r • Ω, f y = r ^ 2 * ∫ x in Ω, f (r • x) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  change ∫ y in r • Ω, f y = _; rw [hint_eq]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 2),
      f (r • x) = r ^ p * Metric.infDist x (frontier Ω) ^ p := fun x ↦ by
    dsimp [f]
    rw [frontier_smul_of_ne_zero hr.ne', infDist_smul_of_pos hr,
      Real.mul_rpow hr.le Metric.infDist_nonneg]
  simp_rw [hpoint, integral_const_mul, ← mul_assoc]
  congr 1; rw [← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_add hr, add_comm]

/-- Homothety scaling of boundary perimeter: for `0 < r`,
`(μHE[1] (frontier (r • Ω))).toReal = r * (μHE[1] (frontier Ω)).toReal`. -/
theorem perimeter_smul_planar {r : ℝ} (hr : 0 < r) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (μHE[1] (frontier (r • Ω))).toReal = r * (μHE[1] (frontier Ω)).toReal := by
  rw [frontier_smul_of_ne_zero hr.ne',
    Measure.euclideanHausdorffMeasure_smul₀ (d := 1) hr.ne', pow_one, ENNReal.toReal_smul,
    NNReal.smul_def, coe_nnNorm, Real.norm_of_nonneg hr.le, smul_eq_mul]

/-- Homothety scaling of planar area: for `0 < r`,
`(μHE[2] (r • Ω)).toReal = r ^ 2 * (μHE[2] Ω).toReal`. -/
theorem area_smul_planar {r : ℝ} (hr : 0 < r) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (μHE[2] (r • Ω)).toReal = r ^ 2 * (μHE[2] Ω).toReal := by
  rw [Measure.euclideanHausdorffMeasure_smul₀ (d := 2) hr.ne', ENNReal.toReal_smul,
    NNReal.smul_def, NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg hr.le, smul_eq_mul]

/-- Homothety scaling of the perimeter-to-area ratio: for `0 < r`,
`perimeterAreaRatio (r • Ω) = r⁻¹ * perimeterAreaRatio Ω`. -/
theorem perimeterAreaRatio_smul {r : ℝ} (hr : 0 < r) :
    perimeterAreaRatio (r • Ω) = r⁻¹ * perimeterAreaRatio Ω := by
  rw [perimeterAreaRatio_def, perimeterAreaRatio_def, perimeter_smul_planar hr,
    area_smul_planar hr, sq, mul_assoc, mul_div_mul_left _ _ hr.ne']; ring

/-- Homothety scaling of the penalized average-distance energy for `0 < r`. -/
theorem penalizedAvgDistEnergy_smul {p lam r : ℝ} (hr : 0 < r) :
    penalizedAvgDistEnergy p lam (r • Ω) =
      r ^ (p + 2) * averageDistTerm p Ω + lam * (r⁻¹ * perimeterAreaRatio Ω) := by
  rw [penalizedAvgDistEnergy_def, averageDistTerm_smul hr, perimeterAreaRatio_smul hr]

/-- Euler–Lagrange scaling relation at any energy minimizer `Ω`: for `0 ≤ p`,
`averageDistTerm p Ω = lam / (p + 2) * perimeterAreaRatio Ω`. -/
theorem averageDistTerm_eq_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p)
    (hmin : IsEnergyMinimizer p lam Ω) :
    averageDistTerm p Ω = lam / (p + 2) * perimeterAreaRatio Ω := by
  set A : ℝ := averageDistTerm p Ω
  set R : ℝ := perimeterAreaRatio Ω
  let f : ℝ → ℝ := fun r ↦ r ^ (p + 2) * A + lam * (r⁻¹ * R)
  have hf_one : f 1 = penalizedAvgDistEnergy p lam Ω := by
    simp [f, A, R, penalizedAvgDistEnergy_def]
  have hmin_on : IsMinOn f (Ioi 0) 1 := by
    rw [isMinOn_iff, hf_one]; intro r (hr : 0 < r); dsimp [f, A, R]
    rw [← penalizedAvgDistEnergy_smul hr]
    exact hmin.le_of_mem (smul_mem_planarAdmissibleSet hmin.mem_planarAdmissibleSet hr)
  have hloc : IsLocalMin f 1 := hmin_on.isLocalMin (isOpen_Ioi.mem_nhds zero_lt_one)
  have hderiv : HasDerivAt f ((p + 2) * A - lam * R) 1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ (p + 2) * A) ((p + 2) * 1 ^ (p + 2 - 1) * A) 1 :=
      (Real.hasDerivAt_rpow_const (p := p + 2) (Or.inl one_ne_zero)).mul_const A
    have h2 : HasDerivAt (fun r : ℝ ↦ lam * (r⁻¹ * R)) (lam * (-(1 ^ 2)⁻¹ * R)) 1 :=
      ((hasDerivAt_inv one_ne_zero).mul_const R).const_mul lam
    simpa [f, sub_eq_add_neg] using h1.fun_add h2
  have hzero : (p + 2) * A - lam * R = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hp2 : p + 2 ≠ 0 := by linarith
  calc A = ((p + 2) * A) / (p + 2) := (mul_div_cancel_left₀ A hp2).symm
    _ = (lam * R) / (p + 2) := by rw [sub_eq_zero.mp hzero]
    _ = lam / (p + 2) * R := by ring

/-- Optimal perimeter-to-area ratio identity for energy minimizers: for `0 ≤ p` and `0 < lam`, any
minimizer `Ω` of `penalizedAvgDistEnergy p lam` over `planarAdmissibleSet` satisfies
`perimeterAreaRatio Ω = (p + 2) / (lam * (p + 3)) * minPenalizedAvgDistEnergy p lam`. -/
theorem perimeterAreaRatio_eq_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    (hmin : IsEnergyMinimizer p lam Ω) :
    perimeterAreaRatio Ω = (p + 2) / (lam * (p + 3)) * minPenalizedAvgDistEnergy p lam := by
  have hmin_eq : minPenalizedAvgDistEnergy p lam =
      lam / (p + 2) * perimeterAreaRatio Ω + lam * perimeterAreaRatio Ω := by
    rw [← hmin.energy_eq_min hp hlam.le, penalizedAvgDistEnergy_def,
      averageDistTerm_eq_of_isEnergyMinimizer hp hmin]
  have hp2 : p + 2 ≠ 0 := by linarith
  have hp3 : p + 3 ≠ 0 := by linarith
  have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [hmin_eq]; field_simp; ring

/-- Non-tautology witness for `IsEnergyMinimizer`: for every `p` and `0 < lam`, a sufficiently small
closed disk in `planarAdmissibleSet` does not minimize `penalizedAvgDistEnergy p lam`. -/
theorem exists_mem_planarAdmissibleSet_not_isEnergyMinimizer (p : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Ω ∈ planarAdmissibleSet, ¬ IsEnergyMinimizer p lam Ω := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB : B ∈ planarAdmissibleSet := closedBall_mem_planarAdmissibleSet 0 zero_lt_one
  have hR_pos : 0 < perimeterAreaRatio B := perimeterAreaRatio_pos_of_mem_planarAdmissibleSet hB
  have hden_pos : 0 < penalizedAvgDistEnergy p lam B + 1 :=
    add_pos_of_nonneg_of_pos (penalizedAvgDistEnergy_nonneg hlam.le p B) zero_lt_one
  let r : ℝ := lam * perimeterAreaRatio B / (penalizedAvgDistEnergy p lam B + 1)
  have hr_pos : 0 < r := div_pos (mul_pos hlam hR_pos) hden_pos
  refine ⟨r • B, smul_mem_planarAdmissibleSet hB hr_pos, fun hmin ↦ ?_⟩
  have hle := hmin.le_of_mem hB
  rw [penalizedAvgDistEnergy_smul hr_pos] at hle
  have hnn : 0 ≤ r ^ (p + 2) * averageDistTerm p B :=
    mul_nonneg (Real.rpow_nonneg hr_pos.le _) (averageDistTerm_nonneg p B)
  have hpen : lam * (r⁻¹ * perimeterAreaRatio B) = penalizedAvgDistEnergy p lam B + 1 := by
    dsimp [r]
    have := hlam.ne'; have := hR_pos.ne'; have := hden_pos.ne'
    field_simp
  linarith

/-- Non-tautology witness for `IsMinimizingSeq`: for any `p` and `0 < lam`, shrinking closed balls
`((n + 1 : ℝ)⁻¹) • closedBall 0 1` do not form a minimizing sequence. -/
theorem not_isMinimizingSeq_shrinking_closedBall (p : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsMinimizingSeq p lam
        (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hmin
  have htend := hmin.tendsto_energy
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hR_pos : 0 < lam * perimeterAreaRatio B := mul_pos hlam
    (perimeterAreaRatio_pos_of_mem_planarAdmissibleSet
      (closedBall_mem_planarAdmissibleSet 0 zero_lt_one))
  have hdiv : Tendsto (fun n : ℕ ↦
      penalizedAvgDistEnergy p lam (((n + 1 : ℝ)⁻¹) • B)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ ↦ ((n : ℝ) + 1) * (lam * perimeterAreaRatio B))
      (fun n ↦ ?_) ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        hR_pos)
    have hr : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [penalizedAvgDistEnergy_smul hr, inv_inv]
    linarith [mul_nonneg (Real.rpow_nonneg hr.le (p + 2)) (averageDistTerm_nonneg p B)]
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _ htend

end

end Papers.arxiv_2201_10100

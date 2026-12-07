module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Flores-Velazco, "Improved Search
   of Relevant Points for Nearest-Neighbor Classification", arXiv:2203.03567,
   https://arxiv.org/abs/2203.03567. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2203_03567.Defs

import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sphere Inversion, Eppstein's Lemma 3, and Border-Point Equivalences

Establishes the exact geometric characterization of the sphere-inversion subroutine from Section 1.1
of `arXiv:2203.03567` (Lemma 3 of Eppstein, SOSA 2022) unconditionally from first principles using
`Mathlib.Geometry.Euclidean.Inversion.Basic` and
`CslibFrontier.Foundations.Geometry.Polyhedra.Polytope`:

* `Papers.arxiv_2203_03567.mem_inversionNeighbors_iff`: for any nonzero radius `R ≠ 0`, a point
  `q ∈ P \ P_{l(p)}` is returned by the inversion method on `p` iff there exists a strictly empty
  open ball with respect to `(P \ P_{l(p)}) ∪ {p}` having `p` and `q` on its boundary sphere.
* `Papers.arxiv_2203_03567.inversionNeighbors_eq_one`: independence of the inversion method from
  the nonzero radius `R`.
* `Papers.arxiv_2203_03567.mem_inversionNeighbors_of_isBichromaticWallPair`,
  `Papers.arxiv_2203_03567.nearestEnemy_mem_inversionNeighbors`: wall symmetry and nearest-enemy
  discovery.
* `Papers.arxiv_2203_03567.isBorderPoint_iff_isRelevantPoint`: exact equivalence between
  defining a bichromatic Voronoi wall (`IsBorderPoint`) and inducing query misclassification upon
  omission (`IsRelevantPoint`), without any general-position assumption.
* `Papers.arxiv_2203_03567.isVoronoiWallPair_iff_affineSpan_voronoiWall`: exact equivalence
  between strict empty-ball pairs and full-dimensional `(d - 1)`-dimensional Voronoi walls.
* `Papers.arxiv_2203_03567.isWeakBorderPoint_iff_isBorderPoint_of_generalPosition`: equivalence
  of weak and strict border points under affine and spherical general position.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2203_03567

section InversionBridge

variable {d : ℕ} {C : Type*}

/-- Extreme points of the convex hull of a finite set in `ℝ^d` coincide with strictly exposed
points via inner products (reusing `Cslib.Polyhedra.IsPolytopeFace.isExposed`). -/
theorem mem_extremePoints_convexHull_finset_iff {S : Finset (Point d)} {x : Point d} :
    x ∈ (convexHull ℝ (S : Set (Point d))).extremePoints ℝ ↔
      x ∈ S ∧ ∃ v : Point d, ∀ z ∈ S, z ≠ x → ⟪v, z⟫ < ⟪v, x⟫ := by
  constructor
  · intro hx
    have hxS : x ∈ S := Finset.mem_coe.mp (extremePoints_convexHull_subset hx)
    have hpoly : Cslib.Polyhedra.IsPolytope (convexHull ℝ (S : Set (Point d))) :=
      Cslib.Polyhedra.isPolytope_convexHull S.finite_toSet
    have hface : Cslib.Polyhedra.IsPolytopeFace (convexHull ℝ (S : Set (Point d))) {x} :=
      ⟨isExtreme_singleton.mpr hx, convex_singleton x⟩
    have hexp : x ∈ (convexHull ℝ (S : Set (Point d))).exposedPoints ℝ :=
      mem_exposedPoints_iff_exposed_singleton.mpr (hface.isExposed hpoly)
    obtain ⟨_, L, hL⟩ := exposed_point_def.mp hexp
    let v : Point d := (InnerProductSpace.toDual ℝ (Point d)).symm L
    have hv : ∀ z : Point d, ⟪v, z⟫ = L z := fun z ↦ by
      change (InnerProductSpace.toDual ℝ (Point d)) v z = L z
      simp [v]
    refine ⟨hxS, v, fun z hzS hzx ↦ ?_⟩
    have hzH : z ∈ convexHull ℝ (S : Set (Point d)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hzS)
    have ⟨hle, himp⟩ := hL z hzH
    rw [hv z, hv x]
    exact lt_of_le_of_ne hle (fun heq ↦ hzx (himp heq.ge))
  · rintro ⟨hxS, v, hv⟩
    let L : StrongDual ℝ (Point d) := InnerProductSpace.toDual ℝ (Point d) v
    have hL : ∀ z : Point d, L z = ⟪v, z⟫ := fun _ ↦ rfl
    apply exposedPoints_subset_extremePoints
    rw [exposed_point_def]
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hxS), L, fun y hy ↦ ?_⟩
    rw [convexHull_eq] at hy
    obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hy
    have hsum_le : L (t.centerMass w z) ≤ L x := by
      rw [t.centerMass_eq_of_sum_1 z hw1, map_sum]
      calc
        ∑ i ∈ t, L (w i • z i) = ∑ i ∈ t, w i * L (z i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        _ ≤ ∑ i ∈ t, w i * L x := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw0 i hi)
          rw [hL, hL]
          by_cases hzx : z i = x
          · simp [hzx]
          · exact (hv (z i) (Finset.mem_coe.mp (hzS i hi)) hzx).le
        _ = (∑ i ∈ t, w i) * L x := (Finset.sum_mul _ _ _).symm
        _ = L x := by rw [hw1, one_mul]
    refine ⟨hsum_le, fun hge ↦ ?_⟩
    have hsum_zero : ∑ i ∈ t, w i * (L x - L (z i)) = 0 := by
      have h1 : ∑ i ∈ t, w i * L (z i) = L (t.centerMass w z) := by
        rw [t.centerMass_eq_of_sum_1 z hw1, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      have h2 : ∑ i ∈ t, w i * L x = L x := by rw [← Finset.sum_mul, hw1, one_mul]
      have h3 : ∑ i ∈ t, w i * (L x - L (z i)) =
          (∑ i ∈ t, w i * L x) - (∑ i ∈ t, w i * L (z i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hterm_nonneg : ∀ i ∈ t, 0 ≤ w i * (L x - L (z i)) := fun i hi ↦ by
      refine mul_nonneg (hw0 i hi) ?_
      rw [hL, hL]
      by_cases hzx : z i = x
      · simp [hzx]
      · linarith [hv (z i) (Finset.mem_coe.mp (hzS i hi)) hzx]
    have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    rw [t.centerMass_eq_of_sum_1 z hw1]
    calc
      ∑ i ∈ t, w i • z i = ∑ i ∈ t, w i • x := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases mul_eq_zero.mp (hzero_each i hi) with hw_zero | hL_eq
        · simp [hw_zero]
        · have hzx : z i = x := by
            by_contra hne
            have hlt := hv (z i) (Finset.mem_coe.mp (hzS i hi)) hne
            rw [hL, hL] at hL_eq
            linarith
          rw [hzx]
      _ = (∑ i ∈ t, w i) • x := Finset.sum_smul.symm
      _ = x := by rw [hw1, one_smul]

/-- Inner product identity for sphere inversion around `p` with radius `R`:
`⟪v, inversion p R x - p⟫ = (R / dist x p) ^ 2 * ⟪v, x - p⟫`. -/
theorem inner_inversion_sub (p v x : Point d) (R : ℝ) :
    ⟪v, EuclideanGeometry.inversion p R x - p⟫ = (R / dist x p) ^ 2 * ⟪v, x - p⟫ := by
  have hvsub : EuclideanGeometry.inversion p R x - p = (R / dist x p) ^ 2 • (x - p) := by
    simpa only [vsub_eq_sub] using EuclideanGeometry.inversion_vsub_center p R x
  rw [hvsub, inner_smul_right]

/-- **Eppstein's Lemma 3** (cited in Section 1.1 and used in Lemma 1 of `arXiv:2203.03567`),
proved unconditionally from first principles: for any nonzero radius `R ≠ 0`, `q` is returned
by the inversion method on `p` iff `q ∈ P \ P_{l(p)}` and there exists a center `r ∈ ℝ^d` whose
open ball with `p` and `q` on its boundary contains no other point of `P \ P_{l(p)}` (neither
inside nor on its boundary), i.e., `q` is a strict Delaunay neighbor of `p` in
`(P \ P_{l(p)}) ∪ {p}`. -/
theorem mem_inversionNeighbors_iff {P : Finset (Point d)} {l : Point d → C}
    {p q : Point d} {R : ℝ} (hR : R ≠ 0) :
    q ∈ inversionNeighbors P l p R ↔
      q ∈ otherClassSubset P l p ∧
        ∃ r : Point d, dist r q = dist r p ∧
          ∀ x ∈ otherClassSubset P l p, x ≠ q → dist r p < dist r x := by
  rw [mem_inversionNeighbors_iff_extreme, mem_extremePoints_convexHull_finset_iff]
  constructor
  · rintro ⟨hqO, _, v, hv⟩
    refine ⟨hqO, ?_⟩
    have hqp : q ≠ p := ne_of_mem_otherClassSubset hqO
    have hinv_ne : EuclideanGeometry.inversion p R q ≠ p :=
      (EuclideanGeometry.inversion_eq_center hR).not.mpr hqp
    have hpS : p ∈ invertedSet P l p R := mem_invertedSet_iff.mpr (Or.inl rfl)
    have hp_lt : ⟪v, p⟫ < ⟪v, EuclideanGeometry.inversion p R q⟫ := hv p hpS hinv_ne.symm
    let α : ℝ := ⟪v, EuclideanGeometry.inversion p R q - p⟫
    have hα_pos : 0 < α := by
      simp only [α, inner_sub_right]
      linarith
    let r : Point d := p + (R ^ 2 / (2 * α)) • v
    have hformula : ∀ x : Point d, x ≠ p →
        dist r x ^ 2 - dist r p ^ 2 =
          ‖x - p‖ ^ 2 * (1 - ⟪v, EuclideanGeometry.inversion p R x - p⟫ / α) := by
      intro x hxp
      rw [dist_sq_sub_dist_sq_eq_sub]
      have hrp : r - p = (R ^ 2 / (2 * α)) • v := by simp [r]
      rw [hrp, inner_smul_right, inner_inversion_sub, dist_eq_norm]
      have hnx : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxp)
      have hαne : α ≠ 0 := ne_of_gt hα_pos
      rw [real_inner_comm (x - p) v]
      field_simp [hnx, hαne]
    refine ⟨r, ?_, ?_⟩
    · rw [dist_eq_dist_iff_sq]
      have hq_eq := hformula q hqp
      have hαne : α ≠ 0 := ne_of_gt hα_pos
      have hzero : (1 : ℝ) - α / α = 0 := by rw [div_self hαne, sub_self]
      change dist r q ^ 2 - dist r p ^ 2 = ‖q - p‖ ^ 2 * (1 - α / α) at hq_eq
      rw [hzero, mul_zero] at hq_eq
      linarith
    · intro x hxO hxq
      have hxp : x ≠ p := ne_of_mem_otherClassSubset hxO
      have hxS : EuclideanGeometry.inversion p R x ∈ invertedSet P l p R :=
        mem_invertedSet_iff.mpr (Or.inr ⟨x, hxO, rfl⟩)
      have hinv_xne : EuclideanGeometry.inversion p R x ≠ EuclideanGeometry.inversion p R q :=
        fun heq ↦ hxq (EuclideanGeometry.inversion_injective p hR heq)
      have hvx_lt : ⟪v, EuclideanGeometry.inversion p R x⟫ <
          ⟪v, EuclideanGeometry.inversion p R q⟫ := hv _ hxS hinv_xne
      have hsub_lt : ⟪v, EuclideanGeometry.inversion p R x - p⟫ < α := by
        simp only [α, inner_sub_right]
        linarith
      have hdiv_lt : ⟪v, EuclideanGeometry.inversion p R x - p⟫ / α < 1 :=
        (div_lt_one hα_pos).mpr hsub_lt
      have hnx_pos : 0 < ‖x - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp))
      rw [dist_lt_dist_iff_sq]
      have hfx := hformula x hxp
      nlinarith
  · rintro ⟨hqO, r, hrq, hrstr⟩
    have hqp : q ≠ p := ne_of_mem_otherClassSubset hqO
    have hinvq_mem : EuclideanGeometry.inversion p R q ∈ invertedSet P l p R :=
      mem_invertedSet_iff.mpr (Or.inr ⟨q, hqO, rfl⟩)
    refine ⟨hqO, hinvq_mem, ?_⟩
    let v : Point d := (2 / R ^ 2) • (r - p)
    have hinner_val : ∀ x : Point d, x ≠ p →
        ⟪v, EuclideanGeometry.inversion p R x - p⟫ =
          1 - (dist r x ^ 2 - dist r p ^ 2) / ‖x - p‖ ^ 2 := by
      intro x hxp
      rw [inner_inversion_sub, dist_sq_sub_dist_sq_eq_sub, dist_eq_norm]
      have hnx : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxp)
      have hRsq : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
      simp only [v, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm (r - p) (x - p)]
      field_simp [hnx, hRsq]
      ring
    have hq_val : ⟪v, EuclideanGeometry.inversion p R q - p⟫ = 1 := by
      rw [hinner_val q hqp, hrq]
      simp
    refine ⟨v, fun z hzS hzne ↦ ?_⟩
    have hsub_iff : ⟪v, z⟫ < ⟪v, EuclideanGeometry.inversion p R q⟫ ↔
        ⟪v, z - p⟫ < ⟪v, EuclideanGeometry.inversion p R q - p⟫ := by
      simp only [inner_sub_right]
      constructor <;> intro h <;> linarith
    rw [hsub_iff, hq_val]
    rcases mem_invertedSet_iff.mp hzS with rfl | ⟨x, hxO, rfl⟩
    · simp
    · have hxp : x ≠ p := ne_of_mem_otherClassSubset hxO
      have hxq : x ≠ q := fun h ↦ hzne (congrArg _ h)
      rw [hinner_val x hxp]
      have hnx_pos : 0 < ‖x - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp))
      have hsq_lt : dist r p ^ 2 < dist r x ^ 2 := (dist_lt_dist_iff_sq r x p).mp (hrstr x hxO hxq)
      have hpos : 0 < (dist r x ^ 2 - dist r p ^ 2) / ‖x - p‖ ^ 2 :=
        div_pos (by linarith) hnx_pos
      linarith

/-- The set `E_p` returned by the inversion method does not depend on the nonzero inversion
radius `R` (Section 1.1). -/
theorem inversionNeighbors_eq_one {P : Finset (Point d)} {l : Point d → C}
    (p : Point d) {R : ℝ} (hR : R ≠ 0) :
    inversionNeighbors P l p R = inversionNeighbors P l p 1 := by
  ext q
  rw [mem_inversionNeighbors_iff hR, mem_inversionNeighbors_iff one_ne_zero]

/-- If `p` and `q` define a bichromatic Voronoi wall of `(P, l)`, then `q` is returned by the
inversion method on `p` (for any nonzero radius `R`). -/
theorem mem_inversionNeighbors_of_isBichromaticWallPair {P : Finset (Point d)} {l : Point d → C}
    {p q : Point d} {R : ℝ} (hR : R ≠ 0) (hw : IsBichromaticWallPair P l p q) :
    q ∈ inversionNeighbors P l p R := by
  rw [isBichromaticWallPair_iff, isVoronoiWallPair_iff] at hw
  obtain ⟨⟨_, hqP, _, r, hrdist, hrstr⟩, hne_col⟩ := hw
  rw [mem_inversionNeighbors_iff hR]
  refine ⟨mem_otherClassSubset_iff.mpr ⟨hqP, hne_col.symm⟩, r, hrdist.symm, fun x hxO hxq ↦ ?_⟩
  exact hrstr x (mem_otherClassSubset_iff.mp hxO).1 (ne_of_mem_otherClassSubset hxO) hxq

/-- Every nearest enemy of `p` in `P \ P_{l(p)}` is returned by the inversion method on `p`. -/
theorem nearestEnemy_mem_inversionNeighbors {P : Finset (Point d)} {l : Point d → C}
    {p q : Point d} {R : ℝ} (hR : R ≠ 0) (hq : q ∈ nearestEnemies P l (l p) p) :
    q ∈ inversionNeighbors P l p R := by
  obtain ⟨hqP, hqne, hqmin⟩ := mem_nearestEnemies_iff.mp hq
  rw [mem_inversionNeighbors_iff hR]
  refine ⟨mem_otherClassSubset_iff.mpr ⟨hqP, hqne⟩, (1 / 2 : ℝ) • (p + q), ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    have h1 : (1 / 2 : ℝ) • (p + q) - q = -((1 / 2 : ℝ) • (q - p)) := by
      simp only [smul_add, smul_sub]
      module
    have h2 : (1 / 2 : ℝ) • (p + q) - p = (1 / 2 : ℝ) • (q - p) := by
      simp only [smul_add, smul_sub]
      module
    rw [h1, h2, norm_neg]
  · intro x hxO hxq
    obtain ⟨hxP, hxne⟩ := mem_otherClassSubset_iff.mp hxO
    have hle : dist p q ≤ dist p x := hqmin x hxP hxne
    have hnorm_le : ‖q - p‖ ≤ ‖x - p‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hle
    rw [dist_lt_dist_iff_sq]
    have hsub : dist ((1 / 2 : ℝ) • (p + q)) x ^ 2 - dist ((1 / 2 : ℝ) • (p + q)) p ^ 2 =
        ‖x - p‖ ^ 2 - ⟪x - p, q - p⟫ := by
      rw [dist_sq_sub_dist_sq_eq_sub]
      have hm : (1 / 2 : ℝ) • (p + q) - p = (1 / 2 : ℝ) • (q - p) := by
        simp only [smul_add, smul_sub]
        module
      rw [hm, inner_smul_right]
      ring
    have hcs : ⟪x - p, q - p⟫ ≤ ‖x - p‖ * ‖q - p‖ := real_inner_le_norm _ _
    have hlt : ⟪x - p, q - p⟫ < ‖x - p‖ ^ 2 := by
      by_cases heq : ⟪x - p, q - p⟫ = ‖x - p‖ ^ 2
      · exfalso
        have hpos : 0 < ‖x - p‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_otherClassSubset hxO))
        have hnorm_eq : ‖q - p‖ = ‖x - p‖ := by nlinarith [norm_nonneg (q - p)]
        have hsq_zero : ‖(x - p) - (q - p)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hnorm_eq, heq]
          ring
        have hvec : x - p = q - p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
        exact hxq (sub_left_inj.mp hvec)
      · exact lt_of_le_of_ne (by nlinarith [norm_nonneg (x - p), norm_nonneg (q - p)]) heq
    linarith

/-- For any non-monochromatic training set, the inversion method on any point `p` returns at
least one point. -/
theorem inversionNeighbors_nonempty {P : Finset (Point d)} {l : Point d → C}
    (hnm : NonMonochromatic P l) (p : Point d) {R : ℝ} (hR : R ≠ 0) :
    (inversionNeighbors P l p R).Nonempty := by
  obtain ⟨q, hq⟩ := nearestEnemies_nonempty hnm (l p) p
  exact ⟨q, nearestEnemy_mem_inversionNeighbors hR hq⟩

end InversionBridge

section BorderEquivalences

variable {d : ℕ} {C : Type*}

/-- **Exact equivalence between border points and relevant points** (Abstract and Section 1):
a training point `p ∈ P` defines a bichromatic Voronoi wall (`IsBorderPoint P l p`) if and only
if its omission from `P` misclassifies some query point `q ∈ ℝ^d` (`IsRelevantPoint P l p`).
Holds unconditionally without any general-position assumption. -/
theorem isBorderPoint_iff_isRelevantPoint {P : Finset (Point d)} {l : Point d → C}
    {p : Point d} :
    IsBorderPoint P l p ↔ IsRelevantPoint P l p := by
  classical
  rw [isBorderPoint_iff, isRelevantPoint_iff]
  constructor
  · intro h
    obtain ⟨p', hw⟩ := h
    rw [isBichromaticWallPair_iff, isVoronoiWallPair_iff] at hw
    obtain ⟨⟨hpP, hp'P, hne, r, hrdist, hrstr⟩, hcol⟩ := hw
    refine ⟨hpP, ?_⟩
    -- Perturb `r` slightly toward `p` along the segment `[r, p]`.
    let T : Finset (Point d) := P.filter fun x ↦ x ≠ p ∧ x ≠ p'
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        ∀ x ∈ T, 0 < (1 - ε) * (dist r x ^ 2 - dist r p' ^ 2) +
          ε * (dist p x ^ 2 - dist p p' ^ 2) := by
      by_cases hT : T.Nonempty
      · let g : Point d → ℝ := fun x ↦
          (dist r x ^ 2 - dist r p' ^ 2) /
            (|dist r x ^ 2 - dist r p' ^ 2| + |dist p x ^ 2 - dist p p' ^ 2| + 1)
        obtain ⟨y, hyT, hymin⟩ := T.exists_min_image g hT
        have hg_pos : ∀ x ∈ T, 0 < g x := fun x hxT ↦ by
          have ⟨hxP, hxp, hxp'⟩ := Finset.mem_filter.mp hxT
          have hlt : dist r p' < dist r x := hrdist ▸ hrstr x hxP hxp hxp'
          have hnum : 0 < dist r x ^ 2 - dist r p' ^ 2 := by
            linarith [(dist_lt_dist_iff_sq r x p').mp hlt]
          exact div_pos hnum (by positivity)
        have hg_lt1 : g y < 1 := by
          have ⟨hyP, hyp, hyp'⟩ := Finset.mem_filter.mp hyT
          have hlt : dist r p' < dist r y := hrdist ▸ hrstr y hyP hyp hyp'
          have hnum : 0 < dist r y ^ 2 - dist r p' ^ 2 := by
            linarith [(dist_lt_dist_iff_sq r y p').mp hlt]
          rw [div_lt_one (by positivity)]
          linarith [le_abs_self (dist r y ^ 2 - dist r p' ^ 2),
            abs_nonneg (dist p y ^ 2 - dist p p' ^ 2)]
        refine ⟨g y / 2, by linarith [hg_pos y hyT], by linarith, fun x hxT ↦ ?_⟩
        have hε_lt : g y / 2 < g x := by linarith [hymin x hxT, hg_pos y hyT]
        have hden : 0 < |dist r x ^ 2 - dist r p' ^ 2| + |dist p x ^ 2 - dist p p' ^ 2| + 1 := by
          positivity
        have hmul := (lt_div_iff₀ hden).mp hε_lt
        have hεpos : 0 < g y / 2 := by linarith [hg_pos y hyT]
        have h1 : (g y / 2) * (dist r x ^ 2 - dist r p' ^ 2) ≤
            (g y / 2) * |dist r x ^ 2 - dist r p' ^ 2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le
        have h2 : -(g y / 2) * (dist p x ^ 2 - dist p p' ^ 2) ≤
            (g y / 2) * |dist p x ^ 2 - dist p p' ^ 2| := by
          have := neg_le_abs (dist p x ^ 2 - dist p p' ^ 2)
          nlinarith
        nlinarith
      · exact ⟨1 / 2, by norm_num, by norm_num, fun x hxT ↦ absurd ⟨x, hxT⟩ hT⟩
    obtain ⟨ε, hε0, hε1, hεT⟩ := hε_exists
    let q : Point d := (1 - ε) • r + ε • p
    have hq_p_lt_p' : dist q p < dist q p' := by
      rw [dist_lt_dist_iff_sq]
      have h0 := dist_sq_sub_dist_sq_combo r p p' p ε
      rw [hrdist, dist_self, zero_pow two_ne_zero, sub_self, sub_zero] at h0
      have hpp' : 0 < dist p p' ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
      nlinarith
    have hq_p'_lt : ∀ x ∈ P, x ≠ p → x ≠ p' → dist q p' < dist q x := by
      intro x hxP hxp hxp'
      rw [dist_lt_dist_iff_sq]
      have h0 := dist_sq_sub_dist_sq_combo r p x p' ε
      have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxP, hxp, hxp'⟩
      linarith [hεT x hxT]
    refine ⟨q, hasUniqueNN_iff.mpr ⟨hpP, fun x hxP hxp ↦ ?_⟩,
      p', hasUniqueNN_iff.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hp'P⟩, ?_⟩, hcol⟩
    · by_cases hxp' : x = p'
      · exact hxp' ▸ hq_p_lt_p'
      · exact hq_p_lt_p'.trans (hq_p'_lt x hxP hxp hxp')
    · intro x hxE hxp'
      obtain ⟨hxp, hxP⟩ := Finset.mem_erase.mp hxE
      exact hq_p'_lt x hxP hxp hxp'
  · rintro ⟨hpP, q, hqU, p', hp'U, hcol⟩
    obtain ⟨_, hq_unique⟩ := hasUniqueNN_iff.mp hqU
    obtain ⟨hp'E, hq_erase⟩ := hasUniqueNN_iff.mp hp'U
    obtain ⟨hp'ne, hp'P⟩ := Finset.mem_erase.mp hp'E
    -- Move along `[q, p']` until equidistant to `p` and `p'`; every other site stays strictly
    -- farther than `p'` along the entire segment `[q, p']`.
    have hqp_lt : dist q p < dist q p' := hq_unique p' hp'P hp'ne
    have hnum_pos : 0 < dist q p' ^ 2 - dist q p ^ 2 := by
      linarith [(dist_lt_dist_iff_sq q p' p).mp hqp_lt]
    have hden_pos : 0 < dist p' p ^ 2 + (dist q p' ^ 2 - dist q p ^ 2) := by
      have : 0 < dist p' p ^ 2 := sq_pos_of_pos (dist_pos.mpr hp'ne)
      linarith
    let t : ℝ := (dist q p' ^ 2 - dist q p ^ 2) / (dist p' p ^ 2 + (dist q p' ^ 2 - dist q p ^ 2))
    have ht0 : 0 < t := div_pos hnum_pos hden_pos
    have ht1 : t < 1 := by
      rw [div_lt_one hden_pos]
      have : 0 < dist p' p ^ 2 := sq_pos_of_pos (dist_pos.mpr hp'ne)
      linarith
    let r : Point d := (1 - t) • q + t • p'
    refine ⟨p', isBichromaticWallPair_iff.mpr ⟨isVoronoiWallPair_iff.mpr
      ⟨hpP, hp'P, hp'ne.symm, r, ?_, ?_⟩, hcol⟩⟩
    · rw [dist_eq_dist_iff_sq]
      have h0 := dist_sq_sub_dist_sq_combo q p' p p' t
      rw [dist_self, zero_pow two_ne_zero, sub_zero] at h0
      have hden_ne : dist p' p ^ 2 + (dist q p' ^ 2 - dist q p ^ 2) ≠ 0 := ne_of_gt hden_pos
      have hcalc :
          (1 - t) * (dist q p ^ 2 - dist q p' ^ 2) + t * dist p' p ^ 2 = 0 := by
        simp only [t]
        field_simp [hden_ne]
        ring
      linarith
    · intro x hxP hxp hxp'
      have hreq : dist r p = dist r p' := by
        rw [dist_eq_dist_iff_sq]
        have h0 := dist_sq_sub_dist_sq_combo q p' p p' t
        rw [dist_self, zero_pow two_ne_zero, sub_zero] at h0
        have hden_ne : dist p' p ^ 2 + (dist q p' ^ 2 - dist q p ^ 2) ≠ 0 := ne_of_gt hden_pos
        have hcalc :
            (1 - t) * (dist q p ^ 2 - dist q p' ^ 2) + t * dist p' p ^ 2 = 0 := by
          simp only [t]
          field_simp [hden_ne]
          ring
        linarith
      rw [hreq, dist_lt_dist_iff_sq]
      have h0 := dist_sq_sub_dist_sq_combo q p' x p' t
      rw [dist_self, zero_pow two_ne_zero, sub_zero] at h0
      have hq_lt : dist q p' < dist q x := hq_erase x (Finset.mem_erase.mpr ⟨hxp, hxP⟩) hxp'
      have hq_sq : dist q p' ^ 2 < dist q x ^ 2 := (dist_lt_dist_iff_sq q x p').mp hq_lt
      have hp'x_pos : 0 < dist p' x ^ 2 := sq_pos_of_pos (dist_pos.mpr hxp'.symm)
      nlinarith

/-- Every strict Voronoi wall pair `IsVoronoiWallPair P p p'` produces a Voronoi wall whose
affine span is the entire `(d - 1)`-dimensional perpendicular bisector `perpBisector p p'`. -/
theorem affineSpan_voronoiWall_eq_perpBisector {P : Finset (Point d)} {p p' : Point d}
    (hw : IsVoronoiWallPair P p p') :
    affineSpan ℝ (voronoiWall P p p') = AffineSubspace.perpBisector p p' := by
  obtain ⟨hpP, hp'P, hne, q, hqdist, hqstr⟩ := isVoronoiWallPair_iff.mp hw
  apply le_antisymm
  · rw [affineSpan_le]
    intro y hy
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact ((mem_voronoiWall_iff hpP hp'P).mp hy).1
  · intro y hy
    have hq_mem : q ∈ voronoiWall P p p' := by
      rw [mem_voronoiWall_iff hpP hp'P]
      refine ⟨hqdist, fun x hx ↦ ?_⟩
      by_cases hxp : x = p
      · simp [hxp]
      · by_cases hxp' : x = p'
        · simp [hxp', hqdist]
        · exact (hqstr x hx hxp hxp').le
    -- Move a tiny step `ε > 0` from `q` toward `y` along `perpBisector p p'`.
    have hydist : dist y p = dist y p' := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hy
    classical
    let T : Finset (Point d) := P.filter fun x ↦ x ≠ p ∧ x ≠ p'
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ T, 0 < (1 - ε) * (dist q x ^ 2 - dist q p ^ 2) +
          ε * (dist y x ^ 2 - dist y p ^ 2) := by
      by_cases hT : T.Nonempty
      · let g : Point d → ℝ := fun x ↦
          (dist q x ^ 2 - dist q p ^ 2) /
            (|dist q x ^ 2 - dist q p ^ 2| + |dist y x ^ 2 - dist y p ^ 2| + 1)
        obtain ⟨z, hzT, hzmin⟩ := T.exists_min_image g hT
        have hg_pos : ∀ x ∈ T, 0 < g x := fun x hxT ↦ by
          have ⟨hxP, hxp, hxp'⟩ := Finset.mem_filter.mp hxT
          have hnum : 0 < dist q x ^ 2 - dist q p ^ 2 := by
            linarith [(dist_lt_dist_iff_sq q x p).mp (hqstr x hxP hxp hxp')]
          exact div_pos hnum (by positivity)
        refine ⟨g z / 2, by linarith [hg_pos z hzT], fun x hxT ↦ ?_⟩
        have hε_lt : g z / 2 < g x := by linarith [hzmin x hxT, hg_pos z hzT]
        have hden : 0 < |dist q x ^ 2 - dist q p ^ 2| + |dist y x ^ 2 - dist y p ^ 2| + 1 := by
          positivity
        have hmul := (lt_div_iff₀ hden).mp hε_lt
        have hεpos : 0 < g z / 2 := by linarith [hg_pos z hzT]
        have h1 : (g z / 2) * (dist q x ^ 2 - dist q p ^ 2) ≤
            (g z / 2) * |dist q x ^ 2 - dist q p ^ 2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le
        have h2 : -(g z / 2) * (dist y x ^ 2 - dist y p ^ 2) ≤
            (g z / 2) * |dist y x ^ 2 - dist y p ^ 2| := by
          have := neg_le_abs (dist y x ^ 2 - dist y p ^ 2)
          nlinarith
        nlinarith
      · exact ⟨1, by norm_num, fun x hxT ↦ absurd ⟨x, hxT⟩ hT⟩
    obtain ⟨ε, hε0, hεT⟩ := hε_exists
    let z : Point d := (1 - ε) • q + ε • y
    have hz_wall : z ∈ voronoiWall P p p' := by
      rw [mem_voronoiWall_iff hpP hp'P]
      have hzdist : dist z p = dist z p' := by
        rw [dist_eq_dist_iff_sq]
        have h0 := dist_sq_sub_dist_sq_combo q y p' p ε
        rw [hqdist, hydist] at h0
        linarith
      refine ⟨hzdist, fun x hxP ↦ ?_⟩
      by_cases hxp : x = p
      · simp [hxp]
      · by_cases hxp' : x = p'
        · simp [hxp', hzdist]
        · rw [dist_le_dist_iff_sq]
          have h0 := dist_sq_sub_dist_sq_combo q y x p ε
          linarith [hεT x (Finset.mem_filter.mpr ⟨hxP, hxp, hxp'⟩)]
    have hy_eq : y = AffineMap.lineMap q z (ε⁻¹) := by
      simp only [AffineMap.lineMap_apply_module, z, smul_add, smul_smul]
      have hεne : ε ≠ 0 := ne_of_gt hε0
      have h1 : (1 - ε⁻¹) • q + (ε⁻¹ * (1 - ε)) • q = (0 : ℝ) • q := by
        rw [← add_smul]
        congr 1
        field_simp [hεne]
        ring
      have h2 : (ε⁻¹ * ε) • y = y := by
        rw [inv_mul_cancel₀ hεne, one_smul]
      rw [← add_assoc, h1, zero_smul, zero_add, h2]
    rw [hy_eq]
    exact AffineMap.lineMap_mem ε⁻¹
      (subset_affineSpan ℝ _ hq_mem) (subset_affineSpan ℝ _ hz_wall)

/-- Exact equivalence between strict empty-ball pairs (`IsVoronoiWallPair P p p'`) and
full-dimensional `(d - 1)`-dimensional Voronoi walls (`affineSpan ℝ (voronoiWall P p p') =
AffineSubspace.perpBisector p p'`, `main.tex:328`), valid in every Euclidean dimension `d : ℕ`. -/
theorem isVoronoiWallPair_iff_affineSpan_voronoiWall {P : Finset (Point d)} {p p' : Point d} :
    IsVoronoiWallPair P p p' ↔
      p ∈ P ∧ p' ∈ P ∧ p ≠ p' ∧
        affineSpan ℝ (voronoiWall P p p') = AffineSubspace.perpBisector p p' := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have h := isVoronoiWallPair_iff.mp hw
    exact ⟨h.1, h.2.1, h.2.2.1, affineSpan_voronoiWall_eq_perpBisector hw⟩
  · rintro ⟨hpP, hp'P, hne, hspan⟩
    classical
    let T : Finset (Point d) := P.filter fun x ↦ x ≠ p ∧ x ≠ p'
    have hwall_ne : (voronoiWall P p p').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hm : midpoint ℝ p p' ∈ AffineSubspace.perpBisector p p' :=
        AffineSubspace.midpoint_mem_perpBisector p p'
      rw [← hspan, hempty] at hm
      have hm' : midpoint ℝ p p' ∈ ((⊥ : AffineSubspace ℝ (Point d)) : Set (Point d)) := by
        simpa using SetLike.mem_coe.mpr hm
      simp at hm'
    -- Each `x ∈ T` admits a witness `q_x ∈ voronoiWall P p p'` strictly farther from `x` than `p`.
    have hex_x : ∀ x ∈ T, ∃ q ∈ voronoiWall P p p', dist q p < dist q x := by
      intro x hxT
      have ⟨hxP, hxp, hxp'⟩ := Finset.mem_filter.mp hxT
      by_contra hno
      push Not at hno
      have hsub : AffineSubspace.perpBisector p p' ≤ AffineSubspace.perpBisector p x := by
        rw [← hspan, affineSpan_le]
        intro q hq
        rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
        have hqle := ((mem_voronoiWall_iff hpP hp'P).mp hq).2 x hxP
        exact le_antisymm hqle (hno q hq)
      have hm : midpoint ℝ p p' ∈ AffineSubspace.perpBisector p x :=
        hsub (AffineSubspace.midpoint_mem_perpBisector p p')
      have hmdist : dist (midpoint ℝ p p') p = dist (midpoint ℝ p p') x :=
        AffineSubspace.mem_perpBisector_iff_dist_eq.mp hm
      let u : Point d := p' - p
      have hu0 : u ≠ 0 := sub_ne_zero.mpr hne.symm
      have hunorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      let t : ℝ := ⟪x - p, u⟫ / ‖u‖ ^ 2
      let v : Point d := (x - p) - t • u
      have hv_orth : ⟪u, v⟫ = 0 := by
        rw [show v = (x - p) - t • u from rfl, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm (x - p) u]
        simp only [t]
        field_simp [ne_of_gt hunorm]
        ring
      have hmv_mem : midpoint ℝ p p' + v ∈ AffineSubspace.perpBisector p p' := by
        rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_eq_dist_iff_sq]
        have h1 := dist_sq_sub_dist_sq_eq (midpoint ℝ p p' + v) p p'
        have h0 := dist_sq_sub_dist_sq_eq (midpoint ℝ p p') p p'
        have hm_eq : dist (midpoint ℝ p p') p ^ 2 = dist (midpoint ℝ p p') p' ^ 2 := by
          rw [dist_midpoint_left, dist_midpoint_right]
        have hin : ⟪p - p', v⟫ = 0 := by
          rw [show p - p' = -u by simp [u], inner_neg_left, hv_orth, neg_zero]
        have hlin : ⟪p - p', midpoint ℝ p p' + v⟫ = ⟪p - p', midpoint ℝ p p'⟫ := by
          rw [inner_add_right, hin, add_zero]
        linarith
      have hmv_px : dist (midpoint ℝ p p' + v) p = dist (midpoint ℝ p p' + v) x :=
        AffineSubspace.mem_perpBisector_iff_dist_eq.mp (hsub hmv_mem)
      have hxv : ⟪x - p, v⟫ = 0 := by
        have h1 := dist_sq_sub_dist_sq_eq (midpoint ℝ p p' + v) x p
        have h0 := dist_sq_sub_dist_sq_eq (midpoint ℝ p p') x p
        have hsq1 : dist (midpoint ℝ p p' + v) x ^ 2 = dist (midpoint ℝ p p' + v) p ^ 2 := by
          rw [hmv_px]
        have hsq0 : dist (midpoint ℝ p p') x ^ 2 = dist (midpoint ℝ p p') p ^ 2 := by rw [hmdist]
        rw [inner_add_right] at h1
        linarith
      have hv0 : v = 0 := by
        have hvsq : ‖v‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          calc
            ⟪v, v⟫ = ⟪(x - p) - t • u, v⟫ := rfl
            _ = ⟪x - p, v⟫ - t * ⟪u, v⟫ := by rw [inner_sub_left, real_inner_smul_left]
            _ = 0 := by rw [hxv, hv_orth, mul_zero, sub_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvsq)
      have hx_line : x - p = t • u := sub_eq_zero.mp hv0
      have hmp_eq : midpoint ℝ p p' = (1 / 2 : ℝ) • (p + p') := by
        ext i; simp [midpoint_eq_smul_add]
      have hx_m : x - midpoint ℝ p p' = (t - 1 / 2) • u := by
        rw [hmp_eq]
        calc
          x - (1 / 2 : ℝ) • (p + p') = (x - p) - (1 / 2 : ℝ) • (p' - p) := by
            ext i; simp; ring
          _ = t • u - (1 / 2 : ℝ) • u := by rw [hx_line]
          _ = (t - 1 / 2) • u := by rw [sub_smul]
      have hp_m : p - midpoint ℝ p p' = (-1 / 2 : ℝ) • u := by
        rw [hmp_eq]
        ext i; simp [u]; ring
      have hnorm_eq : ‖x - midpoint ℝ p p'‖ = ‖p - midpoint ℝ p p'‖ := by
        simpa only [dist_eq_norm, norm_sub_rev] using hmdist.symm
      rw [hx_m, hp_m, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm_eq
      have habs : |t - 1 / 2| = |-1 / 2| := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu0) hnorm_eq
      rw [show |-1 / 2| = (1 / 2 : ℝ) by norm_num] at habs
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with ht1 | ht0
      · have ht : t = 1 := by linarith
        apply hxp'
        calc
          x = p + (x - p) := by abel
          _ = p + (1 : ℝ) • (p' - p) := by rw [hx_line, ht]
          _ = p' := by rw [one_smul]; abel
      · have ht : t = 0 := by linarith
        apply hxp
        calc
          x = p + (x - p) := by abel
          _ = p + (0 : ℝ) • (p' - p) := by rw [hx_line, ht]
          _ = p := by rw [zero_smul, add_zero]
    refine isVoronoiWallPair_iff.mpr ⟨hpP, hp'P, hne, ?_⟩
    by_cases hT : T.Nonempty
    · let qf : Point d → Point d := fun x ↦ if hx : x ∈ T then (hex_x x hx).choose else 0
      have hqf_wall : ∀ x ∈ T, qf x ∈ voronoiWall P p p' := fun x hx ↦ by
        simp only [qf]
        split_ifs
        exact (hex_x x hx).choose_spec.1
      have hqf_lt : ∀ x ∈ T, dist (qf x) p < dist (qf x) x := fun x hx ↦ by
        simp only [qf]
        split_ifs
        exact (hex_x x hx).choose_spec.2
      let w : ℝ := (T.card : ℝ)⁻¹
      have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
      have hw0 : 0 < w := inv_pos.mpr hTpos
      have hsumw : ∑ _x ∈ T, w = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hTpos)]
      let q : Point d := ∑ x ∈ T, w • qf x
      have hdiff_eq : ∀ z : Point d, dist q z ^ 2 - dist q p ^ 2 =
          ∑ x ∈ T, w * (dist (qf x) z ^ 2 - dist (qf x) p ^ 2) := fun z ↦ by
        rw [dist_sq_sub_dist_sq_eq]
        have hinner : ⟪z - p, q⟫ = ∑ x ∈ T, w * ⟪z - p, qf x⟫ := by
          simp only [q, inner_sum, inner_smul_right]
        have hconst : ‖z‖ ^ 2 - ‖p‖ ^ 2 = ∑ _x ∈ T, w * (‖z‖ ^ 2 - ‖p‖ ^ 2) := by
          rw [← Finset.sum_mul, hsumw, one_mul]
        rw [hinner, hconst, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dist_sq_sub_dist_sq_eq]
        ring
      have hqdist : dist q p = dist q p' := by
        rw [dist_eq_dist_iff_sq]
        have h0 := hdiff_eq p'
        have hzero : ∑ x ∈ T, w * (dist (qf x) p' ^ 2 - dist (qf x) p ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hmem := ((mem_voronoiWall_iff hpP hp'P).mp (hqf_wall x hx)).1
          rw [hmem, sub_self, mul_zero]
        linarith
      refine ⟨q, hqdist, fun z hzP hzp hzp' ↦ ?_⟩
      have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hzP, hzp, hzp'⟩
      rw [dist_lt_dist_iff_sq]
      have h0 := hdiff_eq z
      have hnonneg : ∀ x ∈ T, 0 ≤ w * (dist (qf x) z ^ 2 - dist (qf x) p ^ 2) := fun x hx ↦ by
        have hle := ((mem_voronoiWall_iff hpP hp'P).mp (hqf_wall x hx)).2 z hzP
        have hsq : dist (qf x) p ^ 2 ≤ dist (qf x) z ^ 2 := (dist_le_dist_iff_sq _ _ _).mp hle
        exact mul_nonneg hw0.le (by linarith)
      have hzpos : 0 < w * (dist (qf z) z ^ 2 - dist (qf z) p ^ 2) := by
        have hsq : dist (qf z) p ^ 2 < dist (qf z) z ^ 2 :=
          (dist_lt_dist_iff_sq _ _ _).mp (hqf_lt z hzT)
        exact mul_pos hw0 (by linarith)
      have hsum_pos : 0 < ∑ x ∈ T, w * (dist (qf x) z ^ 2 - dist (qf x) p ^ 2) :=
        Finset.sum_pos' hnonneg ⟨z, hzT, hzpos⟩
      linarith
    · obtain ⟨q, hq⟩ := hwall_ne
      have hqdist := ((mem_voronoiWall_iff hpP hp'P).mp hq).1
      refine ⟨q, hqdist, fun z hzP hzp hzp' ↦ ?_⟩
      exact absurd ⟨z, Finset.mem_filter.mpr ⟨hzP, hzp, hzp'⟩⟩ hT

/-- Under general position (every subset of `P` with at most `d + 1` points is affinely
independent, and no `d + 2` points of `P` are cospherical), weak and strict border points
coincide. -/
theorem isWeakBorderPoint_iff_isBorderPoint_of_generalPosition {P : Finset (Point d)}
    {l : Point d → C}
    (haff : ∀ S : Finset (Point d), S ⊆ P → S.card ≤ d + 1 →
      AffineIndependent ℝ ((↑) : S → Point d))
    (hsph : ∀ S : Finset (Point d), S ⊆ P →
      EuclideanGeometry.Cospherical (S : Set (Point d)) → S.card ≤ d + 1)
    {p : Point d} :
    IsWeakBorderPoint P l p ↔ IsBorderPoint P l p := by
  refine ⟨?_, IsBorderPoint.isWeakBorderPoint⟩
  intro hweak
  obtain ⟨hpP, p', hp'P, hcol, r, hr⟩ := isWeakBorderPoint_iff.mp hweak
  have hpp' : p ≠ p' := fun h ↦ hcol (congrArg l h)
  have ⟨hrdist, hrmin⟩ := (mem_voronoiWall_iff hpP hp'P).mp hr
  classical
  let S : Finset (Point d) := P.filter fun x ↦ dist r x = dist r p
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hScosph : EuclideanGeometry.Cospherical (S : Set (Point d)) := by
    refine ⟨r, dist r p, fun x hx ↦ ?_⟩
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    simpa only [dist_comm] using (Finset.mem_filter.mp hxS).2
  have hScard : S.card ≤ d + 1 := hsph S hSP hScosph
  have hSaff : AffineIndependent ℝ ((↑) : S → Point d) := haff S hSP hScard
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpP, rfl⟩
  have hp'S : p' ∈ S := Finset.mem_filter.mpr ⟨hp'P, hrdist.symm⟩
  -- Because `S` is affinely independent, `{x - p | x ∈ S \ {p}}` is linearly independent, so
  -- there exists `u ∈ ℝ^d` with `⟪u, p' - p⟫ = 0` and `⟪u, x - p⟫ < 0` for `x ∈ S \ {p, p'}`.
  let idx : S := ⟨p, hpS⟩
  have hlin : LinearIndependent ℝ (fun i : {j : S // j ≠ idx} ↦ (i.1.1 : Point d) - p) := by
    simpa only [vsub_eq_sub, idx] using
      (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : S → Point d) idx).mp hSaff
  -- Map `u ↦ (i ↦ ⟪u, i - p⟫)` is surjective via linear independence; build `u` on the span.
  let bFun : {j : S // j ≠ idx} → Point d := fun i ↦ i.1.1 - p
  let target : {j : S // j ≠ idx} → ℝ := fun i ↦ if i.1.1 = p' then 0 else -1
  let f : Submodule.span ℝ (Set.range bFun) →ₗ[ℝ] ℝ :=
    (Module.Basis.span hlin).constr ℝ target
  -- Extend `f` to `Point d →ₗ[ℝ] ℝ` via orthogonal projection onto the finite-dimensional span.
  let W : Submodule ℝ (Point d) := Submodule.span ℝ (Set.range bFun)
  let fFull : Point d →ₗ[ℝ] ℝ := f.comp W.orthogonalProjectionOnto.toLinearMap
  let fCont : Point d →L[ℝ] ℝ := fFull.toContinuousLinearMap
  let u : Point d := (InnerProductSpace.toDual ℝ (Point d)).symm fCont
  have hu_apply : ∀ i : {j : S // j ≠ idx}, ⟪u, bFun i⟫ = target i := by
    intro i
    have hmem : bFun i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have h1 : ⟪u, bFun i⟫ = fCont (bFun i) := by
      change (InnerProductSpace.toDual ℝ (Point d)) u (bFun i) = fCont (bFun i)
      simp [u]
    rw [h1]
    change f (W.orthogonalProjectionOnto (bFun i)) = target i
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨bFun i, hmem⟩]
    have hbasis : (⟨bFun i, hmem⟩ : W) = Module.Basis.span hlin i := by
      exact Subtype.ext (by simp [Module.Basis.span_apply, bFun])
    rw [hbasis]
    exact Module.Basis.constr_basis (Module.Basis.span hlin) ℝ target i
  have hu_p' : ⟪u, p' - p⟫ = 0 := by
    let ip' : {j : S // j ≠ idx} := ⟨⟨p', hp'S⟩, fun h ↦ hpp' (congrArg Subtype.val h).symm⟩
    simpa only [bFun, target, ip', ite_true] using hu_apply ip'
  have hu_other : ∀ x ∈ S, x ≠ p → x ≠ p' → ⟪u, x - p⟫ = -1 := by
    intro x hxS hxp hxp'
    let ix : {j : S // j ≠ idx} := ⟨⟨x, hxS⟩, fun h ↦ hxp (congrArg Subtype.val h)⟩
    have h := hu_apply ix
    simpa [bFun, target, ix, hxp'] using h
  -- Perturb `r` to `r' = r + ε • u` for sufficiently small `ε > 0`.
  let T : Finset (Point d) := P.filter fun x ↦ dist r p < dist r x
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ T, 0 < (dist r x ^ 2 - dist r p ^ 2) - 2 * ε * ⟪x - p, u⟫ := by
    by_cases hT : T.Nonempty
    · let g : Point d → ℝ := fun x ↦
        (dist r x ^ 2 - dist r p ^ 2) / (2 * |⟪x - p, u⟫| + 1)
      obtain ⟨y, hyT, hymin⟩ := T.exists_min_image g hT
      have hg_pos : ∀ x ∈ T, 0 < g x := fun x hxT ↦ by
        have hlt : dist r p < dist r x := (Finset.mem_filter.mp hxT).2
        have hnum : 0 < dist r x ^ 2 - dist r p ^ 2 := by
          linarith [(dist_lt_dist_iff_sq r x p).mp hlt]
        exact div_pos hnum (by positivity)
      refine ⟨g y / 2, by linarith [hg_pos y hyT], fun x hxT ↦ ?_⟩
      have hε_lt : g y / 2 < g x := by linarith [hymin x hxT, hg_pos y hyT]
      have hden : 0 < 2 * |⟪x - p, u⟫| + 1 := by positivity
      have hmul := (lt_div_iff₀ hden).mp hε_lt
      have hεpos : 0 < g y / 2 := by linarith [hg_pos y hyT]
      have hle : 2 * (g y / 2) * ⟪x - p, u⟫ ≤ 2 * (g y / 2) * |⟪x - p, u⟫| := by
        have := le_abs_self ⟪x - p, u⟫
        nlinarith
      nlinarith
    · exact ⟨1, by norm_num, fun x hxT ↦ absurd ⟨x, hxT⟩ hT⟩
  obtain ⟨ε, hε0, hεT⟩ := hε_exists
  let r' : Point d := r + ε • u
  have hshift : ∀ x : Point d,
      dist r' x ^ 2 - dist r' p ^ 2 = (dist r x ^ 2 - dist r p ^ 2) - 2 * ε * ⟪x - p, u⟫ := by
    intro x
    rw [dist_sq_sub_dist_sq_eq, dist_sq_sub_dist_sq_eq r]
    simp only [r', inner_add_right, inner_smul_right]
    ring
  refine isBorderPoint_iff.mpr ⟨p', isBichromaticWallPair_iff.mpr
    ⟨isVoronoiWallPair_iff.mpr ⟨hpP, hp'P, hpp', r', ?_, ?_⟩, hcol⟩⟩
  · rw [dist_eq_dist_iff_sq]
    have h0 := hshift p'
    rw [real_inner_comm u (p' - p), hu_p', hrdist] at h0
    linarith
  · intro x hxP hxp hxp'
    rw [dist_lt_dist_iff_sq]
    have h0 := hshift x
    rcases lt_or_eq_of_le (hrmin x hxP) with hlt | heq
    · linarith [hεT x (Finset.mem_filter.mpr ⟨hxP, hlt⟩)]
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxP, heq.symm⟩
      rw [← heq, real_inner_comm u (x - p), hu_other x hxS hxp hxp'] at h0
      linarith

end BorderEquivalences

end Papers.arxiv_2203_03567

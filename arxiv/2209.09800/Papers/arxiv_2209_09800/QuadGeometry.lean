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

public import Papers.arxiv_2209_09800.PlaneFaces
public import Papers.arxiv_2209_09800.PlanarGeometry

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.InteriorSector

/-!
# Quadrilateral Geometry for `F = 1`: Rhombus Diagonals

Geometric lemmas for quadrilateral inner faces of $2$-connected matchstick drawings in
Jérémy Lavollée and Konrad Swanepoel, *A Tight Bound for the Number of Edges of Matchstick Graphs*
(`arXiv:2209.09800`, `main.tex`), proved under standard Lean axioms:

- **Rhombus diagonal augmentation when `F = 1` and a quadrilateral vertex is interior**:
  `exists_matchstick_sup_diag_of_quad_interior_vertex` (`main.tex:223–226`).

## Main declarations

- `Papers.arxiv_2209_09800.exists_matchstick_sup_diag_of_quad_interior_vertex`

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Claim `\label{Fgeq2}` (`main.tex:223–226`): $F = 1$ interior-vertex $60^\circ/120^\circ$ rhombus
  diagonal insertion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph Topology
open scoped EuclideanGeometry Real unitInterval

/-! ### 1. Equilateral Simple 4-Gons Are Strictly Convex Rhombuses -/

section RhombusGeometry

private lemma dist_eq_one_sq {x y : EuclideanSpace ℝ (Fin 2)} (h : Dist.dist x y = 1) :
    (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 1 := by
  have h1 : ‖y - x‖ ^ 2 = 1 := by rw [← dist_eq_norm, _root_.dist_comm, h, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using h1

private lemma rhombus_opposite_sum_eq {x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)}
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h01 : Dist.dist x₀ x₁ = 1) (h12 : Dist.dist x₁ x₂ = 1)
    (h23 : Dist.dist x₂ x₃ = 1) (h30 : Dist.dist x₃ x₀ = 1) :
    x₀ + x₂ = x₁ + x₃ := by
  have s01 := dist_eq_one_sq h01
  have s12 := dist_eq_one_sq h12
  have s23 := dist_eq_one_sq h23
  have s30 := dist_eq_one_sq h30
  let d₀ := x₂ 0 - x₀ 0
  let d₁ := x₂ 1 - x₀ 1
  let u₀ := x₁ 0 - (x₀ 0 + x₂ 0) / 2
  let u₁ := x₁ 1 - (x₀ 1 + x₂ 1) / 2
  let v₀ := x₃ 0 - (x₀ 0 + x₂ 0) / 2
  let v₁ := x₃ 1 - (x₀ 1 + x₂ 1) / 2
  have hud : u₀ * d₀ + u₁ * d₁ = 0 := by
    dsimp [d₀, d₁, u₀, u₁]; linear_combination (s01 - s12) / 2
  have hvd : v₀ * d₀ + v₁ * d₁ = 0 := by
    dsimp [d₀, d₁, v₀, v₁]; linear_combination (s30 - s23) / 2
  have huv_norm : u₀ ^ 2 + u₁ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
    dsimp [u₀, u₁, v₀, v₁]; linear_combination (s01 + s12 - s23 - s30) / 2
  have hdet0 : (u₀ * v₁ - u₁ * v₀) * d₀ = 0 := by linear_combination v₁ * hud - u₁ * hvd
  have hdet1 : (u₀ * v₁ - u₁ * v₀) * d₁ = 0 := by linear_combination -v₀ * hud + u₀ * hvd
  have hd_ne : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact h02 (PiLp.ext fun i ↦ by
      fin_cases i
      · exact (sub_eq_zero.mp hnot.1).symm
      · exact (sub_eq_zero.mp hnot.2).symm)
  have hdet : u₀ * v₁ - u₁ * v₀ = 0 :=
    hd_ne.elim (fun h ↦ (mul_eq_zero.mp hdet0).resolve_right h)
      (fun h ↦ (mul_eq_zero.mp hdet1).resolve_right h)
  have hid : ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) * ((u₀ + v₀) ^ 2 + (u₁ + v₁) ^ 2) =
      (u₀ ^ 2 + u₁ ^ 2 - (v₀ ^ 2 + v₁ ^ 2)) ^ 2 + 4 * (u₀ * v₁ - u₁ * v₀) ^ 2 := by ring
  rw [huv_norm, sub_self, hdet] at hid
  norm_num at hid
  have hne13 : (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 ≠ 0 := by
    intro h0
    have hsq0 : (u₀ - v₀) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u₁ - v₁)]) (sq_nonneg _)
    have hsq1 : (u₁ - v₁) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u₀ - v₀)]) (sq_nonneg _)
    have he0 : u₀ - v₀ = 0 := sq_eq_zero_iff.mp hsq0
    have he1 : u₁ - v₁ = 0 := sq_eq_zero_iff.mp hsq1
    exact h13 (PiLp.ext fun i ↦ by
      fin_cases i
      · change x₁ 0 = x₃ 0; dsimp [u₀, v₀] at he0; linarith
      · change x₁ 1 = x₃ 1; dsimp [u₁, v₁] at he1; linarith)
  have hplus : (u₀ + v₀) ^ 2 + (u₁ + v₁) ^ 2 = 0 := hid.resolve_left hne13
  have hsqp0 : (u₀ + v₀) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (u₁ + v₁)]) (sq_nonneg _)
  have hsqp1 : (u₁ + v₁) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (u₀ + v₀)]) (sq_nonneg _)
  have hp0 : u₀ + v₀ = 0 := sq_eq_zero_iff.mp hsqp0
  have hp1 : u₁ + v₁ = 0 := sq_eq_zero_iff.mp hsqp1
  exact PiLp.ext fun i ↦ by
    simp only [PiLp.add_apply]
    fin_cases i
    · change x₀ 0 + x₂ 0 = x₁ 0 + x₃ 0; dsimp [u₀, v₀] at hp0; linarith
    · change x₀ 1 + x₂ 1 = x₁ 1 + x₃ 1; dsimp [u₁, v₁] at hp1; linarith

private lemma exists_lexMin_fin {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    ∃ k_min : Fin n, ∀ k : Fin n,
      (poly k_min).re ≤ (poly k).re ∧
        ((poly k).re = (poly k_min).re → (poly k_min).im ≤ (poly k).im) := by
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun k : Fin n ↦ (poly k).re)
    Finset.univ_nonempty
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ (poly k).re = (poly a).re)
  have hS₁ : S₁.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  obtain ⟨k_min, hk_min, hk_im⟩ := S₁.exists_min_image (fun k : Fin n ↦ (poly k).im) hS₁
  have hre : (poly k_min).re = (poly a).re := (Finset.mem_filter.mp hk_min).2
  refine ⟨k_min, fun k ↦ ⟨hre ▸ ha k (Finset.mem_univ k), fun hk ↦ hk_im k ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans hre⟩

private lemma im_div_planeToComplexL2 (u v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplexL2 v / planeToComplexL2 u).im =
      stdPlaneOrientation.areaForm u v / Complex.normSq (planeToComplexL2 u) := by
  rw [Complex.div_im, stdPlaneOrientation_areaForm_apply, planeToComplexL2_re,
    planeToComplexL2_im, planeToComplexL2_re, planeToComplexL2_im]
  ring

private lemma quad_interiorAngle_and_diag_aux {n : ℕ} (hn : n = 4)
    {polyR : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpos : (polyR.map planeToComplexL2).IsPositivelyOriented)
    (hinj : Function.Injective polyR)
    (hd : ∀ j : Fin n, Dist.dist (polyR j) (polyR (finRotate n j)) = 1)
    (i : Fin n) :
    (0 < (polyR.map planeToComplexL2).interiorAngle i ∧
      (polyR.map planeToComplexL2).interiorAngle i < π) ∧
      (∀ k : Fin n,
        openSegment ℝ (polyR k) (polyR (finRotate n (finRotate n k))) ⊆
          polyR.openEnclosedRegion) ∧
      ((polyR.map planeToComplexL2).interiorAngle i = 2 * π / 3 →
        Dist.dist (polyR i) (polyR (finRotate n (finRotate n i))) = 1) ∧
      ((polyR.map planeToComplexL2).interiorAngle i = π / 3 →
        Dist.dist (polyR (finRotate n i)) (polyR ((finRotate n).symm i)) = 1) := by
  subst hn
  have hsum : polyR 0 + polyR 2 = polyR 1 + polyR 3 :=
    rhombus_opposite_sum_eq (hinj.ne (by decide)) (hinj.ne (by decide))
      (by simpa [show finRotate 4 0 = 1 by decide] using hd 0)
      (by simpa [show finRotate 4 1 = 2 by decide] using hd 1)
      (by simpa [show finRotate 4 2 = 3 by decide] using hd 2)
      (by simpa [show finRotate 4 3 = 0 by decide] using hd 3)
  let polyC : Polygon ℂ 4 := polyR.map planeToComplexL2
  have h2_eq : ∀ c : Fin 2, polyR 2 c = polyR 1 c + polyR 3 c - polyR 0 c := fun c ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x c) hsum
    simp only [PiLp.add_apply] at h; linarith
  have hrot_area : ∀ k : Fin 4,
      stdPlaneOrientation.areaForm (polyR (finRotate 4 k) - polyR k)
        (polyR ((finRotate 4).symm k) - polyR k) =
        stdPlaneOrientation.areaForm (polyR 1 - polyR 0) (polyR 3 - polyR 0) := fun k ↦ by
    have hsymm : (finRotate 4).symm 0 = 3 ∧ (finRotate 4).symm 1 = 0 ∧
        (finRotate 4).symm 2 = 1 ∧ (finRotate 4).symm 3 = 2 := by decide
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
        show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide, hsymm] <;>
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, h2_eq] <;>
      ring
  have him_eq : ∀ k : Fin 4,
      (polyC.inVec k / polyC.outVec k).im =
        stdPlaneOrientation.areaForm (polyR 1 - polyR 0) (polyR 3 - polyR 0) /
          Complex.normSq (polyC.outVec k) := fun k ↦ by
    have hout : polyC.outVec k = planeToComplexL2 (polyR (finRotate 4 k) - polyR k) := by
      simp [Polygon.outVec_def, polyC]
    have hin : polyC.inVec k = planeToComplexL2 (polyR ((finRotate 4).symm k) - polyR k) := by
      simp [Polygon.inVec_def, polyC]
    rw [hin, hout, im_div_planeToComplexL2, hrot_area k]
  obtain ⟨k_min, hk_min⟩ := exists_lexMin_fin polyC
  have hlex_pos := hpos.im_div_pos_of_lexMin hk_min
  rw [him_eq k_min] at hlex_pos
  have harea_pos : 0 < stdPlaneOrientation.areaForm (polyR 1 - polyR 0) (polyR 3 - polyR 0) :=
    (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr (hpos.isSimple.outVec_ne_zero k_min))).mp
      hlex_pos
  have him_i : 0 < (polyC.inVec i / polyC.outVec i).im := by
    rw [him_eq i]
    exact div_pos harea_pos (Complex.normSq_pos.mpr (hpos.isSimple.outVec_ne_zero i))
  have hang_ioo : 0 < polyC.interiorAngle i ∧ polyC.interiorAngle i < π := by
    rw [Polygon.interiorAngle_def, Polygon.ccwAngle_mem_Ioo_pi_iff]
    exact him_i
  have harea_pos' : 0 < ((polyR 1 0 - polyR 0 0) * (polyR 3 1 - polyR 0 1) -
      (polyR 1 1 - polyR 0 1) * (polyR 3 0 - polyR 0 0)) := by
    simpa only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] using harea_pos
  have hstrict : polyR.IsStrictlyPosConvex stdPlaneOrientation := by
    refine ⟨by omega, fun j k hkj hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hkj hkr ⊢
    all_goals try exact (hkj rfl).elim
    all_goals try exact (hkr (by decide)).elim
    all_goals
      simp only [show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
        show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, h2_eq]
    all_goals
      (refine lt_of_lt_of_eq harea_pos' ?_; ring)
  have hopen_eq : polyR.openEnclosedRegion =
      ⋂ j : Fin 4, polyR.openEdgeHalfPlane stdPlaneOrientation j := by
    rw [← hstrict.isSimple.interior_enclosedRegion, hstrict.enclosedRegion_eq_hull,
      hstrict.interior_hull_eq_iInter_openEdgeHalfPlane]
  have hdiags : ∀ k : Fin 4,
      openSegment ℝ (polyR k) (polyR (finRotate 4 (finRotate 4 k))) ⊆ polyR.openEnclosedRegion := by
    intro k x hx
    rw [openSegment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    dsimp only
    rw [hopen_eq, mem_iInter]
    intro j
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub]
    let k₂ : Fin 4 := finRotate 4 (finRotate 4 k)
    have hdiff : (polyR k + t • (polyR k₂ - polyR k)) - polyR j =
        (1 - t) • (polyR k - polyR j) + t • (polyR k₂ - polyR j) := by
      calc
        (polyR k + t • (polyR k₂ - polyR k)) - polyR j
            = (polyR k + t • (polyR k₂ - polyR k)) - ((1 - t) + t) • polyR j := by
              rw [sub_add_cancel, one_smul]
        _ = (1 - t) • (polyR k - polyR j) + t • (polyR k₂ - polyR j) := by module
    change 0 < stdPlaneOrientation.areaForm (polyR.edgeVec j)
      ((polyR k + t • (polyR k₂ - polyR k)) - polyR j)
    rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hnonneg : ∀ m : Fin 4,
        0 ≤ stdPlaneOrientation.areaForm (polyR.edgeVec j) (polyR m - polyR j) := fun m ↦ by
      by_cases hmj : m = j
      · subst hmj; simp
      · by_cases hmr : m = finRotate 4 j
        · subst hmr
          rw [← vsub_eq_sub, ← Polygon.edgeVec_def]
          simp
        · exact (Polygon.mem_openEdgeHalfPlane_iff.mp (hstrict.2 j m hmj hmr)).le
    have hpos_one :
        0 < stdPlaneOrientation.areaForm (polyR.edgeVec j) (polyR k - polyR j) ∨
        0 < stdPlaneOrientation.areaForm (polyR.edgeVec j) (polyR k₂ - polyR j) := by
      by_cases hkj : k ≠ j ∧ k ≠ finRotate 4 j
      · left
        have hs := hstrict.2 j k hkj.1 hkj.2
        rwa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hs
      · right
        have hk₂_ne : k₂ ≠ j ∧ k₂ ≠ finRotate 4 j := by
          dsimp only [k₂]
          revert hkj
          fin_cases k <;> fin_cases j <;> decide
        have hs := hstrict.2 j k₂ hk₂_ne.1 hk₂_ne.2
        rwa [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hs
    rcases hpos_one with hk_pos | hk₂_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hk_pos)
        (mul_nonneg ht.1.le (hnonneg k₂))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hnonneg k))
        (mul_pos ht.1 hk₂_pos)
  let u := polyC.outVec i
  let w := polyC.inVec i
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u, polyC]
    rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm, _root_.dist_comm]
    exact hd i
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w, polyC]
    rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    simpa only [Equiv.apply_symm_apply] using hd ((finRotate 4).symm i)
  have hu0 : u ≠ 0 := hpos.isSimple.outVec_ne_zero i
  let ξ := w / u
  have hξ_norm : ‖ξ‖ = 1 := by rw [norm_div, hu_norm, hw_norm, div_one]
  have hξ_exp : Complex.exp ((polyC.interiorAngle i : ℂ) * Complex.I) = ξ := by
    have h := Polygon.norm_mul_exp_ccwAngle_mul_I u w
    rw [show ‖w / u‖ = 1 from hξ_norm, Complex.ofReal_one, one_mul,
      ← Polygon.interiorAngle_def] at h
    exact h
  have hξ_re : ξ.re = Real.cos (polyC.interiorAngle i) := by
    rw [← hξ_exp, Complex.exp_ofReal_mul_I_re]
  have hns : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq ξ
    rw [Complex.normSq_apply, hξ_norm, one_pow, ← sq, ← sq] at h
    exact h
  have hd_opp : polyC.interiorAngle i = 2 * π / 3 →
      Dist.dist (polyR i) (polyR (finRotate 4 (finRotate 4 i))) = 1 := fun h23 ↦ by
    have hcos : Real.cos (2 * π / 3) = -1 / 2 := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [h23, hcos] at hξ_re
    have h1ξ : ‖1 + ξ‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, zero_add, ← sq, ← sq]
      nlinarith
    have huw_norm : ‖u + w‖ = 1 := by
      have h1 : ‖u + w‖ = ‖u‖ * ‖1 + ξ‖ := by
        rw [← norm_mul, mul_add, mul_one, show u * ξ = w by dsimp [ξ]; field_simp [hu0]]
      rw [h1, hu_norm, one_mul]
      nlinarith [norm_nonneg (1 + ξ)]
    have hvec : polyR (finRotate 4 (finRotate 4 i)) - polyR i =
        (polyR (finRotate 4 i) - polyR i) + (polyR ((finRotate 4).symm i) - polyR i) := by
      apply PiLp.ext; intro c
      simp only [PiLp.add_apply, PiLp.sub_apply]
      have hsymm : (finRotate 4).symm 0 = 3 ∧ (finRotate 4).symm 1 = 0 ∧
          (finRotate 4).symm 2 = 1 ∧ (finRotate 4).symm 3 = 2 := by decide
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
          show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide, hsymm, h2_eq] <;>
        ring
    have huw_eq : u + w = planeToComplexL2 (polyR (finRotate 4 (finRotate 4 i)) - polyR i) := by
      rw [hvec, map_add]
      simp [u, w, Polygon.outVec_def, Polygon.inVec_def, polyC]
    rw [_root_.dist_comm, dist_eq_norm, ← planeToComplexL2.norm_map, ← huw_eq, huw_norm]
  have hd_adj : polyC.interiorAngle i = π / 3 →
      Dist.dist (polyR (finRotate 4 i)) (polyR ((finRotate 4).symm i)) = 1 := fun h13 ↦ by
    rw [h13, Real.cos_pi_div_three] at hξ_re
    have h1ξ : ‖ξ - 1‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero, ← sq, ← sq]
      nlinarith
    have hwu_norm : ‖w - u‖ = 1 := by
      have h1 : ‖w - u‖ = ‖u‖ * ‖ξ - 1‖ := by
        rw [← norm_mul, mul_sub, mul_one, show u * ξ = w by dsimp [ξ]; field_simp [hu0]]
      rw [h1, hu_norm, one_mul]
      nlinarith [norm_nonneg (ξ - 1)]
    have hwu_eq : w - u =
        planeToComplexL2 (polyR ((finRotate 4).symm i) - polyR (finRotate 4 i)) := by
      simp only [u, w, Polygon.outVec_def, Polygon.inVec_def, polyC, Polygon.map_apply, ← map_sub]
      congr 1; abel
    rw [_root_.dist_comm, dist_eq_norm, ← planeToComplexL2.norm_map, ← hwu_eq, hwu_norm]
  exact ⟨hang_ioo, hdiags, hd_opp, hd_adj⟩

end RhombusGeometry

/-! ### 2. Local Sector Measure, Interior-Vertex `2π` Angle Sum, and `F = 1` Diagonal -/

section InteriorVertexAngleSum

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

private lemma finRotate_four_eq {n : ℕ} (hn : n = 4) (i : Fin n) :
    finRotate n (finRotate n (finRotate n (finRotate n i))) = i := by
  subst hn; fin_cases i <;> decide

private lemma finRotate_two_ne {n : ℕ} (hn : n = 4) (i : Fin n) :
    i ≠ finRotate n (finRotate n i) := by
  subst hn; fin_cases i <;> decide

private def sectorAngles (u w : ℂ) : Set ℝ :=
  {θ ∈ Ico (0 : ℝ) (2 * π) | Polygon.InOpenCCWSector u w (Complex.exp ((θ : ℂ) * Complex.I))}

private lemma sectorAngles_eq_Ioo_or_union {u w : ℂ} (hu : u ≠ 0)
    (_hpos : 0 < Polygon.ccwAngle u w) :
    let α := Polygon.ccwAngle 1 u
    let β := Polygon.ccwAngle u w
    (α + β ≤ 2 * π ∧ sectorAngles u w = Ioo α (α + β)) ∨
      (2 * π < α + β ∧ sectorAngles u w = Ioo α (2 * π) ∪ Ico 0 (α + β - 2 * π)) := by
  intro α β
  have hα0 : 0 ≤ α := Polygon.ccwAngle_nonneg 1 u
  have hα2 : α < 2 * π := Polygon.ccwAngle_lt_two_pi 1 u
  have hβ2 : β < 2 * π := Polygon.ccwAngle_lt_two_pi u w
  have hccw_exp : ∀ θ ∈ Ico (0 : ℝ) (2 * π),
      Polygon.ccwAngle u (Complex.exp ((θ : ℂ) * Complex.I)) =
        if α ≤ θ then θ - α else 2 * π + θ - α := fun θ ⟨hθ0, hθ2⟩ ↦ by
    have hz : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h1z : Polygon.ccwAngle 1 (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
      simpa using Polygon.ccwAngle_smul_mul_exp (u := (1 : ℂ)) one_ne_zero zero_lt_one hθ0 hθ2
    split_ifs with hle
    · have hadd := Polygon.ccwAngle_add_ccwAngle one_ne_zero hz hu (by rwa [h1z])
      rw [h1z] at hadd; linarith
    · have hlt : θ < α := not_le.mp hle
      have hadd := Polygon.ccwAngle_add_ccwAngle one_ne_zero hu hz (by rw [h1z]; exact hlt.le)
      rw [h1z] at hadd
      have hsymm := Polygon.ccwAngle_add_symm hz hu (by linarith : Polygon.ccwAngle _ u ≠ 0)
      linarith
  by_cases hle : α + β ≤ 2 * π
  · refine Or.inl ⟨hle, Set.ext fun θ ↦ ?_⟩
    simp only [sectorAngles, mem_ofPred_eq, Polygon.inOpenCCWSector_iff, mem_Ico, mem_Ioo]
    constructor
    · rintro ⟨hθ, -, h0, hlt⟩
      rw [hccw_exp θ hθ] at h0 hlt
      split_ifs at h0 hlt with hαθ
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith [hθ.1]
    · rintro ⟨h1, h2⟩
      have hθ : θ ∈ Ico 0 (2 * π) := ⟨by linarith, by linarith⟩
      refine ⟨hθ, Complex.exp_ne_zero _, ?_⟩
      rw [hccw_exp θ hθ, ite_eq_left h1.le]
      exact ⟨by linarith, by linarith⟩
  · push Not at hle
    refine Or.inr ⟨hle, Set.ext fun θ ↦ ?_⟩
    simp only [sectorAngles, mem_ofPred_eq, Polygon.inOpenCCWSector_iff, mem_union, mem_Ico,
      mem_Ioo]
    constructor
    · rintro ⟨hθ, -, h0, hlt⟩
      rw [hccw_exp θ hθ] at h0 hlt
      split_ifs at h0 hlt with hαθ
      · exact Or.inl ⟨by linarith, hθ.2⟩
      · exact Or.inr ⟨hθ.1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hθ : θ ∈ Ico 0 (2 * π) := ⟨by linarith, h2⟩
        refine ⟨hθ, Complex.exp_ne_zero _, ?_⟩
        rw [hccw_exp θ hθ, ite_eq_left h1.le]
        exact ⟨by linarith, by linarith⟩
      · have hθ : θ ∈ Ico 0 (2 * π) := ⟨h1, by linarith⟩
        refine ⟨hθ, Complex.exp_ne_zero _, ?_⟩
        rw [hccw_exp θ hθ, ite_eq_right (by linarith)]
        exact ⟨by linarith, by linarith⟩

private lemma measurableSet_sectorAngles {u w : ℂ} (hu : u ≠ 0)
    (hpos : 0 < Polygon.ccwAngle u w) : MeasurableSet (sectorAngles u w) := by
  rcases sectorAngles_eq_Ioo_or_union hu hpos with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact measurableSet_Ioo
  · rw [h]; exact measurableSet_Ioo.union measurableSet_Ico

private lemma volume_sectorAngles {u w : ℂ} (hu : u ≠ 0) (hpos : 0 < Polygon.ccwAngle u w) :
    volume (sectorAngles u w) = ENNReal.ofReal (Polygon.ccwAngle u w) := by
  set α := Polygon.ccwAngle 1 u
  set β := Polygon.ccwAngle u w
  have hα0 : 0 ≤ α := Polygon.ccwAngle_nonneg 1 u
  have hα2 : α < 2 * π := Polygon.ccwAngle_lt_two_pi 1 u
  have hβ2 : β < 2 * π := Polygon.ccwAngle_lt_two_pi u w
  rcases sectorAngles_eq_Ioo_or_union hu hpos with ⟨_, h⟩ | ⟨hlt, h⟩
  · rw [h, Real.volume_Ioo, add_sub_cancel_left]
  · have hdisj : Disjoint (Ioo α (2 * π)) (Ico 0 (α + β - 2 * π)) :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [h1.1, h2.2]
    rw [h, measure_union hdisj measurableSet_Ico, Real.volume_Ioo, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

private noncomputable def orientedVertex {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    (C : List V) (i : Fin C.length) : V := by
  classical
  exact if ((cyclePolygon p C).map planeToComplexL2).IsPositivelyOriented then C[i.1]
    else C[(-i).1]

private noncomputable def orientedCyclePoly {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    (C : List V) : Polygon (EuclideanSpace ℝ (Fin 2)) C.length := by
  classical
  exact if ((cyclePolygon p C).map planeToComplexL2).IsPositivelyOriented then cyclePolygon p C
    else (cyclePolygon p C).reverse

private lemma orientedCyclePoly_apply {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    (C : List V) (i : Fin C.length) :
    orientedCyclePoly p C i = p (orientedVertex p C i) := by
  classical
  dsimp [orientedCyclePoly, orientedVertex]
  split_ifs <;> simp [cyclePolygon_apply, Polygon.reverse_apply]

private lemma orientedVertex_injective {V : Type*} {G : SimpleGraph V}
    (p : V → EuclideanSpace ℝ (Fin 2)) {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) :
    Function.Injective (orientedVertex p C) := by
  classical
  intro i j hij
  dsimp [orientedVertex] at hij
  split_ifs at hij
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp hij)
  · exact neg_injective (Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp hij))

private lemma mem_of_orientedVertex_eq {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    (C : List V) {i : Fin C.length} {v : V} (hv : orientedVertex p C i = v) : v ∈ C := by
  classical
  rw [← hv]; dsimp [orientedVertex]; split_ifs <;> exact List.getElem_mem _

private lemma isPositivelyOriented_orientedCyclePoly {V : Type*} {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    ((orientedCyclePoly p C).map planeToComplexL2).IsPositivelyOriented := by
  classical
  have : NeZero C.length := neZero_length_of_isSimpleCycle hC
  have hsim : ((cyclePolygon p C).map planeToComplexL2).IsSimple ℝ :=
    (hD.isSimple_cyclePolygon hC).map_planeToComplexL2
  dsimp [orientedCyclePoly]
  split_ifs with hpos
  · exact hpos
  · have hrev_eq : (cyclePolygon p C).reverse.map planeToComplexL2 =
        ((cyclePolygon p C).map planeToComplexL2).reverse := by ext k; simp
    rw [hrev_eq]
    exact hsim.isPositivelyOriented_or_reverse.resolve_left hpos

private lemma openEnclosedRegion_orientedCyclePoly {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) (C : List V) :
    (orientedCyclePoly p C).openEnclosedRegion = (cyclePolygon p C).openEnclosedRegion := by
  classical
  dsimp [orientedCyclePoly]
  split_ifs <;> simp

private lemma adj_finRotate_orientedVertex {V : Type*} {G : SimpleGraph V}
    (p : V → EuclideanSpace ℝ (Fin 2)) {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C)
    (i : Fin C.length) :
    G.Adj (orientedVertex p C i) (orientedVertex p C (finRotate C.length i)) := by
  classical
  have hstep : ∀ k : Fin C.length,
      G.Adj C[k.1] (C[(finRotate C.length k).1]'(finRotate C.length k).2) := fun k ↦ by
    simpa only [val_finRotate_eq_mod hC.length_pos k] using hC.2.2 k.1 k.2
  dsimp [orientedVertex]
  split_ifs
  · exact hstep i
  · have hrot : -finRotate C.length i = (finRotate C.length).symm (-i) :=
      (Equiv.eq_symm_apply (finRotate C.length)).mpr (Fin.finRotate_neg_finRotate i)
    simp only [hrot]
    have h1 := hstep ((finRotate C.length).symm (-i))
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

private lemma exists_orientedVertex_eq {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) (C : List V) {v : V} (hv : v ∈ C) :
    ∃ i : Fin C.length, orientedVertex p C i = v := by
  classical
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  dsimp [orientedVertex]
  split_ifs
  · exact ⟨⟨k, hk⟩, rfl⟩
  · exact ⟨-⟨k, hk⟩, by simp⟩

private lemma triangle_interiorAngle_aux {n : ℕ} (hn : n = 3)
    {polyR : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpos : (polyR.map planeToComplexL2).IsPositivelyOriented)
    (hd : ∀ j : Fin n, Dist.dist (polyR j) (polyR (finRotate n j)) = 1)
    (i : Fin n) :
    (polyR.map planeToComplexL2).interiorAngle i = π / 3 := by
  subst hn
  let polyC : Polygon ℂ 3 := polyR.map planeToComplexL2
  have htri_rot : ∀ j : Fin 3,
      (polyC.inVec j / polyC.outVec j).im =
        ((polyC 1 - polyC 0).re * (polyC 2 - polyC 0).im -
          (polyC 1 - polyC 0).im * (polyC 2 - polyC 0).re) /
          Complex.normSq (polyC.outVec j) := fun j ↦ by
    rw [Complex.div_im, Polygon.inVec_def, Polygon.outVec_def]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide,
        show finRotate 3 2 = 0 by decide, show (finRotate 3).symm 0 = 2 by decide,
        show (finRotate 3).symm 1 = 0 by decide, show (finRotate 3).symm 2 = 1 by decide,
        Complex.sub_re, Complex.sub_im] <;>
      ring
  obtain ⟨k_min, hk_min⟩ := exists_lexMin_fin polyC
  have hlex_pos := hpos.im_div_pos_of_lexMin hk_min
  rw [htri_rot k_min] at hlex_pos
  have hdet_pos : 0 < (polyC 1 - polyC 0).re * (polyC 2 - polyC 0).im -
      (polyC 1 - polyC 0).im * (polyC 2 - polyC 0).re :=
    (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr (hpos.isSimple.outVec_ne_zero k_min))).mp
      hlex_pos
  have him_pos : 0 < (polyC.inVec i / polyC.outVec i).im := by
    rw [htri_rot i]
    exact div_pos hdet_pos (Complex.normSq_pos.mpr (hpos.isSimple.outVec_ne_zero i))
  let u := polyC.outVec i
  let w := polyC.inVec i
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u, polyC]
    rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm, _root_.dist_comm]
    exact hd i
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w, polyC]
    rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    simpa only [Equiv.apply_symm_apply] using hd ((finRotate 3).symm i)
  have hwu_norm : ‖w - u‖ = 1 := by
    have hrot2 : finRotate 3 (finRotate 3 i) = (finRotate 3).symm i := by
      fin_cases i <;> decide
    have hsub : w - u =
        planeToComplexL2 (polyR ((finRotate 3).symm i) - polyR (finRotate 3 i)) := by
      simp only [u, w, Polygon.outVec_def, Polygon.inVec_def, polyC, Polygon.map_apply, ← map_sub]
      congr 1; abel
    rw [hsub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, _root_.dist_comm, ← hrot2]
    exact hd (finRotate 3 i)
  let ξ := w / u
  have hξ_norm : ‖ξ‖ = 1 := by rw [norm_div, hu_norm, hw_norm, div_one]
  have hξ1_norm : ‖ξ - 1‖ = 1 := by
    have hu0 : u ≠ 0 := hpos.isSimple.outVec_ne_zero i
    rw [show ξ - 1 = (w - u) / u by dsimp [ξ]; field_simp, norm_div, hwu_norm, hu_norm, div_one]
  have hns1 : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq ξ
    rw [Complex.normSq_apply, hξ_norm, one_pow, ← sq, ← sq] at h
    exact h
  have hns2 : (ξ.re - 1) ^ 2 + ξ.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (ξ - 1)
    rw [Complex.normSq_apply, hξ1_norm, one_pow, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero, ← sq, ← sq] at h
    exact h
  have hre : ξ.re = 1 / 2 := by linarith
  have him : ξ.im = Real.sqrt 3 / 2 := by
    have hsq : ξ.im ^ 2 = 3 / 4 := by rw [hre] at hns1; linarith
    nlinarith [him_pos, Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hξ_eq : ξ = Complex.cos (π / 3 : ℝ) + Complex.sin (π / 3 : ℝ) * Complex.I := by
    have hcos : Complex.cos ((π / 3 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    have hsin : Complex.sin ((π / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
    rw [hcos, hsin]
    apply Complex.ext <;> simp [hre, him]
  have harg : ξ.arg = π / 3 := by
    rw [hξ_eq]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Polygon.interiorAngle_def, Polygon.ccwAngle_def]
  change (if 0 ≤ ξ.arg then ξ.arg else ξ.arg + 2 * π) = π / 3
  rw [harg, ite_eq_left (by positivity)]

private lemma exists_innerFace_inOpenCCWSector_of_notMem_outerCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    {v : V} (hvOut : v ∉ D.outerCycle) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (havoid : ∀ u : V, G.Adj v u →
      ¬ ∃ r : ℝ, 0 < r ∧ z₀ = r • (planeToComplexL2 (p u) - planeToComplexL2 (p v))) :
    ∃ C ∈ D.innerFaces, ∃ (i : Fin C.length), orientedVertex p C i = v ∧
      Polygon.InOpenCCWSector ((orientedCyclePoly p C).map planeToComplexL2 |>.outVec i)
        ((orientedCyclePoly p C).map planeToComplexL2 |>.inVec i) z₀ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let dir : EuclideanSpace ℝ (Fin 2) := planeToComplexL2.symm z₀
  have hdir_ne : dir ≠ 0 := by simpa [dir] using hz₀
  have hv_in : p v ∈ (cyclePolygon p D.outerCycle).openEnclosedRegion := by
    rw [D.matchstick.openEnclosedRegion_cyclePolygon D.outer_isOuterCycle.cycle, mem_preimage]
    exact D.outer_isOuterCycle.vertex_mem_jordanInside_of_notMem hvOut
  have hcont : Continuous (fun t : ℝ ↦ p v + t • dir) := by fun_prop
  have hnhds_out : ∀ᶠ t : ℝ in 𝓝 0,
      p v + t • dir ∈ (cyclePolygon p D.outerCycle).openEnclosedRegion :=
    hcont.continuousAt.preimage_mem_nhds
      ((cyclePolygon p D.outerCycle).isOpen_openEnclosedRegion.mem_nhds
        (by rwa [zero_smul, add_zero]))
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp hnhds_out
  let otherEdges : Finset (V × V) := Finset.univ.filter fun e : V × V ↦
    G.Adj e.1 e.2 ∧ e.1 ≠ v ∧ e.2 ≠ v
  have hnot_seg_other : ∀ e ∈ otherEdges, p v ∉ segment ℝ (p e.1) (p e.2) := by
    intro ⟨a, b⟩ he hmem
    simp only [otherEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [← insert_endpoints_openSegment] at hmem
    rcases hmem with h1 | h2 | hopen
    · exact he.2.1 (D.matchstick.injective h1).symm
    · exact he.2.2 (D.matchstick.injective h2).symm
    · exact D.matchstick.vertex_notMem_openSegment he.1 v hopen
  have hex_δ_edge : ∀ e : V × V, ∃ δ > 0,
      e ∈ otherEdges → ∀ t : ℝ, t ∈ Ioo 0 δ → p v + t • dir ∉ segment ℝ (p e.1) (p e.2) := by
    intro e
    by_cases he : e ∈ otherEdges
    · have hseg_eq : segment ℝ (p e.1) (p e.2) =
          (fun t : ℝ ↦ AffineMap.lineMap (p e.1) (p e.2) t) '' Icc 0 1 :=
        segment_eq_image_lineMap ℝ (p e.1) (p e.2)
      have hopen_compl : IsOpen (segment ℝ (p e.1) (p e.2))ᶜ := by
        rw [hseg_eq]
        exact (isCompact_Icc.image (by fun_prop)).isClosed.isOpen_compl
      have hnhds : ∀ᶠ t : ℝ in 𝓝 0, p v + t • dir ∈ (segment ℝ (p e.1) (p e.2))ᶜ :=
        hcont.continuousAt.preimage_mem_nhds
          (hopen_compl.mem_nhds (by rw [zero_smul, add_zero]; exact hnot_seg_other e he))
      obtain ⟨δe, hδe, hbe⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δe, hδe, fun _ t ht ↦ hbe (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2)⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (he h).elim⟩
  choose δf hδf_pos hδf_avoid using hex_δ_edge
  have : Nonempty V := ⟨v⟩
  let δ := min δ₀ (Finset.univ.inf' Finset.univ_nonempty δf)
  have hδ_pos : 0 < δ := lt_min hδ₀ ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun e _ ↦ hδf_pos e)
  have hray_out : ∀ t ∈ Ioo 0 δ,
      p v + t • dir ∈ (cyclePolygon p D.outerCycle).openEnclosedRegion := fun t ht ↦
    hball₀ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _))
  have hray_no_seg : ∀ ⦃a b : V⦄, G.Adj a b → ∀ t ∈ Ioo 0 δ,
      p v + t • dir ∉ segment ℝ (p a) (p b) := by
    intro a b hab t ht hmem
    by_cases ha : a = v
    · subst ha
      rcases hmem with ⟨r, s, hr, hs, hrs, hcomb⟩
      have hdiff : t • dir = s • (p b - p a) := by
        have h1 : p a + t • dir - (r + s) • p a =
            (r • p a + s • p b) - (r + s) • p a := by rw [hcomb]
        rw [hrs, one_smul, add_sub_cancel_left] at h1
        have hr_eq : r = 1 - s := by linarith
        rw [hr_eq, sub_smul, one_smul] at h1
        rw [smul_sub]
        exact h1.trans (by abel)
      have hs_pos : 0 < s := by
        rcases eq_or_lt_of_le hs with hs0 | hs_pos
        · rw [← hs0, zero_smul] at hdiff
          exact ((smul_eq_zero.mp hdiff).elim (fun h ↦ (ht.1.ne' h).elim)
            (fun h ↦ (hdir_ne h).elim))
        · exact hs_pos
      refine havoid b hab ⟨s / t, div_pos hs_pos ht.1, ?_⟩
      have hz_eq := congrArg planeToComplexL2 hdiff
      simp only [map_smul, map_sub, dir, LinearIsometryEquiv.apply_symm_apply] at hz_eq
      rw [show z₀ = (t⁻¹ * s) • (planeToComplexL2 (p b) - planeToComplexL2 (p a)) by
        rw [mul_smul, ← hz_eq, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]]
      congr 1; ring
    · by_cases hb : b = v
      · subst hb
        rw [segment_symm] at hmem
        rcases hmem with ⟨r, s, hr, hs, hrs, hcomb⟩
        have hdiff : t • dir = s • (p a - p b) := by
          have h1 : p b + t • dir - (r + s) • p b =
              (r • p b + s • p a) - (r + s) • p b := by rw [hcomb]
          rw [hrs, one_smul, add_sub_cancel_left] at h1
          have hr_eq : r = 1 - s := by linarith
          rw [hr_eq, sub_smul, one_smul] at h1
          rw [smul_sub]
          exact h1.trans (by abel)
        have hs_pos : 0 < s := by
          rcases eq_or_lt_of_le hs with hs0 | hs_pos
          · rw [← hs0, zero_smul] at hdiff
            exact ((smul_eq_zero.mp hdiff).elim (fun h ↦ (ht.1.ne' h).elim)
              (fun h ↦ (hdir_ne h).elim))
          · exact hs_pos
        refine havoid a hab.symm ⟨s / t, div_pos hs_pos ht.1, ?_⟩
        have hz_eq := congrArg planeToComplexL2 hdiff
        simp only [map_smul, map_sub, dir, LinearIsometryEquiv.apply_symm_apply] at hz_eq
        rw [show z₀ = (t⁻¹ * s) • (planeToComplexL2 (p a) - planeToComplexL2 (p b)) by
          rw [mul_smul, ← hz_eq, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]]
        congr 1; ring
      · have hmem_other : (a, b) ∈ otherEdges :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ha, hb⟩
        have hlt_e : t < δf (a, b) :=
          ht.2.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (a, b))))
        exact hδf_avoid (a, b) hmem_other t ⟨ht.1, hlt_e⟩ hmem
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ p v + t • dir) '' Ioo 0 δ
  have hS_conn : IsPreconnected S := isPreconnected_Ioo.image _ hcont.continuousOn
  have hS_no_bdry : ∀ C ∈ D.innerFaces, ∀ x ∈ S, x ∉ (cyclePolygon p C).boundary ℝ := by
    rintro C hC x ⟨t, ht, rfl⟩ hbd
    obtain ⟨j, s, hs, hxj⟩ := Polygon.mem_boundary_iff.mp hbd
    have hj_adj : G.Adj C[j.1] (C[(finRotate C.length j).1]'(finRotate C.length j).2) := by
      have hC_cyc := D.inner_isSimpleCycle C hC
      simpa only [val_finRotate_eq_mod hC_cyc.length_pos j] using hC_cyc.2.2 j.1 j.2
    have hxj' : (Polygon.edgePath ℝ (cyclePolygon p C) j) s = p v + t • dir := hxj
    have hseg : p v + t • dir ∈ segment ℝ (p C[j.1])
        (p (C[(finRotate C.length j).1]'(finRotate C.length j).2)) := by
      rw [← hxj']; exact ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module, cyclePolygon_apply]⟩
    exact hray_no_seg hj_adj t ht hseg
  have hS_cov : S ⊆ ⋃ C ∈ D.innerFaces, (cyclePolygon p C).openEnclosedRegion := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hx
    have houter : p v + t • dir ∈ (cyclePolygon p D.outerCycle).enclosedRegion :=
      Polygon.enclosedRegion_def _ ▸ Or.inl (hray_out t ht)
    rw [D.enclosed_eq_biUnion, mem_iUnion₂] at houter
    obtain ⟨C, hC, hxC⟩ := houter
    refine mem_iUnion₂.mpr ⟨C, hC, ?_⟩
    exact (Polygon.mem_enclosedRegion_iff.mp hxC).resolve_right
      (hS_no_bdry C hC _ ⟨t, ht, rfl⟩)
  let x_mid := p v + (δ / 2) • dir
  have hx_mid_S : x_mid ∈ S := ⟨δ / 2, ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩, rfl⟩
  obtain ⟨C₀, hC₀, hx_mid_C₀⟩ := mem_iUnion₂.mp (hS_cov hx_mid_S)
  have hS_sub_C₀ : S ⊆ (cyclePolygon p C₀).openEnclosedRegion := by
    have hdisj : Disjoint (cyclePolygon p C₀).openEnclosedRegion
        (⋃ C ∈ D.innerFaces.erase C₀, (cyclePolygon p C).openEnclosedRegion) :=
      disjoint_iUnion₂_right.mpr fun C hC ↦
        D.inner_open_pairwise_disjoint C₀ hC₀ C (Finset.mem_erase.mp hC).2
          (Finset.mem_erase.mp hC).1.symm
    have hcov2 : S ⊆ (cyclePolygon p C₀).openEnclosedRegion ∪
        ⋃ C ∈ D.innerFaces.erase C₀, (cyclePolygon p C).openEnclosedRegion := by
      intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (hS_cov hx)
      by_cases hEq : C = C₀
      · exact Or.inl (hEq ▸ hxC)
      · exact Or.inr (mem_iUnion₂.mpr ⟨C, Finset.mem_erase.mpr ⟨hEq, hC⟩, hxC⟩)
    exact hS_conn.subset_left_of_subset_union (cyclePolygon p C₀).isOpen_openEnclosedRegion
      (isOpen_biUnion fun C _ ↦ (cyclePolygon p C).isOpen_openEnclosedRegion)
      hdisj hcov2 ⟨x_mid, hx_mid_S, hx_mid_C₀⟩
  have hpv_cl : p v ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t₁ := min (δ / 2) (ε / (2 * ‖dir‖))
    have hdir_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ_pos) (by positivity)
    refine ⟨p v + t₁ • dir, ⟨t₁, ⟨ht₁_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩,
      rfl⟩, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
    have hmul : t₁ * ‖dir‖ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_eq
        (by field_simp [hdir_pos.ne'])
    linarith
  have hpv_enc : p v ∈ (cyclePolygon p C₀).enclosedRegion := by
    have : NeZero C₀.length := neZero_length_of_isSimpleCycle (D.inner_isSimpleCycle C₀ hC₀)
    rw [← (D.isSimple_innerFace hC₀).closure_openEnclosedRegion]
    exact closure_mono hS_sub_C₀ hpv_cl
  have hpv_bdry : p v ∈ (cyclePolygon p C₀).boundary ℝ :=
    (Polygon.mem_enclosedRegion_iff.mp hpv_enc).resolve_left (D.inner_open_vertex_notMem C₀ hC₀ v)
  have hvC₀ : v ∈ C₀ := by
    obtain ⟨j, s, hs, hxj⟩ := Polygon.mem_boundary_iff.mp hpv_bdry
    have hC₀_cyc := D.inner_isSimpleCycle C₀ hC₀
    have hj_adj : G.Adj C₀[j.1] (C₀[(finRotate C₀.length j).1]'(finRotate C₀.length j).2) := by
      simpa only [val_finRotate_eq_mod hC₀_cyc.length_pos j] using hC₀_cyc.2.2 j.1 j.2
    have hseg : p v ∈ segment ℝ (p C₀[j.1])
        (p (C₀[(finRotate C₀.length j).1]'(finRotate C₀.length j).2)) := by
      rw [← hxj]; exact ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module, cyclePolygon_apply]⟩
    rw [← insert_endpoints_openSegment] at hseg
    rcases hseg with h1 | h2 | hopen
    · rw [D.matchstick.injective h1]; exact List.getElem_mem _
    · rw [D.matchstick.injective h2]; exact List.getElem_mem _
    · exact (D.matchstick.vertex_notMem_openSegment hj_adj v hopen).elim
  obtain ⟨i, hi⟩ := exists_orientedVertex_eq p C₀ hvC₀
  let polyR := orientedCyclePoly p C₀
  let polyC := polyR.map planeToComplexL2
  have hpos := isPositivelyOriented_orientedCyclePoly D.matchstick (D.inner_isSimpleCycle C₀ hC₀)
  have hpi : polyC i = planeToComplexL2 (p v) := by
    simp only [polyC, Polygon.map_apply, polyR, orientedCyclePoly_apply, hi]
  let q := planeToComplexL2 (p v + (δ / 2) • dir)
  have hq_ne : q ≠ polyC i := by
    rw [hpi]; simp only [q, map_add, map_smul, dir, LinearIsometryEquiv.apply_symm_apply]
    intro hEq
    have h0 : (δ / 2) • z₀ = 0 := by linear_combination hEq
    exact (smul_eq_zero.mp h0).elim (fun h ↦ div_ne_zero hδ_pos.ne' two_ne_zero h) hz₀
  have hseg_C : openSegment ℝ (polyC i) q ⊆ polyC.interiorRegion := by
    intro z hz
    rw [hpi, openSegment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hpt : p v + (t * (δ / 2)) • dir ∈ S :=
      ⟨t * (δ / 2), ⟨mul_pos ht.1 (half_pos hδ_pos), by nlinarith [ht.2, hδ_pos]⟩, rfl⟩
    have hin : p v + (t * (δ / 2)) • dir ∈ polyR.openEnclosedRegion := by
      rw [openEnclosedRegion_orientedCyclePoly]; exact hS_sub_C₀ hpt
    rw [Polygon.mem_openEnclosedRegion_iff] at hin
    convert hin using 1
    simp only [q, map_add, map_smul, dir, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left,
      smul_smul]
  have hsec := hpos.inOpenCCWSector_of_openSegment_subset i hq_ne hseg_C
  have hq_sub : q - polyC i = (δ / 2) • z₀ := by
    rw [hpi]; simp only [q, map_add, map_smul, dir, LinearIsometryEquiv.apply_symm_apply,
      add_sub_cancel_left]
  rw [hq_sub, Polygon.inOpenCCWSector_iff] at hsec
  refine ⟨C₀, hC₀, i, hi, Polygon.inOpenCCWSector_iff.mpr ⟨hz₀, ?_, ?_⟩⟩
  · have hccw : Polygon.ccwAngle (polyC.outVec i) ((δ / 2) • z₀) =
        Polygon.ccwAngle (polyC.outVec i) z₀ := by
      simpa only [one_smul] using
        Polygon.ccwAngle_smul zero_lt_one (half_pos hδ_pos) (polyC.outVec i) z₀
    rw [← hccw]; exact hsec.2.1
  · have hccw : Polygon.ccwAngle (polyC.outVec i) ((δ / 2) • z₀) =
        Polygon.ccwAngle (polyC.outVec i) z₀ := by
      simpa only [one_smul] using
        Polygon.ccwAngle_smul zero_lt_one (half_pos hδ_pos) (polyC.outVec i) z₀
    rw [← hccw]; exact hsec.2.2

/-- **Rhombus diagonal augmentation (`main.tex:223–226`)**: if `D` is a polygonal face decomposition
with face excess `1` and a vertex `v` of the unique quadrilateral inner face `Q` is an interior
vertex (`v ∉ D.outerCycle`), then we can add a unit-length diagonal of `Q` to `G` preserving
matchstick realizability and increasing the edge count by `1`. -/
theorem exists_matchstick_sup_diag_of_quad_interior_vertex {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (D : MatchstickFaceDecomp G p) (hF : D.faceExcess = 1)
    {Q : List V} (hQ : Q ∈ D.innerFaces) (hQlen : Q.length = 4)
    {v : V} (hvQ : v ∈ Q) (hvOut : v ∉ D.outerCycle) :
    ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b ∧
      IsMatchstickGraph (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) ∧
      (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let facesV : Finset (List V) := D.innerFaces.filter (fun C : List V ↦ v ∈ C)
  have hv_mem_face : ∀ C ∈ facesV, ∃ i : Fin C.length, orientedVertex p C i = v := fun C hC ↦
    exists_orientedVertex_eq p C (Finset.mem_filter.mp hC).2
  let polyOf : ∀ C : List V, Polygon ℂ C.length := fun C ↦
    (orientedCyclePoly p C).map planeToComplexL2
  let uOf : ∀ C : List V, ℂ := fun C ↦
    if hC : C ∈ facesV then (polyOf C).outVec (Classical.choose (hv_mem_face C hC)) else 0
  let wOf : ∀ C : List V, ℂ := fun C ↦
    if hC : C ∈ facesV then (polyOf C).inVec (Classical.choose (hv_mem_face C hC)) else 0
  let angOf : List V → ℝ := fun C ↦
    if hC : C ∈ facesV then (polyOf C).interiorAngle (Classical.choose (hv_mem_face C hC)) else 0
  have hposOf : ∀ C ∈ facesV, (polyOf C).IsPositivelyOriented := fun C hC ↦
    isPositivelyOriented_orientedCyclePoly D.matchstick
      (D.inner_isSimpleCycle C (Finset.mem_filter.mp hC).1)
  have hu_ne : ∀ C ∈ facesV, uOf C ≠ 0 := fun C hC ↦ by
    dsimp [uOf]; rw [dite_eq_left hC]
    exact (hposOf C hC).isSimple.outVec_ne_zero _
  have hang_eq : ∀ C (hC : C ∈ facesV),
      angOf C = Polygon.ccwAngle (uOf C) (wOf C) := fun C hC ↦ by
    dsimp [angOf, uOf, wOf]
    rw [dite_eq_left hC, dite_eq_left hC, dite_eq_left hC, Polygon.interiorAngle_def]
  have hang_pos : ∀ C ∈ facesV, 0 < Polygon.ccwAngle (uOf C) (wOf C) := fun C hC ↦ by
    dsimp [uOf, wOf]
    rw [dite_eq_left hC, dite_eq_left hC]
    exact (hposOf C hC).isSimple.ccwAngle_outVec_inVec_pos _
  have hang_nonneg : ∀ C ∈ facesV, 0 ≤ angOf C := fun C hC ↦ by
    rw [hang_eq C hC]; exact (hang_pos C hC).le
  let secOf : List V → Set ℝ := fun C ↦
    if C ∈ facesV then sectorAngles (uOf C) (wOf C) else ∅
  have hsec_disj : (facesV : Set (List V)).PairwiseDisjoint secOf := by
    intro C₁ h₁ C₂ h₂ hne
    rw [Finset.mem_coe] at h₁ h₂
    refine Set.disjoint_left.mpr fun θ hθ₁ hθ₂ ↦ ?_
    dsimp [secOf] at hθ₁ hθ₂
    have hu₁ : uOf C₁ = (polyOf C₁).outVec (Classical.choose (hv_mem_face C₁ h₁)) := by
      dsimp [uOf]; exact dite_eq_left h₁
    have hw₁ : wOf C₁ = (polyOf C₁).inVec (Classical.choose (hv_mem_face C₁ h₁)) := by
      dsimp [wOf]; exact dite_eq_left h₁
    have hu₂ : uOf C₂ = (polyOf C₂).outVec (Classical.choose (hv_mem_face C₂ h₂)) := by
      dsimp [uOf]; exact dite_eq_left h₂
    have hw₂ : wOf C₂ = (polyOf C₂).inVec (Classical.choose (hv_mem_face C₂ h₂)) := by
      dsimp [wOf]; exact dite_eq_left h₂
    rw [ite_eq_left h₁, hu₁, hw₁] at hθ₁
    rw [ite_eq_left h₂, hu₂, hw₂] at hθ₂
    have hm₁ := (hposOf C₁ h₁).eventually_add_smul_mem_interiorRegion
      (Classical.choose (hv_mem_face C₁ h₁)) hθ₁.2
    have hm₂ := (hposOf C₂ h₂).eventually_add_smul_mem_interiorRegion
      (Classical.choose (hv_mem_face C₂ h₂)) hθ₂.2
    obtain ⟨t, ⟨ht₁, ht₂⟩, _⟩ := (hm₁.and hm₂ |>.and self_mem_nhdsWithin).exists
    have hC₁ := (Finset.mem_filter.mp h₁).1
    have hC₂ := (Finset.mem_filter.mp h₂).1
    have hpi₁ : polyOf C₁ (Classical.choose (hv_mem_face C₁ h₁)) = planeToComplexL2 (p v) := by
      simp [polyOf, orientedCyclePoly_apply, Classical.choose_spec (hv_mem_face C₁ h₁)]
    have hpi₂ : polyOf C₂ (Classical.choose (hv_mem_face C₂ h₂)) = planeToComplexL2 (p v) := by
      simp [polyOf, orientedCyclePoly_apply, Classical.choose_spec (hv_mem_face C₂ h₂)]
    have hp₁ : p v + t • planeToComplexL2.symm (Complex.exp ((θ : ℂ) * Complex.I)) ∈
        (cyclePolygon p C₁).openEnclosedRegion := by
      rw [← openEnclosedRegion_orientedCyclePoly, Polygon.mem_openEnclosedRegion_iff]
      convert ht₁ using 1
      simp only [hpi₁, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
    have hp₂ : p v + t • planeToComplexL2.symm (Complex.exp ((θ : ℂ) * Complex.I)) ∈
        (cyclePolygon p C₂).openEnclosedRegion := by
      rw [← openEnclosedRegion_orientedCyclePoly, Polygon.mem_openEnclosedRegion_iff]
      convert ht₂ using 1
      simp only [hpi₂, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact Set.disjoint_left.mp (D.inner_open_pairwise_disjoint C₁ hC₁ C₂ hC₂ hne) hp₁ hp₂
  let bad : Set ℝ :=
    (fun u : V ↦ Polygon.ccwAngle 1 (planeToComplexL2 (p u) - planeToComplexL2 (p v))) ''
      {u : V | G.Adj v u}
  have hbad_fin : bad.Finite := (Set.toFinite {u : V | G.Adj v u}).image _
  have hcov : Ico (0 : ℝ) (2 * π) \ bad ⊆ ⋃ C ∈ facesV, secOf C := by
    intro θ ⟨hθ, hnotbad⟩
    let z₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz₀ : z₀ ≠ 0 := Complex.exp_ne_zero _
    have havoid : ∀ u : V, G.Adj v u →
        ¬ ∃ r : ℝ, 0 < r ∧ z₀ = r • (planeToComplexL2 (p u) - planeToComplexL2 (p v)) := by
      rintro u huv ⟨r, hr, hEq⟩
      apply hnotbad
      refine ⟨u, huv, ?_⟩
      have h1 : Polygon.ccwAngle 1 z₀ = θ := by
        simpa [z₀] using Polygon.ccwAngle_smul_mul_exp (u := (1 : ℂ)) one_ne_zero zero_lt_one
          hθ.1 hθ.2
      have h2 : Polygon.ccwAngle 1 (r • (planeToComplexL2 (p u) - planeToComplexL2 (p v))) =
          Polygon.ccwAngle 1 (planeToComplexL2 (p u) - planeToComplexL2 (p v)) := by
        simpa only [one_smul] using Polygon.ccwAngle_smul zero_lt_one hr 1
          (planeToComplexL2 (p u) - planeToComplexL2 (p v))
      dsimp only; rw [← h2, ← hEq, h1]
    obtain ⟨C, hC, i, hi, hsec⟩ :=
      exists_innerFace_inOpenCCWSector_of_notMem_outerCycle D hvOut hz₀ havoid
    have hvC : v ∈ C := mem_of_orientedVertex_eq p C hi
    have hC_mem : C ∈ facesV := Finset.mem_filter.mpr ⟨hC, hvC⟩
    have hi_eq : i = Classical.choose (hv_mem_face C hC_mem) :=
      orientedVertex_injective p (D.inner_isSimpleCycle C hC)
        (hi.trans (Classical.choose_spec (hv_mem_face C hC_mem)).symm)
    subst hi_eq
    refine mem_iUnion₂.mpr ⟨C, hC_mem, ?_⟩
    have huC : uOf C = (polyOf C).outVec (Classical.choose (hv_mem_face C hC_mem)) := by
      dsimp [uOf]; exact dite_eq_left hC_mem
    have hwC : wOf C = (polyOf C).inVec (Classical.choose (hv_mem_face C hC_mem)) := by
      dsimp [wOf]; exact dite_eq_left hC_mem
    dsimp [secOf]; rw [ite_eq_left hC_mem, huC, hwC]
    exact ⟨hθ, hsec⟩
  have hsub_union : Ico (0 : ℝ) (2 * π) ⊆ (⋃ C ∈ facesV, secOf C) ∪ bad := fun θ hθ ↦ by
    by_cases hb : θ ∈ bad
    · exact Or.inr hb
    · exact Or.inl (hcov ⟨hθ, hb⟩)
  have hvol_eq : volume (⋃ C ∈ facesV, secOf C) = ENNReal.ofReal (2 * π) := by
    refine le_antisymm ?_ ?_
    · calc volume (⋃ C ∈ facesV, secOf C)
          ≤ volume (Ico (0 : ℝ) (2 * π)) := measure_mono (iUnion₂_subset fun C _ θ hθ ↦ by
            by_cases hC : C ∈ facesV
            · dsimp [secOf] at hθ; rw [ite_eq_left hC] at hθ; exact hθ.1
            · dsimp [secOf] at hθ; rw [ite_eq_right hC] at hθ
              exact hθ.elim)
        _ = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ico, sub_zero]
    · calc ENNReal.ofReal (2 * π) = volume (Ico (0 : ℝ) (2 * π)) := by
            rw [Real.volume_Ico, sub_zero]
        _ ≤ volume ((⋃ C ∈ facesV, secOf C) ∪ bad) := measure_mono hsub_union
        _ ≤ volume (⋃ C ∈ facesV, secOf C) + volume bad := measure_union_le _ _
        _ = volume (⋃ C ∈ facesV, secOf C) := by rw [hbad_fin.countable.measure_zero, add_zero]
  have hvol_sum : volume (⋃ C ∈ facesV, secOf C) = ENNReal.ofReal (∑ C ∈ facesV, angOf C) := by
    have hmeas : ∀ C ∈ facesV, MeasurableSet (secOf C) := fun C hC ↦ by
      dsimp [secOf]; rw [ite_eq_left hC]
      exact measurableSet_sectorAngles (hu_ne C hC) (hang_pos C hC)
    rw [measure_biUnion_finset hsec_disj hmeas,
      ENNReal.ofReal_sum_of_nonneg (fun C hC ↦ hang_nonneg C hC)]
    exact Finset.sum_congr rfl fun C hC ↦ by
      dsimp [secOf]; rw [ite_eq_left hC, hang_eq C hC]
      exact volume_sectorAngles (hu_ne C hC) (hang_pos C hC)
  have hsum_ang : ∑ C ∈ facesV, angOf C = 2 * π := by
    have hEq := hvol_sum.symm.trans hvol_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun C hC ↦ hang_nonneg C hC)
      Real.two_pi_pos.le).mp hEq
  have hQ_mem : Q ∈ facesV := Finset.mem_filter.mpr ⟨hQ, hvQ⟩
  obtain ⟨C₄, hC₄, hC₄len, hrest⟩ := D.faceExcess_eq_one_iff.mp hF
  have hQC₄ : Q = C₄ := by
    by_contra hne
    have := hrest Q hQ hne
    omega
  subst hQC₄
  have hother3 : ∀ C ∈ facesV.erase Q, angOf C = π / 3 := fun C hC ↦ by
    obtain ⟨hne, hCf⟩ := Finset.mem_erase.mp hC
    have hC_in := (Finset.mem_filter.mp hCf).1
    have hC_cyc := D.inner_isSimpleCycle C hC_in
    have hClen : C.length = 3 := hrest C hC_in hne
    dsimp [angOf]; rw [dite_eq_left hCf]
    exact triangle_interiorAngle_aux hClen
      (isPositivelyOriented_orientedCyclePoly D.matchstick hC_cyc)
      (fun j ↦ by
        rw [orientedCyclePoly_apply, orientedCyclePoly_apply]
        exact D.matchstick.dist_eq_one (adj_finRotate_orientedVertex p hC_cyc j))
      (Classical.choose (hv_mem_face C hCf))
  rw [← Finset.add_sum_erase facesV angOf hQ_mem, Finset.sum_congr rfl hother3,
    Finset.sum_const, nsmul_eq_mul] at hsum_ang
  let iQ := Classical.choose (hv_mem_face Q hQ_mem)
  have hQ_cyc := D.inner_isSimpleCycle Q hQ
  have hQ_inj : Function.Injective (orientedCyclePoly p Q) := fun j₁ j₂ hEq ↦ by
    rw [orientedCyclePoly_apply, orientedCyclePoly_apply] at hEq
    exact orientedVertex_injective p hQ_cyc (D.matchstick.injective hEq)
  obtain ⟨⟨hQ_pos, hQ_lt⟩, hQ_diags, hQ_opp, hQ_adj⟩ :=
    quad_interiorAngle_and_diag_aux hQlen
      (isPositivelyOriented_orientedCyclePoly D.matchstick hQ_cyc) hQ_inj
      (fun j ↦ by
        rw [orientedCyclePoly_apply, orientedCyclePoly_apply]
        exact D.matchstick.dist_eq_one (adj_finRotate_orientedVertex p hQ_cyc j))
      iQ
  have hangQ : angOf Q = (polyOf Q).interiorAngle iQ := by
    dsimp [angOf]; rw [dite_eq_left hQ_mem]
  rw [hangQ] at hsum_ang
  set k : ℕ := (facesV.erase Q).card
  have hk_lt : (k : ℝ) < 6 := by nlinarith [Real.pi_pos]
  have hk_gt : 3 < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_nat : k = 4 ∨ k = 5 := by
    have hk1 : 3 < k := by exact_mod_cast hk_gt
    have hk2 : k < 6 := by exact_mod_cast hk_lt
    omega
  have hex_diag : ∃ j₁ j₂ : Fin Q.length, j₂ = finRotate Q.length (finRotate Q.length j₁) ∧
      Dist.dist (orientedCyclePoly p Q j₁) (orientedCyclePoly p Q j₂) = 1 := by
    rcases hk_nat with hk4 | hk5
    · refine ⟨iQ, finRotate Q.length (finRotate Q.length iQ), rfl, hQ_opp ?_⟩
      rw [hk4] at hsum_ang; push_cast at hsum_ang; linarith
    · refine ⟨finRotate Q.length iQ, (finRotate Q.length).symm iQ, ?_, hQ_adj ?_⟩
      · have hrot3 : finRotate Q.length (finRotate Q.length (finRotate Q.length iQ)) =
            (finRotate Q.length).symm iQ := by
          rw [Equiv.eq_symm_apply]
          exact finRotate_four_eq hQlen iQ
        exact hrot3.symm
      · rw [hk5] at hsum_ang; push_cast at hsum_ang; linarith
  obtain ⟨j₁, j₂, hj₂, hdist⟩ := hex_diag
  let a := orientedVertex p Q j₁
  let b := orientedVertex p Q j₂
  have hab_ne : a ≠ b := fun hEq ↦
    finRotate_two_ne hQlen j₁ (hj₂ ▸ orientedVertex_injective p hQ_cyc hEq)
  have hseg_sub : openSegment ℝ (p a) (p b) ⊆ (cyclePolygon p Q).openEnclosedRegion := by
    rw [← openEnclosedRegion_orientedCyclePoly]
    simpa only [a, b, ← orientedCyclePoly_apply, hj₂] using hQ_diags j₁
  have hdist_ab : Dist.dist (p a) (p b) = 1 := by
    simpa only [a, b, ← orientedCyclePoly_apply] using hdist
  have hnadj : ¬ G.Adj a b := fun hadj ↦ by
    have hmid : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈ openSegment ℝ (p a) (p b) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact Set.disjoint_left.mp (D.inner_open_disjoint_segment Q hQ hadj)
      (hseg_sub hmid) (openSegment_subset_segment ℝ _ _ hmid)
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hfrom_eq : ∀ {u w : V}, (SimpleGraph.fromEdgeSet {s(a, b)}).Adj u w →
      (u = a ∧ w = b) ∨ (u = b ∧ w = a) := fun h ↦ by
    rw [fromEdgeSet_adj, mem_singleton_iff] at h
    exact Sym2.eq_iff.mp h.1
  have hdraw : IsMatchstickDrawing G' p := by
    refine ⟨D.matchstick.injective, ?_, ?_, ?_⟩
    · intro u w hadj
      rcases hadj with hG | hfrom
      · exact D.matchstick.dist_eq_one hG
      · rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdist_ab
        · rwa [_root_.dist_comm]
    · intro u w hadj z hz
      rcases hadj with hG | hfrom
      · exact D.matchstick.vertex_notMem_openSegment hG z hz
      · have hz_ab : p z ∈ openSegment ℝ (p a) (p b) := by
          rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · rwa [openSegment_symm]
        exact D.inner_open_vertex_notMem Q hQ z (hseg_sub hz_ab)
    · intro u w u' w' hadj hadj' hne
      refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      rcases hadj with hG | hfrom <;> rcases hadj' with hG' | hfrom'
      · exact Set.disjoint_left.mp (D.matchstick.disjoint_openSegment hG hG' hne) hz hz'
      · have hz_ab : z ∈ openSegment ℝ (p a) (p b) := by
          rcases hfrom_eq hfrom' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz'
          · rwa [openSegment_symm]
        exact Set.disjoint_left.mp (D.inner_open_disjoint_segment Q hQ hG)
          (hseg_sub hz_ab) (openSegment_subset_segment ℝ _ _ hz)
      · have hz_ab : z ∈ openSegment ℝ (p a) (p b) := by
          rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · rwa [openSegment_symm]
        exact Set.disjoint_left.mp (D.inner_open_disjoint_segment Q hQ hG')
          (hseg_sub hz_ab) (openSegment_subset_segment ℝ _ _ hz')
      · apply hne
        rcases hfrom_eq hfrom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hfrom_eq hfrom' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | rfl | exact Sym2.eq_swap
  exact ⟨a, b, hab_ne, hnadj, hdraw.isMatchstickGraph,
    ncard_edgeSet_sup_fromEdgeSet_singleton G hab_ne hnadj⟩

end InteriorVertexAngleSum

end Papers.arxiv_2209_09800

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

import Mathlib.Topology.Connected.HausdorffMeasure
import Papers.arxiv_2201_10100.BoundaryRegularity
import Papers.arxiv_2201_10100.ChordCut
import Papers.arxiv_2201_10100.HalfPlaneCut
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Corner-Cutting Competitor and Smoothness of Penalized Energy Minimizers

First-order corner-cutting competitor construction (`fig13.png`) showing that any non-smooth
admissible planar convex body admits a small half-plane slice reducing perimeter linearly while
losing only quadratic area and non-increasing boundary-distance integral, proving that every
minimizer of `penalizedAvgDistEnergy` has a unique outer unit normal at every boundary point
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `isSmooth_toPlanarConvexBody_of_isEnergyMinimizer`

## Source correspondence

- Section 4 (corner-cutting competitor proof of Lemma , Figure ,
  `\eqref{comp}`–`\eqref{De}`, lines 971–1069)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

/-! ### 2. Corner-Cutting Competitor and Smoothness of Energy Minimizers -/

section CornerCutting

private lemma perpUnit_smul_pos {v : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d) :
    perpUnit (d • v) = perpUnit v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hd_ne : d ≠ 0 := hd.ne'
    have hnorm : ‖d • v‖ = d * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hd.le]
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, perpUnit_apply_zero, perpUnit_apply_one,
        hnorm, PiLp.smul_apply, smul_eq_mul] <;> field_simp

private lemma perpUnit_neg_perpUnit {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    perpUnit (-perpUnit v) = v := by
  have hnorm : ‖perpUnit v‖ = 1 := norm_perpUnit (norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero))
  rw [perpUnit_neg]; ext i; fin_cases i <;> simp [hv, hnorm]

private lemma norm_sq_of_orthonormal {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, horth]; ring

private lemma inner_of_orthonormal {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • e₁ + y₁ • e₂, x₂ • e₁ + y₂ • e₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  have horth' : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, horth, horth']; ring

private lemma exists_inward_wedge_frame_of_not_isSmooth {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) (hnot : ¬ (toPlanarConvexBody hΩ).IsSmooth) :
    ∃ (p₀ e₁ e₂ z_int : EuclideanSpace ℝ (Fin 2)) (M : ℝ),
      p₀ ∈ frontier Ω ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ perpUnit e₁ = e₂ ∧
      0 < M ∧ z_int ∈ interior Ω ∧ 0 < ⟪z_int - p₀, e₂⟫ ∧
      ∀ z ∈ Ω, 0 ≤ ⟪z - p₀, e₂⟫ ∧ |⟪z - p₀, e₁⟫| ≤ M * ⟪z - p₀, e₂⟫ := by
  set K := toPlanarConvexBody hΩ
  have hInt : (interior Ω).Nonempty := nonempty_interior_of_mem_planarAdmissibleSet hΩ
  have hIntK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by simpa [K] using hInt
  rw [ConvexBody.isSmooth_iff] at hnot; push Not at hnot
  obtain ⟨p₀, hp₀, hnot_uniq⟩ := hnot hIntK
  obtain ⟨u₁, hu₁⟩ := K.exists_isOuterNormal hIntK hp₀
  have hnot_all : ¬ ∀ u, K.IsOuterNormal p₀ u → u = u₁ := fun hall ↦ hnot_uniq ⟨u₁, hu₁, hall⟩
  push Not at hnot_all; obtain ⟨u₂, hu₂, hu₂_ne⟩ := hnot_all
  have hu₁_norm : ‖u₁‖ = 1 := (ConvexBody.isOuterNormal_iff.mp hu₁).2.1
  have hu₂_norm : ‖u₂‖ = 1 := (ConvexBody.isOuterNormal_iff.mp hu₂).2.1
  have hu₁_le : ∀ z ∈ Ω, ⟪z - p₀, u₁⟫ ≤ 0 := fun z hz ↦ by
    have h := (ConvexBody.isOuterNormal_iff.mp hu₁).2.2 z (by simpa [K] using hz)
    rw [inner_sub_left, real_inner_comm u₁ z, real_inner_comm u₁ p₀]; linarith
  have hu₂_le : ∀ z ∈ Ω, ⟪z - p₀, u₂⟫ ≤ 0 := fun z hz ↦ by
    have h := (ConvexBody.isOuterNormal_iff.mp hu₂).2.2 z (by simpa [K] using hz)
    rw [inner_sub_left, real_inner_comm u₂ z, real_inner_comm u₂ p₀]; linarith
  have hsum_ne : u₁ + u₂ ≠ 0 := fun hsum0 ↦ by
    obtain ⟨z₀, hz₀⟩ := hInt
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
    have hz₁ : z₀ + (r / 2) • u₁ ∈ Ω := interior_subset (hr_ball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu₁_norm, mul_one]; linarith))
    have h2 := hu₂_le z₀ (interior_subset hz₀)
    rw [eq_neg_of_add_eq_zero_right hsum0, inner_neg_right] at h2
    have h1 := hu₁_le (z₀ + (r / 2) • u₁) hz₁
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₁_norm] at h1
    linarith [hu₁_le z₀ (interior_subset hz₀)]
  set s : ℝ := ‖u₁ + u₂‖
  have hs_pos : 0 < s := norm_pos_iff.mpr hsum_ne
  set e₂ : EuclideanSpace ℝ (Fin 2) := -(s⁻¹ • (u₁ + u₂))
  set e₁ : EuclideanSpace ℝ (Fin 2) := -perpUnit e₂
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      inv_mul_cancel₀ hs_pos.ne']
  have he₂_ne : e₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₂_norm]; exact one_ne_zero)
  have he₁_norm : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [norm_neg, norm_perpUnit he₂_ne]
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁_norm]; exact one_ne_zero)
  have hperp_e₁ : perpUnit e₁ = e₂ := perpUnit_neg_perpUnit he₂_norm
  have horth : ⟪e₁, e₂⟫ = 0 := by rw [← hperp_e₁, inner_self_perpUnit]
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := fun w ↦ by
    simpa only [he₁_norm, inv_one, one_smul, hperp_e₁] using
      eq_inner_smul_add_inner_perpUnit_smul he₁_ne w
  have hsum_e₂ : u₁ + u₂ = (-s) • e₂ := by
    dsimp only [e₂]; rw [smul_neg, neg_smul, neg_neg, smul_inv_smul₀ hs_pos.ne']
  have hu_e₂_eq : ⟪u₁, e₂⟫ = -s / 2 ∧ ⟪u₂, e₂⟫ = -s / 2 := by
    have hdiff_orth : ⟪u₁ - u₂, u₁ + u₂⟫ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, real_inner_comm u₁ u₂]; ring
    have hdiff_e₂ : ⟪u₁, e₂⟫ - ⟪u₂, e₂⟫ = 0 := by
      rw [← inner_sub_left]; dsimp only [e₂]
      rw [inner_neg_right, real_inner_smul_right, hdiff_orth, mul_zero, neg_zero]
    have hsum_inner : ⟪u₁, e₂⟫ + ⟪u₂, e₂⟫ = -s := by
      rw [← inner_add_left, hsum_e₂, real_inner_smul_left, real_inner_self_eq_norm_sq, he₂_norm]
      ring
    exact ⟨by linarith, by linarith⟩
  have hu₂_e₁ : ⟪u₂, e₁⟫ = -⟪u₁, e₁⟫ := by
    have h0 : ⟪u₁, e₁⟫ + ⟪u₂, e₁⟫ = 0 := by
      rw [← inner_add_left, hsum_e₂, real_inner_smul_left, real_inner_comm, horth, mul_zero]
    linarith
  set α₁ : ℝ := ⟪u₁, e₁⟫
  set b : ℝ := s / 2
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ hu₂_ne <| by
    have h0' : ⟪u₁, e₁⟫ = 0 := h0
    rw [hexp u₂, hexp u₁, hu₂_e₁, hu_e₂_eq.1, hu_e₂_eq.2, h0, h0', neg_zero]
  have ha_pos : 0 < |α₁| := abs_pos.mpr hα₁_ne
  set M : ℝ := b / |α₁|
  have hwedge : ∀ z ∈ Ω, 0 ≤ ⟪z - p₀, e₂⟫ ∧ |⟪z - p₀, e₁⟫| ≤ M * ⟪z - p₀, e₂⟫ := fun z hz ↦ by
    have hle1 : α₁ * ⟪z - p₀, e₁⟫ - b * ⟪z - p₀, e₂⟫ ≤ 0 := by
      have h := hu₁_le z hz
      rw [hexp (z - p₀), hexp u₁, hu_e₂_eq.1, inner_of_orthonormal he₁_norm he₂_norm horth] at h
      dsimp only [α₁, b] at *; linarith
    have hle2 : -α₁ * ⟪z - p₀, e₁⟫ - b * ⟪z - p₀, e₂⟫ ≤ 0 := by
      have h := hu₂_le z hz
      rw [hexp (z - p₀), hexp u₂, hu₂_e₁, hu_e₂_eq.2,
        inner_of_orthonormal he₁_norm he₂_norm horth] at h
      dsimp only [α₁, b] at *; linarith
    have habs : |α₁| * |⟪z - p₀, e₁⟫| ≤ b * ⟪z - p₀, e₂⟫ := by
      rw [← abs_mul, abs_le]; exact ⟨by linarith, by linarith⟩
    exact ⟨by nlinarith [show 0 < b from half_pos hs_pos],
      by dsimp only [M]; rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]; linarith⟩
  obtain ⟨z_int, hz_int⟩ := hInt
  have hy_int_pos : 0 < ⟪z_int - p₀, e₂⟫ := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z_int hz_int
    have hz' : z_int - (r / 2) • e₂ ∈ Ω := interior_subset (hr_ball (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), he₂_norm, mul_one]; linarith))
    have hnn := (hwedge (z_int - (r / 2) • e₂) hz').1
    rw [sub_right_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he₂_norm] at hnn; linarith
  exact ⟨p₀, e₁, e₂, z_int, M, by simpa [K] using hp₀, he₁_norm, he₂_norm, horth, hperp_e₁,
    div_pos (half_pos hs_pos) ha_pos, hz_int, hy_int_pos, hwedge⟩

private lemma exists_corner_slice_chord {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) {p₀ e₁ e₂ z_int : EuclideanSpace ℝ (Fin 2)} {M δ : ℝ}
    (hp₀ : p₀ ∈ frontier Ω) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hperp : perpUnit e₁ = e₂) (hz_int : z_int ∈ interior Ω)
    (hwedge : ∀ z ∈ Ω, 0 ≤ ⟪z - p₀, e₂⟫ ∧ |⟪z - p₀, e₁⟫| ≤ M * ⟪z - p₀, e₂⟫)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ⟪z_int - p₀, e₂⟫) :
    ∃ x₁ x₂ : ℝ,
      let w₁ := p₀ + x₁ • e₁ + δ • e₂
      let w₂ := p₀ + x₂ • e₁ + δ • e₂
      x₁ < x₂ ∧ |x₁| ≤ M * δ ∧ |x₂| ≤ M * δ ∧
      w₁ ∈ frontier Ω ∧ w₂ ∈ frontier Ω ∧ w₁ ≠ w₂ ∧
      ¬ segment ℝ w₁ w₂ ⊆ frontier Ω ∧
      perpUnit (w₂ - w₁) = e₂ ∧ ‖w₂ - w₁‖ = x₂ - x₁ ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z - w₁, perpUnit (w₂ - w₁)⟫ = ⟪z - p₀, e₂⟫ - δ := by
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  have hclosed : IsClosed Ω := isClosed_of_mem_planarAdmissibleSet hΩ
  have horth' : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact horth
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := fun w ↦ by
    simpa only [he₁, inv_one, one_smul, hperp] using
      eq_inner_smul_add_inner_perpUnit_smul he₁_ne w
  set y_int : ℝ := ⟪z_int - p₀, e₂⟫
  have hy_int_pos : 0 < y_int := hδ_pos.trans hδ_lt
  set θ : ℝ := δ / y_int
  set q : EuclideanSpace ℝ (Fin 2) := (1 - θ) • p₀ + θ • z_int
  have hq_int : q ∈ interior Ω :=
    hconv.combo_self_interior_mem_interior (hclosed.frontier_subset hp₀) hz_int
      (sub_nonneg.mpr ((div_lt_one hy_int_pos).mpr hδ_lt).le) (div_pos hδ_pos hy_int_pos)
      (sub_add_cancel 1 θ)
  have hq_e₂ : ⟪q - p₀, e₂⟫ = δ := by
    have hq_sub : q - p₀ = θ • (z_int - p₀) := by
      calc q - p₀ = (1 - θ) • p₀ + θ • z_int - ((1 - θ) + θ) • p₀ := by
            rw [sub_add_cancel, one_smul]
        _ = θ • (z_int - p₀) := by module
    rw [hq_sub, real_inner_smul_left]; exact div_mul_cancel₀ δ hy_int_pos.ne'
  set x_q : ℝ := ⟪q - p₀, e₁⟫
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ p₀ + x • e₁ + δ • e₂
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.smul continuous_const)).add continuous_const
  have hφ_xq : φ x_q = q := by
    dsimp only [φ, x_q]; rw [add_assoc, ← hq_e₂, ← hexp (q - p₀), add_sub_cancel]
  set I_δ : Set ℝ := φ ⁻¹' Ω
  have hpre_sub : φ ⁻¹' interior Ω ⊆ I_δ := preimage_mono interior_subset
  have hI_closed : IsClosed I_δ := hclosed.preimage hφ_cont
  have hI_abs : ∀ x ∈ I_δ, |x| ≤ M * δ := fun x hx ↦ by
    have hφ_sub : φ x - p₀ = x • e₁ + δ • e₂ := by dsimp only [φ]; abel
    have hx_e₁ : ⟪φ x - p₀, e₁⟫ = x := by
      rw [hφ_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₁, horth']; ring
    have hx_e₂ : ⟪φ x - p₀, e₂⟫ = δ := by
      rw [hφ_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        horth, real_inner_self_eq_norm_sq, he₂]; ring
    have hb := (hwedge (φ x) hx).2; rwa [hx_e₁, hx_e₂] at hb
  have hI_bddBelow : BddBelow I_δ := ⟨-(M * δ), fun x hx ↦ (abs_le.mp (hI_abs x hx)).1⟩
  have hI_bddAbove : BddAbove I_δ := ⟨M * δ, fun x hx ↦ (abs_le.mp (hI_abs x hx)).2⟩
  have hxq_open : x_q ∈ φ ⁻¹' interior Ω := by simpa only [mem_preimage, hφ_xq] using hq_int
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hφ_cont) x_q hxq_open
  have hI_ne : I_δ.Nonempty := ⟨x_q, hpre_sub hxq_open⟩
  set x₁ : ℝ := sInf I_δ
  set x₂ : ℝ := sSup I_δ
  have hx₁_mem : x₁ ∈ I_δ := hI_closed.csInf_mem hI_ne hI_bddBelow
  have hx₂_mem : x₂ ∈ I_δ := hI_closed.csSup_mem hI_ne hI_bddAbove
  have hx₁_lt_xq : x₁ < x_q := (csInf_le hI_bddBelow (hpre_sub (hη_ball (by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)))).trans_lt
      (by linarith : x_q - η / 2 < x_q)
  have hxq_lt_x₂ : x_q < x₂ := (by linarith : x_q < x_q + η / 2).trans_le
    (le_csSup hI_bddAbove (hpre_sub (hη_ball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))))
  have hx₁₂ : x₁ < x₂ := hx₁_lt_xq.trans hxq_lt_x₂
  set w₁ : EuclideanSpace ℝ (Fin 2) := φ x₁
  set w₂ : EuclideanSpace ℝ (Fin 2) := φ x₂
  have hw₁_fr : w₁ ∈ frontier Ω := ⟨subset_closure hx₁_mem, fun hw₁_int ↦ by
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.preimage hφ_cont) x₁ hw₁_int
    have hmem : x₁ - r / 2 ∈ I_δ := hpre_sub (hr_ball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
    linarith [csInf_le hI_bddBelow hmem]⟩
  have hw₂_fr : w₂ ∈ frontier Ω := ⟨subset_closure hx₂_mem, fun hw₂_int ↦ by
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.preimage hφ_cont) x₂ hw₂_int
    have hmem : x₂ + r / 2 ∈ I_δ := hpre_sub (hr_ball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
    linarith [le_csSup hI_bddAbove hmem]⟩
  have hw_sub : w₂ - w₁ = (x₂ - x₁) • e₁ := by dsimp only [w₁, w₂, φ]; module
  have hw_norm : ‖w₂ - w₁‖ = x₂ - x₁ := by
    rw [hw_sub, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hx₁₂).le, he₁, mul_one]
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ by have h0 : ‖w₂ - w₁‖ = 0 := by simp [heq]
                                       linarith
  have hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier Ω := fun hsub ↦ by
    set t : ℝ := (x_q - x₁) / (x₂ - x₁)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hx₁_lt_xq) (sub_pos.mpr hx₁₂)
    have ht_lt : t < 1 := (div_lt_one (sub_pos.mpr hx₁₂)).mpr (by linarith)
    refine (hsub ⟨1 - t, t, sub_nonneg.mpr ht_lt.le, ht_pos.le, sub_add_cancel 1 t, ?_⟩).2 hq_int
    have hlin : (1 - t) * x₁ + t * x₂ = x_q := by
      dsimp only [t]; have := (sub_pos.mpr hx₁₂).ne'; field_simp; ring
    calc (1 - t) • w₁ + t • w₂
        = ((1 - t) + t) • p₀ + ((1 - t) * x₁ + t * x₂) • e₁ + ((1 - t) + t) • (δ • e₂) := by
          dsimp only [w₁, w₂, φ]; module
      _ = q := by rw [sub_add_cancel, one_smul, one_smul, hlin, ← hφ_xq]
  have hperp_w : perpUnit (w₂ - w₁) = e₂ := by
    rw [hw_sub, perpUnit_smul_pos (sub_pos.mpr hx₁₂), hperp]
  refine ⟨x₁, x₂, hx₁₂, hI_abs x₁ hx₁_mem, hI_abs x₂ hx₂_mem, hw₁_fr, hw₂_fr, hw_ne, hcut,
    hperp_w, hw_norm, fun z ↦ ?_⟩
  rw [hperp_w, show z - w₁ = (z - p₀) - (x₁ • e₁ + δ • e₂) by dsimp only [w₁, φ]; abel,
    inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    horth, real_inner_self_eq_norm_sq, he₂]; ring

private lemma area_sub_corner_cut_le {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hcomp : IsCompact Ω)
    {p₀ e₁ e₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {M δ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (hperp : perpUnit e₁ = e₂)
    (hM_pos : 0 < M) (hδ_pos : 0 < δ)
    (hwedge : ∀ z ∈ Ω, 0 ≤ ⟪z - p₀, e₂⟫ ∧ |⟪z - p₀, e₁⟫| ≤ M * ⟪z - p₀, e₂⟫)
    (hinner : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z - w₁, perpUnit (w₂ - w₁)⟫ = ⟪z - p₀, e₂⟫ - δ) :
    (μHE[2] Ω).toReal -
        (μHE[2] (Ω ∩ {z | 0 ≤ ⟪z - w₁, perpUnit (w₂ - w₁)⟫})).toReal ≤
      2 * M * δ ^ 2 := by
  have hvol_eq : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), (μHE[2] s).toReal = volume.real s :=
    fun s ↦ by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.real]
  rw [hvol_eq, hvol_eq, volume_real_sub_chordHalfPlaneCut hcomp w₁ w₂]
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := fun w ↦ by
    simpa only [he₁, inv_one, one_smul, hperp] using
      eq_inner_smul_add_inner_perpUnit_smul he₁_ne w
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ p₀ + u 0 • e₁ + u 1 • e₂
  have hψ_iso : Isometry ψ := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show ψ u - ψ v = (u 0 - v 0) • e₁ + (u 1 - v 1) • e₂ by dsimp only [ψ]; module,
      norm_sq_of_orthonormal he₁ he₂ horth, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  set R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u | u 0 ∈ Icc (-(M * δ)) (M * δ) ∧ u 1 ∈ Icc 0 δ}
  have hsub_R : {z ∈ Ω | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ < 0} ⊆ ψ '' R := fun z ⟨hzΩ, hz_lt⟩ ↦ by
    rw [hinner z, sub_lt_zero] at hz_lt
    obtain ⟨hy_nn, hx_abs⟩ := hwedge z hzΩ
    exact ⟨WithLp.toLp 2 ![⟪z - p₀, e₁⟫, ⟪z - p₀, e₂⟫],
      ⟨abs_le.mp (hx_abs.trans (mul_le_mul_of_nonneg_left hz_lt.le hM_pos.le)),
        ⟨hy_nn, hz_lt.le⟩⟩,
      by simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc, ← hexp (z - p₀),
        add_sub_cancel]⟩
  let eqv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp : MeasurePreserving eqv volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have himg_eqv : eqv '' R = Icc (-(M * δ)) (M * δ) ×ˢ Icc 0 δ := by
    ext ⟨a, b⟩
    simp only [R, eqv, mem_image, mem_ofPred_eq, mem_prod, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply, Prod.mk.injEq]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h0, h1⟩ ↦ ⟨h0 ▸ hu0, h1 ▸ hu1⟩,
      fun ⟨ha, hb⟩ ↦ ⟨WithLp.toLp 2 ![a, b], ⟨ha, hb⟩, rfl, rfl⟩⟩
  have hvol_eqv : volume R = volume (eqv '' R) := by
    rw [← hmp.map_eq, MeasurableEquiv.map_apply, MeasurableEquiv.preimage_image]
  have hvol_R : volume (ψ '' R) = ENNReal.ofReal (2 * M * δ ^ 2) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      hψ_iso.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol_eqv, himg_eqv,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith [mul_pos hM_pos hδ_pos])]; congr 1; ring
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub_R).trans_eq hvol_R)).trans_eq (ENNReal.toReal_ofReal (by positivity))

private lemma two_arcs_measure_ge_sum_norms {Ω F_le : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hγ0 : γ 0 = p₀) {u_min u_max : ℝ}
    (hu_min_pos : 0 < u_min) (hu_lt : u_min < u_max)
    (hu_max_lt : u_max < (μHE[1] (frontier Ω)).toReal)
    (hsub₁ : γ '' Icc 0 u_min ⊆ F_le) (hsub₂ : γ '' Icc u_max (μHE[1] (frontier Ω)).toReal ⊆ F_le)
    (hfin : μHE[1] F_le ≠ ⊤) :
    ‖γ u_min - p₀‖ + ‖γ u_max - p₀‖ ≤ (μHE[1] F_le).toReal := by
  obtain ⟨-, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨-, -, hγ0P, hinj, -, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hγP : γ P = p₀ := hγ0P.symm.trans hγ0
  set A₁ : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Icc 0 u_min
  set A₂ : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Icc u_max P
  have hinter_sub : A₁ ∩ A₂ ⊆ {p₀} := by
    rintro z ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, hs₂_eq⟩⟩
    rcases lt_or_eq_of_le hs₂.2 with hs₂_lt | rfl
    · exfalso
      have heq := hinj ⟨hs₁.1, (hs₁.2.trans_lt hu_lt).trans hu_max_lt⟩
        ⟨(hu_min_pos.trans hu_lt).le.trans hs₂.1, hs₂_lt⟩ hs₂_eq.symm
      linarith [hs₁.2, hs₂.1, hu_lt]
    · rw [mem_singleton_iff, ← hs₂_eq, hγP]
  have hnull_inter : μHE[1] (A₁ ∩ A₂) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_one]
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) zero_lt_one
    exact measure_mono_null hinter_sub (measure_singleton p₀)
  have hsum_A : μHE[1] A₁ + μHE[1] A₂ ≤ μHE[1] F_le := by
    rw [← measure_union_add_inter A₁ (isCompact_Icc.image hγ.continuous).isClosed.measurableSet,
      hnull_inter, add_zero]
    exact measure_mono (union_subset hsub₁ hsub₂)
  have hed₁ : ENNReal.ofReal ‖γ u_min - p₀‖ ≤ μHE[1] A₁ := by
    rw [← dist_eq_norm, ← edist_dist, ← hγ0, Measure.euclideanHausdorffMeasure_one]
    exact (isPreconnected_Icc.image γ hγ.continuous.continuousOn).edist_le_hausdorffMeasure
      (mem_image_of_mem γ ⟨hu_min_pos.le, le_rfl⟩) (mem_image_of_mem γ ⟨le_rfl, hu_min_pos.le⟩)
  have hed₂ : ENNReal.ofReal ‖γ u_max - p₀‖ ≤ μHE[1] A₂ := by
    rw [← dist_eq_norm, ← edist_dist, ← hγP, Measure.euclideanHausdorffMeasure_one]
    exact (isPreconnected_Icc.image γ hγ.continuous.continuousOn).edist_le_hausdorffMeasure
      (mem_image_of_mem γ ⟨le_rfl, hu_max_lt.le⟩) (mem_image_of_mem γ ⟨hu_max_lt.le, le_rfl⟩)
  have hle_enn : ENNReal.ofReal (‖γ u_min - p₀‖ + ‖γ u_max - p₀‖) ≤ μHE[1] F_le := by
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add hed₁ hed₂).trans hsum_A
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hfin hle_enn)

private lemma frontier_cap_length_ge_sum_norms {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) {p₀ e₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hp₀ : p₀ ∈ frontier Ω) (hw₁ : w₁ ∈ frontier Ω) (hw₂ : w₂ ∈ frontier Ω) (hw_ne : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier Ω) (hδ_pos : 0 < δ)
    (hinner : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z - w₁, perpUnit (w₂ - w₁)⟫ = ⟪z - p₀, e₂⟫ - δ) :
    ‖w₁ - p₀‖ + ‖w₂ - p₀‖ ≤
      (μHE[1] (frontier Ω ∩ {z | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0})).toReal := by
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  have hclosed : IsClosed Ω := isClosed_of_mem_planarAdmissibleSet hΩ
  have hopen_int : openSegment ℝ w₁ w₂ ⊆ interior Ω :=
    (not_segment_subset_frontier_iff hcomp hconv hw₁ hw₂).mp hcut
  have hseg_eq : Ω ∩ {z | ⟪z - p₀, e₂⟫ = δ} = segment ℝ w₁ w₂ := by
    simpa only [hinner, sub_eq_zero] using
      inter_inner_perpUnit_eq_zero_eq_segment hcomp hconv hw₁ hw₂ hw_ne hcut
  have hw₁_e₂ : ⟪w₁ - p₀, e₂⟫ = δ := (hseg_eq.symm ▸ left_mem_segment ℝ w₁ w₂).2
  have hw₂_e₂ : ⟪w₂ - p₀, e₂⟫ = δ := (hseg_eq.symm ▸ right_mem_segment ℝ w₁ w₂).2
  have hfr_eq_pair : frontier Ω ∩ {z | ⟪z - p₀, e₂⟫ = δ} = {w₁, w₂} := by
    refine Subset.antisymm ?_
      (insert_subset_iff.mpr ⟨⟨hw₁, hw₁_e₂⟩, singleton_subset_iff.mpr ⟨hw₂, hw₂_e₂⟩⟩)
    rintro z ⟨hz_fr, hz_eq⟩
    have hz_seg : z ∈ segment ℝ w₁ w₂ := hseg_eq ▸ ⟨hclosed.frontier_subset hz_fr, hz_eq⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simp
      · exact (hz_fr.2 (hopen_int ⟨a, b, ha_pos, hb_pos, hab, rfl⟩)).elim
  obtain ⟨γ₀, hγ₀⟩ := exists_isPeriodicArcLengthParam_of_mem_planarAdmissibleSet hΩ
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, γ₀ c₀ = p₀ := by rw [← mem_range, hγ₀.range_eq_frontier]; exact hp₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ₀ (t + c₀)
  have hγ : IsPeriodicArcLengthParam Ω γ := hγ₀.comp_add_right c₀
  obtain ⟨-, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, hγ0P, hinj, himg, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hγ0 : γ 0 = p₀ := by simpa only [γ, zero_add] using hc₀
  have hγP : γ P = p₀ := hγ0P.symm.trans hγ0
  have himg_Ico : γ '' Ico 0 P = frontier Ω := by
    rw [← himg]; refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact ⟨t, ⟨ht.1, hlt⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, hP⟩, hγ0P⟩
  obtain ⟨t₁, ht₁, hγt₁⟩ := himg_Ico ▸ hw₁
  obtain ⟨t₂, ht₂, hγt₂⟩ := himg_Ico ▸ hw₂
  have ht₁_pos : 0 < t₁ := (eq_or_lt_of_le ht₁.1).resolve_left fun h0 ↦ by
    have h := hw₁_e₂; rw [← hγt₁, ← h0, hγ0, sub_self, inner_zero_left] at h; linarith
  have ht₂_pos : 0 < t₂ := (eq_or_lt_of_le ht₂.1).resolve_left fun h0 ↦ by
    have h := hw₂_e₂; rw [← hγt₂, ← h0, hγ0, sub_self, inner_zero_left] at h; linarith
  have ht_ne : t₁ ≠ t₂ := fun heq ↦ hw_ne (hγt₁ ▸ hγt₂ ▸ congrArg γ heq)
  let h : ℝ → ℝ := fun t ↦ ⟪γ t - p₀, e₂⟫
  have hh_cont : Continuous h := (hγ.continuous.sub continuous_const).inner continuous_const
  have hh_eq_iff : ∀ t ∈ Ico 0 P, h t = δ ↔ t = t₁ ∨ t = t₂ := fun t ht ↦
    ⟨fun hht ↦ by
      have hmem : γ t ∈ frontier Ω ∩ {z | ⟪z - p₀, e₂⟫ = δ} :=
        ⟨himg_Ico ▸ mem_image_of_mem γ ht, hht⟩
      rw [hfr_eq_pair] at hmem
      exact hmem.imp (fun h1 ↦ hinj ht ht₁ (h1.trans hγt₁.symm))
        (fun h2 ↦ hinj ht ht₂ (h2.trans hγt₂.symm)),
     fun hdisj ↦ hdisj.elim (fun heq ↦ by rw [heq]; change ⟪γ t₁ - p₀, e₂⟫ = δ; rwa [hγt₁])
       (fun heq ↦ by rw [heq]; change ⟪γ t₂ - p₀, e₂⟫ = δ; rwa [hγt₂])⟩
  set u_min : ℝ := min t₁ t₂
  set u_max : ℝ := max t₁ t₂
  have hu_min_pos : 0 < u_min := lt_min ht₁_pos ht₂_pos
  have hu_max_lt : u_max < P := max_lt ht₁.2 ht₂.2
  have hu_lt : u_min < u_max := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · simpa only [u_min, u_max, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · simpa only [u_min, u_max, min_eq_right hgt.le, max_eq_left hgt.le] using hgt
  set F_le : Set (EuclideanSpace ℝ (Fin 2)) :=
    frontier Ω ∩ {z | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0}
  have hF_mem : ∀ t ∈ Icc 0 P, h t ≤ δ → γ t ∈ F_le := fun t ht hle ↦
    ⟨himg ▸ mem_image_of_mem γ ht, by
      change ⟪γ t - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0; rw [hinner]; linarith [hle]⟩
  have hsub₁ : γ '' Icc 0 u_min ⊆ F_le := by
    rintro _ ⟨t, ht, rfl⟩
    refine hF_mem t ⟨ht.1, ht.2.trans (hu_lt.le.trans hu_max_lt.le)⟩ ?_
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · by_contra hgt; push Not at hgt
      have hh0 : h 0 = 0 := by simp [h, hγ0]
      obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc ht.1 hh_cont.continuousOn
        ⟨by rw [hh0]; exact hδ_pos.le, hgt.le⟩
      rcases (hh_eq_iff s ⟨hs.1, (hs.2.trans_lt hlt).trans (hu_lt.trans hu_max_lt)⟩).mp hhs
        with heq | heq
      · linarith [hs.2.trans_lt hlt, min_le_left t₁ t₂]
      · linarith [hs.2.trans_lt hlt, min_le_right t₁ t₂]
    · rcases min_choice t₁ t₂ with hm | hm <;> rw [show u_min = min t₁ t₂ from rfl, hm]
      · exact ((hh_eq_iff t₁ ht₁).mpr (Or.inl rfl)).le
      · exact ((hh_eq_iff t₂ ht₂).mpr (Or.inr rfl)).le
  have hsub₂ : γ '' Icc u_max P ⊆ F_le := by
    rintro _ ⟨t, ht, rfl⟩
    refine hF_mem t ⟨(hu_min_pos.le.trans hu_lt.le).trans ht.1, ht.2⟩ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hgt_max
    · rcases max_choice t₁ t₂ with hm | hm <;> rw [show u_max = max t₁ t₂ from rfl, hm]
      · exact ((hh_eq_iff t₁ ht₁).mpr (Or.inl rfl)).le
      · exact ((hh_eq_iff t₂ ht₂).mpr (Or.inr rfl)).le
    · rcases lt_or_eq_of_le ht.2 with hlt_P | rfl
      · by_contra hgt; push Not at hgt
        have hhP : h P = 0 := by simp [h, hγP]
        obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc' ht.2 hh_cont.continuousOn
          ⟨by rw [hhP]; exact hδ_pos.le, hgt.le⟩
        rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
        · rcases (hh_eq_iff s ⟨(hu_min_pos.le.trans hu_lt.le).trans (hgt_max.le.trans hs.1),
            hs_lt⟩).mp hhs with heq | heq
          · linarith [le_max_left t₁ t₂, hgt_max.trans_le hs.1]
          · linarith [le_max_right t₁ t₂, hgt_max.trans_le hs.1]
        · linarith [hhP]
      · simp [h, hγP, hδ_pos.le]
  have hsum_norms : ‖γ u_min - p₀‖ + ‖γ u_max - p₀‖ = ‖w₁ - p₀‖ + ‖w₂ - p₀‖ := by
    rcases le_total t₁ t₂ with hle | hge
    · simp only [u_min, u_max, min_eq_left hle, max_eq_right hle, hγt₁, hγt₂]
    · simp only [u_min, u_max, min_eq_right hge, max_eq_left hge, hγt₁, hγt₂, add_comm]
  rw [← hsum_norms]
  exact two_arcs_measure_ge_sum_norms hγ hγ0 hu_min_pos hu_lt hu_max_lt hsub₁ hsub₂
    ((measure_mono inter_subset_left).trans_lt (perimeter_lt_top_of_mem_planarAdmissibleSet hΩ)).ne

private lemma sqrt_sq_add_sq_sub_abs_ge {M δ x : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hx : |x| ≤ M * δ) :
    (Real.sqrt (M ^ 2 + 1) + M)⁻¹ * δ ≤ Real.sqrt (x ^ 2 + δ ^ 2) - |x| := by
  set S : ℝ := Real.sqrt (M ^ 2 + 1) + M
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  set R : ℝ := Real.sqrt (x ^ 2 + δ ^ 2) + |x|
  have hR_pos : 0 < R := by
    have : 0 < Real.sqrt (x ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [R]; positivity
  have hsqrt_le : Real.sqrt (x ^ 2 + δ ^ 2) ≤ Real.sqrt (M ^ 2 + 1) * δ := by
    have hx_sq : x ^ 2 ≤ (M * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    calc Real.sqrt (x ^ 2 + δ ^ 2) ≤ Real.sqrt ((M ^ 2 + 1) * δ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (M ^ 2 + 1) * δ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
  have hprod : (Real.sqrt (x ^ 2 + δ ^ 2) - |x|) * R = δ ^ 2 := by
    dsimp only [R]
    calc (Real.sqrt (x ^ 2 + δ ^ 2) - |x|) * (Real.sqrt (x ^ 2 + δ ^ 2) + |x|)
        = Real.sqrt (x ^ 2 + δ ^ 2) ^ 2 - |x| ^ 2 := by ring
      _ = (x ^ 2 + δ ^ 2) - x ^ 2 := by rw [Real.sq_sqrt (by positivity), sq_abs]
      _ = δ ^ 2 := by ring
  refine (mul_le_mul_iff_left₀ hR_pos).mp ?_
  rw [hprod]
  calc S⁻¹ * δ * R ≤ S⁻¹ * δ * (S * δ) :=
        mul_le_mul_of_nonneg_left (by dsimp only [R, S]; linarith) (by positivity)
    _ = (S⁻¹ * S) * δ ^ 2 := by ring
    _ = δ ^ 2 := by rw [inv_mul_cancel₀ hS_pos.ne', one_mul]

/-- **Corner-cutting smoothness of energy minimizers.** For every `0 ≤ p` and `0 < lam`, the
underlying convex body `toPlanarConvexBody hmin.mem_planarAdmissibleSet` of any minimizer `Ω` of
`penalizedAvgDistEnergy p lam` over `planarAdmissibleSet` is smooth (`ConvexBody.IsSmooth`). -/
theorem isSmooth_toPlanarConvexBody_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hmin : IsEnergyMinimizer p lam Ω) :
    (toPlanarConvexBody hmin.mem_planarAdmissibleSet).IsSmooth := by
  have hΩ : Ω ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet
  by_contra hnot
  obtain ⟨p₀, e₁, e₂, z_int, M, hp₀, he₁, he₂, horth, hperp, hM_pos, hz_int, hy_int_pos,
    hwedge⟩ := exists_inward_wedge_frame_of_not_isSmooth hΩ hnot
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  set A : ℝ := (μHE[2] Ω).toReal
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hA_pos : 0 < A := area_pos_of_mem_planarAdmissibleSet hΩ
  have hP_pos : 0 < P := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  set c_M : ℝ := (Real.sqrt (M ^ 2 + 1) + M)⁻¹
  have hc_pos : 0 < c_M := inv_pos.mpr (by positivity)
  set y_int : ℝ := ⟪z_int - p₀, e₂⟫
  set δ : ℝ := (1 / 2 : ℝ) * min y_int (A * c_M / (P * M))
  have hmin_pos : 0 < min y_int (A * c_M / (P * M)) := lt_min hy_int_pos (by positivity)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_y : δ < y_int :=
    (show δ < min y_int (A * c_M / (P * M)) by dsimp only [δ]; linarith).trans_le (min_le_left _ _)
  have hδ_lt_th : δ < A * c_M / (P * M) :=
    (show δ < min y_int (A * c_M / (P * M)) by dsimp only [δ]; linarith).trans_le
      (min_le_right _ _)
  obtain ⟨x₁, x₂, _, hx₁_abs, hx₂_abs, hw₁_fr, hw₂_fr, hw_ne, hcut, -, hw_norm, hinner⟩ :=
    exists_corner_slice_chord hΩ hp₀ he₁ he₂ horth hperp hz_int hwedge hδ_pos hδ_lt_y
  set w₁ : EuclideanSpace ℝ (Fin 2) := p₀ + x₁ • e₁ + δ • e₂
  set w₂ : EuclideanSpace ℝ (Fin 2) := p₀ + x₂ • e₁ + δ • e₂
  set Ω_δ : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ {z | 0 ≤ ⟪z - w₁, perpUnit (w₂ - w₁)⟫}
  have hΩ_δ : Ω_δ ∈ planarAdmissibleSet :=
    mem_planarAdmissibleSet.mpr ⟨isCompact_chordHalfPlaneCut hcomp w₁ w₂,
      convex_chordHalfPlaneCut hconv w₁ w₂,
      dimH_chordHalfPlaneCut hcomp hconv hw₁_fr hw₂_fr hw_ne hcut⟩
  have hdist_le : averageDistTerm p Ω_δ ≤ averageDistTerm p Ω := by
    rw [averageDistTerm_def, averageDistTerm_def]
    exact setIntegral_infDist_frontier_rpow_chordCut_le hcomp w₁ w₂ hp
  set A_δ : ℝ := (μHE[2] Ω_δ).toReal
  set P_δ : ℝ := (μHE[1] (frontier Ω_δ)).toReal
  have hA_δ_pos : 0 < A_δ := area_pos_of_mem_planarAdmissibleSet hΩ_δ
  have hΔA : A - A_δ ≤ 2 * M * δ ^ 2 :=
    area_sub_corner_cut_le hcomp he₁ he₂ horth hperp hM_pos hδ_pos hwedge hinner
  have hw₁_norm : ‖w₁ - p₀‖ = Real.sqrt (x₁ ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), show w₁ - p₀ = x₁ • e₁ + δ • e₂ by dsimp only [w₁]; abel,
      norm_sq_of_orthonormal he₁ he₂ horth]
  have hw₂_norm : ‖w₂ - p₀‖ = Real.sqrt (x₂ ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), show w₂ - p₀ = x₂ • e₁ + δ • e₂ by dsimp only [w₂]; abel,
      norm_sq_of_orthonormal he₁ he₂ horth]
  have hΔP_eq : P - P_δ =
      (μHE[1] (frontier Ω ∩ {z | ⟪z - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0})).toReal - ‖w₂ - w₁‖ :=
    toReal_euclideanHausdorffMeasure_one_frontier_sub hcomp hconv hw₁_fr hw₂_fr hw_ne hcut
      (perimeter_lt_top_of_mem_planarAdmissibleSet hΩ)
  have hcap_ge := frontier_cap_length_ge_sum_norms hΩ hp₀ hw₁_fr hw₂_fr hw_ne hcut hδ_pos hinner
  have hchord_le : ‖w₂ - w₁‖ ≤ |x₁| + |x₂| := by
    rw [hw_norm]; linarith [neg_le_abs x₁, le_abs_self x₂]
  have hc₁ := sqrt_sq_add_sq_sub_abs_ge hM_pos hδ_pos hx₁_abs
  have hc₂ := sqrt_sq_add_sq_sub_abs_ge hM_pos hδ_pos hx₂_abs
  have hΔP_ge : 2 * c_M * δ ≤ P - P_δ := by
    rw [hΔP_eq]; rw [hw₁_norm, hw₂_norm] at hcap_ge; linarith
  have hPM_lt : P * M * δ < A * c_M := by
    simpa only [mul_comm (P * M) δ] using (lt_div_iff₀ (mul_pos hP_pos hM_pos)).mp hδ_lt_th
  have hprod_lt : P_δ * A < P * A_δ := by
    have hquad_lt : 2 * P * M * δ ^ 2 < 2 * A * c_M * δ := by nlinarith [hPM_lt, hδ_pos]
    linarith [mul_le_mul_of_nonneg_right (by linarith : P_δ ≤ P - 2 * c_M * δ) hA_pos.le,
      mul_le_mul_of_nonneg_left (by linarith : A - 2 * M * δ ^ 2 ≤ A_δ) hP_pos.le]
  have hratio_lt : perimeterAreaRatio Ω_δ < perimeterAreaRatio Ω := by
    rw [perimeterAreaRatio_def, perimeterAreaRatio_def]
    exact (div_lt_div_iff₀ hA_δ_pos hA_pos).mpr hprod_lt
  have henergy_lt : penalizedAvgDistEnergy p lam Ω_δ < penalizedAvgDistEnergy p lam Ω := by
    rw [penalizedAvgDistEnergy_def, penalizedAvgDistEnergy_def]
    exact add_lt_add_of_le_of_lt hdist_le (mul_lt_mul_of_pos_left hratio_lt hlam)
  exact henergy_lt.not_ge (hmin.le_of_mem hΩ_δ)

end CornerCutting

end Papers.arxiv_2201_10100

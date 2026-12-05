module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12472.SphericalSimplexVolume
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic

/-!
# Steiner Symmetrization Proof of Lemma `\ref{p}`

Formalization of the Appendix (Section 7, `main.tex:360-382`) proof of Lemma `\ref{p}`
(`main.tex:214-216`) in Sergiy Borodachov's paper
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`): among all $(d-1)$-simplices inscribed in a spherical hyperplane slice
$H \cap S^{d-1}$ at distance $a \in (0, 1)$ from the origin, the radial projection onto $S^{d-1}$
attains maximum $(d-1)$-dimensional spherical volume if and only if the simplex is regular.

## Main declarations

* `Papers.«arxiv-2210.12472».lemma_p_maximizer_iff_isRegularSimplex`: characterization of
  volume-maximizing inscribed $(d-1)$-simplices in an arbitrary slice hyperplane as the regular
  simplices.
* `Papers.«arxiv-2210.12472».toSphere_radialProjImage_le_of_isRegularSimplex`: every inscribed
  $(d-1)$-simplex has projected spherical volume at most that of an inscribed regular simplex.
* `Papers.«arxiv-2210.12472».toSphere_radialProjImage_lt_of_not_isRegularSimplex`: strict volume
  inequality for non-regular inscribed $(d-1)$-simplices.
* `Papers.«arxiv-2210.12472».lemma_p_coordHyperplane`: literal statement of Lemma `\ref{p}` on the
  coordinate hyperplane $x_d = a$ in $(d-1)$-dimensional Euclidean Hausdorff measure `μHE[d - 1]`.

## Source correspondence

* Lemma `\ref{p}` (`main.tex:214-216`) and Appendix proof (`main.tex:360-382`):
  `lemma_p_maximizer_iff_isRegularSimplex`, `toSphere_radialProjImage_le_of_isRegularSimplex`,
  `toSphere_radialProjImage_lt_of_not_isRegularSimplex`, `lemma_p_coordHyperplane`.
-/

public section

namespace Papers.arxiv_2210_12472

open scoped InnerProductSpace MeasureTheory
open Metric Set Filter Topology MeasureTheory

section SliceBasisHelpers

private theorem inner_z_of_closedSimplex {d n : ℕ} (z : UnitSphere d) {a : ℝ}
    {Y : Affine.Simplex ℝ (Euc d) n} (hY : ∀ i, Y.points i ∈ sliceHyperplane z a)
    {p : Euc d} (hp : p ∈ Y.closedSimplex) : ⟪(z : Euc d), p⟫_ℝ = a := by
  rcases Y.mem_closedSimplex_iff.mp hp with ⟨α, _, hα1, rfl⟩
  rw [inner_sum]
  calc
    ∑ i, ⟪(z : Euc d), α i • Y.points i⟫_ℝ = ∑ i, α i * a :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, mem_sliceHyperplane_iff.mp (hY i)]
    _ = (∑ i, α i) * a := (Finset.sum_mul _ _ _).symm
    _ = a := by rw [hα1, one_mul]

private theorem zero_notMem_closedSimplex {d n : ℕ} (z : UnitSphere d) {a : ℝ} (ha : 0 < a)
    {Y : Affine.Simplex ℝ (Euc d) n} (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    (0 : Euc d) ∉ Y.closedSimplex := fun h0 ↦ by
  have h := inner_z_of_closedSimplex z hY h0
  rw [inner_zero_right] at h
  linarith

private theorem linearIndependent_slice {d : ℕ} (z : UnitSphere d) {a : ℝ} (ha : a ≠ 0)
    (Y : Affine.Simplex ℝ (Euc d) (d - 1)) (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    LinearIndependent ℝ Y.points := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ i, g i = 0 := by
    have h0 : ⟪(z : Euc d), ∑ i, g i • Y.points i⟫_ℝ = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at h0
    have h0' : (∑ i, g i) * a = 0 := by
      calc
        (∑ i, g i) * a = ∑ i, g i * a := Finset.sum_mul _ _ _
        _ = ∑ i, ⟪(z : Euc d), g i • Y.points i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [inner_smul_right, mem_sliceHyperplane_iff.mp (hY i)]
        _ = 0 := h0
    exact (mul_eq_zero.mp h0').resolve_right ha
  refine (affineIndependent_iff_of_fintype ℝ Y.points).mp Y.independent g hsum ?_
  rwa [Finset.univ.weightedVSub_eq_linear_combination hsum]

private noncomputable def sliceBasis {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d) {a : ℝ}
    (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) :
    Module.Basis (Fin ((d - 1) + 1)) ℝ (Euc d) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_slice z ha Y hY) (by simp; omega)

private theorem sliceBasis_apply {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d) {a : ℝ}
    (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) (i : Fin ((d - 1) + 1)) :
    sliceBasis hd z ha Y hY i = Y.points i := by
  simp [sliceBasis]

private theorem mem_coneBall_simplex_iff {d : ℕ}
    (Y : Affine.Simplex ℝ (Euc d) (d - 1)) (x : Euc d) :
    x ∈ coneBall Y.closedSimplex ↔
      (∃ c : Fin ((d - 1) + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • Y.points i) ∧ ‖x‖ ≤ 1 := by
  rw [mem_coneBall_iff, mem_coneHull_iff]
  constructor
  · rintro ⟨⟨t, y, ht, hy, rfl⟩, hnorm⟩
    rcases Y.mem_closedSimplex_iff.mp hy with ⟨α, hα0, _, rfl⟩
    refine ⟨⟨fun i ↦ t * α i, fun i ↦ mul_nonneg ht (hα0 i), ?_⟩, hnorm⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul t (α i) (Y.points i)).symm
  · rintro ⟨⟨c, hc0, rfl⟩, hnorm⟩
    refine ⟨?_, hnorm⟩
    set t : ℝ := ∑ i, c i
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hc0 i
    rcases ht0.eq_or_lt with hteq | htpos
    · have hci : ∀ i, c i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc0 j).mp hteq.symm i (Finset.mem_univ i)
      refine ⟨0, Y.points ⟨0, Nat.succ_pos _⟩, le_rfl, Y.point_mem_closedSimplex _, ?_⟩
      simp [hci]
    · refine ⟨t, ∑ i, (c i / t) • Y.points i, ht0, Y.mem_closedSimplex_iff.mpr
        ⟨fun i ↦ c i / t, fun i ↦ div_nonneg (hc0 i) ht0,
          by rw [← Finset.sum_div, div_self htpos.ne'], rfl⟩, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_smul, mul_div_cancel₀ _ htpos.ne']

private theorem mem_coneBall_simplex_iff_equivFun {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha : a ≠ 0) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a) (x : Euc d) :
    x ∈ coneBall Y.closedSimplex ↔
      (∀ i, 0 ≤ (sliceBasis hd z ha Y hY).equivFun x i) ∧ ‖x‖ ≤ 1 := by
  set b := sliceBasis hd z ha Y hY
  rw [mem_coneBall_simplex_iff Y x]
  constructor
  · rintro ⟨⟨c, hc0, rfl⟩, hnorm⟩
    refine ⟨fun i ↦ ?_, hnorm⟩
    have heq : b.equivFun (∑ j, c j • Y.points j) i = c i := by
      have hsum : ∑ j, c j • Y.points j = ∑ j, c j • b j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sliceBasis_apply]
      rw [hsum, map_sum, Finset.sum_apply]
      have hterm : ∀ j, b.equivFun (c j • b j) i = if j = i then c j else 0 := fun j ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, b.equivFun_self]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [heq]
    exact hc0 i
  · rintro ⟨hpos, hnorm⟩
    refine ⟨⟨fun i ↦ b.equivFun x i, hpos, ?_⟩, hnorm⟩
    calc
      x = ∑ i, b.equivFun x i • b i := (b.sum_equivFun x).symm
      _ = ∑ i, b.equivFun x i • Y.points i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sliceBasis_apply]

end SliceBasisHelpers

section UnequalEdges

private theorem exists_unequal_adjacent_edges {d : ℕ} (hd : 3 ≤ d)
    (Y : Affine.Simplex ℝ (Euc d) (d - 1)) (hnot : ¬ IsRegularSimplex Y) :
    ∃ i₁ i₂ i₃ : Fin ((d - 1) + 1),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      dist (Y.points i₃) (Y.points i₁) ≠ dist (Y.points i₃) (Y.points i₂) := by
  by_contra hall
  push Not at hall
  let i₀ : Fin ((d - 1) + 1) := ⟨0, by omega⟩
  let i₁ : Fin ((d - 1) + 1) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
  have hc_pos : 0 < dist (Y.points i₀) (Y.points i₁) :=
    dist_pos.mpr fun h ↦ h01 (Y.independent.injective h)
  have hfrom0 : ∀ k, k ≠ i₀ → dist (Y.points i₀) (Y.points k) = dist (Y.points i₀) (Y.points i₁) :=
    fun k hk0 ↦ by
      by_cases hk1 : k = i₁
      · subst hk1; rfl
      · exact hall k i₁ i₀ hk1 hk0 h01.symm
  refine hnot ((isRegularSimplex_iff Y).mpr
    ⟨dist (Y.points i₀) (Y.points i₁), hc_pos, fun a b hab ↦ ?_⟩)
  by_cases ha0 : a = i₀
  · subst ha0; exact hfrom0 b hab.symm
  · by_cases hb0 : b = i₀
    · subst hb0; rw [dist_comm]; exact hfrom0 a ha0
    · calc
        dist (Y.points a) (Y.points b) = dist (Y.points a) (Y.points i₀) :=
          hall b i₀ a hb0 hab.symm (Ne.symm ha0)
        _ = dist (Y.points i₀) (Y.points a) := dist_comm _ _
        _ = dist (Y.points i₀) (Y.points i₁) := hfrom0 a ha0

end UnequalEdges

section SteinerStep

private theorem steiner_symmetrize_simplex {d : ℕ} (z : UnitSphere d) {a : ℝ}
    (ha0 : 0 < a) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    {i₁ i₂ i₃ : Fin ((d - 1) + 1)} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hdist : dist (Y.points i₃) (Y.points i₁) ≠ dist (Y.points i₃) (Y.points i₂)) :
    ∃ Y' : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, Y'.points i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1) ∧
      ‖Y'.points i₃‖ < 1 ∧
      volume (coneBall Y.closedSimplex) ≤ volume (coneBall Y'.closedSimplex) := by
  have hliY : LinearIndependent ℝ Y.points :=
    linearIndependent_slice z ha0.ne' Y fun i ↦ (hY i).1
  let v₁₂ : Euc d := Y.points i₁ - Y.points i₂
  have hv₁₂_ne : v₁₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ h12 (Y.independent.injective h)
  have hnv₁₂_pos : 0 < ‖v₁₂‖ := norm_pos_iff.mpr hv₁₂_ne
  let e : Euc d := ‖v₁₂‖⁻¹ • v₁₂
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv₁₂_pos.ne']
  have he_inner_self : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have he_z : ⟪e, (z : Euc d)⟫_ℝ = 0 := by
    rw [real_inner_comm (z : Euc d) e]
    simp only [e, v₁₂, inner_smul_right, inner_sub_right,
      mem_sliceHyperplane_iff.mp (hY i₁).1, mem_sliceHyperplane_iff.mp (hY i₂).1,
      sub_self, mul_zero]
  have he_i1_i2 : ⟪e, Y.points i₁⟫_ℝ = -⟪e, Y.points i₂⟫_ℝ := by
    have hsum0 : ⟪v₁₂, Y.points i₁ + Y.points i₂⟫_ℝ = 0 := by
      simp only [v₁₂, inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp (hY i₁).2, mem_sphere_zero_iff_norm.mp (hY i₂).2,
        real_inner_comm (Y.points i₁) (Y.points i₂)]
      ring
    have hsum0' : ⟪e, Y.points i₁ + Y.points i₂⟫_ℝ = 0 := by
      simp only [e, inner_smul_left, conj_trivial, hsum0, mul_zero]
    rw [inner_add_right] at hsum0'
    linarith
  have he_diff : ⟪e, v₁₂⟫_ℝ = ‖v₁₂‖ := by
    simp only [e, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [hnv₁₂_pos.ne']
  have he_i1_val : 2 * ⟪e, Y.points i₁⟫_ℝ = ‖v₁₂‖ := by
    have h := he_diff
    simp only [v₁₂, inner_sub_right] at h
    linarith [he_i1_i2]
  have he_i2_val : 2 * ⟪e, Y.points i₂⟫_ℝ = -‖v₁₂‖ := by linarith [he_i1_val, he_i1_i2]
  have he_i3_ne : ⟪e, Y.points i₃⟫_ℝ ≠ 0 := by
    intro h0
    have hv0 : ⟪v₁₂, Y.points i₃⟫_ℝ = 0 := by
      simp only [e, inner_smul_left, conj_trivial] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hnv₁₂_pos.ne')
    simp only [v₁₂, inner_sub_left] at hv0
    have hinner : ⟪Y.points i₃, Y.points i₁⟫_ℝ = ⟪Y.points i₃, Y.points i₂⟫_ℝ := by
      rw [real_inner_comm (Y.points i₁) (Y.points i₃),
        real_inner_comm (Y.points i₂) (Y.points i₃)]
      linarith
    have hsq : dist (Y.points i₃) (Y.points i₁) ^ 2 = dist (Y.points i₃) (Y.points i₂) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
        mem_sphere_zero_iff_norm.mp (hY i₁).2, mem_sphere_zero_iff_norm.mp (hY i₂).2, hinner]
    have hd1 : 0 ≤ dist (Y.points i₃) (Y.points i₁) := dist_nonneg
    have hd2 : 0 ≤ dist (Y.points i₃) (Y.points i₂) := dist_nonneg
    exact hdist (by nlinarith)
  let πL : Euc d → Euc d := fun v ↦ v - ⟪e, v⟫_ℝ • e
  let R : Euc d → Euc d := fun v ↦ v - (2 * ⟪e, v⟫_ℝ) • e
  have hR_norm : ∀ v, ‖R v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [R]
      rw [norm_sub_sq_real, norm_smul, he, mul_one, inner_smul_right,
        real_inner_comm e v, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (R v), norm_nonneg v]
  have hR_add : ∀ u v, R (u + v) = R u + R v := fun u v ↦ by
    simp only [R, inner_add_right]; module
  have hR_smul : ∀ (c : ℝ) v, R (c • v) = c • R v := fun c v ↦ by
    simp only [R, inner_smul_right]; module
  have hR_sum : ∀ (f : Fin ((d - 1) + 1) → Euc d), R (∑ i, f i) = ∑ i, R (f i) := fun f ↦ by
    simp only [R, inner_sum, Finset.mul_sum, Finset.sum_smul, Finset.sum_sub_distrib]
  have hR_i1 : R (Y.points i₁) = Y.points i₂ := by
    simp only [R, he_i1_val, e, smul_smul, mul_inv_cancel₀ hnv₁₂_pos.ne', one_smul, v₁₂,
      sub_sub_cancel]
  have hR_i2 : R (Y.points i₂) = Y.points i₁ := by
    rw [show R (Y.points i₂) = Y.points i₂ - (-‖v₁₂‖) • (‖v₁₂‖⁻¹ • v₁₂) by
        simp only [R, he_i2_val, e],
      neg_smul, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hnv₁₂_pos.ne', one_smul]
    simp [v₁₂]
  have hadd_R : ∀ v, v + R v = (2 : ℝ) • πL v := fun v ↦ by
    simp only [R, πL]; module
  have hπL_norm_sq : ∀ v, ‖πL v‖ ^ 2 = ‖v‖ ^ 2 - ⟪e, v⟫_ℝ ^ 2 := fun v ↦ by
    simp only [πL]
    rw [norm_sub_sq_real, norm_smul, he, mul_one, inner_smul_right,
      real_inner_comm e v, Real.norm_eq_abs, sq_abs]
    ring
  have hπL_orth : ∀ v, πL v ∈ (ℝ ∙ e)ᗮ := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [πL, inner_sub_right, inner_smul_right, he_inner_self, mul_one, sub_self]
  let y' : Fin ((d - 1) + 1) → Euc d :=
    fun i ↦ if i = i₁ ∨ i = i₂ then Y.points i else πL (Y.points i)
  have hy'_mem : ∀ i, y' i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1 := fun i ↦ by
    dsimp only [y']
    split_ifs with h
    · exact ⟨(hY i).1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (hY i).2).le⟩
    · refine ⟨?_, mem_closedBall_zero_iff.mpr ?_⟩
      · rw [mem_sliceHyperplane_iff]
        simp only [πL, inner_sub_right, inner_smul_right,
          real_inner_comm e (z : Euc d), he_z, mul_zero, sub_zero]
        exact mem_sliceHyperplane_iff.mp (hY i).1
      · have hsq : ‖πL (Y.points i)‖ ^ 2 ≤ 1 := by
          rw [hπL_norm_sq, mem_sphere_zero_iff_norm.mp (hY i).2]
          nlinarith [sq_nonneg ⟪e, Y.points i⟫_ℝ]
        nlinarith [norm_nonneg (πL (Y.points i))]
  have hy'_i3 : ‖y' i₃‖ < 1 := by
    have hnot12 : ¬ (i₃ = i₁ ∨ i₃ = i₂) := by push Not; exact ⟨h13.symm, h23.symm⟩
    simp only [y', hnot12, ite_false]
    have hsq : ‖πL (Y.points i₃)‖ ^ 2 < 1 := by
      rw [hπL_norm_sq, mem_sphere_zero_iff_norm.mp (hY i₃).2]
      have hpos : 0 < ⟪e, Y.points i₃⟫_ℝ ^ 2 := sq_pos_of_ne_zero he_i3_ne
      linarith
    nlinarith [norm_nonneg (πL (Y.points i₃))]
  have hli' : LinearIndependent ℝ y' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let coeff : Fin ((d - 1) + 1) → ℝ :=
      fun i ↦ if i = i₁ ∨ i = i₂ then 0 else ⟪e, Y.points i⟫_ℝ
    set s : ℝ := ∑ i, g i * coeff i
    have hcomb : ∑ i, (g i - (if i = i₁ then s * ‖v₁₂‖⁻¹ else
        if i = i₂ then -(s * ‖v₁₂‖⁻¹) else 0)) • Y.points i = 0 := by
      have h1 : ∑ i, g i • y' i = (∑ i, g i • Y.points i) - s • e := by
        have hterm : ∀ i, g i • y' i = g i • Y.points i - (g i * coeff i) • e := fun i ↦ by
          dsimp only [y', coeff]
          split_ifs
          · simp
          · simp only [πL, smul_sub, mul_smul]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rfl
      have h2 : s • e = ∑ i, (if i = i₁ then s * ‖v₁₂‖⁻¹ else
          if i = i₂ then -(s * ‖v₁₂‖⁻¹) else 0) • Y.points i := by
        have heq : ∑ i, (if i = i₁ then s * ‖v₁₂‖⁻¹ else
            if i = i₂ then -(s * ‖v₁₂‖⁻¹) else 0) • Y.points i =
            (s * ‖v₁₂‖⁻¹) • Y.points i₁ - (s * ‖v₁₂‖⁻¹) • Y.points i₂ := by
          have hterm : ∀ i, (if i = i₁ then s * ‖v₁₂‖⁻¹ else
              if i = i₂ then -(s * ‖v₁₂‖⁻¹) else 0) • Y.points i =
              (if i = i₁ then (s * ‖v₁₂‖⁻¹) • Y.points i else 0) -
              (if i = i₂ then (s * ‖v₁₂‖⁻¹) • Y.points i else 0) := fun i ↦ by
            by_cases hi1 : i = i₁
            · subst hi1; simp [h12]
            · by_cases hi2 : i = i₂
              · subst hi2; simp [hi1]
              · simp [hi1, hi2]
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [heq, ← smul_sub, mul_smul]
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← h2, ← h1, hg]
    have hcoeff0 := (Fintype.linearIndependent_iff.mp hliY) _ hcomb
    have hother : ∀ i, i ≠ i₁ → i ≠ i₂ → g i = 0 := fun i hi1 hi2 ↦ by
      have hi := hcoeff0 i
      simp only [hi1, hi2, ite_false, sub_zero] at hi
      exact hi
    have hs0 : s = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi1 : i = i₁
      · subst hi1; simp [coeff]
      · by_cases hi2 : i = i₂
        · subst hi2; simp [coeff]
        · rw [hother i hi1 hi2, zero_mul]
    intro i
    have hi := hcoeff0 i
    rw [hs0, zero_mul, neg_zero] at hi
    simp only [ite_self, sub_zero] at hi
    exact hi
  obtain ⟨Y', hY'_pts⟩ : ∃ Y' : Affine.Simplex ℝ (Euc d) (d - 1), Y'.points = y' :=
    ⟨⟨y', hli'.affineIndependent⟩, rfl⟩
  have hY'_mem : ∀ i, Y'.points i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1 := fun i ↦ by
    rw [hY'_pts]; exact hy'_mem i
  have hproj_eq : ∀ c₁ c₂ : Fin ((d - 1) + 1) → ℝ,
      πL (∑ i, c₁ i • Y.points i) = πL (∑ i, c₂ i • Y.points i) →
      ∀ i, i ≠ i₁ → i ≠ i₂ → c₁ i = c₂ i := fun c₁ c₂ hπ i hi1 hi2 ↦ by
    set r : ℝ := ⟪e, ∑ j, (c₁ j - c₂ j) • Y.points j⟫_ℝ
    have hdiff_eq : ∑ j, (c₁ j - c₂ j) • Y.points j = r • e := by
      have hsub : πL (∑ j, c₁ j • Y.points j) - πL (∑ j, c₂ j • Y.points j) = 0 :=
        sub_eq_zero.mpr hπ
      have hlhs : πL (∑ j, c₁ j • Y.points j) - πL (∑ j, c₂ j • Y.points j) =
          (∑ j, (c₁ j - c₂ j) • Y.points j) - r • e := by
        simp only [πL, r, sub_smul, Finset.sum_sub_distrib, inner_sub_right]
        module
      exact sub_eq_zero.mp (hlhs ▸ hsub)
    have hre : r • e = ∑ j, (if j = i₁ then r * ‖v₁₂‖⁻¹ else
        if j = i₂ then -(r * ‖v₁₂‖⁻¹) else 0) • Y.points j := by
      have hterm : ∀ j, (if j = i₁ then r * ‖v₁₂‖⁻¹ else
          if j = i₂ then -(r * ‖v₁₂‖⁻¹) else 0) • Y.points j =
          (if j = i₁ then (r * ‖v₁₂‖⁻¹) • Y.points j else 0) -
          (if j = i₂ then (r * ‖v₁₂‖⁻¹) • Y.points j else 0) := fun j ↦ by
        by_cases hj1 : j = i₁
        · subst hj1; simp [h12]
        · by_cases hj2 : j = i₂
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← smul_sub, mul_smul]
    have hcomb : ∑ j, ((c₁ j - c₂ j) - (if j = i₁ then r * ‖v₁₂‖⁻¹ else
        if j = i₂ then -(r * ‖v₁₂‖⁻¹) else 0)) • Y.points j = 0 := by
      rw [Finset.sum_congr rfl fun j _ ↦ sub_smul (c₁ j - c₂ j) _ (Y.points j),
        Finset.sum_sub_distrib, ← hre, hdiff_eq, sub_self]
    have hi := (Fintype.linearIndependent_iff.mp hliY) _ hcomb i
    simp only [hi1, hi2, ite_false, sub_zero] at hi
    linarith
  have hsub : TauCeti.steinerSymmetrization e he (coneBall Y.closedSimplex) ⊆
      coneBall Y'.closedSimplex := by
    intro x hx
    let p : (ℝ ∙ e)ᗮ := ⟨πL x, hπL_orth x⟩
    let t : ℝ := ⟪e, x⟫_ℝ
    have hx_eq : x = (p : Euc d) + t • e := by simp [p, πL, t]
    rw [hx_eq, TauCeti.mem_steinerSymmetrization e he (coneBall Y.closedSimplex) p t] at hx
    let I : Set ℝ := {u : ℝ | (p : Euc d) + u • e ∈ coneBall Y.closedSimplex}
    change t ∈ Metric.eball (0 : ℝ) (volume I / 2) at hx
    have hI_nonempty : I.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty, ENNReal.zero_div] at hx
      simp at hx
    have hI_sub_ball : I ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu ↦ by
      have hnorm : ‖(p : Euc d) + u • e‖ ≤ 1 := (mem_coneBall_iff.mp hu).2
      have hpe : ⟪(p : Euc d), e⟫_ℝ = 0 := by
        rw [real_inner_comm e (p : Euc d)]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2
      have hsq : ‖(p : Euc d)‖ ^ 2 + u ^ 2 ≤ 1 := by
        have hnsq : ‖(p : Euc d) + u • e‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg ((p : Euc d) + u • e)]
        rw [norm_add_sq_real, norm_smul, he, mul_one, inner_smul_right, hpe, mul_zero,
          Real.norm_eq_abs, sq_abs] at hnsq
        linarith
      have hu_sq : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖(p : Euc d)‖]
      exact ⟨by nlinarith, by nlinarith⟩
    have h0Y : (0 : Euc d) ∉ Y.closedSimplex :=
      zero_notMem_closedSimplex z ha0 fun i ↦ (hY i).1
    have hI_closed : IsClosed I :=
      (isCompact_coneBall Y.isCompact_closedSimplex h0Y).isClosed.preimage
        (continuous_const.add (continuous_id.smul continuous_const))
    have hI_compact : IsCompact I := isCompact_Icc.of_isClosed_subset hI_closed hI_sub_ball
    let u₁ : ℝ := sInf I
    let u₂ : ℝ := sSup I
    have hu₁_mem : u₁ ∈ I := hI_compact.sInf_mem hI_nonempty
    have hu₂_mem : u₂ ∈ I := hI_compact.sSup_mem hI_nonempty
    have hI_sub_Icc : I ⊆ Set.Icc u₁ u₂ := fun u hu ↦
      ⟨csInf_le hI_compact.bddBelow hu, le_csSup hI_compact.bddAbove hu⟩
    have hvol_le : volume I ≤ ENNReal.ofReal (u₂ - u₁) := by
      calc
        volume I ≤ volume (Set.Icc u₁ u₂) := measure_mono hI_sub_Icc
        _ = ENNReal.ofReal (u₂ - u₁) := Real.volume_Icc
    have ht_lt : |t| < (u₂ - u₁) / 2 := by
      have h1 : edist t 0 < ENNReal.ofReal (u₂ - u₁) / 2 :=
        lt_of_lt_of_le (Metric.mem_eball.mp hx) (ENNReal.div_le_div_right hvol_le 2)
      rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have hpos : 0 < (u₂ - u₁) / 2 := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at h1
        exact not_lt_zero h1
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp h1
    let x₁ : Euc d := (p : Euc d) + u₁ • e
    let x₂ : Euc d := (p : Euc d) + u₂ • e
    rcases (mem_coneBall_simplex_iff Y x₁).mp hu₁_mem with ⟨⟨c₁, hc₁0, hx₁_eq⟩, hx₁_norm⟩
    rcases (mem_coneBall_simplex_iff Y x₂).mp hu₂_mem with ⟨⟨c₂, hc₂0, hx₂_eq⟩, hx₂_norm⟩
    have hπ_p : ∀ u : ℝ, πL ((p : Euc d) + u • e) = (p : Euc d) := fun u ↦ by
      have hpe : ⟪e, (p : Euc d)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2
      simp only [πL, inner_add_right, hpe, inner_smul_right, he_inner_self, mul_one, zero_add,
        add_sub_cancel_right]
    have hc_eq : ∀ i, i ≠ i₁ → i ≠ i₂ → c₁ i = c₂ i :=
      hproj_eq c₁ c₂ (by rw [← hx₁_eq, ← hx₂_eq, hπ_p u₁, hπ_p u₂])
    have hR_pu : ∀ u : ℝ, R ((p : Euc d) + u • e) = (p : Euc d) - u • e := fun u ↦ by
      have hpe : ⟪e, (p : Euc d)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2
      simp only [R, inner_add_right, hpe, inner_smul_right, he_inner_self, mul_one, zero_add]
      module
    have hmid_mem : ∀ (a₁ a₂ : Fin ((d - 1) + 1) → ℝ) (w₁ w₂ : Euc d),
        (∀ i, 0 ≤ a₁ i) → (∀ i, 0 ≤ a₂ i) →
        (∀ i, i ≠ i₁ → i ≠ i₂ → a₁ i = a₂ i) →
        w₁ = ∑ i, a₁ i • Y.points i → w₂ = ∑ i, a₂ i • Y.points i →
        ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 →
        (1 / 2 : ℝ) • (w₂ + R w₁) ∈ coneBall Y'.closedSimplex := by
      intro a₁ a₂ w₁ w₂ ha₁0 ha₂0 ha_eq hw₁ hw₂ hnw₁ hnw₂
      rw [mem_coneBall_simplex_iff Y']
      refine ⟨⟨fun i ↦ if i = i₁ then (a₂ i₁ + a₁ i₂) / 2 else
          if i = i₂ then (a₂ i₂ + a₁ i₁) / 2 else a₁ i, fun i ↦ ?_, ?_⟩, ?_⟩
      · dsimp only
        split_ifs
        · linarith [ha₂0 i₁, ha₁0 i₂]
        · linarith [ha₂0 i₂, ha₁0 i₁]
        · exact ha₁0 i
      · rw [hw₁, hw₂, hR_sum]
        have hR_term : ∑ i, R (a₁ i • Y.points i) = ∑ i, a₁ i • R (Y.points i) :=
          Finset.sum_congr rfl fun i _ ↦ hR_smul (a₁ i) (Y.points i)
        rw [hR_term, smul_add, Finset.smul_sum, Finset.smul_sum]
        have hswap : ∑ i, a₁ i • R (Y.points i) =
            ∑ i, (if i = i₁ then a₁ i₂ • Y.points i₁ else
              if i = i₂ then a₁ i₁ • Y.points i₂ else a₁ i • R (Y.points i)) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ a₁ i • R (Y.points i))
            (Finset.mem_univ i₁)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i₁)
            (fun i ↦ a₁ i • R (Y.points i)) (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩)
          have h1' := Finset.add_sum_erase Finset.univ
            (fun i ↦ if i = i₁ then a₁ i₂ • Y.points i₁ else
              if i = i₂ then a₁ i₁ • Y.points i₂ else a₁ i • R (Y.points i)) (Finset.mem_univ i₁)
          have h2' := Finset.add_sum_erase (Finset.univ.erase i₁)
            (fun i ↦ if i = i₁ then a₁ i₂ • Y.points i₁ else
              if i = i₂ then a₁ i₁ • Y.points i₂ else a₁ i • R (Y.points i))
            (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩)
          rw [← h1, ← h2, ← h1', ← h2']
          simp only [ite_true, h12.symm, ite_false, hR_i1, hR_i2]
          have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, a₁ i • R (Y.points i) =
              ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
                (if i = i₁ then a₁ i₂ • Y.points i₁ else
                  if i = i₂ then a₁ i₁ • Y.points i₂ else a₁ i • R (Y.points i)) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
              have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              simp [hi1, hi2]
          rw [hrest]
          abel
        have hswap' : ∑ i, (1 / 2 : ℝ) • (a₁ i • R (Y.points i)) =
            ∑ i, (1 / 2 : ℝ) • (if i = i₁ then a₁ i₂ • Y.points i₁ else
              if i = i₂ then a₁ i₁ • Y.points i₂ else a₁ i • R (Y.points i)) := by
          rw [← Finset.smul_sum, ← Finset.smul_sum, hswap]
        rw [hswap', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only
        rw [hY'_pts]
        dsimp only [y']
        by_cases hi1 : i = i₁
        · subst hi1; simp only [ite_true, true_or]; module
        · by_cases hi2 : i = i₂
          · subst hi2; simp only [hi1, ite_false, ite_true, or_true]; module
          · simp only [hi1, hi2, or_self, ite_false, ← ha_eq i hi1 hi2]
            rw [← smul_add, ← smul_add, hadd_R]
            module
      · calc
          ‖(1 / 2 : ℝ) • (w₂ + R w₁)‖ = (1 / 2 : ℝ) * ‖w₂ + R w₁‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (‖w₂‖ + ‖R w₁‖) := by gcongr; exact norm_add_le _ _
          _ = (1 / 2 : ℝ) * (‖w₂‖ + ‖w₁‖) := by rw [hR_norm]
          _ ≤ 1 := by linarith
    have hq_pos : (p : Euc d) + ((u₂ - u₁) / 2) • e ∈ coneBall Y'.closedSimplex := by
      have heq : (p : Euc d) + ((u₂ - u₁) / 2) • e = (1 / 2 : ℝ) • (x₂ + R x₁) := by
        simp only [x₁, x₂, hR_pu]; module
      rw [heq]
      exact hmid_mem c₁ c₂ x₁ x₂ hc₁0 hc₂0 hc_eq hx₁_eq hx₂_eq hx₁_norm hx₂_norm
    have hq_neg : (p : Euc d) + (-((u₂ - u₁) / 2)) • e ∈ coneBall Y'.closedSimplex := by
      have heq : (p : Euc d) + (-((u₂ - u₁) / 2)) • e = (1 / 2 : ℝ) • (x₁ + R x₂) := by
        simp only [x₁, x₂, hR_pu]; module
      rw [heq]
      exact hmid_mem c₂ c₁ x₂ x₁ hc₂0 hc₁0 (fun i h1 h2 ↦ (hc_eq i h1 h2).symm)
        hx₂_eq hx₁_eq hx₂_norm hx₁_norm
    set h : ℝ := (u₂ - u₁) / 2
    have hh_pos : 0 < h := lt_of_le_of_lt (abs_nonneg t) ht_lt
    have ht_bd : -h < t ∧ t < h := abs_lt.mp ht_lt
    have h1 : (h + t) / (2 * h) + (h - t) / (2 * h) = 1 := by field_simp [hh_pos.ne']; ring
    have h2 : (h + t) / (2 * h) * h + (h - t) / (2 * h) * (-h) = t := by
      field_simp [hh_pos.ne']; ring
    have hx_conv : x = ((h + t) / (2 * h)) • ((p : Euc d) + h • e) +
        ((h - t) / (2 * h)) • ((p : Euc d) + (-h) • e) := by
      rw [hx_eq]
      calc
        (p : Euc d) + t • e =
            ((h + t) / (2 * h) + (h - t) / (2 * h)) • (p : Euc d) +
              ((h + t) / (2 * h) * h + (h - t) / (2 * h) * (-h)) • e := by
          rw [h1, one_smul, h2]
        _ = ((h + t) / (2 * h)) • ((p : Euc d) + h • e) +
              ((h - t) / (2 * h)) • ((p : Euc d) + (-h) • e) := by module
    rw [hx_conv]
    exact (convex_coneBall Y'.convex_closedSimplex) hq_pos hq_neg
      (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity))
      (by field_simp [hh_pos.ne']; ring)
  have h0Y : (0 : Euc d) ∉ Y.closedSimplex :=
    zero_notMem_closedSimplex z ha0 fun i ↦ (hY i).1
  have hvol_le : volume (coneBall Y.closedSimplex) ≤ volume (coneBall Y'.closedSimplex) := by
    rw [← TauCeti.volume_steinerSymmetrization e he
      (measurableSet_coneBall Y.isCompact_closedSimplex h0Y).nullMeasurableSet]
    exact measure_mono hsub
  exact ⟨Y', hY'_mem, hY'_pts ▸ hy'_i3, hvol_le⟩

end SteinerStep

section PushVertexToSphere

private theorem pushVertexToSphere {d : ℕ} (hd : 3 ≤ d) (z : UnitSphere d) {a : ℝ} (ha0 : 0 < a)
    (S : Affine.Simplex ℝ (Euc d) (d - 1))
    (hS : ∀ i, S.points i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1)
    (k : Fin ((d - 1) + 1)) (hk : ‖S.points k‖ < 1) :
    ∃ S_new : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, S_new.points i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1) ∧
      ‖S_new.points k‖ = 1 ∧
      (∀ j, j ≠ k → S_new.points j = S.points j) ∧
      volume (coneBall S.closedSimplex) < volume (coneBall S_new.closedSimplex) := by
  have hd1 : 1 ≤ d := by omega
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcard_erase : ((Finset.univ.erase k).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have : (d - 1) + 1 - 1 = d - 1 := by omega
    rw [this, Nat.cast_sub hd1, Nat.cast_one]
  have hliS : LinearIndependent ℝ S.points :=
    linearIndependent_slice z ha0.ne' S fun i ↦ (hS i).1
  let q : Euc d := ((d : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase k, S.points j
  have hq_slice : q ∈ sliceHyperplane z a := by
    rw [mem_sliceHyperplane_iff]
    simp only [q, inner_smul_right, inner_sum]
    have hsum : ∑ j ∈ Finset.univ.erase k, ⟪(z : Euc d), S.points j⟫_ℝ = ((d : ℝ) - 1) * a := by
      rw [Finset.sum_congr rfl fun j _ ↦ mem_sliceHyperplane_iff.mp (hS j).1,
        Finset.sum_const, nsmul_eq_mul, hcard_erase]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hdm1_pos.ne', one_mul]
  have hq_norm : ‖q‖ ≤ 1 := by
    calc
      ‖q‖ = ((d : ℝ) - 1)⁻¹ * ‖∑ j ∈ Finset.univ.erase k, S.points j‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ((d : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase k, ‖S.points j‖ := by
        gcongr; exact norm_sum_le _ _
      _ ≤ ((d : ℝ) - 1)⁻¹ * ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) := by
        gcongr with j _
        exact mem_closedBall_zero_iff.mp (hS j).2
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase, inv_mul_cancel₀ hdm1_pos.ne']
  have hSk_sub_q_ne : S.points k - q ≠ 0 := by
    intro h0
    have hcomb : ∑ i, (if i = k then (1 : ℝ) else -((d : ℝ) - 1)⁻¹) • S.points i = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [ite_true, one_smul]
      have herase : ∑ j ∈ Finset.univ.erase k,
          (if j = k then (1 : ℝ) else -((d : ℝ) - 1)⁻¹) • S.points j = -q := by
        have hcongr : ∑ j ∈ Finset.univ.erase k,
            (if j = k then (1 : ℝ) else -((d : ℝ) - 1)⁻¹) • S.points j =
            ∑ j ∈ Finset.univ.erase k, (-((d : ℝ) - 1)⁻¹) • S.points j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        rw [hcongr, ← Finset.smul_sum, neg_smul]
      rw [herase, ← sub_eq_add_neg, h0]
    have hk1 := (Fintype.linearIndependent_iff.mp hliS) _ hcomb k
    simp at hk1
  have hnv_pos : 0 < ‖S.points k - q‖ := norm_pos_iff.mpr hSk_sub_q_ne
  let φ : ℝ → Euc d := fun t ↦ S.points k + t • (S.points k - q)
  let R : ℝ := (1 + ‖S.points k‖) / ‖S.points k - q‖
  have hR_nonneg : 0 ≤ R := by positivity
  have hφ0 : ‖φ 0‖ < 1 := by simpa [φ] using hk
  have hφR : 1 ≤ ‖φ R‖ := by
    have htri := norm_sub_norm_le (R • (S.points k - q)) (-S.points k)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hR_nonneg] at htri
    have hcalc : R * ‖S.points k - q‖ = 1 + ‖S.points k‖ := div_mul_cancel₀ _ hnv_pos.ne'
    have hcomm : R • (S.points k - q) + S.points k = φ R := add_comm _ _
    rw [hcomm, hcalc] at htri
    linarith
  have hcont : ContinuousOn (fun t ↦ ‖φ t‖) (Set.Icc 0 R) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
  obtain ⟨t, ⟨ht0, _⟩, hφt_norm⟩ :=
    intermediate_value_Icc hR_nonneg hcont ⟨hφ0.le, hφR⟩
  dsimp only at hφt_norm
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by
    rw [← h] at hφt_norm; linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hφt_slice : φ t ∈ sliceHyperplane z a := by
    rw [mem_sliceHyperplane_iff]
    simp only [φ, inner_add_right, inner_smul_right, inner_sub_right,
      mem_sliceHyperplane_iff.mp (hS k).1, mem_sliceHyperplane_iff.mp hq_slice,
      sub_self, mul_zero, add_zero]
  let s_new : Fin ((d - 1) + 1) → Euc d := Function.update S.points k (φ t)
  have hs_new_mem : ∀ i, s_new i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1 := fun i ↦ by
    by_cases hik : i = k
    · subst hik
      simp only [s_new, Function.update_self]
      exact ⟨hφt_slice, mem_closedBall_zero_iff.mpr hφt_norm.le⟩
    · simp only [s_new, Function.update_of_ne hik]
      exact hS i
  have hli_new : LinearIndependent ℝ s_new := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb : ∑ i, (if i = k then g k * (1 + t) else
        g i - g k * t * ((d : ℝ) - 1)⁻¹) • S.points i = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hg ⊢
      simp only [s_new, Function.update_self, ite_true] at hg ⊢
      have herase_g : ∑ j ∈ Finset.univ.erase k,
          g j • Function.update S.points k (φ t) j =
          ∑ j ∈ Finset.univ.erase k, g j • S.points j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase_g] at hg
      have herase_c : ∑ j ∈ Finset.univ.erase k,
          (if j = k then g k * (1 + t) else g j - g k * t * ((d : ℝ) - 1)⁻¹) • S.points j =
          (∑ j ∈ Finset.univ.erase k, g j • S.points j) - (g k * t) • q := by
        have hterm : ∀ j ∈ Finset.univ.erase k,
            (if j = k then g k * (1 + t) else g j - g k * t * ((d : ℝ) - 1)⁻¹) • S.points j =
            g j • S.points j - (g k * t) • (((d : ℝ) - 1)⁻¹ • S.points j) := fun j hj ↦ by
          simp only [Finset.ne_of_mem_erase hj, ite_false, sub_smul, mul_smul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum,
          ← Finset.smul_sum]
      rw [herase_c]
      have hφ_exp : g k • φ t = (g k * (1 + t)) • S.points k - (g k * t) • q := by
        simp only [φ]; module
      rw [hφ_exp] at hg
      convert hg using 1
      abel
    have h0 := (Fintype.linearIndependent_iff.mp hliS) _ hcomb
    have hgk : g k = 0 := by
      have hk0 := h0 k
      simp only [ite_true] at hk0
      exact (mul_eq_zero.mp hk0).resolve_right h1t_pos.ne'
    intro i
    by_cases hik : i = k
    · subst hik; exact hgk
    · have hi0 := h0 i
      simp only [hik, ite_false, hgk, zero_mul, sub_zero] at hi0
      exact hi0
  obtain ⟨S_new, hSn_pts⟩ : ∃ S_new : Affine.Simplex ℝ (Euc d) (d - 1), S_new.points = s_new :=
    ⟨⟨s_new, hli_new.affineIndependent⟩, rfl⟩
  have hSn_mem : ∀ i, S_new.points i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1 := fun i ↦ by
    rw [hSn_pts]; exact hs_new_mem i
  have hSn_k : S_new.points k = φ t := by rw [hSn_pts]; simp [s_new]
  have hSn_ne : ∀ j, j ≠ k → S_new.points j = S.points j := fun j hj ↦ by
    rw [hSn_pts]; simp [s_new, hj]
  have hsub_simp : S.closedSimplex ⊆ S_new.closedSimplex := by
    rw [S.closedSimplex_def]
    refine convexHull_min ?_ S_new.convex_closedSimplex
    rintro _ ⟨i, rfl⟩
    by_cases hik : i = k
    · subst i
      refine S_new.mem_closedSimplex_iff.mpr ⟨fun j ↦
          if j = k then (1 + t)⁻¹ else t / ((1 + t) * ((d : ℝ) - 1)), fun j ↦ ?_, ?_, ?_⟩
      · dsimp only
        split_ifs <;> positivity
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true]
        have herase : ∑ j ∈ Finset.univ.erase k,
            (if j = k then (1 + t)⁻¹ else t / ((1 + t) * ((d : ℝ) - 1))) =
            ((d : ℝ) - 1) * (t / ((1 + t) * ((d : ℝ) - 1))) := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ t / ((1 + t) * ((d : ℝ) - 1)))
              fun j hj ↦ by simp [Finset.ne_of_mem_erase hj],
            Finset.sum_const, nsmul_eq_mul, hcard_erase]
        rw [herase]
        field_simp [h1t_pos.ne', hdm1_pos.ne']
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true, hSn_k]
        have herase : ∑ j ∈ Finset.univ.erase k,
            (if j = k then (1 + t)⁻¹ else t / ((1 + t) * ((d : ℝ) - 1))) • S_new.points j =
            (t / (1 + t)) • q := by
          have hcongr : ∑ j ∈ Finset.univ.erase k,
              (if j = k then (1 + t)⁻¹ else t / ((1 + t) * ((d : ℝ) - 1))) • S_new.points j =
              ∑ j ∈ Finset.univ.erase k, (t / (1 + t)) • (((d : ℝ) - 1)⁻¹ • S.points j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hjk := Finset.ne_of_mem_erase hj
              simp only [hjk, ite_false, hSn_ne j hjk, smul_smul]
              congr 1; field_simp [h1t_pos.ne', hdm1_pos.ne']
          rw [hcongr, ← Finset.smul_sum, ← Finset.smul_sum]
        rw [herase]
        have h1 : (1 + t)⁻¹ • φ t + (t / (1 + t)) • q =
            ((1 + t)⁻¹ * (1 + t)) • S.points k + (t / (1 + t) - (1 + t)⁻¹ * t) • q := by
          simp only [φ]; module
        rw [h1, inv_mul_cancel₀ h1t_pos.ne', one_smul,
          show t / (1 + t) - (1 + t)⁻¹ * t = 0 by field_simp [h1t_pos.ne']; ring,
          zero_smul, add_zero]
    · rw [← hSn_ne i hik]
      exact S_new.point_mem_closedSimplex i
  have hsub_cone : coneBall S.closedSimplex ⊆ coneBall S_new.closedSimplex := fun x hx ↦ by
    rcases mem_coneBall_iff.mp hx with ⟨hxcone, hnorm⟩
    rcases mem_coneHull_iff.mp hxcone with ⟨r, y, hr, hy, rfl⟩
    exact mem_coneBall_iff.mpr ⟨mem_coneHull_iff.mpr ⟨r, y, hr, hsub_simp hy, rfl⟩, hnorm⟩
  let bS := sliceBasis hd1 z ha0.ne' S fun i ↦ (hS i).1
  let bN := sliceBasis hd1 z ha0.ne' S_new fun i ↦ (hSn_mem i).1
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin ((d - 1) + 1), j₀ ≠ k := by
    by_cases hk0 : k = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      rw [hk0] at h; simp at h
    · exact ⟨⟨0, by omega⟩, Ne.symm hk0⟩
  set U : Set (Euc d) :=
    {x : Euc d | (∀ i, 0 < bN.equivFun x i) ∧ ‖x‖ < 1 ∧ bS.equivFun x j₀ < 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x : Euc d | ∀ i, 0 < bN.equivFun x i} := by
      rw [show {x : Euc d | ∀ i, 0 < bN.equivFun x i} = ⋂ i, {x : Euc d | 0 < bN.equivFun x i} by
        ext x; simp]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
      exact ((LinearMap.proj i).comp bN.equivFun.toLinearMap).continuous_of_finiteDimensional
    have h2 : IsOpen {x : Euc d | ‖x‖ < 1} := by
      simpa [Metric.ball, dist_zero_right] using isOpen_ball (x := (0 : Euc d)) (ε := 1)
    have h3 : IsOpen {x : Euc d | bS.equivFun x j₀ < 0} :=
      isOpen_lt ((LinearMap.proj j₀).comp bS.equivFun.toLinearMap).continuous_of_finiteDimensional
        continuous_const
    exact h1.inter (h2.inter h3)
  have hU_sub : U ⊆ coneBall S_new.closedSimplex \ coneBall S.closedSimplex := by
    intro x ⟨hposN, hnorm, hnegS⟩
    refine ⟨(mem_coneBall_simplex_iff_equivFun hd1 z ha0.ne' S_new (fun i ↦ (hSn_mem i).1) x).mpr
        ⟨fun i ↦ (hposN i).le, hnorm.le⟩, fun hxS ↦ ?_⟩
    have hge := ((mem_coneBall_simplex_iff_equivFun hd1 z ha0.ne' S (fun i ↦ (hS i).1) x).mp
      hxS).1 j₀
    linarith
  have hU_ne : U.Nonempty := by
    let ε : ℝ := t / (2 * (1 + t))
    have hε_pos : 0 < ε := by positivity
    have hε_lt1 : ε < 1 := by
      dsimp only [ε]
      rw [div_lt_one (by positivity)]; linarith
    let p₀ : Euc d := (1 / 2 : ℝ) • ((1 - ε) • φ t + ε • q)
    refine ⟨p₀, fun i ↦ ?_, ?_, ?_⟩
    · have hp₀_N : p₀ = ∑ j, (if j = k then (1 / 2 : ℝ) * (1 - ε) else
          (1 / 2 : ℝ) * ε * ((d : ℝ) - 1)⁻¹) • bN j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true, bN, sliceBasis_apply, hSn_k]
        have herase : ∑ j ∈ Finset.univ.erase k,
            (if j = k then (1 / 2 : ℝ) * (1 - ε) else
              (1 / 2 : ℝ) * ε * ((d : ℝ) - 1)⁻¹) • S_new.points j =
            ((1 / 2 : ℝ) * ε) • q := by
          have hcongr : ∑ j ∈ Finset.univ.erase k,
              (if j = k then (1 / 2 : ℝ) * (1 - ε) else
                (1 / 2 : ℝ) * ε * ((d : ℝ) - 1)⁻¹) • S_new.points j =
              ∑ j ∈ Finset.univ.erase k, ((1 / 2 : ℝ) * ε) • (((d : ℝ) - 1)⁻¹ • S.points j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hjk := Finset.ne_of_mem_erase hj
              simp only [hjk, ite_false, hSn_ne j hjk, mul_smul]
          rw [hcongr, ← Finset.smul_sum, ← Finset.smul_sum]
        rw [herase]
        simp only [p₀]; module
      rw [hp₀_N, map_sum, Finset.sum_apply]
      have hterm : ∀ j, bN.equivFun ((if j = k then (1 / 2 : ℝ) * (1 - ε) else
          (1 / 2 : ℝ) * ε * ((d : ℝ) - 1)⁻¹) • bN j) i =
          if j = i then (if j = k then (1 / 2 : ℝ) * (1 - ε) else
            (1 / 2 : ℝ) * ε * ((d : ℝ) - 1)⁻¹) else 0 := fun j ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, bN.equivFun_self]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs
      · linarith [hε_lt1]
      · positivity
    · have hw_le : ‖(1 - ε) • φ t + ε • q‖ ≤ 1 := by
        calc
          ‖(1 - ε) • φ t + ε • q‖ ≤ ‖(1 - ε) • φ t‖ + ‖ε • q‖ := norm_add_le _ _
          _ = (1 - ε) * 1 + ε * ‖q‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hε_pos.le, hφt_norm]
          _ ≤ (1 - ε) * 1 + ε * 1 := by gcongr
          _ = 1 := by ring
      rw [show ‖p₀‖ = (1 / 2 : ℝ) * ‖(1 - ε) • φ t + ε • q‖ by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]]
      linarith
    · have hp₀_S : p₀ = ∑ j, (if j = k then (1 / 2 : ℝ) * (1 - ε) * (1 + t) else
          (1 / 2 : ℝ) * (ε - (1 - ε) * t) * ((d : ℝ) - 1)⁻¹) • bS j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true, bS, sliceBasis_apply]
        have herase : ∑ j ∈ Finset.univ.erase k,
            (if j = k then (1 / 2 : ℝ) * (1 - ε) * (1 + t) else
              (1 / 2 : ℝ) * (ε - (1 - ε) * t) * ((d : ℝ) - 1)⁻¹) • S.points j =
            ((1 / 2 : ℝ) * (ε - (1 - ε) * t)) • q := by
          have hcongr : ∑ j ∈ Finset.univ.erase k,
              (if j = k then (1 / 2 : ℝ) * (1 - ε) * (1 + t) else
                (1 / 2 : ℝ) * (ε - (1 - ε) * t) * ((d : ℝ) - 1)⁻¹) • S.points j =
              ∑ j ∈ Finset.univ.erase k,
                ((1 / 2 : ℝ) * (ε - (1 - ε) * t)) • (((d : ℝ) - 1)⁻¹ • S.points j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp only [Finset.ne_of_mem_erase hj, ite_false, mul_smul]
          rw [hcongr, ← Finset.smul_sum, ← Finset.smul_sum]
        rw [herase]
        simp only [p₀, φ]; module
      rw [hp₀_S, map_sum, Finset.sum_apply]
      have hterm : ∀ j, bS.equivFun ((if j = k then (1 / 2 : ℝ) * (1 - ε) * (1 + t) else
          (1 / 2 : ℝ) * (ε - (1 - ε) * t) * ((d : ℝ) - 1)⁻¹) • bS j) j₀ =
          if j = j₀ then (if j = k then (1 / 2 : ℝ) * (1 - ε) * (1 + t) else
            (1 / 2 : ℝ) * (ε - (1 - ε) * t) * ((d : ℝ) - 1)⁻¹) else 0 := fun j ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, bS.equivFun_self]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hj₀, ite_false]
      have hneg : ε - (1 - ε) * t < 0 := by
        dsimp only [ε]
        have hcalc : t / (2 * (1 + t)) - (1 - t / (2 * (1 + t))) * t = -(t / 2) := by
          field_simp [h1t_pos.ne']; ring
        rw [hcalc]; linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hneg) (by positivity)
  have hdiff_pos : 0 < volume (coneBall S_new.closedSimplex \ coneBall S.closedSimplex) :=
    lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
  have h0S : (0 : Euc d) ∉ S.closedSimplex :=
    zero_notMem_closedSimplex z ha0 fun i ↦ (hS i).1
  have hdecomp := measure_inter_add_sdiff (μ := volume) (coneBall S_new.closedSimplex)
    (measurableSet_coneBall S.isCompact_closedSimplex h0S)
  rw [inter_eq_right.mpr hsub_cone] at hdecomp
  have hvol_lt : volume (coneBall S.closedSimplex) < volume (coneBall S_new.closedSimplex) := by
    rw [← hdecomp]
    exact ENNReal.lt_add_right (volume_coneBall_ne_top S.isCompact_closedSimplex h0S) hdiff_pos.ne'
  exact ⟨S_new, hSn_mem, by rw [hSn_k, hφt_norm], hSn_ne, hvol_lt⟩

private theorem pushAllToSphere {d : ℕ} (hd : 3 ≤ d) (z : UnitSphere d) {a : ℝ} (ha0 : 0 < a) :
    ∀ n : ℕ, ∀ S : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, S.points i ∈ sliceHyperplane z a ∩ Metric.closedBall 0 1) →
      (Finset.univ.filter fun i ↦ ‖S.points i‖ < 1).card = n →
      ∃ S' : Affine.Simplex ℝ (Euc d) (d - 1),
        (∀ i, S'.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) ∧
        volume (coneBall S.closedSimplex) ≤ volume (coneBall S'.closedSimplex) := by
  intro n
  induction n with
  | zero =>
    intro S hS hcard
    refine ⟨S, fun i ↦ ⟨(hS i).1, mem_sphere_zero_iff_norm.mpr ?_⟩, le_rfl⟩
    have hnotlt : ¬ ‖S.points i‖ < 1 := fun hlt ↦ by
      have hmem : i ∈ Finset.univ.filter fun j ↦ ‖S.points j‖ < 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty i hmem
    exact le_antisymm (mem_closedBall_zero_iff.mp (hS i).2) (not_lt.mp hnotlt)
  | succ m ih =>
    intro S hS hcard
    have hne : (Finset.univ.filter fun i ↦ ‖S.points i‖ < 1).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨k, hk_mem⟩ := hne
    have hk : ‖S.points k‖ < 1 := (Finset.mem_filter.mp hk_mem).2
    obtain ⟨S_new, hSn_mem, hSn_k, hSn_ne, hvol_lt⟩ := pushVertexToSphere hd z ha0 S hS k hk
    have hfilt : (Finset.univ.filter fun i ↦ ‖S_new.points i‖ < 1) =
        (Finset.univ.filter fun i ↦ ‖S.points i‖ < 1).erase k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hik : i = k
      · subst hik; simp [hSn_k]
      · simp [hik, hSn_ne i hik]
    have hcard_new : (Finset.univ.filter fun i ↦ ‖S_new.points i‖ < 1).card = m := by
      rw [hfilt, Finset.card_erase_of_mem hk_mem, hcard, Nat.add_sub_cancel]
    obtain ⟨S', hS'_mem, hS'_vol⟩ := ih S_new hSn_mem hcard_new
    exact ⟨S', hS'_mem, hvol_lt.le.trans hS'_vol⟩

private theorem exists_strictly_larger_of_not_isRegularSimplex {d : ℕ} (hd : 3 ≤ d)
    (z : UnitSphere d) {a : ℝ} (ha0 : 0 < a) (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hnot : ¬ IsRegularSimplex Y) :
    ∃ W : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, W.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) ∧
      (volume : Measure (Euc d)).toSphere (radialProjImage Y.closedSimplex) <
        (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hdist⟩ := exists_unequal_adjacent_edges hd Y hnot
  obtain ⟨Y', hY'_mem, hY'_i3, hvol1⟩ :=
    steiner_symmetrize_simplex z ha0 Y hY h12 h13 h23 hdist
  obtain ⟨Y'', hY''_mem, _, _, hvol2⟩ := pushVertexToSphere hd z ha0 Y' hY'_mem i₃ hY'_i3
  obtain ⟨W, hW_mem, hvol3⟩ := pushAllToSphere hd z ha0 _ Y'' hY''_mem rfl
  have h0Y : (0 : Euc d) ∉ Y.closedSimplex :=
    zero_notMem_closedSimplex z ha0 fun i ↦ (hY i).1
  have h0W : (0 : Euc d) ∉ W.closedSimplex :=
    zero_notMem_closedSimplex z ha0 fun i ↦ (hW_mem i).1
  refine ⟨W, hW_mem, ?_⟩
  rw [toSphere_radialProjImage_eq_mul_volume_coneBall hd1 Y.isCompact_closedSimplex h0Y,
    toSphere_radialProjImage_eq_mul_volume_coneBall hd1 W.isCompact_closedSimplex h0W,
    mul_comm (d : ENNReal), mul_comm (d : ENNReal)]
  exact ENNReal.mul_lt_mul_left (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d)
    (lt_of_le_of_lt hvol1 (lt_of_lt_of_le hvol2 hvol3))

end PushVertexToSphere

section MainTheorems

/-- Lemma `\ref{p}` (`main.tex:214-216`, Appendix `main.tex:360-382`): among all $(d-1)$-simplices
inscribed in a spherical hyperplane slice $H \cap S^{d-1}$ at height $a \in (0, 1)$, the radial
projection onto $S^{d-1}$ attains maximum spherical volume if and only if the simplex is regular.
-/
theorem lemma_p_maximizer_iff_isRegularSimplex {d : ℕ} (hd : 2 ≤ d) (z : UnitSphere d)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) :
    (∀ W : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, W.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) →
        (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) ≤
          (volume : Measure (Euc d)).toSphere (radialProjImage Y.closedSimplex)) ↔
      IsRegularSimplex Y := by
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨fun _ ↦ isRegularSimplex_of_dim_two Y, fun _ W hW ↦
      (toSphere_radialProjImage_eq_of_dim_two z ha0 ha1 hW hY).le⟩
  · have hd3 : 3 ≤ d := by omega
    have hmp : ∀ S : Affine.Simplex ℝ (Euc d) (d - 1),
        (∀ i, S.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) →
        (∀ W : Affine.Simplex ℝ (Euc d) (d - 1),
          (∀ i, W.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1) →
            (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) ≤
              (volume : Measure (Euc d)).toSphere (radialProjImage S.closedSimplex)) →
        IsRegularSimplex S := fun S hS hmax ↦ by
      by_contra hnot
      obtain ⟨W, hW, hlt⟩ := exists_strictly_larger_of_not_isRegularSimplex hd3 z ha0 S hS hnot
      exact not_lt_of_ge (hmax W hW) hlt
    refine ⟨hmp Y hY, fun hreg W hW ↦ ?_⟩
    obtain ⟨Ymax, hYmax_mem, hYmax_max⟩ := exists_maximizer_inscribed_simplex hd z ha0 ha1
    have hYmax_reg : IsRegularSimplex Ymax := hmp Ymax hYmax_mem hYmax_max
    rw [toSphere_radialProjImage_eq_of_isRegularSimplex hd z ha0 ha1 hreg hY hYmax_reg hYmax_mem]
    exact hYmax_max W hW

/-- Every $(d-1)$-simplex inscribed in $H \cap S^{d-1}$ has projected spherical volume at most that
of any regular $(d-1)$-simplex inscribed in $H \cap S^{d-1}$ (`main.tex:214-216`). -/
theorem toSphere_radialProjImage_le_of_isRegularSimplex {d : ℕ} (hd : 2 ≤ d)
    (z : UnitSphere d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {Y V : Affine.Simplex ℝ (Euc d) (d - 1)}
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hV : ∀ i, V.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hVreg : IsRegularSimplex V) :
    (volume : Measure (Euc d)).toSphere (radialProjImage Y.closedSimplex) ≤
      (volume : Measure (Euc d)).toSphere (radialProjImage V.closedSimplex) :=
  (lemma_p_maximizer_iff_isRegularSimplex hd z ha0 ha1 V hV).mpr hVreg Y hY

/-- Any non-regular $(d-1)$-simplex inscribed in $H \cap S^{d-1}$ has strictly smaller projected
spherical volume than any regular $(d-1)$-simplex inscribed in $H \cap S^{d-1}$
(`main.tex:214-216`). -/
theorem toSphere_radialProjImage_lt_of_not_isRegularSimplex {d : ℕ} (hd : 2 ≤ d)
    (z : UnitSphere d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {Y V : Affine.Simplex ℝ (Euc d) (d - 1)}
    (hY : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hV : ∀ i, V.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1)
    (hVreg : IsRegularSimplex V) (hnot : ¬ IsRegularSimplex Y) :
    (volume : Measure (Euc d)).toSphere (radialProjImage Y.closedSimplex) <
      (volume : Measure (Euc d)).toSphere (radialProjImage V.closedSimplex) := by
  refine lt_of_le_of_ne
    (toSphere_radialProjImage_le_of_isRegularSimplex hd z ha0 ha1 hY hV hVreg) fun heq ↦ ?_
  refine hnot ((lemma_p_maximizer_iff_isRegularSimplex hd z ha0 ha1 Y hY).mp fun W hW ↦ ?_)
  rw [heq]
  exact toSphere_radialProjImage_le_of_isRegularSimplex hd z ha0 ha1 hW hV hVreg

/-- Literal coordinate-hyperplane statement of Lemma `\ref{p}` (`main.tex:214-216`): among all
$(d-1)$-simplices inscribed in $\{x \in S^{d-1} : x_d = a\}$ ($0 < a < 1$), the radial projection
attains maximum $(d-1)$-dimensional Hausdorff measure `μHE[d - 1]` if and only if the simplex is
regular. -/
theorem lemma_p_coordHyperplane {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (Y : Affine.Simplex ℝ (Euc d) (d - 1))
    (hY : ∀ i, Y.points i ∈ coordHyperplane (by omega) a ∩ Metric.sphere 0 1) :
    (∀ W : Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ i, W.points i ∈ coordHyperplane (by omega) a ∩ Metric.sphere 0 1) →
        μHE[d - 1] ((Subtype.val : UnitSphere d → Euc d) '' radialProjImage W.closedSimplex) ≤
          μHE[d - 1] ((Subtype.val : UnitSphere d → Euc d) '' radialProjImage Y.closedSimplex)) ↔
      IsRegularSimplex Y := by
  have hd1 : 1 ≤ d := by omega
  let z : UnitSphere d := ⟨EuclideanSpace.single ⟨d - 1, by omega⟩ 1, by simp⟩
  have hY' : ∀ i, Y.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1 := by
    simpa only [coordHyperplane_def] using hY
  have h0Y : (0 : Euc d) ∉ Y.closedSimplex :=
    zero_notMem_closedSimplex z ha0 fun i ↦ (hY' i).1
  have hY_eq := euclideanHausdorffMeasure_radialProjImage_eq_toSphere hd1
    (measurableSet_radialProjImage Y.isCompact_closedSimplex h0Y)
  rw [← lemma_p_maximizer_iff_isRegularSimplex hd z ha0 ha1 Y hY']
  refine ⟨fun h W hW ↦ ?_, fun h W hW ↦ ?_⟩
  · have h0W : (0 : Euc d) ∉ W.closedSimplex :=
      zero_notMem_closedSimplex z ha0 fun i ↦ (hW i).1
    have hW_eq := euclideanHausdorffMeasure_radialProjImage_eq_toSphere hd1
      (measurableSet_radialProjImage W.isCompact_closedSimplex h0W)
    rw [← hW_eq, ← hY_eq]
    exact h W (by simpa only [coordHyperplane_def] using hW)
  · have hW' : ∀ i, W.points i ∈ sliceHyperplane z a ∩ Metric.sphere 0 1 := by
      simpa only [coordHyperplane_def] using hW
    have h0W : (0 : Euc d) ∉ W.closedSimplex :=
      zero_notMem_closedSimplex z ha0 fun i ↦ (hW' i).1
    have hW_eq := euclideanHausdorffMeasure_radialProjImage_eq_toSphere hd1
      (measurableSet_radialProjImage W.isCompact_closedSimplex h0W)
    rw [hW_eq, hY_eq]
    exact h W hW'

end MainTheorems

end Papers.arxiv_2210_12472

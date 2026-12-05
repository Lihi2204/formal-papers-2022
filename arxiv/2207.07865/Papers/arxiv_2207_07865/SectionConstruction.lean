module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.ActiveWedges

/-!
# Section 4.2 (Part 2): Constructing Non-Horizontal Taxicab Conic Sections

This module completes Section 4.2 of *A new perspective on taxicab conic sections*
(`arXiv:2207.07865`, Section `\ref{conicsectionswhenellisnonhorizontalsection}`).

## Main declarations

* `taxicabCone_inter_slicingPlane_eq`: Theorem `\label{sectionconstructionthm}`, decomposing
  `C(ℓ_a, P_A, κ) ∩ S` into finite active vertices, segments between adjacent vertices,
  complementary rays for anti-adjacent vertices, and non-crossing rays toward vertices at infinity.

## Source correspondence

* Section 4.2: `taxicabCone_inter_slicingPlane_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Metric Set

section SectionConstruction

private lemma abs_lin_add_of_same_sign {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (huv : 0 < u * v) :
    |a * u + b * v| = a * |u| + b * |v| := by
  rcases mul_pos_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [abs_of_nonneg (add_nonneg (mul_nonneg ha hu.le) (mul_nonneg hb hv.le)),
      abs_of_nonneg hu.le, abs_of_nonneg hv.le]
  · rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu.le)
        (mul_nonpos_of_nonneg_of_nonpos hb hv.le)),
      abs_of_nonpos hu.le, abs_of_nonpos hv.le]
    ring

private lemma abs_lin_add_neg_of_opp_sign {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (huv : u * v < 0) :
    |a * u + b * (-v)| = a * |u| + b * |v| := by
  have huv' : 0 < u * (-v) := by linarith
  simpa [abs_neg] using abs_lin_add_of_same_sign ha hb huv'

private lemma slicingPlane_affine_mem {x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ slicingPlane) (hy : y ∈ slicingPlane) (a b : ℝ) (hab : a + b = 1) :
    a • x + b • y ∈ slicingPlane := by
  rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, mem_slicingPlane_iff.mp hx, mem_slicingPlane_iff.mp hy]
  linarith

private lemma adjacent_segment_mem_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i₁ i₂ : Fin 3} {s₁ s₂ : Bool} (hadj : AreAdjacentVertices a A κ i₁ s₁ i₂ s₂)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ segment ℝ (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂)) :
    x ∈ taxicabCone a A κ ∩ slicingPlane := by
  obtain ⟨hfin1, hfin2, hsame, d₁, d₂, hadj_r, hv1_ray, hv2_ray⟩ := hadj
  let v₁ := nonhorizontalVertex a A κ i₁ s₁
  let v₂ := nonhorizontalVertex a A κ i₂ s₂
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hv1S := (mem_activeRay_iff_param_pos ha2 hadj_r.1 d₁ (div_ne_zero hD hfin1)).mp hv1_ray
  have hv2S := (mem_activeRay_iff_param_pos ha2 hadj_r.2.1 d₂ (div_ne_zero hD hfin2)).mp hv2_ray
  let t₁ := (coneLinearVal A a / vertexDenom a A κ i₁ s₁) * signReal d₁
  let t₂ := (coneLinearVal A a / vertexDenom a A κ i₂ s₂) * signReal d₂
  have hv1_eq : v₁ = a + t₁ • (signReal d₁ • refDirection a i₁) := by
    simp only [v₁, nonhorizontalVertex_def, t₁, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  have hv2_eq : v₂ = a + t₂ • (signReal d₂ • refDirection a i₂) := by
    simp only [v₂, nonhorizontalVertex_def, t₂, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  rw [segment_eq_image] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  have hxS : (1 - θ) • v₁ + θ • v₂ ∈ slicingPlane :=
    slicingPlane_affine_mem (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁)
      (nonhorizontalVertex_mem_slicingPlane ha2 κ i₂ s₂) (1 - θ) θ (by ring)
  refine ⟨?_, hxS⟩
  have hd_x : Metric.infDist ((1 - θ) • v₁ + θ • v₂) (taxicabLine a) =
      (1 - θ) * t₁ + θ * t₂ := by
    rw [show (1 - θ) • v₁ + θ • v₂ =
        a + ((1 - θ) * t₁) • (signReal d₁ • refDirection a i₁) +
          (θ * t₂) • (signReal d₂ • refDirection a i₂) by rw [hv1_eq, hv2_eq]; module]
    exact infDist_activeWedge ha2 hadj_r
      (mul_nonneg (sub_nonneg.mpr hθ1) hv1S.le) (mul_nonneg hθ0 hv2S.le)
  have hd_v1 : Metric.infDist v₁ (taxicabLine a) = t₁ := by
    rw [hv1_eq]; exact infDist_activeRay ha2 hadj_r hv1S.le
  have hd_v2 : Metric.infDist v₂ (taxicabLine a) = t₂ := by
    rw [hv2_eq]; exact infDist_activeRay ha2 (areAdjacentRays_symm hadj_r) hv2S.le
  have hv1c := (mem_taxicabCone_iff.mp
    (nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj_r.1 hdeg hfin1))
  have hv2c := (mem_taxicabCone_iff.mp
    (nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj_r.2.1 hdeg hfin2))
  rw [hd_v1, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hv1c
  rw [hd_v2, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hv2c
  rw [mem_taxicabCone_iff, hd_x, infDist_taxicabPlane_eq_div_planeMaxNorm hA, coneLinearVal_add,
    coneLinearVal_smul, coneLinearVal_smul,
    abs_lin_add_of_same_sign (sub_nonneg.mpr hθ1) hθ0 hsame, hv1c, hv2c]
  ring

private lemma antiAdjacent_single_ray_mem {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i₁ i₂ : Fin 3} {s₁ s₂ d₁ d₂ : Bool}
    (hfin1 : IsFiniteVertex a A κ i₁ s₁) (hfin2 : IsFiniteVertex a A κ i₂ s₂)
    (hopp : OppositeSidesOfSlicePlane A
      (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂))
    (hadj : AreAdjacentRays a i₁ d₁ i₂ (!d₂))
    (hv1_ray : nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁)
    (hv2_ray : nonhorizontalVertex a A κ i₂ s₂ ∈ activeRay a i₂ d₂)
    {s : ℝ} (hs : 0 ≤ s) :
    nonhorizontalVertex a A κ i₁ s₁ +
        s • (nonhorizontalVertex a A κ i₁ s₁ - nonhorizontalVertex a A κ i₂ s₂) ∈
      taxicabCone a A κ ∩ slicingPlane := by
  let v₁ := nonhorizontalVertex a A κ i₁ s₁
  let v₂ := nonhorizontalVertex a A κ i₂ s₂
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hv1S := (mem_activeRay_iff_param_pos ha2 hadj.1 d₁ (div_ne_zero hD hfin1)).mp hv1_ray
  have hv2S := (mem_activeRay_iff_param_pos ha2 hadj.2.1 d₂ (div_ne_zero hD hfin2)).mp hv2_ray
  let t₁ := (coneLinearVal A a / vertexDenom a A κ i₁ s₁) * signReal d₁
  let t₂ := (coneLinearVal A a / vertexDenom a A κ i₂ s₂) * signReal d₂
  have hv1_eq : v₁ = a + t₁ • (signReal d₁ • refDirection a i₁) := by
    simp only [v₁, nonhorizontalVertex_def, t₁, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  have hv2_eq : v₂ = a + t₂ • (signReal d₂ • refDirection a i₂) := by
    simp only [v₂, nonhorizontalVertex_def, t₂, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  have hxS : v₁ + s • (v₁ - v₂) ∈ slicingPlane := by
    rw [show v₁ + s • (v₁ - v₂) = (1 + s) • v₁ + (-s) • v₂ by module]
    exact slicingPlane_affine_mem (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁)
      (nonhorizontalVertex_mem_slicingPlane ha2 κ i₂ s₂) (1 + s) (-s) (by ring)
  refine ⟨?_, hxS⟩
  have hd_v1 : Metric.infDist v₁ (taxicabLine a) = t₁ := by
    rw [hv1_eq]; exact infDist_activeRay ha2 hadj hv1S.le
  have hd_v2 : Metric.infDist v₂ (taxicabLine a) = t₂ := by
    have hadj_sym := areAdjacentRays_neg ha2 (areAdjacentRays_symm hadj)
    rw [Bool.not_not] at hadj_sym
    rw [hv2_eq]; exact infDist_activeRay ha2 hadj_sym hv2S.le
  have hv1c := (mem_taxicabCone_iff.mp
    (nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj.1 hdeg hfin1))
  have hv2c := (mem_taxicabCone_iff.mp
    (nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj.2.1 hdeg hfin2))
  rw [hd_v1, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hv1c
  rw [hd_v2, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hv2c
  have hpt : v₁ + s • (v₁ - v₂) =
      a + ((1 + s) * t₁) • (signReal d₁ • refDirection a i₁) +
        (s * t₂) • (signReal (!d₂) • refDirection a i₂) := by
    rw [hv1_eq, hv2_eq, signReal_not]; module
  have hd_x : Metric.infDist (v₁ + s • (v₁ - v₂)) (taxicabLine a) = (1 + s) * t₁ + s * t₂ := by
    rw [hpt]
    exact infDist_activeWedge ha2 hadj (mul_nonneg (by linarith) hv1S.le) (mul_nonneg hs hv2S.le)
  have hLx : coneLinearVal A (v₁ + s • (v₁ - v₂)) =
      (1 + s) * coneLinearVal A v₁ + s * (-coneLinearVal A v₂) := by
    rw [show v₁ + s • (v₁ - v₂) = (1 + s) • v₁ + s • (-v₂) by module,
      coneLinearVal_add, coneLinearVal_smul, coneLinearVal_smul,
      ← neg_one_smul ℝ v₂, coneLinearVal_smul]
    ring
  rw [mem_taxicabCone_iff, hd_x, infDist_taxicabPlane_eq_div_planeMaxNorm hA, hLx,
    abs_lin_add_neg_of_opp_sign (by linarith) hs hopp, hv1c, hv2c]
  ring

private lemma antiAdjacent_rays_mem_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i₁ i₂ : Fin 3} {s₁ s₂ : Bool} (hanti : AreAntiAdjacentVertices a A κ i₁ s₁ i₂ s₂)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ complementaryRays (nonhorizontalVertex a A κ i₁ s₁)
      (nonhorizontalVertex a A κ i₂ s₂)) :
    x ∈ taxicabCone a A κ ∩ slicingPlane := by
  obtain ⟨hfin1, hfin2, hopp, d₁, d₂, hanti_r, hv1_ray, hv2_ray⟩ := hanti
  rw [complementaryRays_def, mem_union, mem_closedRay_iff, mem_closedRay_iff] at hx
  rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact antiAdjacent_single_ray_mem ha2 hA hκ hdeg hfin1 hfin2 hopp hanti_r hv1_ray hv2_ray hs
  · have hopp' : OppositeSidesOfSlicePlane A
        (nonhorizontalVertex a A κ i₂ s₂) (nonhorizontalVertex a A κ i₁ s₁) := by
      rw [oppositeSidesOfSlicePlane_def, mul_comm]; exact hopp
    have hadj' : AreAdjacentRays a i₂ d₂ i₁ (!d₁) := by
      have h := areAdjacentRays_neg ha2 (areAdjacentRays_symm hanti_r)
      simpa using h
    exact antiAdjacent_single_ray_mem ha2 hA hκ hdeg hfin2 hfin1 hopp' hadj' hv2_ray hv1_ray hs

private lemma infinite_ray_mem_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i₁ i₂ : Fin 3} {s₁ s₂ : Bool} {d₁ d₂ : Bool}
    (hfin1 : IsFiniteVertex a A κ i₁ s₁) (hinf2 : IsInfiniteVertex a A κ i₂ s₂)
    (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂)
    (hv1_ray : nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁)
    (hdisj : Disjoint (closedRay (nonhorizontalVertex a A κ i₁ s₁)
      (signReal d₂ • refDirection a i₂)) (planeSliceLine A))
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ closedRay (nonhorizontalVertex a A κ i₁ s₁) (signReal d₂ • refDirection a i₂)) :
    x ∈ taxicabCone a A κ ∩ slicingPlane := by
  let v₁ := nonhorizontalVertex a A κ i₁ s₁
  let u₂ := signReal d₂ • refDirection a i₂
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hv1S := (mem_activeRay_iff_param_pos ha2 hadj.1 d₁ (div_ne_zero hD hfin1)).mp hv1_ray
  let t₁ := (coneLinearVal A a / vertexDenom a A κ i₁ s₁) * signReal d₁
  have hv1_eq : v₁ = a + t₁ • (signReal d₁ • refDirection a i₁) := by
    simp only [v₁, nonhorizontalVertex_def, t₁, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  have hv1c := (mem_taxicabCone_iff.mp
    (nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj.1 hdeg hfin1))
  have hd_v1 : Metric.infDist v₁ (taxicabLine a) = t₁ := by
    rw [hv1_eq]; exact infDist_activeRay ha2 hadj hv1S.le
  rw [hd_v1, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hv1c
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hL_u2_abs : |coneLinearVal A u₂| = planeMaxNorm A / κ := by
    rw [isInfiniteVertex_def, vertexDenom_def] at hinf2
    have hlin : coneLinearVal A (refDirection a i₂) = signReal s₂ * (planeMaxNorm A / κ) := by
      linarith
    rw [show u₂ = signReal d₂ • refDirection a i₂ by rfl, coneLinearVal_smul, hlin, abs_mul,
      abs_mul, abs_signReal, abs_signReal, one_mul, one_mul, abs_of_pos (div_pos hM hκ)]
  have hLu2_ne : coneLinearVal A u₂ ≠ 0 := by
    intro hz; rw [hz, abs_zero] at hL_u2_abs; linarith [div_pos hM hκ]
  have hLv1_ne : coneLinearVal A v₁ ≠ 0 := fun hz ↦
    Set.disjoint_left.mp hdisj (left_mem_closedRay v₁ u₂)
      ((coneLinearVal_eq_zero_iff_mem_planeSliceLine
        (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁)).mp hz)
  have hsame_sign : 0 < coneLinearVal A v₁ * coneLinearVal A u₂ := by
    by_contra hle; push Not at hle
    have hneg : coneLinearVal A v₁ * coneLinearVal A u₂ < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero hLv1_ne hLu2_ne)
    let t0 := -coneLinearVal A v₁ / coneLinearVal A u₂
    have ht0 : 0 ≤ t0 := by
      dsimp [t0]; rcases mul_neg_iff.mp hneg with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · exact div_nonneg_of_nonpos (neg_nonpos.mpr hp.le) hn.le
      · exact div_nonneg (neg_nonneg.mpr hn.le) hp.le
    have hv1_2 : v₁ 2 = 1 :=
      mem_slicingPlane_iff.mp (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁)
    have hzS : v₁ + t0 • u₂ ∈ slicingPlane := by
      rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp [u₂, refDirection_apply_two, hv1_2]
    have hzL : coneLinearVal A (v₁ + t0 • u₂) = 0 := by
      rw [coneLinearVal_add, coneLinearVal_smul]; dsimp [t0]; field_simp [hLu2_ne]; ring
    exact Set.disjoint_left.mp hdisj ⟨t0, ht0, rfl⟩
      ((coneLinearVal_eq_zero_iff_mem_planeSliceLine hzS).mp hzL)
  rw [mem_closedRay_iff] at hx
  obtain ⟨t₂, ht₂, rfl⟩ := hx
  have hv1_2 : v₁ 2 = 1 :=
    mem_slicingPlane_iff.mp (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁)
  have hxS : v₁ + t₂ • u₂ ∈ slicingPlane := by
    rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp [u₂, refDirection_apply_two, hv1_2]
  refine ⟨?_, hxS⟩
  have hd_x : Metric.infDist (v₁ + t₂ • u₂) (taxicabLine a) = t₁ + t₂ := by
    rw [show v₁ + t₂ • u₂ =
        a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂) by
      rw [hv1_eq]]
    exact infDist_activeWedge ha2 hadj hv1S.le ht₂
  rw [mem_taxicabCone_iff, hd_x, infDist_taxicabPlane_eq_div_planeMaxNorm hA,
    coneLinearVal_add, coneLinearVal_smul,
    show |coneLinearVal A v₁ + t₂ * coneLinearVal A u₂| =
      |1 * coneLinearVal A v₁ + t₂ * coneLinearVal A u₂| by ring_nf,
    abs_lin_add_of_same_sign zero_le_one ht₂ hsame_sign, one_mul, hv1c, hL_u2_abs]
  field_simp [hM.ne', hκ.ne']
  ring

private lemma infinite_ray_piece_of_denom_zero {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i₁ i₂ : Fin 3} {d₁ d₂ σ p₁ p₂ : Bool} (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂)
    (hp₁ : signReal p₁ = signReal σ * signReal d₁)
    (hp₂ : signReal p₂ = signReal σ * signReal d₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (heq : (signReal d₁ * vertexDenom a A κ i₁ p₁) * t₁ +
      (signReal d₂ * vertexDenom a A κ i₂ p₂) * t₂ = coneLinearVal A a)
    (hden2 : vertexDenom a A κ i₂ p₂ = 0) :
    AreAdjacentToInfVertex a A κ i₁ p₁ d₁ i₂ d₂ ∧
      a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂) ∈
        closedRay (nonhorizontalVertex a A κ i₁ p₁) (signReal d₂ • refDirection a i₂) := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hden1 : vertexDenom a A κ i₁ p₁ ≠ 0 := fun hden1 ↦ by
    rw [hden1, hden2, mul_zero, mul_zero, zero_mul, zero_mul, add_zero] at heq
    exact hD heq.symm
  have ht₁_eq : t₁ = (coneLinearVal A a / vertexDenom a A κ i₁ p₁) * signReal d₁ := by
    have ht_mul : (t₁ * signReal d₁) * vertexDenom a A κ i₁ p₁ = coneLinearVal A a := by
      rw [hden2, mul_zero, zero_mul, add_zero] at heq
      linarith
    have hdiv := eq_div_of_mul_eq hden1 ht_mul
    calc t₁ = (t₁ * signReal d₁) * signReal d₁ := by
          rw [mul_assoc, signReal_mul_self, mul_one]
      _ = (coneLinearVal A a / vertexDenom a A κ i₁ p₁) * signReal d₁ := by rw [hdiv]
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h0 ↦ by
    rw [← h0] at ht₁_eq
    have hne : (coneLinearVal A a / vertexDenom a A κ i₁ p₁) * signReal d₁ ≠ 0 :=
      mul_ne_zero (div_ne_zero hD hden1) (signReal_ne_zero d₁)
    exact hne ht₁_eq.symm
  have hv1_ray : nonhorizontalVertex a A κ i₁ p₁ ∈ activeRay a i₁ d₁ := by
    rw [nonhorizontalVertex_def, mem_activeRay_iff_param_pos ha2 hadj.1 d₁ (div_ne_zero hD hden1)]
    rwa [← ht₁_eq]
  have hv1_eq : nonhorizontalVertex a A κ i₁ p₁ =
      a + t₁ • (signReal d₁ • refDirection a i₁) := by
    rw [nonhorizontalVertex_def, show coneLinearVal A a / vertexDenom a A κ i₁ p₁ =
        t₁ * signReal d₁ by
      rw [ht₁_eq, mul_assoc, signReal_mul_self, mul_one], smul_smul]
  have hdisj : Disjoint (closedRay (nonhorizontalVertex a A κ i₁ p₁)
      (signReal d₂ • refDirection a i₂)) (planeSliceLine A) := by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ hzP
    have hzS : nonhorizontalVertex a A κ i₁ p₁ +
        s • (signReal d₂ • refDirection a i₂) ∈ slicingPlane := by
      rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp [refDirection_apply_two,
        mem_slicingPlane_iff.mp (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ p₁)]
    have hzL : coneLinearVal A (nonhorizontalVertex a A κ i₁ p₁ +
        s • (signReal d₂ • refDirection a i₂)) = 0 :=
      (coneLinearVal_eq_zero_iff_mem_planeSliceLine hzS).mpr hzP
    let c₁ := coneLinearVal A (refDirection a i₁)
    let c₂ := coneLinearVal A (refDirection a i₂)
    have hc2_eq : signReal d₂ * c₂ = signReal σ * (planeMaxNorm A / κ) := by
      have h2 := vertexDenom_def a A κ i₂ p₂
      rw [hden2, hp₂] at h2
      have h2' : signReal σ * (planeMaxNorm A / κ) * signReal d₂ = c₂ := by linarith
      have hd2 := congrArg (fun u ↦ signReal d₂ * u) h2'
      calc signReal d₂ * c₂ = signReal d₂ * (signReal σ * (planeMaxNorm A / κ) * signReal d₂) :=
            hd2.symm
        _ = signReal σ * (planeMaxNorm A / κ) * (signReal d₂ * signReal d₂) := by ring
        _ = signReal σ * (planeMaxNorm A / κ) := by rw [signReal_mul_self, mul_one]
    have hc1_eq : coneLinearVal A a + t₁ * (signReal d₁ * c₁) =
        signReal σ * (planeMaxNorm A / κ) * t₁ := by
      have h1 := vertexDenom_def a A κ i₁ p₁
      rw [hp₁] at h1
      have hlin : signReal d₁ * vertexDenom a A κ i₁ p₁ * t₁ = coneLinearVal A a := by
        rw [hden2, mul_zero, zero_mul, add_zero] at heq; exact heq
      rw [h1] at hlin
      calc coneLinearVal A a + t₁ * (signReal d₁ * c₁)
        _ = t₁ * (signReal d₁ * (signReal σ * signReal d₁ * (planeMaxNorm A / κ))) := by
            linear_combination -hlin
        _ = t₁ * (signReal σ * (planeMaxNorm A / κ) * (signReal d₁ * signReal d₁)) := by ring
        _ = signReal σ * (planeMaxNorm A / κ) * t₁ := by rw [signReal_mul_self, mul_one]; ring
    have hval : coneLinearVal A (nonhorizontalVertex a A κ i₁ p₁ +
        s • (signReal d₂ • refDirection a i₂)) =
        signReal σ * (planeMaxNorm A / κ) * (t₁ + s) := by
      rw [hv1_eq, coneLinearVal_add, coneLinearVal_add, coneLinearVal_smul, coneLinearVal_smul,
        coneLinearVal_smul, coneLinearVal_smul]
      change coneLinearVal A a + t₁ * (signReal d₁ * c₁) + s * (signReal d₂ * c₂) = _
      rw [hc2_eq]
      linarith [hc1_eq]
    rw [hzL] at hval
    rcases mul_eq_zero.mp hval.symm with hsign | hsum
    · exact absurd hsign (mul_ne_zero (signReal_ne_zero σ) hq.ne')
    · linarith
  exact ⟨⟨hden1, ⟨p₂, hden2⟩, hadj, hv1_ray, hdisj⟩, ⟨t₂, ht₂, by rw [hv1_eq]⟩⟩

private lemma antiAdjacent_cone_branch {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) (hA : A ≠ 0) (hdeg : IsNondegenerateCone A a)
    {i₁ i₂ : Fin 3} {p₁ p₂ d₁ d₂ : Bool}
    (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂)
    (hden1 : vertexDenom a A κ i₁ p₁ ≠ 0) (hden2 : vertexDenom a A κ i₂ p₂ ≠ 0)
    {t₁ t₂ t₁s t₂s : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₁s : t₁s = (coneLinearVal A a / vertexDenom a A κ i₁ p₁) * signReal d₁)
    (ht₂s : t₂s = (coneLinearVal A a / vertexDenom a A κ i₂ p₂) * signReal d₂)
    (ht1n : t₁s < 0) (ht2p : 0 < t₂s)
    (hsum : t₁ / t₁s + t₂ / t₂s = 1)
    (hLprod : coneLinearVal A (nonhorizontalVertex a A κ i₁ p₁) *
      coneLinearVal A (nonhorizontalVertex a A κ i₂ p₂) =
      (planeMaxNorm A / κ) ^ 2 * (t₁s * t₂s)) :
    ∃ p : (Fin 3 × Bool) × (Fin 3 × Bool),
      AreAntiAdjacentVertices a A κ p.1.1 p.1.2 p.2.1 p.2.2 ∧
      a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂) ∈
        complementaryRays (nonhorizontalVertex a A κ p.1.1 p.1.2)
          (nonhorizontalVertex a A κ p.2.1 p.2.2) := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  let v₁ := nonhorizontalVertex a A κ i₁ p₁
  let v₂ := nonhorizontalVertex a A κ i₂ p₂
  have hv1_eq : v₁ = a + t₁s • (signReal d₁ • refDirection a i₁) := by
    simp only [v₁, nonhorizontalVertex_def, ht₁s, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  have hv2_eq : v₂ = a + t₂s • (signReal d₂ • refDirection a i₂) := by
    simp only [v₂, nonhorizontalVertex_def, ht₂s, smul_smul, mul_assoc, signReal_mul_self, mul_one]
  have hv1_ray : v₁ ∈ activeRay a i₁ (!d₁) := by
    rw [show v₁ = a + (coneLinearVal A a / vertexDenom a A κ i₁ p₁) • refDirection a i₁ from rfl,
      mem_activeRay_iff_param_pos ha2 hadj.1 (!d₁) (div_ne_zero hD hden1), signReal_not]
    have hmul : coneLinearVal A a / vertexDenom a A κ i₁ p₁ * -signReal d₁ = -t₁s := by
      rw [ht₁s]; ring
    rw [hmul]
    exact neg_pos.mpr ht1n
  have hv2_ray : v₂ ∈ activeRay a i₂ d₂ := by
    rw [show v₂ = a + (coneLinearVal A a / vertexDenom a A κ i₂ p₂) • refDirection a i₂ from rfl,
      mem_activeRay_iff_param_pos ha2 hadj.2.1 d₂ (div_ne_zero hD hden2), ← ht₂s]
    exact ht2p
  have hopp : OppositeSidesOfSlicePlane A v₂ v₁ := by
    rw [oppositeSidesOfSlicePlane_def, mul_comm, hLprod]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hq.ne') (mul_neg_of_neg_of_pos ht1n ht2p)
  have hanti_r : AreAntiAdjacentRays a i₂ d₂ i₁ (!d₁) := by
    rw [areAntiAdjacentRays_def, Bool.not_not]
    exact areAdjacentRays_symm hadj
  refine ⟨((i₂, p₂), (i₁, p₁)), ⟨hden2, hden1, hopp, d₂, !d₁, hanti_r, hv2_ray, hv1_ray⟩, ?_⟩
  let s := -t₁ / t₁s
  have hs_nn : 0 ≤ s := div_nonneg_of_nonpos (neg_nonpos.mpr ht₁) ht1n.le
  have hs_t1 : -s * t₁s = t₁ := by dsimp [s]; rw [neg_div, neg_neg, div_mul_cancel₀ _ ht1n.ne]
  have hs_t2 : (1 + s) * t₂s = t₂ := by
    have hdiv : t₂ / t₂s = 1 + s := by dsimp [s]; rw [neg_div]; linarith
    calc (1 + s) * t₂s = (t₂ / t₂s) * t₂s := by rw [hdiv]
      _ = t₂ := div_mul_cancel₀ _ ht2p.ne'
  rw [complementaryRays_def]
  refine Or.inl ⟨s, hs_nn, ?_⟩
  have hpt_eq : v₂ + s • (v₂ - v₁) =
      a + (-s * t₁s) • (signReal d₁ • refDirection a i₁) +
        ((1 + s) * t₂s) • (signReal d₂ • refDirection a i₂) := by
    rw [hv1_eq, hv2_eq]; module
  rw [hpt_eq, hs_t1, hs_t2]

/-- Theorem `\label{sectionconstructionthm}`: for a nondegenerate cone `C(ℓ_a, P_A, κ)` with
non-horizontal defining line (`a 2 = 1`), the conic section `C ∩ S` equals the union of:
(1) the finite vertices on the active reference lines,
(2) the segments joining pairs of adjacent vertices,
(3) the complementary rays associated to pairs of anti-adjacent vertices, and
(4) the rays based at finite vertices adjacent to a vertex at infinity that are parallel to that
reference line and do not cross `P^S`. -/
theorem taxicabCone_inter_slicingPlane_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    taxicabCone a A κ ∩ slicingPlane =
      {v | ∃ (i : Fin 3) (s : Bool), IsActiveRefLine a i ∧ IsFiniteVertex a A κ i s ∧
          v = nonhorizontalVertex a A κ i s} ∪
      (⋃ (p : (Fin 3 × Bool) × (Fin 3 × Bool))
        (_ : AreAdjacentVertices a A κ p.1.1 p.1.2 p.2.1 p.2.2),
        segment ℝ (nonhorizontalVertex a A κ p.1.1 p.1.2)
          (nonhorizontalVertex a A κ p.2.1 p.2.2)) ∪
      (⋃ (p : (Fin 3 × Bool) × (Fin 3 × Bool))
        (_ : AreAntiAdjacentVertices a A κ p.1.1 p.1.2 p.2.1 p.2.2),
        complementaryRays (nonhorizontalVertex a A κ p.1.1 p.1.2)
          (nonhorizontalVertex a A κ p.2.1 p.2.2)) ∪
      (⋃ (q : (Fin 3 × Bool × Bool) × (Fin 3 × Bool))
        (_ : AreAdjacentToInfVertex a A κ q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2),
        closedRay (nonhorizontalVertex a A κ q.1.1 q.1.2.1)
          (signReal q.2.2 • refDirection a q.2.1)) := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  ext x
  simp only [mem_union, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hxcone, hxS⟩
    obtain ⟨i₁, i₂, d₁, d₂, hadj, t₁, t₂, ht₁, ht₂, rfl⟩ :=
      exists_activeWedge_mem_of_mem_slicingPlane ha2 hxS
    have hdist : Metric.infDist
        (a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂))
        (taxicabLine a) = t₁ + t₂ := infDist_activeWedge ha2 hadj ht₁ ht₂
    let pt := a + t₁ • (signReal d₁ • refDirection a i₁) +
      t₂ • (signReal d₂ • refDirection a i₂)
    rw [mem_taxicabCone_iff, hdist, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hxcone
    have hLne : coneLinearVal A pt ≠ 0 := by
      intro hz
      rw [hz, abs_zero, zero_div, mul_zero] at hxcone
      have ht0 : t₁ = 0 ∧ t₂ = 0 := ⟨by linarith, by linarith⟩
      simp only [pt, ht0.1, ht0.2, zero_smul, add_zero] at hz
      exact hD hz
    have hσ_sign : ∃ σ : Bool, signReal σ * (planeMaxNorm A / κ) * (t₁ + t₂) =
        coneLinearVal A pt := by
      rcases lt_or_gt_of_ne hLne with hneg | hpos
      · refine ⟨false, ?_⟩
        rw [abs_of_neg hneg] at hxcone
        have hmul : (planeMaxNorm A / κ) * (t₁ + t₂) = -coneLinearVal A pt := by
          calc (planeMaxNorm A / κ) * (t₁ + t₂)
            _ = (planeMaxNorm A / κ) * (κ * (-coneLinearVal A pt / planeMaxNorm A)) := by
                rw [hxcone]
            _ = -coneLinearVal A pt := by field_simp [hM.ne', hκ.ne']
        simp only [signReal_false]; linarith
      · refine ⟨true, ?_⟩
        rw [abs_of_pos hpos] at hxcone
        have hmul : (planeMaxNorm A / κ) * (t₁ + t₂) = coneLinearVal A pt := by
          calc (planeMaxNorm A / κ) * (t₁ + t₂)
            _ = (planeMaxNorm A / κ) * (κ * (coneLinearVal A pt / planeMaxNorm A)) := by
                rw [hxcone]
            _ = coneLinearVal A pt := by field_simp [hM.ne', hκ.ne']
        simp only [signReal_true]; linarith
    obtain ⟨σ, hσ⟩ := hσ_sign
    let p₁ : Bool := if d₁ then σ else !σ
    let p₂ : Bool := if d₂ then σ else !σ
    have hp₁ : signReal p₁ = signReal σ * signReal d₁ := by cases σ <;> cases d₁ <;> simp [p₁]
    have hp₂ : signReal p₂ = signReal σ * signReal d₂ := by cases σ <;> cases d₂ <;> simp [p₂]
    let c₁ := coneLinearVal A (refDirection a i₁)
    let c₂ := coneLinearVal A (refDirection a i₂)
    let α := coneLinearVal A a
    have hL_pt : coneLinearVal A pt =
        α + t₁ * (signReal d₁ * c₁) + t₂ * (signReal d₂ * c₂) := by
      simp only [pt, α, c₁, c₂, coneLinearVal_add, coneLinearVal_smul]
    rw [hL_pt] at hσ
    have heq_lin : (signReal d₁ * vertexDenom a A κ i₁ p₁) * t₁ +
        (signReal d₂ * vertexDenom a A κ i₂ p₂) * t₂ = α := by
      have h1 := vertexDenom_def a A κ i₁ p₁
      have h2 := vertexDenom_def a A κ i₂ p₂
      rw [hp₁] at h1; rw [hp₂] at h2
      have hs1 := signReal_mul_self d₁
      have hs2 := signReal_mul_self d₂
      linear_combination hσ + (t₁ * signReal d₁) * h1 + (t₂ * signReal d₂) * h2 +
        (t₁ * signReal σ * (planeMaxNorm A / κ)) * hs1 +
        (t₂ * signReal σ * (planeMaxNorm A / κ)) * hs2
    by_cases hden2 : vertexDenom a A κ i₂ p₂ = 0
    · obtain ⟨hinf_adj, hmem⟩ := infinite_ray_piece_of_denom_zero ha2 hA hκ hdeg hadj
        hp₁ hp₂ ht₁ ht₂ heq_lin hden2
      exact Or.inr ⟨((i₁, p₁, d₁), (i₂, d₂)), hinf_adj, hmem⟩
    · by_cases hden1 : vertexDenom a A κ i₁ p₁ = 0
      · have heq_swap : (signReal d₂ * vertexDenom a A κ i₂ p₂) * t₂ +
            (signReal d₁ * vertexDenom a A κ i₁ p₁) * t₁ = α := by linarith
        obtain ⟨hinf_adj, hmem⟩ := infinite_ray_piece_of_denom_zero ha2 hA hκ hdeg
          (areAdjacentRays_symm hadj) hp₂ hp₁ ht₂ ht₁ heq_swap hden1
        rw [add_right_comm] at hmem
        exact Or.inr ⟨((i₂, p₂, d₂), (i₁, d₁)), hinf_adj, hmem⟩
      · let t₁s := (α / vertexDenom a A κ i₁ p₁) * signReal d₁
        let t₂s := (α / vertexDenom a A κ i₂ p₂) * signReal d₂
        have ht₁s_ne : t₁s ≠ 0 := mul_ne_zero (div_ne_zero hD hden1) (signReal_ne_zero d₁)
        have ht₂s_ne : t₂s ≠ 0 := mul_ne_zero (div_ne_zero hD hden2) (signReal_ne_zero d₂)
        have hsum_ratio : t₁ / t₁s + t₂ / t₂s = 1 := by
          have h1 : t₁ / t₁s = (signReal d₁ * vertexDenom a A κ i₁ p₁ * t₁) / α := by
            dsimp [t₁s]
            have hinv : (α / vertexDenom a A κ i₁ p₁ * signReal d₁)⁻¹ =
                signReal d₁ * vertexDenom a A κ i₁ p₁ / α := by
              have hs := signReal_mul_self d₁
              field_simp [hD, hden1, signReal_ne_zero d₁]
              rw [sq, hs]
            rw [div_eq_mul_inv, hinv]
            ring
          have h2 : t₂ / t₂s = (signReal d₂ * vertexDenom a A κ i₂ p₂ * t₂) / α := by
            dsimp [t₂s]
            have hinv : (α / vertexDenom a A κ i₂ p₂ * signReal d₂)⁻¹ =
                signReal d₂ * vertexDenom a A κ i₂ p₂ / α := by
              have hs := signReal_mul_self d₂
              field_simp [hD, hden2, signReal_ne_zero d₂]
              rw [sq, hs]
            rw [div_eq_mul_inv, hinv]
            ring
          rw [h1, h2, ← add_div, heq_lin, div_self hD]
        let v₁ := nonhorizontalVertex a A κ i₁ p₁
        let v₂ := nonhorizontalVertex a A κ i₂ p₂
        have hLv1 : coneLinearVal A v₁ = signReal σ * (planeMaxNorm A / κ) * t₁s := by
          rw [show v₁ = nonhorizontalVertex a A κ i₁ p₁ from rfl,
            coneLinearVal_nonhorizontalVertex κ i₁ p₁ hden1, hp₁]
          dsimp [t₁s, α]
          have hs := signReal_mul_self d₁
          calc coneLinearVal A a * (signReal σ * signReal d₁ * (planeMaxNorm A / κ)) /
                vertexDenom a A κ i₁ p₁
            _ = signReal σ * (planeMaxNorm A / κ) *
                  (coneLinearVal A a / vertexDenom a A κ i₁ p₁ * signReal d₁) := by ring
        have hLv2 : coneLinearVal A v₂ = signReal σ * (planeMaxNorm A / κ) * t₂s := by
          rw [show v₂ = nonhorizontalVertex a A κ i₂ p₂ from rfl,
            coneLinearVal_nonhorizontalVertex κ i₂ p₂ hden2, hp₂]
          dsimp [t₂s, α]
          have hs := signReal_mul_self d₂
          calc coneLinearVal A a * (signReal σ * signReal d₂ * (planeMaxNorm A / κ)) /
                vertexDenom a A κ i₂ p₂
            _ = signReal σ * (planeMaxNorm A / κ) *
                  (coneLinearVal A a / vertexDenom a A κ i₂ p₂ * signReal d₂) := by ring
        have hL_prod : coneLinearVal A v₁ * coneLinearVal A v₂ =
            (planeMaxNorm A / κ) ^ 2 * (t₁s * t₂s) := by
          rw [hLv1, hLv2]
          have hσs := signReal_mul_self σ
          linear_combination (planeMaxNorm A / κ) ^ 2 * t₁s * t₂s * hσs
        rcases lt_or_gt_of_ne ht₁s_ne with ht1n | ht1p <;>
          rcases lt_or_gt_of_ne ht₂s_ne with ht2n | ht2p
        · have h1le : t₁ / t₁s ≤ 0 := div_nonpos_of_nonneg_of_nonpos ht₁ ht1n.le
          have h2le : t₂ / t₂s ≤ 0 := div_nonpos_of_nonneg_of_nonpos ht₂ ht2n.le
          linarith
        · obtain ⟨p, hp, hmem⟩ := antiAdjacent_cone_branch ha2 hκ hA hdeg hadj hden1 hden2
            ht₁ rfl rfl ht1n ht2p hsum_ratio hL_prod
          exact Or.inl (Or.inr ⟨p, hp, hmem⟩)
        · have hsum' : t₂ / t₂s + t₁ / t₁s = 1 := by linarith
          have hL_prod' : coneLinearVal A v₂ * coneLinearVal A v₁ =
              (planeMaxNorm A / κ) ^ 2 * (t₂s * t₁s) := by linarith
          obtain ⟨p, hp, hmem⟩ := antiAdjacent_cone_branch ha2 hκ hA hdeg
            (areAdjacentRays_symm hadj) hden2 hden1 ht₂ rfl rfl ht2n ht1p hsum' hL_prod'
          rw [add_right_comm] at hmem
          exact Or.inl (Or.inr ⟨p, hp, hmem⟩)
        · have hv1_ray : v₁ ∈ activeRay a i₁ d₁ := by
            rw [show v₁ = a + (coneLinearVal A a / vertexDenom a A κ i₁ p₁) • refDirection a i₁
                from rfl,
              mem_activeRay_iff_param_pos ha2 hadj.1 d₁ (div_ne_zero hD hden1)]
            exact ht1p
          have hv2_ray : v₂ ∈ activeRay a i₂ d₂ := by
            rw [show v₂ = a + (coneLinearVal A a / vertexDenom a A κ i₂ p₂) • refDirection a i₂
                from rfl,
              mem_activeRay_iff_param_pos ha2 hadj.2.1 d₂ (div_ne_zero hD hden2)]
            exact ht2p
          have hsame : SameSideOfSlicePlane A v₁ v₂ := by
            rw [sameSideOfSlicePlane_def, hL_prod]
            exact mul_pos (sq_pos_of_ne_zero hq.ne') (mul_pos ht1p ht2p)
          have hadjv : AreAdjacentVertices a A κ i₁ p₁ i₂ p₂ :=
            ⟨hden1, hden2, hsame, d₁, d₂, hadj, hv1_ray, hv2_ray⟩
          let θ := t₂ / t₂s
          have hθ0 : 0 ≤ θ := div_nonneg ht₂ ht2p.le
          have h1θ : 1 - θ = t₁ / t₁s := by dsimp [θ]; linarith
          have hθ1 : θ ≤ 1 := by
            have hge0 : 0 ≤ 1 - θ := by rw [h1θ]; exact div_nonneg ht₁ ht1p.le
            linarith
          refine Or.inl (Or.inl (Or.inr ⟨((i₁, p₁), (i₂, p₂)), hadjv, ?_⟩))
          rw [segment_eq_image]
          refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
          have hv1_eq : v₁ = a + t₁s • (signReal d₁ • refDirection a i₁) := by
            simp only [v₁, nonhorizontalVertex_def, t₁s, α, smul_smul, mul_assoc,
              signReal_mul_self, mul_one]
          have hv2_eq : v₂ = a + t₂s • (signReal d₂ • refDirection a i₂) := by
            simp only [v₂, nonhorizontalVertex_def, t₂s, α, smul_smul, mul_assoc,
              signReal_mul_self, mul_one]
          change (1 - θ) • v₁ + θ • v₂ = _
          rw [hv1_eq, hv2_eq]
          have hlin : (1 - θ) • (a + t₁s • (signReal d₁ • refDirection a i₁)) +
              θ • (a + t₂s • (signReal d₂ • refDirection a i₂)) =
              a + ((1 - θ) * t₁s) • (signReal d₁ • refDirection a i₁) +
                (θ * t₂s) • (signReal d₂ • refDirection a i₂) := by module
          rw [hlin, h1θ, div_mul_cancel₀ _ ht1p.ne']
          dsimp [θ]; rw [div_mul_cancel₀ _ ht2p.ne']
  · rintro (((⟨i, s, hact, hfin, rfl⟩ | ⟨p, hp, hxseg⟩) | ⟨p, hp, hxanti⟩) | ⟨q, hq_inf, hxray⟩)
    · exact ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hact hdeg hfin,
        nonhorizontalVertex_mem_slicingPlane ha2 κ i s⟩
    · exact adjacent_segment_mem_taxicabCone ha2 hA hκ hdeg hp hxseg
    · exact antiAdjacent_rays_mem_taxicabCone ha2 hA hκ hdeg hp hxanti
    · obtain ⟨s₂, hs₂⟩ := hq_inf.2.1
      exact infinite_ray_mem_taxicabCone ha2 hA hκ hdeg hq_inf.1 hs₂
        hq_inf.2.2.1 hq_inf.2.2.2.1 hq_inf.2.2.2.2 hxray


end SectionConstruction

end Papers.arxiv_2207_07865

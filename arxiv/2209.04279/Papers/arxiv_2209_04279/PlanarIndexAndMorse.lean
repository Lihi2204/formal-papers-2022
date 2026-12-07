module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
public import Papers.arxiv_2209_04279.Preliminaries

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Poincaré Index, Star-Shaped Boundary Degree, and Periodic Morse Alternation

Completes the Section 1 topological and analytical infrastructure for *The normal map as a vector
field* (`arXiv:2209.04279`, Section 1 item 3 and Section 2):

* **Planar Poincaré index** `planarPoincareIndex` on `ℂ` and `planarPoincareIndexR2` on
  `EuclideanSpace ℝ (Fin 2)` wrapping `PoincareHopf.vectorFieldIndex`, with germ invariance and
  transverse Jacobian determinant formula `SignType.sign A.det`.
* **Boundary Poincaré index formula** `starDegree_eq_sum_planarPoincareIndex` (and constant-radius
  specialization `ballDegree_eq_sum_planarPoincareIndex`): for any continuous map `g : ℂ → ℂ` and
  continuous positive star-radius `rStar : Circle → ℝ`, the degree of normalized `g` along the
  star-shaped Jordan curve `w ↦ rStar w • w` equals the sum of Poincaré indices of the zeros of `g`
  inside the enclosed star domain.
* **Periodic nondegenerate Morse alternation**: for a `T`-periodic (`0 < T`) `C²` function
  `f : ℝ → ℝ` whose critical points are nondegenerate (`f'' ≠ 0`), the critical point set on
  `[0, T)` is finite, alternates strictly between local minima (`0 < f''`) and local maxima
  (`f'' < 0`), contains at least one minimum and one maximum, and has equal counts of minima and
  maxima.

## Main declarations

* `Papers.arxiv_2209_04279.planarPoincareIndex`,
  `Papers.arxiv_2209_04279.planarPoincareIndex_congr_nhds`,
  `Papers.arxiv_2209_04279.planarPoincareIndex_eq_sign_det`.
* `Papers.arxiv_2209_04279.planarPoincareIndexR2`,
  `Papers.arxiv_2209_04279.planarPoincareIndexR2_congr_nhds`,
  `Papers.arxiv_2209_04279.planarPoincareIndexR2_eq_sign_det`.
* `Papers.arxiv_2209_04279.starDegree_eq_sum_planarPoincareIndex`,
  `Papers.arxiv_2209_04279.ballDegree_eq_sum_planarPoincareIndex`.
* `Papers.arxiv_2209_04279.periodicCritSet`, `Papers.arxiv_2209_04279.periodicCritPos`,
  `Papers.arxiv_2209_04279.periodicCritNeg`,
  `Papers.arxiv_2209_04279.finite_periodicCritSet`,
  `Papers.arxiv_2209_04279.ncard_periodicCritPos_eq_ncard_periodicCritNeg`,
  `Papers.arxiv_2209_04279.one_le_ncard_periodicCritPos`,
  `Papers.arxiv_2209_04279.ncard_periodicCritSet_eq_two_mul`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 1
  item 3 and Section 2 Theorem 1): planar Poincaré index, boundary index theorem, and periodic
  nondegenerate extremum alternation on `S¹`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Real Set Topology PaperLib
open scoped ContDiff Manifold

namespace Papers.arxiv_2209_04279

/-! ### Section 1: Planar Poincaré Index and Star-Shaped Boundary Degree -/

section PlanarPoincareIndex

/-- Planar Poincaré index of a continuous map `g : ℂ → ℂ` at `z : ℂ`. -/
def planarPoincareIndex (g : ℂ → ℂ) (hg : Continuous g) (z : ℂ) : ℤ :=
  PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
    (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
    (PoincareHopf.continuous_totalSpaceMk_model hg) z

theorem planarPoincareIndex_def (g : ℂ → ℂ) (hg : Continuous g) (z : ℂ) :
    planarPoincareIndex g hg z =
      PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
        (PoincareHopf.continuous_totalSpaceMk_model hg) z := by rfl

theorem planarPoincareIndex_congr_nhds {g₁ g₂ : ℂ → ℂ} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {z : ℂ} (hfg : g₁ =ᶠ[𝓝 z] g₂) :
    planarPoincareIndex g₁ hg₁ z = planarPoincareIndex g₂ hg₂ z :=
  PoincareHopf.vectorFieldIndex_congr_nhds Complex.finrank_real_complex _ _ hfg

theorem planarPoincareIndex_eq_sign_det {g : ℂ → ℂ} (hg : Continuous g) {z : ℂ} (hgz : g z = 0)
    {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt g A z) (hdet : A.det ≠ 0) :
    planarPoincareIndex g hg z = SignType.sign A.det :=
  PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt Complex.finrank_real_complex
    (PoincareHopf.continuous_totalSpaceMk_model hg) hgz hA hdet

/-- Planar Poincaré index of a continuous vector field `v : ℝ² → ℝ²` at `z : ℝ²`. -/
@[expose] def planarPoincareIndexR2 (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hv : Continuous v) (z : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  planarPoincareIndex
    (fun w ↦ euclideanFin2EquivComplex (v (euclideanFin2EquivComplex.symm w)))
    (euclideanFin2EquivComplex.continuous.comp (hv.comp euclideanFin2EquivComplex.symm.continuous))
    (euclideanFin2EquivComplex z)

theorem planarPoincareIndexR2_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hv : Continuous v) (z : EuclideanSpace ℝ (Fin 2)) :
    planarPoincareIndexR2 v hv z =
      planarPoincareIndex
        (fun w ↦ euclideanFin2EquivComplex (v (euclideanFin2EquivComplex.symm w)))
        (euclideanFin2EquivComplex.continuous.comp
          (hv.comp euclideanFin2EquivComplex.symm.continuous))
        (euclideanFin2EquivComplex z) := by rfl

theorem planarPoincareIndexR2_congr_nhds
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) {z : EuclideanSpace ℝ (Fin 2)}
    (hfg : v₁ =ᶠ[𝓝 z] v₂) :
    planarPoincareIndexR2 v₁ hv₁ z = planarPoincareIndexR2 v₂ hv₂ z := by
  refine planarPoincareIndex_congr_nhds _ _ ?_
  have hcont : ContinuousAt euclideanFin2EquivComplex.symm (euclideanFin2EquivComplex z) :=
    euclideanFin2EquivComplex.symm.continuous.continuousAt
  have hmem : euclideanFin2EquivComplex.symm (euclideanFin2EquivComplex z) = z :=
    euclideanFin2EquivComplex.symm_apply_apply z
  filter_upwards [hcont.eventually (hmem ▸ hfg)] with w hw
  simp [hw]

/-- Nondegenerate zero formula on `ℝ²`: if `v z = 0` with invertible derivative `A`, then
`planarPoincareIndexR2 v hv z = SignType.sign A.det`. -/
theorem planarPoincareIndexR2_eq_sign_det
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v)
    {z : EuclideanSpace ℝ (Fin 2)} (hvz : v z = 0)
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : HasFDerivAt v A z) (hdet : A.det ≠ 0) :
    planarPoincareIndexR2 v hv z = SignType.sign A.det := by
  let e := euclideanFin2EquivComplex.toLinearEquiv
  let Ac : ℂ →L[ℝ] ℂ :=
    euclideanFin2EquivComplex.toContinuousLinearMap.comp
      (A.comp euclideanFin2EquivComplex.symm.toContinuousLinearMap)
  have hA' : HasFDerivAt v A (euclideanFin2EquivComplex.symm (euclideanFin2EquivComplex z)) := by
    simpa using hA
  have hAc : HasFDerivAt
      (fun w ↦ euclideanFin2EquivComplex (v (euclideanFin2EquivComplex.symm w)))
      Ac (euclideanFin2EquivComplex z) :=
    euclideanFin2EquivComplex.toContinuousLinearMap.hasFDerivAt.comp _
      (hA'.comp (euclideanFin2EquivComplex z)
        euclideanFin2EquivComplex.symm.toContinuousLinearMap.hasFDerivAt)
  have hdet_eq : Ac.det = A.det := by
    change LinearMap.det ((e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) ∘ₗ A.toLinearMap ∘ₗ
      (e.symm : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = LinearMap.det A.toLinearMap
    exact LinearMap.det_conj A.toLinearMap e
  rw [planarPoincareIndexR2_def, planarPoincareIndex_eq_sign_det _
    (by simp [hvz]) hAc (hdet_eq.symm ▸ hdet), hdet_eq]

private def starDir (z : ℂ) : Circle :=
  if h : z = 0 then 1 else unitCircleOfNeZero z h

private lemma starDir_of_ne {z : ℂ} (hz : z ≠ 0) :
    starDir z = unitCircleOfNeZero z hz := dite_eq_right hz

private lemma starDir_smul_pos (w : Circle) {c : ℝ} (hc : 0 < c) :
    starDir (c • (w : ℂ)) = w := by
  have hne : c • (w : ℂ) ≠ 0 := smul_ne_zero hc.ne' (Circle.coe_ne_zero w)
  rw [starDir_of_ne hne]
  apply Circle.ext
  rw [coe_unitCircleOfNeZero, norm_smul, Real.norm_of_nonneg hc.le, Circle.norm_coe, mul_one,
    Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp [hc.ne']

/-- Boundary degree of a continuous field `g : ℂ → ℂ` along any continuous star-shaped curve
`w ↦ rStar w • (w : ℂ)` (`0 < rStar w`) equals the sum of local Poincaré indices at its zeros
strictly inside the enclosed star-shaped region. -/
theorem starDegree_eq_sum_planarPoincareIndex {g : ℂ → ℂ} (hg : Continuous g)
    (rStar : Circle → ℝ) (hrStar_cont : Continuous rStar) (hrStar_pos : ∀ w, 0 < rStar w)
    {Z : Finset ℂ}
    (hZ_mem : ∀ z ∈ Z, g z = 0 ∧ (z = 0 ∨ ∀ hz : z ≠ 0, ‖z‖ < rStar (unitCircleOfNeZero z hz)))
    (hZ_complete : ∀ z : ℂ, g z = 0 →
      (z = 0 ∨ ∃ hz : z ≠ 0, ‖z‖ ≤ rStar (unitCircleOfNeZero z hz)) → z ∈ Z)
    (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖g (rStar w • (w : ℂ))‖⁻¹ : ℝ) • g (rStar w • (w : ℂ))) :
    u.circleDegree = ∑ z ∈ Z, planarPoincareIndex g hg z := by
  obtain ⟨wmin, -, hwmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Circle))
    hrStar_cont.continuousOn
  obtain ⟨wmax, -, hwmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Circle))
    hrStar_cont.continuousOn
  let m : ℝ := rStar wmin
  have hm_pos : 0 < m := hrStar_pos wmin
  have hm_le (w : Circle) : m ≤ rStar w := hwmin (Set.mem_univ w)
  let R : ℝ := rStar wmax + 1
  have hR_gt (w : Circle) : rStar w < R := by
    have hle : rStar w ≤ rStar wmax := hwmax (Set.mem_univ w)
    linarith
  have hR_pos : 0 < R := lt_trans (hrStar_pos wmax) (hR_gt wmax)
  let rFn : ℂ → ℝ := fun z ↦ if z = 0 then m else rStar (starDir z)
  have hrFn_of_ne {z : ℂ} (hz : z ≠ 0) : rFn z = rStar (unitCircleOfNeZero z hz) := by
    simp [rFn, starDir_of_ne hz, hz]
  have hrFn_pos (z : ℂ) : 0 < rFn z := by
    dsimp [rFn]
    split_ifs
    · exact hm_pos
    · exact hrStar_pos _
  let closedStar : Set ℂ := {z | ‖z‖ ≤ rFn z}
  let closedExt : Set ℂ := {z | m / 2 ≤ ‖z‖ ∧ rFn z ≤ ‖z‖}
  have hdir_contOn : ContinuousOn starDir {z : ℂ | m / 2 ≤ ‖z‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let dMap : C({z : ℂ | m / 2 ≤ ‖z‖}, Circle) :=
      normalizeCircleMap (fun z ↦ (z : ℂ)) continuous_subtype_val fun z ↦
        norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) z.2)
    have heq : {z : ℂ | m / 2 ≤ ‖z‖}.domRestrict starDir = dMap := by
      funext z
      apply Circle.ext
      have hz0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) z.2)
      rw [Set.domRestrict_apply, starDir_of_ne hz0, coe_unitCircleOfNeZero]
      exact (coe_normalizeCircleMap_apply _ _ _ z).symm
    rw [heq]
    exact dMap.continuous
  have hF2_cl : IsClosed {z : ℂ | m / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ rFn z} := by
    have hcl_ge : IsClosed {z : ℂ | m / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    let f : ℂ → ℝ := fun z ↦ ‖z‖ - rStar (starDir z)
    have hf_cont : ContinuousOn f {z : ℂ | m / 2 ≤ ‖z‖} :=
      continuous_norm.continuousOn.sub (hrStar_cont.comp_continuousOn hdir_contOn)
    have heq : {z : ℂ | m / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ rFn z} =
        {z : ℂ | m / 2 ≤ ‖z‖} ∩ f ⁻¹' Set.Iic 0 := by
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) hz1)
        refine ⟨hz1, ?_⟩
        simp only [Set.mem_preimage, Set.mem_Iic, f, sub_nonpos, starDir_of_ne hz0]
        rwa [hrFn_of_ne hz0] at hz2
      · rintro ⟨hz1, hz2⟩
        have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) hz1)
        refine ⟨hz1, ?_⟩
        simp only [Set.mem_preimage, Set.mem_Iic, f, sub_nonpos, starDir_of_ne hz0] at hz2
        rwa [hrFn_of_ne hz0]
    rw [heq]
    exact hf_cont.preimage_isClosed_of_isClosed hcl_ge isClosed_Iic
  have hclosedStar_cl : IsClosed closedStar := by
    have heq : closedStar =
        Metric.closedBall 0 (m / 2) ∪ {z : ℂ | m / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ rFn z} := by
      ext z
      simp only [closedStar, Set.mem_ofPred_eq, Set.mem_union, Metric.mem_closedBall,
        dist_zero_right]
      by_cases hz : ‖z‖ ≤ m / 2
      · refine ⟨fun _ ↦ Or.inl hz, fun _ ↦ ?_⟩
        dsimp [rFn]
        split_ifs
        · linarith
        · exact hz.trans ((half_le_self hm_pos.le).trans (hm_le _))
      · have hz' : m / 2 ≤ ‖z‖ := le_of_not_ge hz
        exact ⟨fun h ↦ Or.inr ⟨hz', h⟩, fun h ↦ h.elim (fun h' ↦ absurd h' hz) And.right⟩
    rw [heq]
    exact Metric.isClosed_closedBall.union hF2_cl
  have hclosedExt_cl : IsClosed closedExt := by
    have hcl_ge : IsClosed {z : ℂ | m / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    let f : ℂ → ℝ := fun z ↦ rStar (starDir z) - ‖z‖
    have hf_cont : ContinuousOn f {z : ℂ | m / 2 ≤ ‖z‖} :=
      (hrStar_cont.comp_continuousOn hdir_contOn).sub continuous_norm.continuousOn
    have heq : closedExt = {z : ℂ | m / 2 ≤ ‖z‖} ∩ f ⁻¹' Set.Iic 0 := by
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) hz1)
        refine ⟨hz1, ?_⟩
        simp only [Set.mem_preimage, Set.mem_Iic, f, sub_nonpos, starDir_of_ne hz0]
        rwa [hrFn_of_ne hz0] at hz2
      · rintro ⟨hz1, hz2⟩
        have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) hz1)
        refine ⟨hz1, ?_⟩
        simp only [Set.mem_preimage, Set.mem_Iic, f, sub_nonpos, starDir_of_ne hz0] at hz2
        rwa [hrFn_of_ne hz0]
    rw [heq]
    exact hf_cont.preimage_isClosed_of_isClosed hcl_ge isClosed_Iic
  let gExt : ℂ → ℂ := fun z ↦
    if ‖z‖ ≤ rFn z then g z
    else ((‖z‖ / rFn z : ℝ) : ℂ) * g (rFn z • (starDir z : ℂ))
  have hgExt_cont : Continuous gExt := by
    rw [← continuousOn_univ]
    have huniv : closedStar ∪ closedExt = Set.univ := by
      ext z
      simp only [Set.mem_union, closedStar, closedExt, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hle : ‖z‖ ≤ rFn z
      · exact Or.inl hle
      · refine Or.inr ⟨?_, le_of_not_ge hle⟩
        have hlt : rFn z < ‖z‖ := lt_of_not_ge hle
        have hm_le' : m ≤ rFn z := by
          dsimp [rFn]; split_ifs; exacts [le_rfl, hm_le _]
        linarith
    rw [← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hclosedStar_cl hclosedExt_cl
    · exact hg.continuousOn.congr fun z hz ↦ by simp [gExt, show ‖z‖ ≤ rFn z from hz]
    · have hcont2 : ContinuousOn (fun z : ℂ ↦
          ((‖z‖ / rStar (starDir z) : ℝ) : ℂ) * g (rStar (starDir z) • (starDir z : ℂ)))
          {z : ℂ | m / 2 ≤ ‖z‖} :=
        (Complex.continuous_ofReal.comp_continuousOn
          (continuous_norm.continuousOn.div (hrStar_cont.comp_continuousOn hdir_contOn)
            fun z _ ↦ (hrStar_pos _).ne')).mul
          (hg.comp_continuousOn ((hrStar_cont.comp_continuousOn hdir_contOn).smul
            (continuous_subtype_val.comp_continuousOn hdir_contOn)))
      have hcont2' : ContinuousOn (fun z : ℂ ↦
          ((‖z‖ / rStar (starDir z) : ℝ) : ℂ) * g (rStar (starDir z) • (starDir z : ℂ)))
          closedExt := hcont2.mono fun z hz ↦ hz.1
      refine hcont2'.congr fun z hz ↦ ?_
      have hmz : m / 2 ≤ ‖z‖ := hz.1
      have hge : rFn z ≤ ‖z‖ := hz.2
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) hmz)
      dsimp only [gExt]
      split_ifs with hle
      · have heq : ‖z‖ = rFn z := le_antisymm hle hge
        have hbd : rStar (starDir z) • (starDir z : ℂ) = z := by
          rw [starDir_of_ne hz0, coe_unitCircleOfNeZero, ← hrFn_of_ne hz0, ← heq,
            smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]
        rw [hbd, starDir_of_ne hz0, ← hrFn_of_ne hz0, ← heq, div_self (norm_ne_zero_iff.2 hz0),
          Complex.ofReal_one, one_mul]
      · rw [hrFn_of_ne hz0, starDir_of_ne hz0]
  have hboundary_ne (w : Circle) : g (rStar w • (w : ℂ)) ≠ 0 := fun h0 ↦ by
    have hw_ne : rStar w • (w : ℂ) ≠ 0 := by
      simp [(hrStar_pos w).ne', Circle.coe_ne_zero w]
    have hdir : unitCircleOfNeZero (rStar w • (w : ℂ)) hw_ne = w := by
      rw [← starDir_of_ne hw_ne]
      exact starDir_smul_pos w (hrStar_pos w)
    have hmem : rStar w • (w : ℂ) ∈ Z := hZ_complete _ h0 <| Or.inr ⟨hw_ne, by
      rw [hdir, norm_smul, Real.norm_of_nonneg (hrStar_pos w).le, Circle.norm_coe, mul_one]⟩
    have hlt := (hZ_mem _ hmem).2.resolve_left hw_ne hw_ne
    rw [hdir, norm_smul, Real.norm_of_nonneg (hrStar_pos w).le, Circle.norm_coe, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hgExt_zeros (z : ℂ) : z ∈ Z ↔ gExt z = 0 := by
    constructor
    · intro hz
      obtain ⟨hg0, hloc⟩ := hZ_mem z hz
      have hle : ‖z‖ ≤ rFn z := by
        rcases hloc with rfl | hlt
        · simp [norm_zero, (hrFn_pos 0).le]
        · by_cases hz0 : z = 0
          · simp [hz0, (hrFn_pos 0).le]
          · rw [hrFn_of_ne hz0]; exact (hlt hz0).le
      simp [gExt, hle, hg0]
    · intro hz
      by_cases hle : ‖z‖ ≤ rFn z
      · simp only [gExt, hle, ↓reduceIte] at hz
        by_cases hz0 : z = 0
        · exact hZ_complete z hz (Or.inl hz0)
        · exact hZ_complete z hz (Or.inr ⟨hz0, by rwa [← hrFn_of_ne hz0]⟩)
      · simp only [gExt, hle, ↓reduceIte, mul_eq_zero, Complex.ofReal_eq_zero] at hz
        rcases hz with hsc | hg0
        · exfalso
          have hpos : 0 < ‖z‖ / rFn z :=
            div_pos (lt_trans (hrFn_pos z) (lt_of_not_ge hle)) (hrFn_pos z)
          exact hpos.ne' hsc
        · exfalso
          have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0, (hrFn_pos 0).le] at hle
          rw [hrFn_of_ne hz0, starDir_of_ne hz0] at hg0
          exact hboundary_ne (unitCircleOfNeZero z hz0) hg0
  have hZ_ball : ∀ z ∈ Z, ‖R⁻¹ • z‖ < 1 := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_lt_iff₀ hR_pos, mul_one]
    rcases (hZ_mem z hz).2 with rfl | hlt
    · simpa using hR_pos
    · by_cases hz0 : z = 0
      · simpa [hz0] using hR_pos
      · exact (hlt hz0).trans (hR_gt _)
  let gR : ℂ → ℂ := fun y ↦ R⁻¹ • gExt (R • y)
  have hgR_cont : Continuous gR :=
    (hgExt_cont.comp (continuous_id.const_smul R)).const_smul R⁻¹
  let ZR : Finset ℂ := Z.image (fun z ↦ R⁻¹ • z)
  have hZR (y : ℂ) : y ∈ ZR ↔ gR y = 0 := by
    simp only [ZR, Finset.mem_image, gR, smul_eq_zero, inv_eq_zero, hR_pos.ne', false_or,
      ← hgExt_zeros]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    · intro hRy
      exact ⟨R • y, hRy, by rw [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]⟩
  have hZR_ball : ∀ y ∈ ZR, ‖y‖ < 1 := by
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact hZ_ball z hz
  have hu_R (w : Circle) : (u w : ℂ) = (‖gR (w : ℂ)‖⁻¹ : ℝ) • gR (w : ℂ) := by
    have hw_ne : R • (w : ℂ) ≠ 0 := smul_ne_zero hR_pos.ne' (Circle.coe_ne_zero w)
    have hdir : starDir (R • (w : ℂ)) = w := starDir_smul_pos w hR_pos
    have hnot_le : ¬ ‖R • (w : ℂ)‖ ≤ rFn (R • (w : ℂ)) := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, Circle.norm_coe, mul_one, hrFn_of_ne hw_ne,
        ← starDir_of_ne hw_ne, hdir]
      exact not_le_of_gt (hR_gt w)
    have hgExt_Rw : gExt (R • (w : ℂ)) = ((R / rStar w : ℝ) : ℂ) * g (rStar w • (w : ℂ)) := by
      change (if ‖R • (w : ℂ)‖ ≤ rFn (R • (w : ℂ)) then g (R • (w : ℂ))
        else ((‖R • (w : ℂ)‖ / rFn (R • (w : ℂ)) : ℝ) : ℂ) *
          g (rFn (R • (w : ℂ)) • (starDir (R • (w : ℂ)) : ℂ))) = _
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot_le), norm_smul,
        Real.norm_of_nonneg hR_pos.le, Circle.norm_coe, mul_one, hrFn_of_ne hw_ne,
        ← starDir_of_ne hw_ne, hdir]
    have hcoeff_pos : 0 < R⁻¹ * (R / rStar w) := mul_pos (inv_pos.2 hR_pos)
      (div_pos hR_pos (hrStar_pos w))
    have hgRw : gR (w : ℂ) = (R⁻¹ * (R / rStar w)) • g (rStar w • (w : ℂ)) := by
      change R⁻¹ • gExt (R • (w : ℂ)) = (R⁻¹ * (R / rStar w)) • g (rStar w • (w : ℂ))
      rw [hgExt_Rw]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    have hinv : (R⁻¹ * (R / rStar w))⁻¹ * (R⁻¹ * (R / rStar w)) = 1 :=
      inv_mul_cancel₀ hcoeff_pos.ne'
    rw [hu w, hgRw, norm_smul, Real.norm_of_nonneg hcoeff_pos.le, mul_inv, smul_smul]
    congr 1
    calc ‖g (rStar w • (w : ℂ))‖⁻¹
        = (R⁻¹ * (R / rStar w))⁻¹ * (R⁻¹ * (R / rStar w)) * ‖g (rStar w • (w : ℂ))‖⁻¹ := by
          rw [hinv, one_mul]
      _ = (R⁻¹ * (R / rStar w))⁻¹ * ‖g (rStar w • (w : ℂ))‖⁻¹ * (R⁻¹ * (R / rStar w)) := by
          ring
  have hsum_R := PoincareHopf.circleDegree_eq_sum_vectorFieldIndex hgR_cont hZR hZR_ball u hu_R
  let fScale : ℂ → ℂ := fun y ↦ R • y
  have hfScale_diffeo : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fScale := by
    let eR : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun y ↦ R • y
        invFun := fun z ↦ R⁻¹ • z
        map_add' := fun a b ↦ smul_add R a b
        map_smul' := fun c a ↦ smul_comm R c a
        left_inv := fun a ↦ by simp [hR_pos.ne']
        right_inv := fun z ↦ by simp [hR_pos.ne']
        continuous_toFun := continuous_id.const_smul R
        continuous_invFun := continuous_id.const_smul R⁻¹ }
    let dR : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
      { toEquiv := eR.toLinearEquiv.toEquiv
        contMDiff_toFun := (eR.contDiff : ContDiff ℝ 1 ⇑eR).contMDiff
        contMDiff_invFun := (eR.symm.contDiff : ContDiff ℝ 1 ⇑eR.symm).contMDiff }
    exact dR.isLocalDiffeomorph
  have hpull_eq (y : ℂ) :
      PoincareHopf.pullbackVectorField hfScale_diffeo
          (fun x : ℂ ↦ (gExt x : TangentSpace 𝓘(ℝ, ℂ) x)) y =
        (gR y : TangentSpace 𝓘(ℝ, ℂ) y) := by
    rw [PoincareHopf.pullbackVectorField_eq_iff hfScale_diffeo
      (fun x : ℂ ↦ (gExt x : TangentSpace 𝓘(ℝ, ℂ) x)) y (gR y : TangentSpace 𝓘(ℝ, ℂ) y)]
    have hfd : HasFDerivAt fScale (R • ContinuousLinearMap.id ℝ ℂ) y :=
      (hasFDerivAt_id y).const_smul R
    have hfderiv : fderiv ℝ fScale y = R • ContinuousLinearMap.id ℝ ℂ := HasFDerivAt.fderiv hfd
    rw [mfderiv_eq_fderiv, hfderiv]
    change R • (R⁻¹ • gExt (R • y)) = gExt (R • y)
    rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
  rw [hsum_R, Finset.sum_image (fun a _ b _ hab ↦ by
    have h := congrArg (R • ·) hab
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, one_smul] at h)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hidx_pb := PoincareHopf.vectorFieldIndex_pullback Complex.finrank_real_complex hfScale_diffeo
    (PoincareHopf.continuous_totalSpaceMk_model hgExt_cont) (R⁻¹ • z)
  have hidx_eq :
      PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
          (v := fun x : ℂ ↦ (gR x : TangentSpace 𝓘(ℝ, ℂ) x))
          (PoincareHopf.continuous_totalSpaceMk_model hgR_cont) (R⁻¹ • z) =
        PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
          (v := PoincareHopf.pullbackVectorField hfScale_diffeo
            (fun x : ℂ ↦ (gExt x : TangentSpace 𝓘(ℝ, ℂ) x)))
          (PoincareHopf.continuous_pullbackVectorField hfScale_diffeo
            (PoincareHopf.continuous_totalSpaceMk_model hgExt_cont)) (R⁻¹ • z) :=
    PoincareHopf.vectorFieldIndex_congr_nhds Complex.finrank_real_complex _ _
      (Filter.Eventually.of_forall fun y ↦ (hpull_eq y).symm)
  have hopen_star :
      IsOpen {x : ℂ | x = 0 ∨ ∃ hx : x ≠ 0, ‖x‖ < rStar (unitCircleOfNeZero x hx)} := by
    let openOuter : Set ℂ := {x : ℂ | m / 2 < ‖x‖}
    have hopen_outer : IsOpen openOuter := isOpen_lt continuous_const continuous_norm
    have hdir_cont : ContinuousOn starDir openOuter :=
      hdir_contOn.mono fun x hx ↦ show m / 2 ≤ ‖x‖ from le_of_lt hx
    let hfun : ℂ → ℝ := fun x ↦ ‖x‖ - rStar (starDir x)
    have hfun_cont : ContinuousOn hfun openOuter :=
      continuous_norm.continuousOn.sub (hrStar_cont.comp_continuousOn hdir_cont)
    have hpart_open : IsOpen (openOuter ∩ hfun ⁻¹' Set.Iio 0) :=
      hfun_cont.isOpen_inter_preimage hopen_outer isOpen_Iio
    have heq : {x : ℂ | x = 0 ∨ ∃ hx : x ≠ 0, ‖x‖ < rStar (unitCircleOfNeZero x hx)} =
        Metric.ball 0 m ∪ (openOuter ∩ hfun ⁻¹' Set.Iio 0) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Metric.mem_ball, dist_zero_right,
        Set.mem_inter_iff, openOuter, Set.mem_preimage, Set.mem_Iio, hfun, sub_neg]
      constructor
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact Or.inl (by simpa using hm_pos)
        · by_cases hx' : ‖x‖ < m
          · exact Or.inl hx'
          · have hgt : m / 2 < ‖x‖ := by linarith [not_lt.1 hx', hm_pos]
            refine Or.inr ⟨hgt, ?_⟩
            simpa [starDir, hx] using hlt
      · rintro (hx | ⟨hx1, hx2⟩)
        · by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr ⟨hx0, hx.trans_le (hm_le _)⟩
        · have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos hm_pos) hx1)
          exact Or.inr ⟨hx0, by simpa [starDir, hx0] using hx2⟩
    rw [heq]
    exact Metric.isOpen_ball.union hpart_open
  have hz_mem_open :
      z ∈ {x : ℂ | x = 0 ∨ ∃ hx : x ≠ 0, ‖x‖ < rStar (unitCircleOfNeZero x hx)} := by
    rcases (hZ_mem z hz).2 with rfl | hlt
    · exact Or.inl rfl
    · by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr ⟨hz0, hlt hz0⟩
  have hev_gExt : gExt =ᶠ[𝓝 z] g := by
    filter_upwards [hopen_star.mem_nhds hz_mem_open] with x hx
    have hle : ‖x‖ ≤ rFn x := by
      rcases hx with rfl | ⟨hx0, hlt⟩
      · simp [norm_zero, (hrFn_pos 0).le]
      · simpa [rFn, starDir, hx0] using hlt.le
    simp [gExt, hle]
  have hidx_nhds :
      PoincareHopf.vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
          (v := fun x : ℂ ↦ (gExt x : TangentSpace 𝓘(ℝ, ℂ) x))
          (PoincareHopf.continuous_totalSpaceMk_model hgExt_cont) z =
        planarPoincareIndex g hg z :=
    PoincareHopf.vectorFieldIndex_congr_nhds Complex.finrank_real_complex _ _ hev_gExt
  have hRfz : fScale (R⁻¹ • z) = z := by
    change R • (R⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
  rw [hidx_eq, hidx_pb, hRfz, hidx_nhds]

/-- Constant-radius specialization of `starDegree_eq_sum_planarPoincareIndex` on a disk
`Metric.closedBall 0 r` (`0 < r`). -/
theorem ballDegree_eq_sum_planarPoincareIndex {g : ℂ → ℂ} (hg : Continuous g)
    {r : ℝ} (hr : 0 < r) {Z : Finset ℂ}
    (hZ_mem : ∀ z ∈ Z, g z = 0 ∧ ‖z‖ < r)
    (hZ_complete : ∀ z : ℂ, g z = 0 → ‖z‖ ≤ r → z ∈ Z)
    (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) = (‖g (r • (w : ℂ))‖⁻¹ : ℝ) • g (r • (w : ℂ))) :
    u.circleDegree = ∑ z ∈ Z, planarPoincareIndex g hg z :=
  starDegree_eq_sum_planarPoincareIndex hg (fun _ ↦ r) continuous_const (fun _ ↦ hr)
    (fun z hz ↦ ⟨(hZ_mem z hz).1, Or.inr fun _ ↦ (hZ_mem z hz).2⟩)
    (fun z hgz h ↦ hZ_complete z hgz (by
      rcases h with rfl | ⟨_, hle⟩
      · simpa using hr.le
      · exact hle))
    u hu

end PlanarPoincareIndex

/-! ### Section 2: Periodic Nondegenerate Morse Alternation -/

section PeriodicMorseAlternation

/-- Critical point set of `f : ℝ → ℝ` on one period `[0, T)`. -/
def periodicCritSet (f : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Ico 0 T | deriv f t = 0}

/-- Nondegenerate local minima (`f'(t) = 0` and `0 < f''(t)`) of `f` on `[0, T)`. -/
def periodicCritPos (f : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Ico 0 T | deriv f t = 0 ∧ 0 < deriv (deriv f) t}

/-- Nondegenerate local maxima (`f'(t) = 0` and `f''(t) < 0`) of `f` on `[0, T)`. -/
def periodicCritNeg (f : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Ico 0 T | deriv f t = 0 ∧ deriv (deriv f) t < 0}

theorem periodicCritSet_def (f : ℝ → ℝ) (T : ℝ) :
    periodicCritSet f T = {t ∈ Set.Ico 0 T | deriv f t = 0} := by rfl

theorem periodicCritPos_def (f : ℝ → ℝ) (T : ℝ) :
    periodicCritPos f T = {t ∈ Set.Ico 0 T | deriv f t = 0 ∧ 0 < deriv (deriv f) t} := by rfl

theorem periodicCritNeg_def (f : ℝ → ℝ) (T : ℝ) :
    periodicCritNeg f T = {t ∈ Set.Ico 0 T | deriv f t = 0 ∧ deriv (deriv f) t < 0} := by rfl

@[simp, grind =]
theorem mem_periodicCritSet {f : ℝ → ℝ} {T t : ℝ} :
    t ∈ periodicCritSet f T ↔ t ∈ Set.Ico 0 T ∧ deriv f t = 0 := Iff.rfl

@[simp, grind =]
theorem mem_periodicCritPos {f : ℝ → ℝ} {T t : ℝ} :
    t ∈ periodicCritPos f T ↔ t ∈ Set.Ico 0 T ∧ deriv f t = 0 ∧ 0 < deriv (deriv f) t := Iff.rfl

@[simp, grind =]
theorem mem_periodicCritNeg {f : ℝ → ℝ} {T t : ℝ} :
    t ∈ periodicCritNeg f T ↔ t ∈ Set.Ico 0 T ∧ deriv f t = 0 ∧ deriv (deriv f) t < 0 := Iff.rfl

private lemma periodic_shift_equiv {P : ℝ → Prop} {T : ℝ} (hT : 0 < T)
    (hP : ∀ t, P (t + T) ↔ P t) (a : ℝ) :
    Nonempty ({t : ℝ // t ∈ Set.Ico a (a + T) ∧ P t} ≃ {u : ℝ // u ∈ Set.Ico 0 T ∧ P u}) := by
  have hPz (t : ℝ) (k : ℤ) : P (t + k * T) ↔ P t := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hP, ih]
    | pred k ih =>
      let m : ℤ := -(k : ℤ) - 1
      have hm_eq : (m : ℝ) * T + T = ((-(k : ℤ) : ℤ) : ℝ) * T := by
        dsimp [m]; push_cast; ring
      have hk := hP (t + (m : ℝ) * T)
      rw [add_assoc, hm_eq] at hk
      exact hk.symm.trans ih
  let toF (x : {t : ℝ // t ∈ Set.Ico a (a + T) ∧ P t}) :
      {u : ℝ // u ∈ Set.Ico 0 T ∧ P u} :=
    let k : ℤ := ⌊x.1 / T⌋
    ⟨x.1 - k * T, ⟨⟨by
      have hk := (mul_le_mul_iff_left₀ hT).2 (Int.floor_le (x.1 / T))
      rw [div_mul_cancel₀ _ hT.ne'] at hk
      linarith, by
      have hk := (mul_lt_mul_iff_left₀ hT).2 (Int.lt_floor_add_one (x.1 / T))
      rw [div_mul_cancel₀ _ hT.ne'] at hk
      linarith⟩, by
      rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, hPz]
      exact x.2.2⟩⟩
  let invF (y : {u : ℝ // u ∈ Set.Ico 0 T ∧ P u}) :
      {t : ℝ // t ∈ Set.Ico a (a + T) ∧ P t} :=
    let m : ℤ := ⌈(a - y.1) / T⌉
    ⟨y.1 + m * T, ⟨⟨by
      have hm := (mul_le_mul_iff_left₀ hT).2 (Int.le_ceil ((a - y.1) / T))
      rw [div_mul_cancel₀ _ hT.ne'] at hm
      linarith, by
      have hm := (mul_lt_mul_iff_left₀ hT).2 (Int.ceil_lt_add_one ((a - y.1) / T))
      rw [add_mul, one_mul, div_mul_cancel₀ _ hT.ne'] at hm
      linarith⟩, (hPz y.1 m).2 y.2.2⟩⟩
  refine ⟨⟨toF, invF, fun x ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩⟩
  · have hdiff : ∃ n : ℤ, (invF (toF x)).1 - x.1 = n * T :=
      ⟨⌈(a - (x.1 - ↑⌊x.1 / T⌋ * T)) / T⌉ - ⌊x.1 / T⌋, by
        dsimp only [invF, toF]; push_cast; ring⟩
    obtain ⟨n, hn⟩ := hdiff
    have hlo : -T < (invF (toF x)).1 - x.1 := by
      linarith [(invF (toF x)).2.1.1, x.2.1.2]
    have hhi : (invF (toF x)).1 - x.1 < T := by
      linarith [(invF (toF x)).2.1.2, x.2.1.1]
    rw [hn] at hlo hhi
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hn0, Int.cast_zero, zero_mul] at hn
    linarith
  · have hdiff : ∃ n : ℤ, (toF (invF y)).1 - y.1 = n * T :=
      ⟨-⌊(y.1 + (⌈(a - y.1) / T⌉ : ℤ) * T) / T⌋ + ⌈(a - y.1) / T⌉, by
        dsimp only [invF, toF]; push_cast; ring⟩
    obtain ⟨n, hn⟩ := hdiff
    have hlo : -T < (toF (invF y)).1 - y.1 := by
      linarith [(toF (invF y)).2.1.1, y.2.1.2]
    have hhi : (toF (invF y)).1 - y.1 < T := by
      linarith [(toF (invF y)).2.1.2, y.2.1.1]
    rw [hn] at hlo hhi
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hn0, Int.cast_zero, zero_mul] at hn
    linarith

private lemma tendsto_slope_Ioi_of_hasDerivAt {g : ℝ → ℝ} {a d : ℝ} (hg : HasDerivAt g d a) :
    Tendsto (fun x ↦ (g x - g a) / (x - a)) (𝓝[>] a) (𝓝 d) := by
  have ht : Tendsto (slope g a) (𝓝[≠] a) (𝓝 d) := hasDerivAt_iff_tendsto_slope.1 hg
  have ht' : Tendsto (slope g a) (𝓝[>] a) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [slope_def_field]

private lemma tendsto_slope_Iio_of_hasDerivAt {g : ℝ → ℝ} {b d : ℝ} (hg : HasDerivAt g d b) :
    Tendsto (fun x ↦ (g x - g b) / (x - b)) (𝓝[<] b) (𝓝 d) := by
  have ht : Tendsto (slope g b) (𝓝[≠] b) (𝓝 d) := hasDerivAt_iff_tendsto_slope.1 hg
  have ht' : Tendsto (slope g b) (𝓝[<] b) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [slope_def_field]

private lemma deriv_sign_between_zeros {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {a b : ℝ} (hab : a < b)
    (ha : g a = 0) (hb : g b = 0) (hno : ∀ x ∈ Set.Ioo a b, g x ≠ 0)
    (hda : deriv g a ≠ 0) (hdb : deriv g b ≠ 0) :
    0 < deriv g a ↔ deriv g b < 0 := by
  have hg_cont : Continuous g := hg.continuous
  have hpos_of_da : 0 < deriv g a → ∀ x ∈ Set.Ioo a b, 0 < g x := by
    intro hda_pos
    have htend : Tendsto (fun x ↦ (g x - g a) / (x - a)) (𝓝[>] a) (𝓝 (deriv g a)) :=
      tendsto_slope_Ioi_of_hasDerivAt (hg a).hasDerivAt
    have hev : ∀ᶠ x in 𝓝[>] a, 0 < (g x - g a) / (x - a) :=
      htend.eventually (Ioi_mem_nhds hda_pos)
    have hnear : ∀ᶠ x in 𝓝[>] a, x ∈ Set.Ioo a b :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hab))
    obtain ⟨x₀, hx₀_pos, hx₀_mem⟩ := (hev.and hnear).exists
    have hgx₀ : 0 < g x₀ := by
      have hxa : 0 < x₀ - a := sub_pos.2 hx₀_mem.1
      rw [ha, sub_zero, div_pos_iff_of_pos_right hxa] at hx₀_pos
      exact hx₀_pos
    intro x hx
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h0 | hneg
    · exact hno x hx h0
    · rcases le_total x x₀ with hxx | hxx
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo hxx hg_cont.continuousOn ⟨hneg, hgx₀⟩
        exact hno c ⟨lt_of_lt_of_le hx.1 hc.1.le, lt_of_le_of_lt hc.2.le hx₀_mem.2⟩ hgc
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo' hxx hg_cont.continuousOn ⟨hneg, hgx₀⟩
        exact hno c ⟨lt_of_lt_of_le hx₀_mem.1 hc.1.le, lt_of_le_of_lt hc.2.le hx.2⟩ hgc
  have hneg_of_da : deriv g a < 0 → ∀ x ∈ Set.Ioo a b, g x < 0 := by
    intro hda_neg x hx
    have hneg_pos : 0 < deriv (-g) a := by
      have hd := (hg a).hasDerivAt.neg
      rw [hd.deriv]
      exact neg_pos.2 hda_neg
    have htend : Tendsto (fun y ↦ ((-g y) - (-g a)) / (y - a)) (𝓝[>] a) (𝓝 (deriv (-g) a)) :=
      tendsto_slope_Ioi_of_hasDerivAt (hg a).neg.hasDerivAt
    have hev : ∀ᶠ y in 𝓝[>] a, 0 < ((-g y) - (-g a)) / (y - a) :=
      htend.eventually (Ioi_mem_nhds hneg_pos)
    have hnear : ∀ᶠ y in 𝓝[>] a, y ∈ Set.Ioo a b :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hab))
    obtain ⟨x₀, hx₀_pos, hx₀_mem⟩ := (hev.and hnear).exists
    have hgx₀ : g x₀ < 0 := by
      have hxa : 0 < x₀ - a := sub_pos.2 hx₀_mem.1
      rw [ha, neg_zero, sub_zero, div_pos_iff_of_pos_right hxa] at hx₀_pos
      linarith
    by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with h0 | hpos
    · exact hno x hx h0.symm
    · rcases le_total x x₀ with hxx | hxx
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo' hxx hg_cont.continuousOn ⟨hgx₀, hpos⟩
        exact hno c ⟨lt_of_lt_of_le hx.1 hc.1.le, lt_of_le_of_lt hc.2.le hx₀_mem.2⟩ hgc
      · obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo hxx hg_cont.continuousOn ⟨hgx₀, hpos⟩
        exact hno c ⟨lt_of_lt_of_le hx₀_mem.1 hc.1.le, lt_of_le_of_lt hc.2.le hx.2⟩ hgc
  constructor
  · intro hda_pos
    have hall := hpos_of_da hda_pos
    have htend : Tendsto (fun x ↦ (g x - g b) / (x - b)) (𝓝[<] b) (𝓝 (deriv g b)) :=
      tendsto_slope_Iio_of_hasDerivAt (hg b).hasDerivAt
    have hnonpos : deriv g b ≤ 0 := by
      refine le_of_tendsto htend ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hab))] with
        x hx
      rw [hb, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hall x ⟨hx.2, hx.1⟩).le (sub_neg.2 hx.1).le
    exact lt_of_le_of_ne hnonpos hdb
  · intro hdb_neg
    by_contra hle
    have hda_neg : deriv g a < 0 := lt_of_le_of_ne (not_lt.1 hle) hda
    have hall := hneg_of_da hda_neg
    have htend : Tendsto (fun x ↦ (g x - g b) / (x - b)) (𝓝[<] b) (𝓝 (deriv g b)) :=
      tendsto_slope_Iio_of_hasDerivAt (hg b).hasDerivAt
    have hnonneg : 0 ≤ deriv g b := by
      refine ge_of_tendsto htend ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hab))] with
        x hx
      rw [hb, sub_zero]
      exact div_nonneg_of_nonpos (hall x ⟨hx.2, hx.1⟩).le (sub_neg.2 hx.1).le
    linarith

/-- For a `T`-periodic (`0 < T`) `C²` nondegenerate function `f : ℝ → ℝ`, its critical set on
`[0, T)` is finite, has equal numbers of minima and maxima, and has at least one of each. -/
theorem finite_periodicCritSet_and_counts {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T)
    (hnondeg : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    (periodicCritSet f T).Finite ∧
      (periodicCritPos f T).ncard = (periodicCritNeg f T).ncard ∧
      1 ≤ (periodicCritPos f T).ncard ∧
      (periodicCritSet f T).ncard = 2 * (periodicCritPos f T).ncard := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) :=
    (contDiff_deriv_of_contDiff_two hf).differentiable one_ne_zero
  have hf'_cont : Continuous (deriv f) := hf'_diff.continuous
  have hf'_per : Function.Periodic (deriv f) T := periodic_deriv hf_diff hper
  have hf''_per : Function.Periodic (deriv (deriv f)) T := periodic_deriv hf'_diff hf'_per
  obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 hT.le) hf.continuous.continuousOn
  have ht₀_global : ∀ y : ℝ, f t₀ ≤ f y := fun y ↦ by
    let k : ℤ := ⌊y / T⌋
    have hy_mem : y - k * T ∈ Set.Icc 0 T := ⟨by
      have hk := (mul_le_mul_iff_left₀ hT).2 (Int.floor_le (y / T))
      rw [div_mul_cancel₀ _ hT.ne'] at hk
      linarith, by
      have hk := (mul_lt_mul_iff_left₀ hT).2 (Int.lt_floor_add_one (y / T))
      rw [div_mul_cancel₀ _ hT.ne'] at hk
      linarith⟩
    have hle : f t₀ ≤ f (y - k * T) := ht₀_min hy_mem
    have hper_y : f (y - k * T) = f y := by
      simpa [sub_eq_add_neg, Int.cast_neg] using hper.int_mul (-k) y
    rwa [hper_y] at hle
  have ht₀_locmin : IsLocalMin f t₀ := Filter.Eventually.of_forall ht₀_global
  have ht₀_deriv : deriv f t₀ = 0 := ht₀_locmin.deriv_eq_zero
  have ht₀_d2_nonneg : 0 ≤ deriv (deriv f) t₀ := by
    by_contra hlt
    have hneg := not_le.1 hlt
    have htend : Tendsto (fun x ↦ (deriv f x - deriv f t₀) / (x - t₀))
        (𝓝[>] t₀) (𝓝 (deriv (deriv f) t₀)) :=
      tendsto_slope_Ioi_of_hasDerivAt (hf'_diff t₀).hasDerivAt
    have hev : ∀ᶠ x in 𝓝[>] t₀, (deriv f x - deriv f t₀) / (x - t₀) < 0 :=
      htend.eventually (Iio_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    have hderiv_neg : ∀ x ∈ Set.Ioc t₀ (t₀ + δ / 2), deriv f x < 0 := fun x hx ↦ by
      have hx_mem : x ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
        linarith [hx.2]
      have hdiv := hball hx_mem hx.1
      rw [ht₀_deriv, sub_zero, div_neg_iff] at hdiv
      rcases hdiv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 (not_lt.2 (sub_pos.2 hx.1).le)
      · exact h1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f)
      (by linarith : t₀ < t₀ + δ / 2) hf.continuous.continuousOn
      (fun x _ ↦ (hf_diff x).hasDerivAt)
    have hfc_neg : deriv f c < 0 := hderiv_neg c ⟨hc.1, hc.2.le⟩
    have hf_lt : f (t₀ + δ / 2) < f t₀ := by
      have hsub : 0 < δ / 2 := half_pos hδ
      have heq : (f (t₀ + δ / 2) - f t₀) / (t₀ + δ / 2 - t₀) = deriv f c := hslope.symm
      rw [show t₀ + δ / 2 - t₀ = δ / 2 by ring, div_eq_iff hsub.ne'] at heq
      nlinarith
    exact absurd (ht₀_global (t₀ + δ / 2)) (not_le.2 hf_lt)
  have ht₀_d2_pos : 0 < deriv (deriv f) t₀ :=
    lt_of_le_of_ne ht₀_d2_nonneg (hnondeg t₀ ht₀_deriv).symm
  let Cshift : Set ℝ := {t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0}
  have hCshift_fin : Cshift.Finite := by
    have hcl_Icc : IsClosed {t ∈ Set.Icc t₀ (t₀ + T) | deriv f t = 0} :=
      isClosed_Icc.inter (isClosed_singleton.preimage hf'_cont)
    have hcomp : IsCompact {t ∈ Set.Icc t₀ (t₀ + T) | deriv f t = 0} :=
      isCompact_Icc.of_isClosed_subset hcl_Icc (fun _ h ↦ h.1)
    have hdisc : IsDiscrete {t ∈ Set.Icc t₀ (t₀ + T) | deriv f t = 0} := by
      rw [isDiscrete_iff_nhdsNE]
      intro c hc
      have hdc : deriv (deriv f) c ≠ 0 := hnondeg c hc.2
      have htend : Tendsto (fun x ↦ (deriv f x - deriv f c) / (x - c))
          (𝓝[≠] c) (𝓝 (deriv (deriv f) c)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hf'_diff c).hasDerivAt).congr fun x ↦ by
          rw [slope_def_field]
      have hev : ∀ᶠ x in 𝓝[≠] c, (deriv f x - deriv f c) / (x - c) ≠ 0 :=
        htend.eventually (isOpen_compl_singleton.mem_nhds hdc)
      rw [Filter.inf_principal_eq_bot]
      refine hev.mono fun x hx hx_mem ↦ ?_
      have hfx : deriv f x = 0 := hx_mem.2
      rw [hc.2, sub_zero, hfx, zero_div] at hx
      exact hx rfl
    exact (hcomp.finite hdisc).subset fun t ht ↦ ⟨Set.Ico_subset_Icc_self ht.1, ht.2⟩
  have hfin_orig : (periodicCritSet f T).Finite := by
    obtain ⟨eqv⟩ := periodic_shift_equiv (P := fun t ↦ deriv f t = 0) hT
      (fun t ↦ by rw [hf'_per t]) t₀
    have hfin_sub : Finite {t : ℝ // t ∈ Set.Ico t₀ (t₀ + T) ∧ deriv f t = 0} := hCshift_fin
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ eqv)
  have hk_pos : 0 < hCshift_fin.toFinset.card := by
    rw [Finset.card_pos]
    exact ⟨t₀, hCshift_fin.mem_toFinset.2 ⟨⟨le_rfl, by linarith⟩, ht₀_deriv⟩⟩
  let k := hCshift_fin.toFinset.card
  let e : Fin k ↪o ℝ := hCshift_fin.toFinset.orderEmbOfFin rfl
  have he_mem (i : Fin k) : e i ∈ Set.Ico t₀ (t₀ + T) ∧ deriv f (e i) = 0 :=
    hCshift_fin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ rfl i)
  have he_zero : e ⟨0, hk_pos⟩ = t₀ := by
    have ht0_in : t₀ ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hCshift_fin.mem_toFinset.2 ⟨⟨le_rfl, by linarith⟩, ht₀_deriv⟩
    obtain ⟨j, hj⟩ := ht0_in
    have hj0 : (⟨0, hk_pos⟩ : Fin k) ≤ j := Nat.zero_le j.1
    have hle1 : e ⟨0, hk_pos⟩ ≤ e j := e.monotone hj0
    have hle2 : t₀ ≤ e ⟨0, hk_pos⟩ := (he_mem ⟨0, hk_pos⟩).1.1
    linarith
  have he_no_between (i : ℕ) (hi : i + 1 < k) :
      ∀ x ∈ Set.Ioo (e ⟨i, Nat.lt_of_succ_lt hi⟩) (e ⟨i + 1, hi⟩), deriv f x ≠ 0 := by
    intro x hx hfx0
    have hx_mem : x ∈ Set.Ico t₀ (t₀ + T) :=
      ⟨(he_mem ⟨i, _⟩).1.1.trans hx.1.le, hx.2.trans (he_mem ⟨i + 1, hi⟩).1.2⟩
    have hx_range : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hCshift_fin.mem_toFinset.2 ⟨hx_mem, hfx0⟩
    obtain ⟨j, rfl⟩ := hx_range
    have hij1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) < j := e.lt_iff_lt.1 hx.1
    have hij2 : j < (⟨i + 1, hi⟩ : Fin k) := e.lt_iff_lt.1 hx.2
    change i < j.1 at hij1
    change j.1 < i + 1 at hij2
    omega
  have he_sign_step (i : ℕ) (hi : i + 1 < k) :
      0 < deriv (deriv f) (e ⟨i, Nat.lt_of_succ_lt hi⟩) ↔
        deriv (deriv f) (e ⟨i + 1, hi⟩) < 0 :=
    deriv_sign_between_zeros hf'_diff (e.strictMono (by exact Nat.lt_succ_self i))
      (he_mem ⟨i, _⟩).2 (he_mem ⟨i + 1, hi⟩).2 (he_no_between i hi)
      (hnondeg _ (he_mem ⟨i, _⟩).2) (hnondeg _ (he_mem ⟨i + 1, hi⟩).2)
  have he_even : ∀ i : ℕ, ∀ hi : i < k, 0 < deriv (deriv f) (e ⟨i, hi⟩) ↔ Even i := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [he_zero]
      simp [ht₀_d2_pos]
    | succ i ih =>
      intro hi
      have hi0 : i < k := Nat.lt_of_succ_lt hi
      have hstep := he_sign_step i hi
      have hne1 := hnondeg _ (he_mem ⟨i + 1, hi⟩).2
      rw [ih hi0] at hstep
      rw [Nat.even_add_one]
      constructor
      · intro hpos hev
        have hneg : deriv (deriv f) (e ⟨i + 1, hi⟩) < 0 := hstep.1 hev
        linarith
      · intro hodd
        by_contra hle
        have hneg : deriv (deriv f) (e ⟨i + 1, hi⟩) < 0 := lt_of_le_of_ne (not_lt.1 hle) hne1
        exact hodd (hstep.2 hneg)
  have he_last_no : ∀ x ∈ Set.Ioo (e ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩) (t₀ + T),
      deriv f x ≠ 0 := by
    intro x hx hfx0
    have hx_mem : x ∈ Set.Ico t₀ (t₀ + T) :=
      ⟨(he_mem ⟨k - 1, _⟩).1.1.trans hx.1.le, hx.2⟩
    have hx_range : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hCshift_fin.mem_toFinset.2 ⟨hx_mem, hfx0⟩
    obtain ⟨j, rfl⟩ := hx_range
    have hij : (⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ : Fin k) < j := e.lt_iff_lt.1 hx.1
    change k - 1 < j.1 at hij
    omega
  have he_last_sign :
      0 < deriv (deriv f) (e ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩) ↔
        deriv (deriv f) (t₀ + T) < 0 :=
    deriv_sign_between_zeros hf'_diff (he_mem ⟨k - 1, _⟩).1.2 (he_mem ⟨k - 1, _⟩).2
      (by simpa [hf'_per t₀] using ht₀_deriv) he_last_no (hnondeg _ (he_mem ⟨k - 1, _⟩).2)
      (by simpa [hf''_per t₀] using (hnondeg t₀ ht₀_deriv))
  have hk_even : Even k := by
    have hnot : ¬ deriv (deriv f) (t₀ + T) < 0 := by
      rw [hf''_per t₀]; linarith
    have hnot_last : ¬ 0 < deriv (deriv f) (e ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩) :=
      fun h ↦ hnot (he_last_sign.1 h)
    have hnot_ev : ¬ Even (k - 1) := fun h ↦
      hnot_last ((he_even (k - 1) (Nat.sub_lt hk_pos zero_lt_one)).2 h)
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hnot_ev
    refine ⟨r + 1, ?_⟩
    omega
  obtain ⟨m, hm_eq⟩ := hk_even
  have hm_pos : 1 ≤ m := by omega
  have hpos_shift_ncard :
      ({t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0 ∧ 0 < deriv (deriv f) t}).ncard = m := by
    let S := {t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0 ∧ 0 < deriv (deriv f) t}
    have heq_set : S = Set.range (fun r : Fin m ↦ e ⟨2 * r.1, by omega⟩) := by
      ext t
      constructor
      · intro ht
        have ht_in : t ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hCshift_fin.mem_toFinset.2 ⟨ht.1, ht.2.1⟩
        obtain ⟨j, rfl⟩ := ht_in
        obtain ⟨r, hr⟩ := (he_even j.1 j.2).1 ht.2.2
        refine ⟨⟨r, by omega⟩, congrArg e (Fin.ext (by dsimp; omega))⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(he_mem _).1, (he_mem _).2, (he_even (2 * r.1) (by omega)).2 ⟨r.1, by omega⟩⟩
    have hinj : Function.Injective (fun r : Fin m ↦ e ⟨2 * r.1, by omega⟩) := fun a b hab ↦ by
      have hval := congrArg Fin.val (e.injective hab)
      dsimp at hval
      exact Fin.ext (by omega)
    change S.ncard = m
    rw [heq_set, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_fin]
  have hneg_shift_ncard :
      ({t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0 ∧ deriv (deriv f) t < 0}).ncard = m := by
    let S := {t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0 ∧ deriv (deriv f) t < 0}
    have heq_set : S = Set.range (fun r : Fin m ↦ e ⟨2 * r.1 + 1, by omega⟩) := by
      ext t
      constructor
      · intro ht
        have ht_in : t ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hCshift_fin.mem_toFinset.2 ⟨ht.1, ht.2.1⟩
        obtain ⟨j, rfl⟩ := ht_in
        have hnot : ¬ 0 < deriv (deriv f) (e j) := fun h ↦ by linarith [ht.2.2]
        have hodd : Odd j.1 := Nat.not_even_iff_odd.1 fun h ↦ hnot ((he_even j.1 j.2).2 h)
        obtain ⟨r, hr⟩ := hodd
        refine ⟨⟨r, by omega⟩, congrArg e (Fin.ext (by dsimp; omega))⟩
      · rintro ⟨r, rfl⟩
        have hnot_ev : ¬ Even (2 * r.1 + 1) := Nat.not_even_iff_odd.2 ⟨r.1, rfl⟩
        have hnot_pos : ¬ 0 < deriv (deriv f) (e ⟨2 * r.1 + 1, by omega⟩) := fun h ↦
          hnot_ev ((he_even (2 * r.1 + 1) (by omega)).1 h)
        have hne := hnondeg _ (he_mem ⟨2 * r.1 + 1, by omega⟩).2
        exact ⟨(he_mem _).1, (he_mem _).2, lt_of_le_of_ne (not_lt.1 hnot_pos) hne⟩
    have hinj : Function.Injective (fun r : Fin m ↦ e ⟨2 * r.1 + 1, by omega⟩) := fun a b hab ↦ by
      have hval := congrArg Fin.val (e.injective hab)
      dsimp at hval
      exact Fin.ext (by omega)
    change S.ncard = m
    rw [heq_set, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_fin]
  have hall_shift_ncard : Cshift.ncard = 2 * m := by
    have hcard : Cshift.ncard = k := by
      rw [← hCshift_fin.coe_toFinset, Set.ncard_coe_finset]
    rw [hcard, hm_eq, two_mul]
  obtain ⟨eqvAll⟩ := periodic_shift_equiv (P := fun t ↦ deriv f t = 0) hT
    (fun t ↦ by rw [hf'_per t]) t₀
  obtain ⟨eqvPos⟩ := periodic_shift_equiv
    (P := fun t ↦ deriv f t = 0 ∧ 0 < deriv (deriv f) t) hT
    (fun t ↦ by rw [hf'_per t, hf''_per t]) t₀
  obtain ⟨eqvNeg⟩ := periodic_shift_equiv
    (P := fun t ↦ deriv f t = 0 ∧ deriv (deriv f) t < 0) hT
    (fun t ↦ by rw [hf'_per t, hf''_per t]) t₀
  have hnc_all : (periodicCritSet f T).ncard = Cshift.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr eqvAll).symm
  have hnc_pos : (periodicCritPos f T).ncard =
      ({t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0 ∧ 0 < deriv (deriv f) t}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr eqvPos).symm
  have hnc_neg : (periodicCritNeg f T).ncard =
      ({t ∈ Set.Ico t₀ (t₀ + T) | deriv f t = 0 ∧ deriv (deriv f) t < 0}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr eqvNeg).symm
  refine ⟨hfin_orig, ?_, ?_, ?_⟩
  · rw [hnc_pos, hnc_neg, hpos_shift_ncard, hneg_shift_ncard]
  · rw [hnc_pos, hpos_shift_ncard]; exact hm_pos
  · rw [hnc_all, hall_shift_ncard, hnc_pos, hpos_shift_ncard]

theorem finite_periodicCritSet {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T)
    (hnondeg : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    (periodicCritSet f T).Finite :=
  (finite_periodicCritSet_and_counts hT hf hper hnondeg).1

theorem ncard_periodicCritPos_eq_ncard_periodicCritNeg {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T)
    (hnondeg : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    (periodicCritPos f T).ncard = (periodicCritNeg f T).ncard :=
  (finite_periodicCritSet_and_counts hT hf hper hnondeg).2.1

theorem one_le_ncard_periodicCritPos {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T)
    (hnondeg : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    1 ≤ (periodicCritPos f T).ncard :=
  (finite_periodicCritSet_and_counts hT hf hper hnondeg).2.2.1

theorem ncard_periodicCritSet_eq_two_mul {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T)
    (hnondeg : ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    (periodicCritSet f T).ncard = 2 * (periodicCritPos f T).ncard :=
  (finite_periodicCritSet_and_counts hT hf hper hnondeg).2.2.2

end PeriodicMorseAlternation

end Papers.arxiv_2209_04279

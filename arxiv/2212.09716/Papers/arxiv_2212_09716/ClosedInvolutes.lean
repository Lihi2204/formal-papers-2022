module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Ivan Izmestiev, Matteo
   Raffaelli, Gudrun Szewieczek, Serge Tabachnikov, "Differential geometry of space curves:
   Forgotten chapters", arXiv:2212.09716v1, https://arxiv.org/abs/2212.09716v1, DOI:
   https://doi.org/10.1007/s00283-023-10280-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09716.EvoluteInvariants
public import Papers.arxiv_2212_09716.InvoluteMonodromy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Closed Involutes via Total Torsion and Constant-Curvature Developments

Bridges `Papers.arxiv_2212_09716.InvoluteMonodromy` and
`Papers.arxiv_2212_09716.EvoluteInvariants` to formalize the final monodromy corollary and
closed-development example of Section 3 (`\label{evolutes}`, lines 405–415) of D. Fuchs,
I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov, *Differential geometry of space
curves: forgotten chapters* (`arXiv:2212.09716v1`, `evolutes8.tex`):

1. **Rolling-plane representation and total curvature of an arclength-reparametrized evolute**:
   if `e` is a unit-speed arclength reparametrization of `spaceEvolute ξ` via `φ` (`φ' = |σ_ξ|`),
   then `ξ` is realized as the rolling-plane trajectory `t ↦ rollingPlaneMap e (φ t) p₀` of a fixed
   point `p₀ ∈ ℝ²`, and the total curvature of `e` equals the total absolute torsion of `ξ`.
2. **Torsion of a rolling-plane involute and direct all-involutes-closed corollary**: for a
   cusp-free rolling-plane involute `ξ s = rollingPlaneMap e s p₀` of a $C^4$ unit-speed space curve
   `e`, the torsion satisfies $\tau_\xi(s) = \kappa_e(s) / (w_1(s) \tau_e(s))$, so
   $\tau_\xi(s) \|\xi'(s)\| = \pm \kappa_e(s)$ with constant sign; consequently, if a closed $C^4$
   unit-speed curve `e` has one closed cusp-free rolling-plane involute whose total torsion lies in
   $2\pi\mathbb{Z}$, then `rollingMonodromy e L = id` and every involute of `e` is closed.
3. **Constructed unit-speed evolute corollary**: starting only from a closed $C^6$ unit-speed space
   curve `ξ` with non-vanishing curvature, torsion, and evolute speed factor whose total torsion is
   an integer multiple of $2\pi$, we construct the global $C^3$ arclength reparametrization
   `e = spaceEvolute ξ ∘ ψ` (with `φ(t) = ∫_0^t |σ_ξ|` and `ψ = φ⁻¹`), realize `ξ` as a rolling
   involute of `e`, and prove that `rollingMonodromy e L_e = id` and all involutes of `e` are
   closed.
4. **Closed planar development of constant-curvature-$1$ curves**: any unit-speed space curve with
   constant curvature $1$ has circular planar development $e_H(s) = (\sin s, 1 - \cos s)$, which
   closes after length $2 m \pi$ ($m \in \mathbb{N}$).

## Main declarations

- `exists_rollingPlaneMap_eq_involute`: realization of a space curve `ξ` as a rolling-plane
  involute of an arclength-reparametrized `spaceEvolute ξ`.
- `totalCurvature_reparam_spaceEvolute`: total curvature of an arclength reparametrization of
  `spaceEvolute ξ` equals the total absolute torsion of `ξ`.
- `frenetTorsion_rollingPlaneMap`: pointwise Frenet torsion formula
  $\tau_\xi(s) = \kappa_e(s) / (w_1(s) \tau_e(s))$ for a regular rolling-plane involute.
- `all_involutes_closed_of_closed_involute_totalTorsion`: direct rolling-plane corollary showing
  all involutes of a closed $C^4$ unit-speed curve `e` are closed when one regular rolling-plane
  involute is closed with total torsion in $2\pi\mathbb{Z}$.
- `exists_unitSpeed_evolute_all_involutes_closed`: existence of a closed $C^3$ unit-speed evolute
  `e` realizing a closed $C^6$ unit-speed curve `ξ` with total torsion in $2\pi\mathbb{Z}$ such
  that `rollingMonodromy e L_e = id` and every involute of `e` is closed.
- `planarDevelopment_const_curvature_one`, `planarDevelopment_closed_const_curvature_one`: closed
  circular development for curves of constant curvature $1$ and length $2 m \pi$.

## Source correspondence

- `evolutes8.tex` (`arXiv:2212.09716v1`), Section 3
  (`\label{evolutes}`, Corollary, lines 407–413): `exists_rollingPlaneMap_eq_involute`,
  `totalCurvature_reparam_spaceEvolute`, `frenetTorsion_rollingPlaneMap`,
  `all_involutes_closed_of_closed_involute_totalTorsion`,
  `exists_unitSpeed_evolute_all_involutes_closed`.
- `evolutes8.tex` (`arXiv:2212.09716v1`), Section 3
  (`\label{evolutes}`, line 414): `planarDevelopment_const_curvature_one`,
  `planarDevelopment_closed_const_curvature_one`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry Filter InnerProductGeometry MeasureTheory Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2212_09716

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma continuous_pos_or_neg_of_ne_zero {f : ℝ → ℝ}
    (hf : Continuous f) (hne : ∀ t, f t ≠ 0) :
    (∀ t, 0 < f t) ∨ (∀ t, f t < 0) := by
  rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
  · right; intro t
    by_contra hge
    have h0 := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hf.continuousOn
    have hmem : (0 : ℝ) ∈ uIcc (f 0) (f t) :=
      ⟨le_trans (min_le_left _ _) hneg.le, le_trans (not_lt.mp hge) (le_max_right _ _)⟩
    obtain ⟨c, _, hc⟩ := h0 hmem
    exact hne c hc
  · left; intro t
    by_contra hle
    have h0 := intermediate_value_uIcc (a := t) (b := (0 : ℝ)) hf.continuousOn
    have hmem : (0 : ℝ) ∈ uIcc (f t) (f 0) :=
      ⟨le_trans (min_le_left _ _) (not_lt.mp hle), le_trans hpos.le (le_max_right _ _)⟩
    obtain ⟨c, _, hc⟩ := h0 hmem
    exact hne c hc

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f s, g s] : ℝ²)) (toLp 2 ![f', g']) t := by
  have heq : (fun s ↦ (toLp 2 ![f s, g s] : ℝ²)) =
      fun s ↦ f s • EuclideanSpace.single (0 : Fin 2) 1 +
        g s • EuclideanSpace.single (1 : Fin 2) 1 := by
    funext s; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  refine ((hf.smul_const (EuclideanSpace.single (0 : Fin 2) 1)).add
    (hg.smul_const (EuclideanSpace.single (1 : Fin 2) 1))).congr_deriv ?_
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma deriv2_comp_reparam {e : ℝ → ℝ³} {φ : ℝ → ℝ} {t : ℝ}
    (he : ContDiffAt ℝ 2 e (φ t)) (hφ : ContDiffAt ℝ 2 φ t) :
    deriv (e ∘ φ) t = deriv φ t • deriv e (φ t) ∧
      deriv (deriv (e ∘ φ)) t =
        deriv (deriv φ) t • deriv e (φ t) + (deriv φ t ^ 2) • deriv (deriv e) (φ t) := by
  have hdφ : HasDerivAt φ (deriv φ t) t := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hcomp1 : deriv (e ∘ φ) =ᶠ[𝓝 t] fun s ↦ deriv φ s • deriv e (φ s) := by
    filter_upwards [hφ.eventually (by simp),
      hdφ.continuousAt.eventually (he.eventually (by simp))] with s hsφ hse
    exact ((hse.differentiableAt (by norm_num)).hasDerivAt.scomp s
      (hsφ.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hdφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hde2 : HasDerivAt (deriv e) (deriv (deriv e) (φ t)) (φ t) :=
    ((he.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  refine ⟨hcomp1.self_of_nhds, ?_⟩
  have h := (hdφ2.smul (hde2.scomp t hdφ)).congr_of_eventuallyEq hcomp1
  refine h.deriv.trans ?_
  simp only [smul_smul, sq]; abel

private lemma frenetCurvature_comp_reparam {e : ℝ → ℝ³} {φ : ℝ → ℝ} {t : ℝ}
    (he : ContDiffAt ℝ 2 e (φ t)) (hunit : ∀ᶠ u in 𝓝 (φ t), ‖deriv e u‖ = 1)
    (hφ : ContDiffAt ℝ 2 φ t) (hφ'_pos : 0 < deriv φ t) :
    frenetCurvature (e ∘ φ) t = frenetCurvature e (φ t) := by
  obtain ⟨hd1, hd2⟩ := deriv2_comp_reparam he hφ
  rw [frenetCurvature_eq_norm_cross3_div, frenetCurvature_of_unitSpeed he hunit, hd1, hd2,
    cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
    zero_add, cross3_smul_left, cross3_smul_right, smul_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hunit.self_of_nhds, mul_one,
    norm_cross3_of_inner_eq_zero (by
      rw [real_inner_comm]; exact inner_deriv_deriv_of_unitSpeed he hunit),
    hunit.self_of_nhds, one_mul, abs_of_pos hφ'_pos,
    abs_of_pos (mul_pos hφ'_pos (sq_pos_of_pos hφ'_pos))]
  have hφ_ne : deriv φ t ≠ 0 := hφ'_pos.ne'
  field_simp [hφ_ne]

private lemma curveBinormal_comp_reparam {e : ℝ → ℝ³} {φ : ℝ → ℝ} {t : ℝ}
    (he : ContDiffAt ℝ 2 e (φ t)) (hunit : ∀ᶠ u in 𝓝 (φ t), ‖deriv e u‖ = 1)
    (hφ : ContDiffAt ℝ 2 φ t) (hφ'_pos : 0 < deriv φ t) :
    curveBinormal (e ∘ φ) t = curveBinormal e (φ t) := by
  obtain ⟨hd1, hd2⟩ := deriv2_comp_reparam he hφ
  have hT : curveTangent (e ∘ φ) t = curveTangent e (φ t) := by
    rw [curveTangent_def, curveTangent_of_unitSpeed hunit.self_of_nhds, hd1, norm_smul,
      Real.norm_eq_abs, abs_of_pos hφ'_pos, hunit.self_of_nhds, mul_one, smul_smul,
      inv_mul_cancel₀ hφ'_pos.ne', one_smul]
  have horth : ⟪deriv (deriv e) (φ t), deriv e (φ t)⟫ = 0 :=
    inner_deriv_deriv_of_unitSpeed he hunit
  have hacc_eq : curveNormalAccel (e ∘ φ) t =
      (deriv φ t ^ 2) • curveNormalAccel e (φ t) := by
    rw [curveNormalAccel_def, curveNormalAccel_of_unitSpeed he hunit, hd1, hd2, norm_smul,
      Real.norm_eq_abs, abs_of_pos hφ'_pos, hunit.self_of_nhds, mul_one, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hunit.self_of_nhds, one_pow, horth, mul_zero, mul_zero,
      add_zero, mul_one, smul_smul, smul_smul]
    have hφ_ne : deriv φ t ≠ 0 := hφ'_pos.ne'
    have hcancel : (deriv φ t ^ 2)⁻¹ * (deriv (deriv φ) t * deriv φ t) * deriv φ t =
        deriv (deriv φ) t := by field_simp [hφ_ne]
    rw [hcancel]; abel
  have hN : principalNormal (e ∘ φ) t = principalNormal e (φ t) := by
    rw [principalNormal_def, principalNormal_def, hacc_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sq_pos_of_pos hφ'_pos), mul_inv, smul_smul]
    congr 1
    have hsq_ne : deriv φ t ^ 2 ≠ 0 := (sq_pos_of_pos hφ'_pos).ne'
    field_simp [hsq_ne]
  rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, hT, hN]

private lemma rolling_plane_deriv_cancel {e : ℝ → ℝ³} {φ : ℝ → ℝ}
    {u v : ℝ → ℝ} {t σa : ℝ}
    (he : ContDiff ℝ 2 e) (hunit_e : ∀ s, ‖deriv e s‖ = 1)
    (hφ : HasDerivAt φ σa t)
    (hu : HasDerivAt u (-σa + σa * frenetCurvature e (φ t) * v t) t)
    (hv : HasDerivAt v (-(σa * frenetCurvature e (φ t)) * u t) t) :
    HasDerivAt (fun s ↦ planarRot (cumulativeCurvature e (φ s)) (toLp 2 ![u s, v s]) +
        planarDevelopment e (φ s)) 0 t := by
  have hw := hasDerivAt_vec2 hu hv
  have hθ : HasDerivAt (fun s ↦ cumulativeCurvature e (φ s))
      (frenetCurvature e (φ t) * σa) t :=
    (hasDerivAt_cumulativeCurvature he hunit_e (φ t)).comp t hφ
  have hrot_clm := (hasDerivAt_planarRot_clm (cumulativeCurvature e (φ t))).scomp t hθ
  have hdev : HasDerivAt (fun s ↦ planarDevelopment e (φ s))
      (σa • planarRot (cumulativeCurvature e (φ t))
        (EuclideanSpace.single (0 : Fin 2) 1)) t :=
    (hasDerivAt_planarDevelopment he hunit_e (φ t)).scomp t hφ
  have happ := (hrot_clm.clm_apply hw).add hdev
  refine (happ.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [Function.comp_apply])).congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    rot90CLM_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← planarRot_rot90, ← map_smul, ← map_smul, ← map_add, ← map_add]
  have hzero : (frenetCurvature e (φ t) * σa) • rot90 (toLp 2 ![u t, v t] : ℝ²) +
      toLp 2 ![-σa + σa * frenetCurvature e (φ t) * v t,
        -(σa * frenetCurvature e (φ t)) * u t] +
      σa • EuclideanSpace.single (0 : Fin 2) 1 = 0 := by
    ext i; fin_cases i
    · simp [rot90_apply_zero, EuclideanSpace.single]; ring
    · simp [rot90_apply_one, EuclideanSpace.single]; ring
  rw [hzero, map_zero]

private lemma hasDerivAt_rollingCoords {e : ℝ → ℝ³} (t : ℝ) (p : ℝ²)
    (he : ContDiff ℝ 2 e) (hunit : ∀ s, ‖deriv e s‖ = 1) :
    HasDerivAt (fun s ↦ planarRot (-cumulativeCurvature e s) (p - planarDevelopment e s))
      (-frenetCurvature e t •
          rot90 (planarRot (-cumulativeCurvature e t) (p - planarDevelopment e t)) -
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
  have hrot_clm := (hasDerivAt_planarRot_symm_clm (cumulativeCurvature e t)).scomp t
    (hasDerivAt_cumulativeCurvature he hunit t)
  have happ := hrot_clm.clm_apply ((hasDerivAt_planarDevelopment he hunit t).const_sub p)
  refine (happ.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [Function.comp_apply, planarRot_symm])).congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    map_neg, rot90CLM_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    smul_neg, ← neg_smul, sub_eq_add_neg]
  rw [planarRot_symm]

private lemma hasDerivAt_rollingCoordOne {e : ℝ → ℝ³} (s : ℝ) (p : ℝ²)
    (he : ContDiff ℝ 2 e) (hunit : ∀ u, ‖deriv e u‖ = 1) :
    HasDerivAt (fun u ↦ (planarRot (-cumulativeCurvature e u) (p - planarDevelopment e u)) 1)
      (-(frenetCurvature e s *
        (planarRot (-cumulativeCurvature e s) (p - planarDevelopment e s)) 0)) s := by
  let pr1 : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (pr1.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_rollingCoords s p he hunit)).congr_deriv
    (by simp [pr1, PiLp.proj_apply, rot90_apply_one, EuclideanSpace.single])

/-- **Rolling-plane realization of an involute**: if `e` is a $C^3$ unit-speed space curve with
strictly positive curvature reparametrizing `spaceEvolute ξ` via a $C^2$ map `φ`
(`e ∘ φ = spaceEvolute ξ`, `φ' = |σ_ξ|`), where `ξ` is $C^5$ unit-speed with positive curvature,
non-vanishing torsion, and non-vanishing evolute speed factor, then there exists a fixed point
`p₀ ∈ ℝ²` such that `rollingPlaneMap e (φ t) p₀ = ξ t` for all `t`. -/
theorem exists_rollingPlaneMap_eq_involute {e ξ : ℝ → ℝ³} {φ : ℝ → ℝ}
    (he : ContDiff ℝ 3 e) (hunit_e : ∀ s, ‖deriv e s‖ = 1)
    (hκ_e : ∀ s, 0 < frenetCurvature e s)
    (hξ : ContDiff ℝ 5 ξ) (hunit_ξ : ∀ t, ‖deriv ξ t‖ = 1)
    (hκ_ξ : ∀ t, 0 < frenetCurvature ξ t) (hτ_ξ : ∀ t, frenetTorsion ξ t ≠ 0)
    (hσ_ξ : ∀ t, evoluteSpeedFactor ξ t ≠ 0)
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_deriv : ∀ t, HasDerivAt φ |evoluteSpeedFactor ξ t| t)
    (hreparam : ∀ t, e (φ t) = spaceEvolute ξ t) :
    ∃ p₀ : ℝ², ∀ t : ℝ, rollingPlaneMap e (φ t) p₀ = ξ t := by
  have hcomp_eq : e ∘ φ = spaceEvolute ξ := funext hreparam
  have hBe_eq : ∀ t, curveBinormal e (φ t) =
      (frenetTorsion ξ t / |frenetTorsion ξ t|) • curveTangent ξ t := by
    intro t
    have hφ'_pos : 0 < deriv φ t := by rw [(hφ_deriv t).deriv]; exact abs_pos.mpr (hσ_ξ t)
    have hBe := curveBinormal_comp_reparam (he.contDiffAt.of_le (by norm_num))
      (Eventually.of_forall hunit_e) hφ_cd.contDiffAt hφ'_pos
    rw [hcomp_eq, curveBinormal_spaceEvolute hξ.contDiffAt (Eventually.of_forall hunit_ξ)
      (hκ_ξ t) (hτ_ξ t) (hσ_ξ t)] at hBe
    exact hBe.symm
  have hmem : ∀ t, ξ t ∈ osculatingPlane e (φ t) := by
    intro t
    rw [mem_osculatingPlane_iff, hBe_eq t, hreparam t, real_inner_smul_right,
      ← neg_sub (spaceEvolute ξ t), inner_neg_left,
      mem_normalPlane_iff.mp (spaceEvolute_mem_normalPlane ξ t), neg_zero, mul_zero]
  let u : ℝ → ℝ := fun t ↦ ⟪ξ t - e (φ t), curveTangent e (φ t)⟫
  let v : ℝ → ℝ := fun t ↦ ⟪ξ t - e (φ t), principalNormal e (φ t)⟫
  let p : ℝ → ℝ² := fun t ↦
    planarRot (cumulativeCurvature e (φ t)) (toLp 2 ![u t, v t]) + planarDevelopment e (φ t)
  have hosc_w : ∀ t, osculatingFrameMap e (φ t) (toLp 2 ![u t, v t]) = ξ t := by
    intro t
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ_e (φ t))
    have hf := isRightHandedFrame3_frenetFrame hreg hacc
    have hexp := hf.eq_inner_smul_add (ξ t - e (φ t))
    have hB0 : ⟪curveBinormal e (φ t), ξ t - e (φ t)⟫ = 0 := by
      rw [real_inner_comm]; exact mem_osculatingPlane_iff.mp (hmem t)
    rw [hB0, zero_smul, add_zero] at hexp
    rw [osculatingFrameMap_def]
    have hw0 : (toLp 2 ![u t, v t] : ℝ²) 0 = ⟪curveTangent e (φ t), ξ t - e (φ t)⟫ := by
      dsimp [u]; rw [real_inner_comm]
    have hw1 : (toLp 2 ![u t, v t] : ℝ²) 1 = ⟪principalNormal e (φ t), ξ t - e (φ t)⟫ := by
      dsimp [v]; rw [real_inner_comm]
    rw [hw0, hw1, add_assoc, ← hexp, add_sub_cancel]
  have hp_deriv : ∀ t, HasDerivAt p 0 t := by
    intro t
    have hφt := hφ_deriv t
    have hξt : HasDerivAt ξ (deriv ξ t) t :=
      (hξ.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
    have het : HasDerivAt (fun s ↦ e (φ s))
        (|evoluteSpeedFactor ξ t| • curveTangent e (φ t)) t := by
      have h1 := (he.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.scomp t hφt
      rwa [curveTangent_of_unitSpeed (hunit_e (φ t))]
    have hT_comp : HasDerivAt (fun s ↦ curveTangent e (φ s))
        ((|evoluteSpeedFactor ξ t| * frenetCurvature e (φ t)) • principalNormal e (φ t)) t :=
      hasDerivAt_curveTangent_comp_unitSpeed (he.contDiffAt.of_le (by norm_num))
        (hunit_e (φ t)) hφt
    have hN_comp : HasDerivAt (fun s ↦ principalNormal e (φ s))
        (|evoluteSpeedFactor ξ t| • (-frenetCurvature e (φ t) • curveTangent e (φ t) +
          frenetTorsion e (φ t) • curveBinormal e (φ t))) t :=
      (hasDerivAt_principalNormal_of_unitSpeed he.contDiffAt (hunit_e (φ t))
        (hκ_e (φ t))).scomp t hφt
    obtain ⟨hreg_e, hacc_e⟩ := frenetCurvature_pos_iff.mp (hκ_e (φ t))
    have hfe := isRightHandedFrame3_frenetFrame hreg_e hacc_e
    have hξ'_eq : deriv ξ t =
        (frenetTorsion ξ t / |frenetTorsion ξ t|) • curveBinormal e (φ t) := by
      rw [hBe_eq t, smul_smul, ← curveTangent_of_unitSpeed (hunit_ξ t)]
      have hτa : |frenetTorsion ξ t| ≠ 0 := abs_ne_zero.mpr (hτ_ξ t)
      have hsq : frenetTorsion ξ t / |frenetTorsion ξ t| *
          (frenetTorsion ξ t / |frenetTorsion ξ t|) = 1 := by
        field_simp [hτa]; exact (sq_abs _).symm
      rw [hsq, one_smul]
    have hB0 : ⟪ξ t - e (φ t), curveBinormal e (φ t)⟫ = 0 :=
      mem_osculatingPlane_iff.mp (hmem t)
    have hu : HasDerivAt u (-|evoluteSpeedFactor ξ t| +
        |evoluteSpeedFactor ξ t| * frenetCurvature e (φ t) * v t) t := by
      refine ((hξt.sub het).inner ℝ hT_comp).congr_deriv ?_
      rw [hξ'_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, hfe.inner_b_t, hfe.inner_t_t]; dsimp [v]; ring
    have hv : HasDerivAt v (-(|evoluteSpeedFactor ξ t| * frenetCurvature e (φ t)) * u t) t := by
      refine ((hξt.sub het).inner ℝ hN_comp).congr_deriv ?_
      rw [hξ'_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hfe.inner_b_n,
        hfe.inner_t_n, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      change |evoluteSpeedFactor ξ t| *
        (-frenetCurvature e (φ t) * u t +
          frenetTorsion e (φ t) * ⟪ξ t - e (φ t), curveBinormal e (φ t)⟫) + _ = _
      rw [hB0]; ring
    exact rolling_plane_deriv_cancel (he.of_le (by norm_num)) hunit_e hφt hu hv
  have hp_const : ∀ t, p t = p 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hp_deriv s).differentiableAt)
      (fun s ↦ (hp_deriv s).deriv) t 0
  refine ⟨p 0, fun t ↦ ?_⟩
  rw [rollingPlaneMap_def, ← hp_const t]
  dsimp only [p]
  rw [add_sub_cancel_right, ← planarRot_symm, LinearIsometryEquiv.symm_apply_apply, hosc_w t]

/-- **Total curvature of an arclength-reparametrized evolute**: if a $C^2$ unit-speed space curve
`e` reparametrizes `spaceEvolute ξ` via a $C^2$ map `φ` (`e ∘ φ = spaceEvolute ξ`, `φ' = |σ_ξ|`),
where `ξ` is $C^5$ unit-speed with positive curvature, non-vanishing torsion, and non-vanishing
evolute speed factor, then for `a ≤ b` the total curvature of `e` on `[φ a, φ b]` equals the total
absolute torsion `∫ t in a..b, |τ_ξ(t)|`. -/
theorem totalCurvature_reparam_spaceEvolute {e ξ : ℝ → ℝ³} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (he : ContDiff ℝ 2 e) (hunit_e : ∀ s, ‖deriv e s‖ = 1)
    (hξ : ContDiff ℝ 5 ξ) (hunit_ξ : ∀ t, ‖deriv ξ t‖ = 1)
    (hκ_ξ : ∀ t, 0 < frenetCurvature ξ t) (hτ_ξ : ∀ t, frenetTorsion ξ t ≠ 0)
    (hσ_ξ : ∀ t, evoluteSpeedFactor ξ t ≠ 0)
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_deriv : ∀ t, HasDerivAt φ |evoluteSpeedFactor ξ t| t)
    (hreparam : ∀ t, e (φ t) = spaceEvolute ξ t) :
    ∫ s in φ a..φ b, frenetCurvature e s = ∫ t in a..b, |frenetTorsion ξ t| := by
  have hcomp_eq : e ∘ φ = spaceEvolute ξ := funext hreparam
  have hcont_k : Continuous (frenetCurvature e) :=
    continuous_frenetCurvature_of_unitSpeed he hunit_e
  have hcont_φ' : Continuous (fun t ↦ |evoluteSpeedFactor ξ t|) := by
    have hcont_σ : Continuous (evoluteSpeedFactor ξ) := continuous_iff_continuousAt.mpr fun t ↦
      (contDiffAt_evoluteSpeedFactor (n := 1) hξ.contDiffAt (hκ_ξ t) (hτ_ξ t)).continuousAt
    exact hcont_σ.abs
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := φ) (f' := fun t ↦ |evoluteSpeedFactor ξ t|) (g := frenetCurvature e) (a := a) (b := b)
    (fun t _ ↦ hφ_deriv t) hcont_φ'.continuousOn hcont_k
  rw [← hsub, ← totalCurvature_spaceEvolute hab (fun t _ ↦ hξ.contDiffAt)
    (fun t _ ↦ Eventually.of_forall hunit_ξ) (fun t _ ↦ hκ_ξ t) (fun t _ ↦ hτ_ξ t)
    (fun t _ ↦ hσ_ξ t)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hφ'_pos : 0 < deriv φ t := by rw [(hφ_deriv t).deriv]; exact abs_pos.mpr (hσ_ξ t)
  have hk_eq := frenetCurvature_comp_reparam he.contDiffAt (Eventually.of_forall hunit_e)
    hφ_cd.contDiffAt hφ'_pos
  rw [hcomp_eq] at hk_eq
  dsimp only [Function.comp_apply]
  rw [← hk_eq, norm_deriv_spaceEvolute (hξ.contDiffAt.of_le (by norm_num)) (hunit_ξ t)
    (hκ_ξ t) (hτ_ξ t)]

/-- **Torsion of a rolling-plane involute**: for a $C^4$ unit-speed space curve `e` with
$\kappa_e(s) > 0$ and $\tau_e(s) \neq 0$, if the rolling-plane involute
$\xi(u) = R_u(p_0)$ is regular at $s$ ($\xi'(s) \neq 0$), then its torsion satisfies
$\tau_\xi(s) = \kappa_e(s) / (w_1(s) \tau_e(s))$, where $w_1(s)$ is the normal coordinate of $p_0$
in the rolling Frenet frame at $s$. -/
theorem frenetTorsion_rollingPlaneMap {e : ℝ → ℝ³} {s : ℝ} (p₀ : ℝ²)
    (he : ContDiff ℝ 4 e) (hunit : ∀ u, ‖deriv e u‖ = 1)
    (hκ : 0 < frenetCurvature e s) (hτ : frenetTorsion e s ≠ 0)
    (hreg : deriv (fun u ↦ rollingPlaneMap e u p₀) s ≠ 0) :
    frenetTorsion (fun u ↦ rollingPlaneMap e u p₀) s =
      frenetCurvature e s /
        ((planarRot (-cumulativeCurvature e s) (p₀ - planarDevelopment e s)) 1 *
          frenetTorsion e s) := by
  let ξ : ℝ → ℝ³ := fun u ↦ rollingPlaneMap e u p₀
  let w₁ : ℝ → ℝ := fun u ↦ (planarRot (-cumulativeCurvature e u) (p₀ - planarDevelopment e u)) 1
  let lam : ℝ → ℝ := fun u ↦ w₁ u * frenetTorsion e u
  have he3 : ContDiff ℝ 3 e := he.of_le (by norm_num)
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  obtain ⟨hreg_e, hacc_e⟩ := frenetCurvature_pos_iff.mp hκ
  have hfe := isRightHandedFrame3_frenetFrame hreg_e hacc_e
  have hκ_cont : Continuous (frenetCurvature e) :=
    continuous_frenetCurvature_of_unitSpeed he2 hunit
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion e) s :=
    contDiffAt_frenetTorsion (n := 1) he.contDiffAt hreg_e hacc_e
  have hw1_diff : ∀ u, DifferentiableAt ℝ w₁ u := fun u ↦
    (hasDerivAt_rollingCoordOne u p₀ he2 hunit).differentiableAt
  have hw1_cont : Continuous w₁ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hw1_diff u).continuousAt
  have hlam_diff_ev : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ lam u :=
    (hτ_c1.eventually (by simp)).mono fun u hu ↦ (hw1_diff u).mul (hu.differentiableAt one_ne_zero)
  have hlam_cont : ContinuousAt lam s := hw1_cont.continuousAt.mul hτ_c1.continuousAt
  have hξ'_eq_ev : ∀ᶠ u in 𝓝 s, deriv ξ u = lam u • curveBinormal e u :=
    (hκ_cont.continuousAt.eventually (lt_mem_nhds hκ)).mono fun u hu ↦
      deriv_rollingPlaneMap p₀ he3 hunit hu
  have hlam_ne : lam s ≠ 0 := by
    intro h0; apply hreg
    rw [show deriv ξ s = lam s • curveBinormal e s from hξ'_eq_ev.self_of_nhds, h0, zero_smul]
  have hξ''_eq_ev : ∀ᶠ u in 𝓝 s,
      deriv (deriv ξ) u =
        deriv lam u • curveBinormal e u - (lam u * frenetTorsion e u) • principalNormal e u := by
    filter_upwards [hξ'_eq_ev.eventually_nhds, hlam_diff_ev,
      hκ_cont.continuousAt.eventually (lt_mem_nhds hκ)] with u hu_ev hu_lam hu_κ
    have hB_has := hasDerivAt_curveBinormal_of_unitSpeed he3.contDiffAt (hunit u) hu_κ
    refine (((hu_lam.hasDerivAt.smul hB_has).congr_of_eventuallyEq hu_ev).congr_deriv ?_).deriv
    simp only [smul_neg, neg_smul, smul_smul]; abel
  have hframe_ev : ∀ᶠ u in 𝓝 s,
      ‖deriv ξ u‖ = |lam u| ∧
        principalNormal ξ u =
          -((lam u * frenetTorsion e u) / |lam u * frenetTorsion e u|) • principalNormal e u ∧
        curveBinormal ξ u = (frenetTorsion e u / |frenetTorsion e u|) • curveTangent e u := by
    filter_upwards [hκ_cont.continuousAt.eventually (lt_mem_nhds hκ),
      hτ_c1.continuousAt.eventually (isOpen_ne.mem_nhds hτ),
      hlam_cont.eventually (isOpen_ne.mem_nhds hlam_ne),
      hξ'_eq_ev, hξ''_eq_ev] with u hu_κ hu_τ hu_lam hu_d1 hu_d2
    obtain ⟨hreg_u, hacc_u⟩ := frenetCurvature_pos_iff.mp hu_κ
    have hfu := isRightHandedFrame3_frenetFrame hreg_u hacc_u
    have hnorm1 : ‖deriv ξ u‖ = |lam u| := by
      rw [hu_d1, norm_smul, hfu.norm_b, mul_one, Real.norm_eq_abs]
    have hT : curveTangent ξ u = (lam u / |lam u|) • curveBinormal e u := by
      rw [curveTangent_def, hnorm1, hu_d1, smul_smul, inv_mul_eq_div]
    have hna : curveNormalAccel ξ u = -(lam u * frenetTorsion e u) • principalNormal e u := by
      rw [curveNormalAccel_def, hnorm1, hu_d2, hu_d1, sq_abs]
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, hfu.inner_b_b,
        hfu.inner_n_b, mul_one, mul_zero, sub_zero, smul_smul]
      have hcancel : (lam u ^ 2)⁻¹ * (lam u * deriv lam u * lam u) = deriv lam u := by
        field_simp [hu_lam]
      rw [hcancel, sub_sub_cancel_left, neg_smul]
    have hN : principalNormal ξ u =
        -((lam u * frenetTorsion e u) / |lam u * frenetTorsion e u|) • principalNormal e u := by
      rw [principalNormal_def, hna, norm_smul, hfu.norm_n, mul_one, Real.norm_eq_abs, abs_neg,
        smul_smul, mul_neg, inv_mul_eq_div]
    have hB : curveBinormal ξ u = (frenetTorsion e u / |frenetTorsion e u|) • curveTangent e u := by
      rw [curveBinormal_eq_cross3, hT, hN, cross3_smul_left, cross3_smul_right, hfu.cross3_b_n,
        smul_neg, abs_mul (lam u) (frenetTorsion e u)]
      have hvec : -(-(lam u * frenetTorsion e u / (|lam u| * |frenetTorsion e u|)) •
            curveTangent e u) =
          (lam u * frenetTorsion e u / (|lam u| * |frenetTorsion e u|)) • curveTangent e u := by
        rw [neg_smul, neg_neg]
      rw [hvec, smul_smul]
      congr 1
      have hla : |lam u| ≠ 0 := abs_ne_zero.mpr hu_lam
      have hτa : |frenetTorsion e u| ≠ 0 := abs_ne_zero.mpr hu_τ
      have hsq : |lam u| ^ 2 = lam u ^ 2 := sq_abs _
      field_simp [hla, hτa]
      rw [hsq]
    exact ⟨hnorm1, hN, hB⟩
  have hsign_ev : ∀ᶠ u in 𝓝 s,
      frenetTorsion e u / |frenetTorsion e u| = frenetTorsion e s / |frenetTorsion e s| := by
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · exact (hτ_c1.continuousAt.eventually (gt_mem_nhds hneg)).mono fun u hu ↦ by
        rw [abs_of_neg hu, abs_of_neg hneg, div_neg_self hu.ne, div_neg_self hneg.ne]
    · exact (hτ_c1.continuousAt.eventually (lt_mem_nhds hpos)).mono fun u hu ↦ by
        rw [abs_of_pos hu, abs_of_pos hpos, div_self hu.ne', div_self hpos.ne']
  have hB_const_ev : curveBinormal ξ =ᶠ[𝓝 s]
      fun u ↦ (frenetTorsion e s / |frenetTorsion e s|) • curveTangent e u := by
    filter_upwards [hframe_ev, hsign_ev] with u hu hus
    rw [hu.2.2, hus]
  have hdB : deriv (curveBinormal ξ) s =
      ((frenetTorsion e s / |frenetTorsion e s|) * frenetCurvature e s) • principalNormal e s := by
    have hT_has := hasDerivAt_curveTangent_of_unitSpeed he2.contDiffAt (hunit s)
    refine (((hT_has.const_smul (frenetTorsion e s / |frenetTorsion e s|)).congr_of_eventuallyEq
      hB_const_ev).congr_deriv ?_).deriv
    rw [smul_smul]
  obtain ⟨hnorm1_s, hN_s, _⟩ := hframe_ev.self_of_nhds
  change frenetTorsion ξ s = frenetCurvature e s / lam s
  rw [frenetTorsion_def, hnorm1_s, hdB, hN_s, real_inner_smul_left, real_inner_smul_right,
    hfe.inner_n_n, mul_one, abs_mul (lam s) (frenetTorsion e s)]
  have hla : |lam s| ≠ 0 := abs_ne_zero.mpr hlam_ne
  have hτa : |frenetTorsion e s| ≠ 0 := abs_ne_zero.mpr hτ
  have hsq_l : |lam s| ^ 2 = lam s ^ 2 := sq_abs _
  have hsq_τ : |frenetTorsion e s| ^ 2 = frenetTorsion e s ^ 2 := sq_abs _
  field_simp [hla, hτa, hlam_ne, hτ]
  rw [hsq_l, hsq_τ]; ring

/-- **All involutes closed from one closed involute with quantized total torsion**: if a closed
($L$-periodic) $C^4$ unit-speed space curve `e` with strictly positive curvature and non-vanishing
torsion has a point `p₀ ∈ ℝ²` whose rolling-plane involute `ξ s = rollingPlaneMap e s p₀` is
$L$-periodic, cusp-free (`∀ s, deriv ξ s ≠ 0`), and has total torsion
$\int_0^L \tau_\xi(s) \|\xi'(s)\|\,ds \in 2\pi\mathbb{Z}$, then `rollingMonodromy e L = id` and
every rolling-plane involute of `e` is $L$-periodic. -/
theorem all_involutes_closed_of_closed_involute_totalTorsion
    {e : ℝ → ℝ³} {L : ℝ} {p₀ : ℝ²}
    (he : ContDiff ℝ 4 e) (hunit : ∀ s, ‖deriv e s‖ = 1)
    (hper : ∀ s, e (s + L) = e s) (hκ : ∀ s, 0 < frenetCurvature e s)
    (hτ : ∀ s, frenetTorsion e s ≠ 0)
    (hper_ξ : ∀ s, rollingPlaneMap e (s + L) p₀ = rollingPlaneMap e s p₀)
    (hreg_ξ : ∀ s, deriv (fun u ↦ rollingPlaneMap e u p₀) s ≠ 0)
    (htors : ∃ m : ℤ,
      ∫ s in (0 : ℝ)..L,
        frenetTorsion (fun u ↦ rollingPlaneMap e u p₀) s *
          ‖deriv (fun u ↦ rollingPlaneMap e u p₀) s‖ =
        m * (2 * Real.pi)) :
    (∀ q : ℝ², rollingMonodromy e L q = q) ∧
      (∀ q : ℝ², ∀ s : ℝ, rollingPlaneMap e (s + L) q = rollingPlaneMap e s q) := by
  have he3 : ContDiff ℝ 3 e := he.of_le (by norm_num)
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have hfix : rollingMonodromy e L p₀ = p₀ := by
    refine (rollingPlaneMap_period_eq_iff_fixedPoint he2 hunit hper (hκ 0) p₀).mp ?_
    simpa using hper_ξ 0
  let lam : ℝ → ℝ := fun s ↦
    (planarRot (-cumulativeCurvature e s) (p₀ - planarDevelopment e s)) 1 * frenetTorsion e s
  have hlam_cont : Continuous lam := by
    have hw1_cont : Continuous
        (fun s ↦ (planarRot (-cumulativeCurvature e s) (p₀ - planarDevelopment e s)) 1) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_rollingCoordOne s p₀ he2 hunit).continuousAt
    have hτ_cont : Continuous (frenetTorsion e) := continuous_iff_continuousAt.mpr fun s ↦ by
      obtain ⟨hreg_s, hacc_s⟩ := frenetCurvature_pos_iff.mp (hκ s)
      exact (contDiffAt_frenetTorsion (n := 1) he.contDiffAt hreg_s hacc_s).continuousAt
    exact hw1_cont.mul hτ_cont
  have hlam_ne : ∀ s, lam s ≠ 0 := fun s h0 ↦ by
    apply hreg_ξ s
    rw [deriv_rollingPlaneMap p₀ he3 hunit (hκ s)]
    change lam s • curveBinormal e s = 0
    rw [h0, zero_smul]
  have hint_pt : ∀ s,
      frenetTorsion (fun u ↦ rollingPlaneMap e u p₀) s *
        ‖deriv (fun u ↦ rollingPlaneMap e u p₀) s‖ =
      (lam s / |lam s|) * frenetCurvature e s := fun s ↦ by
    obtain ⟨hreg_s, hacc_s⟩ := frenetCurvature_pos_iff.mp (hκ s)
    rw [frenetTorsion_rollingPlaneMap p₀ he hunit (hκ s) (hτ s) (hreg_ξ s),
      deriv_rollingPlaneMap p₀ he3 hunit (hκ s), norm_smul,
      norm_curveBinormal hreg_s hacc_s, mul_one, Real.norm_eq_abs]
    change frenetCurvature e s / lam s * |lam s| = lam s / |lam s| * frenetCurvature e s
    have hla : |lam s| ≠ 0 := abs_ne_zero.mpr (hlam_ne s)
    have hsq : |lam s| ^ 2 = lam s ^ 2 := sq_abs _
    field_simp [hlam_ne s, hla]
    rw [hsq]
  obtain ⟨m, hm⟩ := htors
  have hangle : (cumulativeCurvature e L : Real.Angle) = 0 := by
    rw [cumulativeCurvature_def]
    rcases continuous_pos_or_neg_of_ne_zero hlam_cont hlam_ne with hpos | hneg
    · have heq : (∫ s in (0 : ℝ)..L,
          frenetTorsion (fun u ↦ rollingPlaneMap e u p₀) s *
            ‖deriv (fun u ↦ rollingPlaneMap e u p₀) s‖) =
          ∫ s in (0 : ℝ)..L, frenetCurvature e s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          rw [hint_pt s, abs_of_pos (hpos s), div_self (hpos s).ne', one_mul]
      rw [← heq, hm, Real.Angle.coe_eq_zero_iff]
      exact ⟨m, by simp [zsmul_eq_mul]⟩
    · have heq : (∫ s in (0 : ℝ)..L,
          frenetTorsion (fun u ↦ rollingPlaneMap e u p₀) s *
            ‖deriv (fun u ↦ rollingPlaneMap e u p₀) s‖) =
          -(∫ s in (0 : ℝ)..L, frenetCurvature e s) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [hint_pt s, abs_of_neg (hneg s), div_neg_self (hneg s).ne, neg_one_mul]
      have hcurv : (∫ s in (0 : ℝ)..L, frenetCurvature e s) = (-m : ℤ) * (2 * Real.pi) := by
        push_cast; linarith
      rw [hcurv, Real.Angle.coe_eq_zero_iff]
      exact ⟨-m, by simp [zsmul_eq_mul]⟩
  exact ⟨rollingMonodromy_eq_id_of_angle_eq_zero_of_fixedPoint hangle ⟨p₀, hfix⟩,
    all_involutes_periodic_of_angle_eq_zero_of_fixedPoint he2 hunit hper hangle ⟨p₀, hfix⟩⟩

private lemma all_involutes_closed_of_reparam
    {e ξ : ℝ → ℝ³} {φ : ℝ → ℝ} {L_e L_ξ : ℝ} (hLξ : 0 ≤ L_ξ)
    (he : ContDiff ℝ 3 e) (hunit_e : ∀ s, ‖deriv e s‖ = 1)
    (hper_e : ∀ s, e (s + L_e) = e s) (hκ_e : ∀ s, 0 < frenetCurvature e s)
    (hξ : ContDiff ℝ 5 ξ) (hunit_ξ : ∀ t, ‖deriv ξ t‖ = 1)
    (hper_ξ : ∀ t, ξ (t + L_ξ) = ξ t) (hκ_ξ : ∀ t, 0 < frenetCurvature ξ t)
    (hτ_ξ : ∀ t, frenetTorsion ξ t ≠ 0) (hσ_ξ : ∀ t, evoluteSpeedFactor ξ t ≠ 0)
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_deriv : ∀ t, HasDerivAt φ |evoluteSpeedFactor ξ t| t)
    (hφ0 : φ 0 = 0) (hφL : φ L_ξ = L_e) (hreparam : ∀ t, e (φ t) = spaceEvolute ξ t)
    (htors : ∃ m : ℤ, ∫ t in (0 : ℝ)..L_ξ, frenetTorsion ξ t = m * (2 * Real.pi)) :
    (∀ q : ℝ², rollingMonodromy e L_e q = q) ∧
      (∀ q : ℝ², ∀ s : ℝ, rollingPlaneMap e (s + L_e) q = rollingPlaneMap e s q) := by
  obtain ⟨p₀, hp₀⟩ := exists_rollingPlaneMap_eq_involute he hunit_e hκ_e hξ hunit_ξ hκ_ξ hτ_ξ
    hσ_ξ hφ_cd hφ_deriv hreparam
  have hfix : rollingMonodromy e L_e p₀ = p₀ := by
    refine (rollingPlaneMap_period_eq_iff_fixedPoint (he.of_le (by norm_num)) hunit_e hper_e
      (hκ_e 0) p₀).mp ?_
    rw [← hφL, ← hφ0, hp₀ L_ξ, hp₀ 0]
    simpa using hper_ξ 0
  have htot : cumulativeCurvature e L_e = ∫ t in (0 : ℝ)..L_ξ, |frenetTorsion ξ t| := by
    have htc := totalCurvature_reparam_spaceEvolute hLξ (he.of_le (by norm_num)) hunit_e hξ hunit_ξ
      hκ_ξ hτ_ξ hσ_ξ hφ_cd hφ_deriv hreparam
    rw [hφ0, hφL] at htc
    rw [cumulativeCurvature_def]; exact htc
  have hcont_τ : Continuous (frenetTorsion ξ) := continuous_iff_continuousAt.mpr fun t ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ_ξ t)
    exact (contDiffAt_frenetTorsion (n := 2) hξ.contDiffAt hreg hacc).continuousAt
  obtain ⟨m, hm⟩ := htors
  have hangle : (cumulativeCurvature e L_e : Real.Angle) = 0 := by
    rw [htot]
    rcases continuous_pos_or_neg_of_ne_zero hcont_τ hτ_ξ with hpos | hneg
    · have habs : (∫ t in (0 : ℝ)..L_ξ, |frenetTorsion ξ t|) =
          ∫ t in (0 : ℝ)..L_ξ, frenetTorsion ξ t :=
        intervalIntegral.integral_congr fun t _ ↦ abs_of_pos (hpos t)
      rw [habs, hm, Real.Angle.coe_eq_zero_iff]
      exact ⟨m, by simp [zsmul_eq_mul]⟩
    · have habs : (∫ t in (0 : ℝ)..L_ξ, |frenetTorsion ξ t|) =
          -(∫ t in (0 : ℝ)..L_ξ, frenetTorsion ξ t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ abs_of_neg (hneg t)
      rw [habs, hm, Real.Angle.coe_eq_zero_iff]
      exact ⟨-m, by simp [zsmul_eq_mul]⟩
  exact ⟨rollingMonodromy_eq_id_of_angle_eq_zero_of_fixedPoint hangle ⟨p₀, hfix⟩,
    all_involutes_periodic_of_angle_eq_zero_of_fixedPoint (he.of_le (by norm_num)) hunit_e
      hper_e hangle ⟨p₀, hfix⟩⟩

private lemma deriv_add_period_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hper : ∀ t, f (t + L) = f t) (t : ℝ) : deriv f (t + L) = deriv f t := by
  rw [← deriv_comp_add_const f L t, show (fun u ↦ f (u + L)) = f from funext hper]

private lemma spaceEvolute_and_speed_add_period {ξ : ℝ → ℝ³} {L : ℝ}
    (hper : ∀ t, ξ (t + L) = ξ t) :
    (∀ t, spaceEvolute ξ (t + L) = spaceEvolute ξ t) ∧
      (∀ t, evoluteSpeedFactor ξ (t + L) = evoluteSpeedFactor ξ t) := by
  have hd1 := deriv_add_period_aux hper
  have hd2 := deriv_add_period_aux hd1
  have hr : ∀ t, curvatureRadius ξ (t + L) = curvatureRadius ξ t := fun t ↦ by
    simp only [curvatureRadius_def, frenetCurvature_def, curveNormalAccel_def, hd1 t, hd2 t]
  have hdr := deriv_add_period_aux hr
  have hN : ∀ t, principalNormal ξ (t + L) = principalNormal ξ t := fun t ↦ by
    simp only [principalNormal_def, curveNormalAccel_def, hd1 t, hd2 t]
  have hB : ∀ t, curveBinormal ξ (t + L) = curveBinormal ξ t := fun t ↦ by
    simp only [curveBinormal_eq_cross3, curveTangent_def, principalNormal_def,
      curveNormalAccel_def, hd1 t, hd2 t]
  have hdB := deriv_add_period_aux hB
  have hτ : ∀ t, frenetTorsion ξ (t + L) = frenetTorsion ξ t := fun t ↦ by
    simp only [frenetTorsion_def, hd1 t, hdB t, hN t]
  have hquot : ∀ t, deriv (curvatureRadius ξ) (t + L) / frenetTorsion ξ (t + L) =
      deriv (curvatureRadius ξ) t / frenetTorsion ξ t := fun t ↦ by
    rw [hdr t, hτ t]
  have hdquot := deriv_add_period_aux
    (f := fun u ↦ deriv (curvatureRadius ξ) u / frenetTorsion ξ u) hquot
  exact ⟨fun t ↦ by simp only [spaceEvolute_def, hper t, hr t, hN t, hdr t, hτ t, hB t],
    fun t ↦ by simp only [evoluteSpeedFactor_def, hr t, hτ t, hdquot t]⟩

private lemma surjective_of_continuous_add_period {φ : ℝ → ℝ} {L_ξ L_e : ℝ}
    (hLξ : 0 < L_ξ) (hLe : 0 < L_e) (hcont : Continuous φ) (hφ0 : φ 0 = 0)
    (hshift : ∀ t, φ (t + L_ξ) = φ t + L_e) : Function.Surjective φ := by
  have hnat : ∀ n : ℕ, φ (n * L_ξ) = n * L_e := fun n ↦ by
    induction n with
    | zero => simpa using hφ0
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hshift, ih, add_mul, one_mul]
  have hsub : ∀ t, φ (t - L_ξ) = φ t - L_e := fun t ↦ by
    have h := hshift (t - L_ξ)
    rw [sub_add_cancel] at h; linarith
  have hneg : ∀ n : ℕ, φ (-(n * L_ξ)) = -(n * L_e) := fun n ↦ by
    induction n with
    | zero => simpa using hφ0
    | succ k ih =>
      have heq : -(((k + 1 : ℕ) : ℝ) * L_ξ) = -(k * L_ξ) - L_ξ := by push_cast; ring
      rw [heq, hsub, ih]; push_cast; ring
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / L_e)
  have hbound : |s| < n * L_e := (div_lt_iff₀ hLe).mp hn
  have hlo : -(n * L_e) ≤ s := by linarith [(abs_lt.mp hbound).1]
  have hhi : s ≤ n * L_e := by linarith [(abs_lt.mp hbound).2]
  have hle : -(n * L_ξ) ≤ n * L_ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmem : s ∈ Icc (φ (-(n * L_ξ))) (φ (n * L_ξ)) := by
    rw [hneg n, hnat n]; exact ⟨hlo, hhi⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hcont.continuousOn hmem
  exact ⟨t, ht⟩

/-- **Existence of a closed unit-speed evolute with all involutes closed**: starting from any
closed ($L_\xi$-periodic, $L_\xi > 0$) $C^6$ unit-speed space curve `ξ` with strictly positive
curvature, non-vanishing torsion, non-vanishing evolute speed factor, and total torsion in
$2\pi\mathbb{Z}$, its arclength-reparametrized evolute `e` is a closed ($L_e$-periodic, $L_e > 0$)
$C^3$ unit-speed space curve with strictly positive curvature realizing `ξ` as a rolling-plane
involute (`rollingPlaneMap e (∫_0^t |σ_ξ|) p₀ = ξ t`), having trivial monodromy
`rollingMonodromy e L_e = id`, and having every rolling-plane involute $L_e$-periodic. -/
theorem exists_unitSpeed_evolute_all_involutes_closed
    {ξ : ℝ → ℝ³} {L_ξ : ℝ} (hLξ : 0 < L_ξ)
    (hξ : ContDiff ℝ 6 ξ) (hunit_ξ : ∀ t, ‖deriv ξ t‖ = 1)
    (hper_ξ : ∀ t, ξ (t + L_ξ) = ξ t) (hκ_ξ : ∀ t, 0 < frenetCurvature ξ t)
    (hτ_ξ : ∀ t, frenetTorsion ξ t ≠ 0) (hσ_ξ : ∀ t, evoluteSpeedFactor ξ t ≠ 0)
    (htors : ∃ m : ℤ, ∫ t in (0 : ℝ)..L_ξ, frenetTorsion ξ t = m * (2 * Real.pi)) :
    ∃ e : ℝ → ℝ³, ∃ L_e : ℝ,
      0 < L_e ∧ ContDiff ℝ 3 e ∧ (∀ s, ‖deriv e s‖ = 1) ∧ (∀ s, e (s + L_e) = e s) ∧
        (∀ s, 0 < frenetCurvature e s) ∧
        (∀ t, e (∫ u in (0 : ℝ)..t, |evoluteSpeedFactor ξ u|) = spaceEvolute ξ t) ∧
        (∃ p₀ : ℝ², ∀ t,
          rollingPlaneMap e (∫ u in (0 : ℝ)..t, |evoluteSpeedFactor ξ u|) p₀ = ξ t) ∧
        (∀ q : ℝ², rollingMonodromy e L_e q = q) ∧
        (∀ q : ℝ², ∀ s : ℝ, rollingPlaneMap e (s + L_e) q = rollingPlaneMap e s q) := by
  have hσ_cd : ContDiff ℝ 2 (evoluteSpeedFactor ξ) :=
    contDiff_iff_contDiffAt.mpr fun t ↦
      contDiffAt_evoluteSpeedFactor (n := 2) hξ.contDiffAt (hκ_ξ t) (hτ_ξ t)
  have habs_σ_cd : ContDiff ℝ 2 (fun t ↦ |evoluteSpeedFactor ξ t|) := by
    rcases continuous_pos_or_neg_of_ne_zero hσ_cd.continuous hσ_ξ with hpos | hneg
    · rw [show (fun t ↦ |evoluteSpeedFactor ξ t|) = evoluteSpeedFactor ξ from
        funext fun t ↦ abs_of_pos (hpos t)]
      exact hσ_cd
    · rw [show (fun t ↦ |evoluteSpeedFactor ξ t|) = -evoluteSpeedFactor ξ from
        funext fun t ↦ abs_of_neg (hneg t)]
      exact hσ_cd.neg
  have habs_σ_cont : Continuous (fun t ↦ |evoluteSpeedFactor ξ t|) := habs_σ_cd.continuous
  let φ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, |evoluteSpeedFactor ξ u|
  let L_e : ℝ := φ L_ξ
  have hφ_deriv : ∀ t, HasDerivAt φ |evoluteSpeedFactor ξ t| t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (habs_σ_cont.intervalIntegrable 0 t)
      (habs_σ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) habs_σ_cont.continuousAt
  have hφ_cd : ContDiff ℝ 3 φ := by
    rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv φ = fun t ↦ |evoluteSpeedFactor ξ t| from funext fun t ↦ (hφ_deriv t).deriv]
    exact habs_σ_cd
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hφ_mono : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hφ_deriv t).deriv]; exact abs_pos.mpr (hσ_ξ t)
  have hLe_pos : 0 < L_e := by
    change 0 < φ L_ξ; rw [← hφ0]; exact hφ_mono hLξ
  obtain ⟨hev_per, hσ_per⟩ := spaceEvolute_and_speed_add_period hper_ξ
  have hφ_shift : ∀ t, φ (t + L_ξ) = φ t + L_e := fun t ↦ by
    dsimp only [φ, L_e]
    rw [add_comm (∫ u in (0 : ℝ)..t, |evoluteSpeedFactor ξ u|),
      ← intervalIntegral.integral_add_adjacent_intervals
        (habs_σ_cont.intervalIntegrable 0 L_ξ) (habs_σ_cont.intervalIntegrable L_ξ (t + L_ξ))]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
      (f := fun u ↦ |evoluteSpeedFactor ξ u|) L_ξ
    rw [zero_add] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [hσ_per u]
  have hφ_surj : Function.Surjective φ :=
    surjective_of_continuous_add_period hLξ hLe_pos hφ_cd.continuous hφ0 hφ_shift
  let eφ : ℝ ≃ ℝ := Equiv.ofBijective φ ⟨hφ_mono.injective, hφ_surj⟩
  let ψ : ℝ → ℝ := eφ.symm
  have hψφ : ∀ t, ψ (φ t) = t := fun t ↦ eφ.symm_apply_apply t
  have hφψ : ∀ s, φ (ψ s) = s := fun s ↦ eφ.apply_symm_apply s
  have hψ_shift : ∀ s, ψ (s + L_e) = ψ s + L_ξ := fun s ↦ by
    apply hφ_mono.injective
    rw [hφψ (s + L_e), hφ_shift (ψ s), hφψ s]
  have hψ_cd : ContDiff ℝ 3 ψ := contDiff_iff_contDiffAt.mpr fun s ↦ by
    have hf' := (hφ_deriv (ψ s)).hasFDerivAt_equiv (abs_ne_zero.mpr (hσ_ξ (ψ s)))
    have hinv_cd := (hφ_cd.contDiffAt (x := ψ s)).to_localInverse hf' (by norm_num)
    have hinv_ev :=
      ((hφ_cd.contDiffAt (x := ψ s)).hasStrictFDerivAt hf' (by norm_num)).eventually_right_inverse
    rw [hφψ s] at hinv_cd hinv_ev
    refine hinv_cd.congr_of_eventuallyEq ?_
    filter_upwards [hinv_ev] with y hy
    have h := congrArg ψ hy
    rw [hψφ] at h
    exact h.symm
  have hψ_deriv : ∀ s, HasDerivAt ψ |evoluteSpeedFactor ξ (ψ s)|⁻¹ s := fun s ↦
    (hφ_deriv (ψ s)).of_local_left_inverse hψ_cd.continuous.continuousAt
      (abs_ne_zero.mpr (hσ_ξ (ψ s))) (Eventually.of_forall hφψ)
  let e : ℝ → ℝ³ := spaceEvolute ξ ∘ ψ
  have hev_cd : ContDiff ℝ 3 (spaceEvolute ξ) := contDiff_iff_contDiffAt.mpr fun t ↦
    contDiffAt_spaceEvolute (n := 3) hξ.contDiffAt (hκ_ξ t) (hτ_ξ t)
  have he_cd : ContDiff ℝ 3 e := hev_cd.comp hψ_cd
  have he_unit : ∀ s, ‖deriv e s‖ = 1 := fun s ↦ by
    obtain ⟨hreg_s, hacc_s⟩ := frenetCurvature_pos_iff.mp (hκ_ξ (ψ s))
    have hd_ev := hasDerivAt_spaceEvolute (hξ.contDiffAt.of_le (by norm_num))
      (hunit_ξ (ψ s)) (hκ_ξ (ψ s)) (hτ_ξ (ψ s))
    have hd_e := hd_ev.scomp s (hψ_deriv s)
    rw [hd_e.deriv, smul_smul, norm_smul, norm_curveBinormal hreg_s hacc_s, mul_one,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr (hσ_ξ (ψ s)))]
  have he_per : ∀ s, e (s + L_e) = e s := fun s ↦ by
    change spaceEvolute ξ (ψ (s + L_e)) = spaceEvolute ξ (ψ s)
    rw [hψ_shift s, hev_per (ψ s)]
  have hreparam : ∀ t, e (φ t) = spaceEvolute ξ t := fun t ↦ by
    change spaceEvolute ξ (ψ (φ t)) = spaceEvolute ξ t; rw [hψφ t]
  have he_κ : ∀ s, 0 < frenetCurvature e s := fun s ↦ by
    have hφ'_pos : 0 < deriv φ (ψ s) := by
      rw [(hφ_deriv (ψ s)).deriv]; exact abs_pos.mpr (hσ_ξ (ψ s))
    have hk := frenetCurvature_comp_reparam (he_cd.contDiffAt.of_le (by norm_num))
      (Eventually.of_forall he_unit) (hφ_cd.contDiffAt.of_le (by norm_num)) hφ'_pos
    rw [show e ∘ φ = spaceEvolute ξ from funext hreparam, hφψ s,
      frenetCurvature_spaceEvolute (hξ.contDiffAt.of_le (by norm_num))
        (Eventually.of_forall hunit_ξ) (hκ_ξ (ψ s)) (hτ_ξ (ψ s)) (hσ_ξ (ψ s))] at hk
    rw [← hk]
    exact div_pos (abs_pos.mpr (hτ_ξ (ψ s))) (abs_pos.mpr (hσ_ξ (ψ s)))
  have hrealize := exists_rollingPlaneMap_eq_involute he_cd he_unit he_κ
    (hξ.of_le (by norm_num)) hunit_ξ hκ_ξ hτ_ξ hσ_ξ (hφ_cd.of_le (by norm_num)) hφ_deriv hreparam
  obtain ⟨hmono, hall⟩ := all_involutes_closed_of_reparam hLξ.le he_cd he_unit he_per he_κ
    (hξ.of_le (by norm_num)) hunit_ξ hper_ξ hκ_ξ hτ_ξ hσ_ξ (hφ_cd.of_le (by norm_num))
    hφ_deriv hφ0 rfl hreparam htors
  exact ⟨e, L_e, hLe_pos, he_cd, he_unit, he_per, he_κ, hreparam, hrealize, hmono, hall⟩

/-- **Planar development of a constant-curvature-$1$ curve**: if `e` has constant curvature $1$,
then its planar development is $e_H(t) = (\sin t, 1 - \cos t)$. -/
theorem planarDevelopment_const_curvature_one {e : ℝ → ℝ³}
    (hκ : ∀ s, frenetCurvature e s = 1) (t : ℝ) :
    planarDevelopment e t = toLp 2 ![Real.sin t, 1 - Real.cos t] := by
  have hθ : ∀ s, cumulativeCurvature e s = s := fun s ↦ by
    rw [cumulativeCurvature_def, intervalIntegral.integral_congr fun _ _ ↦ hκ _,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [planarDevelopment_def]
  have heq : (fun s ↦ planarRot (cumulativeCurvature e s) (EuclideanSpace.single (0 : Fin 2) 1)) =
      fun s ↦ toLp 2 ![Real.cos s, Real.sin s] := by
    funext s; rw [hθ s]; ext i; fin_cases i <;>
      simp [planarRot_apply_zero, planarRot_apply_one, EuclideanSpace.single]
  rw [heq]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ (toLp 2 ![Real.sin u, 1 - Real.cos u] : ℝ²))
        (toLp 2 ![Real.cos s, Real.sin s]) s := fun s _ ↦
    hasDerivAt_vec2 (Real.hasDerivAt_sin s)
      (by simpa [neg_neg] using (Real.hasDerivAt_cos s).const_sub (1 : ℝ))
  have hcont : Continuous (fun s ↦ (toLp 2 ![Real.cos s, Real.sin s] : ℝ²)) := by
    have hsplit : (fun s ↦ (toLp 2 ![Real.cos s, Real.sin s] : ℝ²)) =
        fun s ↦ Real.cos s • EuclideanSpace.single (0 : Fin 2) 1 +
          Real.sin s • EuclideanSpace.single (1 : Fin 2) 1 := by
      funext s; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hsplit]
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  ext i; fin_cases i <;> simp

/-- **Closed development of a constant-curvature-$1$ curve of length $2 m \pi$**: for any space
curve `e` of constant curvature $1$ and any $m \in \mathbb{N}$, the planar development closes at
$L = 2 m \pi$ and `rollingMonodromy e L` is the identity on $\mathbb{R}^2$. -/
theorem planarDevelopment_closed_const_curvature_one {e : ℝ → ℝ³}
    (hκ : ∀ s, frenetCurvature e s = 1) (m : ℕ) :
    planarDevelopment e (2 * m * Real.pi) = planarDevelopment e 0 ∧
      ∀ p : ℝ², rollingMonodromy e (2 * m * Real.pi) p = p := by
  have hθ : cumulativeCurvature e (2 * m * Real.pi) = 2 * m * Real.pi := by
    rw [cumulativeCurvature_def, intervalIntegral.integral_congr fun _ _ ↦ hκ _,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hdev : planarDevelopment e (2 * m * Real.pi) = 0 := by
    rw [planarDevelopment_const_curvature_one hκ]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.zero_apply]
      rw [show (2 : ℝ) * m * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.zero_apply]
      rw [show (2 : ℝ) * m * Real.pi = (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi, sub_self]
  refine ⟨by rw [hdev, planarDevelopment_zero], fun p ↦ ?_⟩
  have hangle : (cumulativeCurvature e (2 * m * Real.pi) : Real.Angle) = 0 := by
    rw [hθ, Real.Angle.coe_eq_zero_iff]
    exact ⟨m, by simp [zsmul_eq_mul]; ring⟩
  rw [rollingMonodromy_def, planarRot_def, hangle, Orientation.rotation_zero, hdev, add_zero]; rfl

end Papers.arxiv_2212_09716

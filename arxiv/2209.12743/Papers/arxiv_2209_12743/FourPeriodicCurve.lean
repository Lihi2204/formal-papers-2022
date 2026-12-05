module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.Billiard.AngularTwist
public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Rotational 4-Periodic Invariant Curves

This module formalizes Subsection 2.3 (the angular parametrization $\delta = d(\psi)$,
Theorem `\label{4-periodic}`, Corollary `\label{relations1}`, and $C^2$/$C^1$ smoothness with
$|d'| < 1$) from Misha Bialy's paper *Effective rigidity away from the boundary for
centrally-symmetric billiards* (`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve`: continuous $2\pi$-periodic
  rotational invariant graph of $4$-periodic billiard orbits in symplectic $(p, \varphi)$ phase
  space, together with `stepAngle`, `psiOfPhi`, `phiOfPsi`, and `angleProfile` ($\delta = d(\psi)$).
- `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.periodic_pi_pα`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.angleProfile_periodic_pi`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.orbit_vertices_parallelogram`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.orthoptic_rectangle`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.angleProfile_mem_Ioo_pi_div_two`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.angleProfile_quarter_turn`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.tan_angleProfile_eq`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.orthopticRadius`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.h_sq_add_shift_eq_orthopticRadius`:
  all items (A)–(D) of Theorem `\label{4-periodic}`.
- `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.h_eq_orthopticRadius_mul_sin`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.h_shift_eq_orthopticRadius_mul_cos`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.contDiff_angleProfile`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.abs_deriv_angleProfile_lt_one`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.contDiff_pα`,
  `Papers.arxiv_2209_12743.FourPeriodicInvariantCurve.tangent_invariant`:
  Corollary `\label{relations1}`, $C^2$ smoothness of $d$, $|d'| < 1$, $C^1$ smoothness of
  $p_\alpha$, and $DT$-invariance of the positive-twist tangent vector.

## Source correspondence

- Subsection `\label{d-of-psi}`: `FourPeriodicInvariantCurve`, `angleProfile`,
  `curveSet_eq_image_angleProfile`.
- Theorem `\label{4-periodic}`: `angleProfile_periodic_pi`, `orbit_vertices_parallelogram`,
  `orthoptic_rectangle`, `angleProfile_mem_Ioo_pi_div_two`, `angleProfile_quarter_turn`,
  `tan_angleProfile_eq`, `deriv_h_mul_tan_angleProfile`, `h_sq_add_shift_eq_orthopticRadius`.
- Corollary `\label{relations1}`: `h_eq_orthopticRadius_mul_sin`,
  `h_shift_eq_orthopticRadius_mul_cos`.
- Corollary 2.3 (smoothness of $\alpha$): `contDiff_angleProfile`,
  `abs_deriv_angleProfile_lt_one`, `contDiff_pα`, `tangent_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_12743

open Filter Function Set Topology
open scoped ContDiff Real RealInnerProductSpace

/-! ### Part 1: Continuous Rotational 4-Periodic Invariant Curves and Angular Profile -/

/-- A continuous `2π`-periodic rotational invariant graph `p = pα(φ)` of `4`-periodic billiard
orbits in the symplectic phase space `Dynamics.billiardPhaseSpace γ.h`. -/
@[ext]
structure FourPeriodicInvariantCurve (γ : Geometry.SupportConvexCurve) where
  /-- Graph height `pα : ℝ → ℝ` in symplectic `(p, φ)` coordinates. -/
  pα : ℝ → ℝ
  /-- Continuity of the invariant graph `pα`. -/
  continuous_pα : Continuous pα
  /-- `2π`-periodicity of `pα`. -/
  periodic_pα : Function.Periodic pα (2 * Real.pi)
  /-- Every graph point `(pα φ, φ)` lies in the billiard phase space. -/
  mem_phaseSpace : ∀ φ : ℝ, (pα φ, φ) ∈ Dynamics.billiardPhaseSpace γ.h
  /-- Invariance of the graph under `Dynamics.billiardMap γ.h`. -/
  invariant : ∀ φ : ℝ,
    (Dynamics.billiardMap γ.h (pα φ, φ)).1 = pα (Dynamics.billiardMap γ.h (pα φ, φ)).2
  /-- Every point on the graph is `4`-periodic with rotation number `1 / 4` on the cover. -/
  four_periodic : ∀ φ : ℝ,
    (Dynamics.billiardMap γ.h)^[4] (pα φ, φ) = (pα φ, φ + 2 * Real.pi)

/-- Connectedness dichotomy: any continuous `T`-invariant graph `p = f(φ)` inside
`Dynamics.billiardPhaseSpace γ.h` whose outgoing angle map is bijective preserves strict open
super-graph regions `{f(φ) < p}`. -/
theorem graph_phaseSpace_invariant_above {γ : Geometry.SupportConvexCurve}
    (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_mem : ∀ φ, (f φ, φ) ∈ Dynamics.billiardPhaseSpace γ.h)
    (hf_inv : ∀ φ, (Dynamics.billiardMap γ.h (f φ, φ)).1 = f (Dynamics.billiardMap γ.h (f φ, φ)).2)
    (hf_step_bij : Bijective (fun φ ↦ (Dynamics.billiardMap γ.h (f φ, φ)).2)) :
    ∀ z ∈ Dynamics.billiardPhaseSpace γ.h,
      f z.2 < z.1 ↔ f (Dynamics.billiardMap γ.h z).2 < (Dynamics.billiardMap γ.h z).1 := by
  let U := Dynamics.billiardPhaseSpace γ.h
  let G : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 = f z.2}
  let A : Set (ℝ × ℝ) := {z ∈ U | f z.2 < z.1}
  let B : Set (ℝ × ℝ) := {z ∈ U | z.1 < f z.2}
  let T := Dynamics.billiardMap γ.h
  let Tinv := Dynamics.billiardMapInv γ.h
  have hbij := Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos
  have hbij_inv := Dynamics.bijOn_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos
  have hT_cont : ContinuousOn T U :=
    (Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).continuousOn
  have hTinv_cont : ContinuousOn Tinv U :=
    (Dynamics.contDiffOn_billiardMapInv γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos).continuousOn
  have hG_inv : ∀ w ∈ U, (w ∈ G ↔ T w ∈ G) := by
    rintro ⟨p, φ⟩ hmem
    refine ⟨fun hp ↦ by change p = f φ at hp; subst hp; exact hf_inv φ, fun hTw ↦ ?_⟩
    obtain ⟨φ₀, hφ₀⟩ := hf_step_bij.surjective (T (p, φ)).2
    have hφ₀' : (Dynamics.billiardMap γ.h (f φ₀, φ₀)).2 = (T (p, φ)).2 := hφ₀
    have hT₀ : T (f φ₀, φ₀) = T (p, φ) := by
      ext
      · change (Dynamics.billiardMap γ.h (f φ₀, φ₀)).1 = (T (p, φ)).1
        rw [hf_inv φ₀, hφ₀']
        exact hTw.symm
      · exact hφ₀'
    rw [← hbij.injOn (hf_mem φ₀) hmem hT₀]; rfl
  have hstrip : ∀ (f₁ f₂ : ℝ → ℝ) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂),
      (∀ φ, f₁ φ < f₂ φ) → IsPreconnected {z : ℝ × ℝ | f₁ z.2 < z.1 ∧ z.1 < f₂ z.2} := by
    intro f₁ f₂ hf₁ hf₂ hlt
    let g : ℝ × ℝ → ℝ × ℝ := fun u ↦ ((1 - u.2) * f₁ u.1 + u.2 * f₂ u.1, u.1)
    have hg_cont : Continuous g :=
      (((continuous_const.sub continuous_snd).mul (hf₁.comp continuous_fst)).add
        (continuous_snd.mul (hf₂.comp continuous_fst))).prodMk continuous_fst
    have himg : {z : ℝ × ℝ | f₁ z.2 < z.1 ∧ z.1 < f₂ z.2} = g '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
      ext ⟨p, φ⟩; constructor
      · rintro ⟨h1, h2⟩; have hd : 0 < f₂ φ - f₁ φ := sub_pos.mpr (hlt φ)
        refine ⟨(φ, (p - f₁ φ) / (f₂ φ - f₁ φ)),
          ⟨mem_univ _, div_pos (sub_pos.mpr h1) hd, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
        ext <;> [ (dsimp only [g]; field_simp [hd.ne']; ring); rfl]
      · rintro ⟨⟨φ, t⟩, ⟨_, ht⟩, heq⟩
        obtain ⟨hp, rfl⟩ := Prod.mk.inj heq
        have hφ := hlt φ
        dsimp only [g] at hp
        rw [← hp]
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    rw [himg]; exact (isPreconnected_univ.prod isPreconnected_Ioo).image g hg_cont.continuousOn
  have hA_pre : IsPreconnected A := by
    rw [show A = {z : ℝ × ℝ | f z.2 < z.1 ∧ z.1 < γ.h z.2} by
      ext ⟨p, φ⟩
      exact ⟨fun ⟨hU, h⟩ ↦ ⟨h, hU.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [(hf_mem φ).1], h2⟩, h1⟩⟩]
    exact hstrip f γ.h hf_cont γ.continuous_h fun φ ↦ (hf_mem φ).2
  have hB_pre : IsPreconnected B := by
    rw [show B = {z : ℝ × ℝ | -γ.h (z.2 + Real.pi) < z.1 ∧ z.1 < f z.2} by
      ext ⟨p, φ⟩
      exact ⟨fun ⟨hU, h⟩ ↦ ⟨hU.1, h⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith [(hf_mem φ).2]⟩, h2⟩⟩]
    exact hstrip _ f (γ.continuous_h.comp (continuous_id.add continuous_const)).neg hf_cont
      fun φ ↦ (hf_mem φ).1
  have hA_open : IsOpen A := (Dynamics.isOpen_billiardPhaseSpace γ.continuous_h).inter
    (isOpen_lt (hf_cont.comp continuous_snd) continuous_fst)
  have hB_open : IsOpen B := (Dynamics.isOpen_billiardPhaseSpace γ.continuous_h).inter
    (isOpen_lt continuous_fst (hf_cont.comp continuous_snd))
  have hTA_sub : T '' A ⊆ A ∪ B := by
    rintro w ⟨z, hz, rfl⟩
    rcases lt_trichotomy (T z).1 (f (T z).2) with hlt | heq | hgt
    · exact Or.inr ⟨hbij.mapsTo hz.1, hlt⟩
    · exact False.elim ((ne_of_lt hz.2).symm ((hG_inv z hz.1).mpr heq))
    · exact Or.inl ⟨hbij.mapsTo hz.1, hgt⟩
  have hTA_mem : ∃ z ∈ A, T z ∈ A := by
    have hlt : f 0 < γ.h 0 := (hf_mem 0).2
    let pFun : ℝ → ℝ := fun δ ↦ Dynamics.bmMomentumP (γ.h (0 + δ)) (deriv γ.h (0 + δ)) δ
    let p1Fun : ℝ → ℝ := fun δ ↦ Dynamics.bmMomentumPPrime (γ.h (0 + δ)) (deriv γ.h (0 + δ)) δ
    have hcont_P : Continuous pFun := by
      have hc0 : Continuous γ.h := γ.continuous_h
      have hc1 : Continuous (deriv γ.h) := γ.continuous_deriv_h
      rw [show pFun = fun δ : ℝ ↦ γ.h (0 + δ) * Real.cos δ - deriv γ.h (0 + δ) * Real.sin δ from
        funext fun δ ↦ Dynamics.bmMomentumP_apply _ _ _]; fun_prop
    have hcont_p1 : Continuous p1Fun := by
      have hc0 : Continuous γ.h := γ.continuous_h
      have hc1 : Continuous (deriv γ.h) := γ.continuous_deriv_h
      rw [show p1Fun = fun δ : ℝ ↦ γ.h (0 + δ) * Real.cos δ + deriv γ.h (0 + δ) * Real.sin δ from
        funext fun δ ↦ Dynamics.bmMomentumPPrime_apply _ _ _]; fun_prop
    have hP0 : pFun 0 = γ.h 0 := by simp [pFun, Dynamics.bmMomentumP_apply]
    have hP10 : p1Fun 0 = γ.h 0 := by simp [p1Fun, Dynamics.bmMomentumPPrime_apply]
    have hev_p : ∀ᶠ δ in 𝓝 0, f 0 < pFun δ := by
      have hp_t : Tendsto pFun (𝓝 0) (𝓝 (γ.h 0)) := by
        rw [← hP0]; exact hcont_P.continuousAt.tendsto
      exact hp_t.eventually (Ioi_mem_nhds hlt)
    have hev_p1 : ∀ᶠ δ in 𝓝 0, f (2 * δ) < p1Fun δ := by
      have h1 : Tendsto p1Fun (𝓝 0) (𝓝 (γ.h 0)) := by
        rw [← hP10]; exact hcont_p1.continuousAt.tendsto
      have h2 : Tendsto (fun δ : ℝ ↦ f (2 * δ)) (𝓝 0) (𝓝 (f 0)) := by
        have h0 : f (2 * (0 : ℝ)) = f 0 := by ring_nf
        rw [← h0]; exact (hf_cont.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
      filter_upwards [(h1.sub h2).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with δ hδ
      linarith
    obtain ⟨δ, ⟨hp, hp1⟩, hδ⟩ := ((hev_p.filter_mono nhdsWithin_le_nhds).and
      (hev_p1.filter_mono nhdsWithin_le_nhds) |>.and (Ioo_mem_nhdsGT Real.pi_pos)).exists
    set z := Dynamics.angularToSymplectic γ.h (0 + δ, δ)
    have hzU : z ∈ U := Dynamics.mapsTo_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hδ
    have hTz_eq : T z = Dynamics.angularToNextSymplectic γ.h (0 + δ, δ) :=
      Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hδ
    refine ⟨z, ⟨hzU, by simpa [z, pFun, Dynamics.angularToSymplectic_apply] using hp⟩,
      ⟨hbij.mapsTo hzU, ?_⟩⟩
    have h2δ : (T z).2 = 2 * δ := by
      rw [hTz_eq, Dynamics.angularToNextSymplectic_apply]; dsimp; ring
    rw [h2δ, hTz_eq, Dynamics.angularToNextSymplectic_apply]; exact hp1
  have hdisj : Disjoint A B := disjoint_left.mpr fun z h1 h2 ↦ not_lt_of_gt h1.2 h2.2
  have hTA_sub_A : T '' A ⊆ A := by
    obtain ⟨z₀, hz₀A, hTz₀A⟩ := hTA_mem
    exact (hA_pre.image T (hT_cont.mono fun z hz ↦ hz.1)).subset_left_of_subset_union
      hA_open hB_open hdisj hTA_sub ⟨T z₀, ⟨z₀, hz₀A, rfl⟩, hTz₀A⟩
  have hTB_sub : T '' B ⊆ A ∪ B := by
    rintro w ⟨z, hz, rfl⟩
    rcases lt_trichotomy (T z).1 (f (T z).2) with hlt | heq | hgt
    · exact Or.inr ⟨hbij.mapsTo hz.1, hlt⟩
    · exact False.elim ((ne_of_lt hz.2) ((hG_inv z hz.1).mpr heq))
    · exact Or.inl ⟨hbij.mapsTo hz.1, hgt⟩
  have hTB_sub_B : T '' B ⊆ B := by
    by_contra hnot
    obtain ⟨w, ⟨z, hzB, rfl⟩, hwnot⟩ := not_subset.mp hnot
    have hwA : T z ∈ A := (hTB_sub ⟨z, hzB, rfl⟩).resolve_right hwnot
    have hTB_sub_A : T '' B ⊆ A :=
      (hB_pre.image T (hT_cont.mono fun u hu ↦ hu.1)).subset_left_of_subset_union
        hA_open hB_open hdisj hTB_sub ⟨T z, ⟨z, hzB, rfl⟩, hwA⟩
    have hB_ne : B.Nonempty := ⟨((-γ.h (0 + Real.pi) + f 0) / 2, 0),
      ⟨⟨by change -γ.h (0 + Real.pi) < _; linarith [(hf_mem 0).1],
        by change _ < γ.h 0; linarith [(hf_mem 0).1, (hf_mem 0).2]⟩,
        by change _ < f 0; linarith [(hf_mem 0).1]⟩⟩
    obtain ⟨u₀, hu₀B⟩ := hB_ne
    have hTu₀A : T u₀ ∈ A := hTB_sub_A ⟨u₀, hu₀B, rfl⟩
    have hTinvA_sub : Tinv '' A ⊆ A ∪ B := by
      rintro x ⟨v, hvA, rfl⟩
      have hxU : Tinv v ∈ U := hbij_inv.mapsTo hvA.1
      have hxG : Tinv v ∉ G := fun h ↦ by
        have h1 := (hG_inv (Tinv v) hxU).mp h
        change T (Tinv v) ∈ G at h1
        rw [show T (Tinv v) = v from Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h
          γ.radiusOfCurvature_pos hvA.1] at h1
        exact (ne_of_lt hvA.2).symm h1
      rcases lt_trichotomy (Tinv v).1 (f (Tinv v).2) with hlt | heq | hgt
      · exact Or.inr ⟨hxU, hlt⟩
      · exact False.elim (hxG heq)
      · exact Or.inl ⟨hxU, hgt⟩
    obtain ⟨z₀, hz₀A, hTz₀A⟩ := hTA_mem
    have hTinv_A : Tinv '' A ⊆ A := by
      have h_eq : Tinv (T z₀) = z₀ := Dynamics.billiardMapInv_billiardMap
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz₀A.1
      refine (hA_pre.image Tinv (hTinv_cont.mono fun u hu ↦ hu.1)).subset_left_of_subset_union
        hA_open hB_open hdisj hTinvA_sub ⟨z₀, ⟨T z₀, hTz₀A, h_eq⟩, hz₀A⟩
    have hu₀A : u₀ ∈ A := by
      have h1 : Tinv (T u₀) ∈ A := hTinv_A ⟨T u₀, hTu₀A, rfl⟩
      have heq : Tinv (T u₀) = u₀ := Dynamics.billiardMapInv_billiardMap
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hu₀B.1
      rwa [heq] at h1
    exact not_lt_of_gt hu₀A.2 hu₀B.2
  intro z hzU
  refine ⟨fun hzA ↦ (hTA_sub_A ⟨z, ⟨hzU, hzA⟩, rfl⟩).2, fun hTzA ↦ ?_⟩
  by_contra hnot
  rcases lt_or_gt_of_ne (fun heq ↦ (ne_of_lt hTzA).symm ((hG_inv z hzU).mp heq.symm)) with
    hlt | hgt
  · exact hnot hlt
  · exact not_lt_of_gt hTzA (hTB_sub_B ⟨z, ⟨hzU, hgt⟩, rfl⟩).2

/-- Strict monotonicity of fiber momentum along `(0, π)` on `γ`: for fixed `φ`,
`δ ↦ bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ` is strictly decreasing on `[0, π]`. -/
lemma fiberMomIn_strictAnti {γ : Geometry.SupportConvexCurve} (φ : ℝ) :
    StrictAntiOn (fun δ ↦ Dynamics.bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ)
      (Icc 0 Real.pi) := by
  have hderiv : ∀ δ, HasDerivAt
      (fun u ↦ Dynamics.bmMomentumP (γ.h (φ + u)) (deriv γ.h (φ + u)) u)
      (-(γ.h (φ + δ) + deriv (deriv γ.h) (φ + δ)) * Real.sin δ) δ := fun δ ↦ by
    have hd0 : HasDerivAt γ.h (deriv γ.h (φ + δ)) (φ + δ) :=
      ((γ.contDiff_h.differentiable two_ne_zero) (φ + δ)).hasDerivAt
    have hd1 : HasDerivAt (deriv γ.h) (deriv (deriv γ.h) (φ + δ)) (φ + δ) :=
      ((γ.contDiff_h.differentiable_deriv_two) (φ + δ)).hasDerivAt
    have hsh : HasDerivAt (fun u : ℝ ↦ φ + u) (0 + 1) δ :=
      (hasDerivAt_const δ φ).add (hasDerivAt_id δ)
    rw [show (fun u ↦ Dynamics.bmMomentumP (γ.h (φ + u)) (deriv γ.h (φ + u)) u) =
      fun u ↦ γ.h (φ + u) * Real.cos u - deriv γ.h (φ + u) * Real.sin u from
        funext fun u ↦ Dynamics.bmMomentumP_apply _ _ _]
    refine (((hd0.comp δ hsh).mul (Real.hasDerivAt_cos δ)).sub
      ((hd1.comp δ hsh).mul (Real.hasDerivAt_sin δ))).congr_deriv ?_
    dsimp only [Function.comp_def]; ring
  have hcont : Continuous fun δ ↦ Dynamics.bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ :=
    continuous_iff_continuousAt.mpr fun δ ↦ (hderiv δ).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hcont.continuousOn fun δ hδ ↦ ?_
  rw [interior_Icc] at hδ; rw [(hderiv δ).deriv]
  have hpos : 0 < (γ.h (φ + δ) + deriv (deriv γ.h) (φ + δ)) * Real.sin δ :=
    mul_pos (γ.radiusOfCurvature_pos (φ + δ)) (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2)
  linarith

/-- Strict negative twist in `(p, φ)`: raising `p` at fixed `φ` strictly decreases the outgoing
angle `(billiardMap γ.h (p, φ)).2`. -/
theorem billiardMap_snd_strictAnti_fst {γ : Geometry.SupportConvexCurve} {p₁ p₂ φ : ℝ}
    (h₁ : (p₁, φ) ∈ Dynamics.billiardPhaseSpace γ.h)
    (h₂ : (p₂, φ) ∈ Dynamics.billiardPhaseSpace γ.h) (hlt : p₁ < p₂) :
    (Dynamics.billiardMap γ.h (p₂, φ)).2 < (Dynamics.billiardMap γ.h (p₁, φ)).2 := by
  set q₁ := Dynamics.angularOfSymplectic γ.h (p₁, φ)
  set q₂ := Dynamics.angularOfSymplectic γ.h (p₂, φ)
  obtain ⟨hq₁, hqz₁⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos h₁
  obtain ⟨hq₂, hqz₂⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos h₂
  have hq₁_1 : q₁.1 = φ + q₁.2 := by
    have hs := congrArg Prod.snd hqz₁
    simp only [Dynamics.angularToSymplectic_apply] at hs; linarith
  have hq₂_1 : q₂.1 = φ + q₂.2 := by
    have hs := congrArg Prod.snd hqz₂
    simp only [Dynamics.angularToSymplectic_apply] at hs; linarith
  have hp₁ : Dynamics.bmMomentumP (γ.h (φ + q₁.2)) (deriv γ.h (φ + q₁.2)) q₁.2 = p₁ := by
    have hf := congrArg Prod.fst hqz₁; simp only [Dynamics.angularToSymplectic_apply] at hf
    rwa [← hq₁_1]
  have hp₂ : Dynamics.bmMomentumP (γ.h (φ + q₂.2)) (deriv γ.h (φ + q₂.2)) q₂.2 = p₂ := by
    have hf := congrArg Prod.fst hqz₂; simp only [Dynamics.angularToSymplectic_apply] at hf
    rwa [← hq₂_1]
  have hδ : q₂.2 < q₁.2 := by
    by_contra hle; push Not at hle
    have hge := (fiberMomIn_strictAnti (γ := γ) φ).antitoneOn
      (Ioo_subset_Icc_self hq₁) (Ioo_subset_Icc_self hq₂) hle
    linarith
  have ho₁ : (Dynamics.billiardMap γ.h (p₁, φ)).2 = φ + 2 * q₁.2 := by
    simp only [Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply]
    change q₁.1 + q₁.2 = φ + 2 * q₁.2; linarith
  have ho₂ : (Dynamics.billiardMap γ.h (p₂, φ)).2 = φ + 2 * q₂.2 := by
    simp only [Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply]
    change q₂.1 + q₂.2 = φ + 2 * q₂.2; linarith
  linarith

namespace FourPeriodicInvariantCurve

/-- The invariant graph subset `{(p, φ) | p = pα φ}` in `ℝ × ℝ`. -/
def curveSet {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 = α.pα z.2}

/-- Definitional unfolding of `FourPeriodicInvariantCurve.curveSet`. -/
theorem curveSet_def {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    α.curveSet = {z : ℝ × ℝ | z.1 = α.pα z.2} := rfl

/-- Membership criterion for `FourPeriodicInvariantCurve.curveSet`. -/
@[simp, grind =]
theorem mem_curveSet_iff {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    {z : ℝ × ℝ} : z ∈ α.curveSet ↔ z.1 = α.pα z.2 := Iff.rfl

/-- The angle advance map `φ ↦ (T_h(pα φ, φ)).2` along an invariant curve `α`. -/
noncomputable def stepAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : ℝ :=
  (Dynamics.billiardMap γ.h (α.pα φ, φ)).2

/-- Definitional unfolding of `FourPeriodicInvariantCurve.stepAngle`. -/
theorem stepAngle_def {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    α.stepAngle = fun φ ↦ (Dynamics.billiardMap γ.h (α.pα φ, φ)).2 := rfl

/-- Evaluation formula for `FourPeriodicInvariantCurve.stepAngle`. -/
@[simp, grind =]
theorem stepAngle_apply {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (φ : ℝ) : α.stepAngle φ = (Dynamics.billiardMap γ.h (α.pα φ, φ)).2 := rfl

/-- `billiardMap γ.h` maps `(α.pα φ, φ)` to `(α.pα (α.stepAngle φ), α.stepAngle φ)`. -/
theorem billiardMap_graph {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (φ : ℝ) :
    Dynamics.billiardMap γ.h (α.pα φ, φ) = (α.pα (α.stepAngle φ), α.stepAngle φ) :=
  Prod.ext (α.invariant φ) rfl

/-- Iterating `billiardMap γ.h` along `α` corresponds to iterating `α.stepAngle`. -/
theorem iterate_billiardMap_graph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (n : ℕ) (φ : ℝ) :
    (Dynamics.billiardMap γ.h)^[n] (α.pα φ, φ) =
      (α.pα (α.stepAngle^[n] φ), α.stepAngle^[n] φ) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, α.billiardMap_graph, ih]

/-- Fourth iterate of `α.stepAngle`: `stepAngle^[4] φ = φ + 2π`. -/
theorem iterate_four_stepAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : α.stepAngle^[4] φ = φ + 2 * Real.pi := by
  have h := congrArg Prod.snd (α.four_periodic φ)
  rwa [α.iterate_billiardMap_graph 4 φ] at h

/-- `α.stepAngle` advances by `2π` under `φ ↦ φ + 2π`. -/
theorem stepAngle_add_two_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) :
    α.stepAngle (φ + 2 * Real.pi) = α.stepAngle φ + 2 * Real.pi := by
  rw [stepAngle_apply, α.periodic_pα φ,
    Dynamics.billiardMap_add_two_pi (γ.contDiff_h.of_le one_le_two) γ.periodic_h (α.pα φ) φ]
  rfl

/-- `α.stepAngle` is continuous. -/
theorem continuous_stepAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Continuous α.stepAngle :=
  continuous_snd.comp ((Dynamics.contDiffOn_billiardMap γ.contDiff_h
    γ.radiusOfCurvature_pos).continuousOn.comp_continuous
    (α.continuous_pα.prodMk continuous_id) α.mem_phaseSpace)

/-- Forward step advance `stepAngle φ - φ ∈ (0, 2π)`. -/
theorem stepAngle_sub_mem_Ioo {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : α.stepAngle φ - φ ∈ Ioo 0 (2 * Real.pi) :=
  (Dynamics.billiardMap_generating_relations γ.contDiff_h γ.radiusOfCurvature_pos
    (α.mem_phaseSpace φ)).1

/-- `α.stepAngle` is bijective on `ℝ`. -/
theorem bijective_stepAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Bijective α.stepAngle := by
  refine ⟨fun φ₁ φ₂ heq ↦ ?_, fun θ ↦ ?_⟩
  · have hT : Dynamics.billiardMap γ.h (α.pα φ₁, φ₁) =
        Dynamics.billiardMap γ.h (α.pα φ₂, φ₂) := by
      rw [α.billiardMap_graph, α.billiardMap_graph, heq]
    exact congrArg Prod.snd ((Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos).injOn (α.mem_phaseSpace φ₁) (α.mem_phaseSpace φ₂) hT)
  · refine ⟨α.stepAngle^[3] (θ - 2 * Real.pi), ?_⟩
    rw [← Function.iterate_succ_apply' α.stepAngle 3, α.iterate_four_stepAngle]; ring

/-- `α.stepAngle` is strictly increasing on `ℝ`. -/
theorem strictMono_stepAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : StrictMono α.stepAngle := by
  rcases α.continuous_stepAngle.strictMono_of_inj α.bijective_stepAngle.injective with hmono | hanti
  · exact hmono
  · exfalso
    have hlt := hanti (by linarith [Real.pi_pos] : (0 : ℝ) < 0 + 2 * Real.pi)
    rw [α.stepAngle_add_two_pi] at hlt; linarith [Real.pi_pos]

/-- Order isomorphism induced by `α.stepAngle : ℝ ≃o ℝ`. -/
noncomputable def stepAngleOrderIso {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : ℝ ≃o ℝ :=
  α.strictMono_stepAngle.orderIsoOfSurjective α.stepAngle α.bijective_stepAngle.surjective

/-- Homeomorphism induced by `α.stepAngle : ℝ ≃ₜ ℝ`. -/
noncomputable def stepAngleHomeomorph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : ℝ ≃ₜ ℝ := α.stepAngleOrderIso.toHomeomorph

/-- Midpoint-angle reparametrization `ψOfPhi φ = (φ + stepAngle φ) / 2` along `α`. -/
noncomputable def psiOfPhi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : ℝ := (φ + α.stepAngle φ) / 2

/-- Definitional unfolding of `FourPeriodicInvariantCurve.psiOfPhi`. -/
theorem psiOfPhi_def {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    α.psiOfPhi = fun φ ↦ (φ + α.stepAngle φ) / 2 := rfl

/-- Evaluation formula for `FourPeriodicInvariantCurve.psiOfPhi`. -/
@[simp, grind =]
theorem psiOfPhi_apply {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (φ : ℝ) : α.psiOfPhi φ = (φ + α.stepAngle φ) / 2 := rfl

/-- `α.psiOfPhi` is continuous. -/
theorem continuous_psiOfPhi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Continuous α.psiOfPhi :=
  (continuous_id.add α.continuous_stepAngle).div_const 2

/-- `α.psiOfPhi` is strictly increasing on `ℝ`. -/
theorem strictMono_psiOfPhi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : StrictMono α.psiOfPhi := fun _ _ hlt ↦ by
  simp only [psiOfPhi_apply]; linarith [α.strictMono_stepAngle hlt]

/-- `α.psiOfPhi` shifts by `2π` under `φ ↦ φ + 2π`. -/
theorem psiOfPhi_add_two_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) :
    α.psiOfPhi (φ + 2 * Real.pi) = α.psiOfPhi φ + 2 * Real.pi := by
  simp only [psiOfPhi_apply, α.stepAngle_add_two_pi]; ring

/-- `α.psiOfPhi` is surjective onto `ℝ`. -/
theorem surjective_psiOfPhi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Surjective α.psiOfPhi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h_int : ∀ k : ℤ, α.psiOfPhi ((k : ℝ) * (2 * Real.pi)) =
      α.psiOfPhi 0 + (k : ℝ) * (2 * Real.pi) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have ih' : α.psiOfPhi ((k : ℝ) * (2 * Real.pi)) =
          α.psiOfPhi 0 + (k : ℝ) * (2 * Real.pi) := ih
      rw [show (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi by
        push_cast; ring, α.psiOfPhi_add_two_pi, ih']; ring
    | pred k ih =>
      have hk : ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      have hsh := α.psiOfPhi_add_two_pi (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [hk, ih] at hsh
      change α.psiOfPhi (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) =
        α.psiOfPhi 0 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast at hsh ⊢; linarith
  have htop : Tendsto α.psiOfPhi atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - α.psiOfPhi 0) / (2 * Real.pi))
    refine ⟨(n : ℝ) * (2 * Real.pi), fun x hx ↦ ?_⟩
    have hlt : b - α.psiOfPhi 0 < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hn
    have hi := h_int (n : ℤ); simp only [Int.cast_natCast] at hi
    exact (by linarith : b ≤ α.psiOfPhi ((n : ℝ) * (2 * Real.pi))).trans
      (α.strictMono_psiOfPhi.monotone hx)
  have hbot : Tendsto α.psiOfPhi atBot atBot := tendsto_atBot_atBot.mpr fun b ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((α.psiOfPhi 0 - b) / (2 * Real.pi))
    refine ⟨-((n : ℝ) * (2 * Real.pi)), fun x hx ↦ ?_⟩
    have hlt : α.psiOfPhi 0 - b < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hn
    have hi := h_int (-(n : ℤ)); simp only [Int.cast_neg, Int.cast_natCast, neg_mul] at hi
    exact (α.strictMono_psiOfPhi.monotone hx).trans (by linarith)
  exact α.continuous_psiOfPhi.surjective htop hbot

/-- Order isomorphism `ψOfPhi : ℝ ≃o ℝ` induced by `φ ↦ (φ + stepAngle φ) / 2`. -/
noncomputable def psiOfPhiOrderIso {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : ℝ ≃o ℝ :=
  α.strictMono_psiOfPhi.orderIsoOfSurjective α.psiOfPhi α.surjective_psiOfPhi

/-- Homeomorphism `ψOfPhi : ℝ ≃ₜ ℝ` induced by `φ ↦ (φ + stepAngle φ) / 2`. -/
noncomputable def psiOfPhiHomeomorph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : ℝ ≃ₜ ℝ := α.psiOfPhiOrderIso.toHomeomorph

/-- Canonical inverse map `phiOfPsi : ℝ → ℝ` sending the midpoint angle `ψ` to `φ`. -/
noncomputable def phiOfPsi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) : ℝ := α.psiOfPhiHomeomorph.symm ψ

/-- Definitional unfolding of `FourPeriodicInvariantCurve.phiOfPsi`. -/
theorem phiOfPsi_def {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    α.phiOfPsi = α.psiOfPhiHomeomorph.symm := rfl

/-- Right-inverse identity `psiOfPhi (phiOfPsi ψ) = ψ`. -/
@[grind =]
theorem psiOfPhi_phiOfPsi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) : α.psiOfPhi (α.phiOfPsi ψ) = ψ :=
  α.psiOfPhiHomeomorph.apply_symm_apply ψ

/-- Left-inverse identity `phiOfPsi (psiOfPhi φ) = φ`. -/
@[grind =]
theorem phiOfPsi_psiOfPhi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) : α.phiOfPsi (α.psiOfPhi φ) = φ :=
  α.psiOfPhiHomeomorph.symm_apply_apply φ

/-- `α.phiOfPsi` is continuous. -/
theorem continuous_phiOfPsi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Continuous α.phiOfPsi :=
  α.psiOfPhiHomeomorph.continuous_invFun

/-- `α.phiOfPsi` is strictly increasing on `ℝ`. -/
theorem strictMono_phiOfPsi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : StrictMono α.phiOfPsi :=
  α.psiOfPhiOrderIso.symm.strictMono

/-- `α.phiOfPsi` shifts by `2π` under `ψ ↦ ψ + 2π`. -/
theorem phiOfPsi_add_two_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) :
    α.phiOfPsi (ψ + 2 * Real.pi) = α.phiOfPsi ψ + 2 * Real.pi := by
  apply α.strictMono_psiOfPhi.injective
  rw [α.psiOfPhi_phiOfPsi, α.psiOfPhi_add_two_pi, α.psiOfPhi_phiOfPsi]

/-- The canonical angular profile `d(ψ) = (stepAngle (phiOfPsi ψ) - phiOfPsi ψ) / 2`
representing the invariant curve `α = {δ = d(ψ)}` in `(ψ, δ)` coordinates
(Subsection `\label{d-of-psi}`). -/
noncomputable def angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) : ℝ :=
  (α.stepAngle (α.phiOfPsi ψ) - α.phiOfPsi ψ) / 2

/-- Definitional unfolding of `FourPeriodicInvariantCurve.angleProfile`. -/
theorem angleProfile_def {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    α.angleProfile = fun ψ ↦ (α.stepAngle (α.phiOfPsi ψ) - α.phiOfPsi ψ) / 2 := rfl

/-- Evaluation formula for `FourPeriodicInvariantCurve.angleProfile`. -/
@[simp, grind =]
theorem angleProfile_apply {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (ψ : ℝ) : α.angleProfile ψ = (α.stepAngle (α.phiOfPsi ψ) - α.phiOfPsi ψ) / 2 := rfl

/-- `α.angleProfile` is continuous. -/
theorem continuous_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : Continuous α.angleProfile :=
  ((α.continuous_stepAngle.comp α.continuous_phiOfPsi).sub α.continuous_phiOfPsi).div_const 2

/-- `α.angleProfile` is `2π`-periodic. -/
theorem periodic_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    Function.Periodic α.angleProfile (2 * Real.pi) := fun ψ ↦ by
  simp only [angleProfile_apply, α.phiOfPsi_add_two_pi, α.stepAngle_add_two_pi]; ring

/-- `α.angleProfile` takes values in `(0, π)`. -/
theorem angleProfile_mem_Ioo {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) : α.angleProfile ψ ∈ Ioo 0 Real.pi := by
  have h := α.stepAngle_sub_mem_Ioo (α.phiOfPsi ψ)
  simp only [angleProfile_apply, mem_Ioo]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Incoming angle identity `ψ - d(ψ) = phiOfPsi ψ`. -/
theorem sub_angleProfile_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) :
    ψ - α.angleProfile ψ = α.phiOfPsi ψ := by
  have h := α.psiOfPhi_phiOfPsi ψ; rw [psiOfPhi_apply] at h; rw [angleProfile_apply]; linarith

/-- Outgoing angle identity `ψ + d(ψ) = stepAngle (phiOfPsi ψ)`. -/
theorem add_angleProfile_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) :
    ψ + α.angleProfile ψ = α.stepAngle (α.phiOfPsi ψ) := by
  have h := α.psiOfPhi_phiOfPsi ψ; rw [psiOfPhi_apply] at h; rw [angleProfile_apply]; linarith

/-- `Dynamics.angularOfSymplectic γ.h` evaluated on `(α.pα φ, φ)` equals
`(ψOfPhi φ, angleProfile (psiOfPhi φ))`. -/
theorem angularOfSymplectic_graph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (φ : ℝ) :
    Dynamics.angularOfSymplectic γ.h (α.pα φ, φ) =
      (α.psiOfPhi φ, α.angleProfile (α.psiOfPhi φ)) := by
  obtain ⟨_, hright⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos (α.mem_phaseSpace φ)
  have hφ : φ = (Dynamics.angularOfSymplectic γ.h (α.pα φ, φ)).1 -
      (Dynamics.angularOfSymplectic γ.h (α.pα φ, φ)).2 := by
    simpa [Dynamics.angularToSymplectic_apply] using (congrArg Prod.snd hright).symm
  have hφ1 : α.stepAngle φ = (Dynamics.angularOfSymplectic γ.h (α.pα φ, φ)).1 +
      (Dynamics.angularOfSymplectic γ.h (α.pα φ, φ)).2 := by
    simp [stepAngle_apply, Dynamics.billiardMap_apply]
  ext
  · rw [psiOfPhi_apply]; linarith
  · rw [angleProfile_apply, α.phiOfPsi_psiOfPhi]; linarith

/-- `Dynamics.angularToSymplectic γ.h` maps `(ψ, α.angleProfile ψ)` to
`(α.pα (α.phiOfPsi ψ), α.phiOfPsi ψ)`. -/
theorem angularToSymplectic_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) :
    Dynamics.angularToSymplectic γ.h (ψ, α.angleProfile ψ) =
      (α.pα (α.phiOfPsi ψ), α.phiOfPsi ψ) := by
  have h1 := α.angularOfSymplectic_graph (α.phiOfPsi ψ)
  rw [α.psiOfPhi_phiOfPsi] at h1; rw [← h1]
  exact (Dynamics.angularToSymplectic_angularOfSymplectic γ.contDiff_h γ.radiusOfCurvature_pos
    (α.mem_phaseSpace (α.phiOfPsi ψ))).2

/-- `Dynamics.angularToNextSymplectic γ.h` maps `(ψ, α.angleProfile ψ)` to
`(α.pα (α.stepAngle (α.phiOfPsi ψ)), α.stepAngle (α.phiOfPsi ψ))`. -/
theorem angularToNextSymplectic_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) :
    Dynamics.angularToNextSymplectic γ.h (ψ, α.angleProfile ψ) =
      (α.pα (α.stepAngle (α.phiOfPsi ψ)), α.stepAngle (α.phiOfPsi ψ)) := by
  rw [← Dynamics.billiardMap_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos
    (α.angleProfile_mem_Ioo ψ), α.angularToSymplectic_angleProfile, α.billiardMap_graph]

/-- The invariant graph `α.curveSet` is the exact image of `{δ = α.angleProfile ψ}` under
`Dynamics.angularToSymplectic γ.h`. -/
theorem curveSet_eq_image_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    α.curveSet =
      Set.range (fun ψ : ℝ ↦ Dynamics.angularToSymplectic γ.h (ψ, α.angleProfile ψ)) := by
  ext ⟨p, φ⟩
  refine ⟨fun hp ↦ ⟨α.psiOfPhi φ, ?_⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · rw [mem_curveSet_iff] at hp
    change Dynamics.angularToSymplectic γ.h (α.psiOfPhi φ, α.angleProfile (α.psiOfPhi φ)) =
      (p, φ)
    rw [α.angularToSymplectic_angleProfile, α.phiOfPsi_psiOfPhi]; exact Prod.ext hp.symm rfl
  · change Dynamics.angularToSymplectic γ.h (ψ, α.angleProfile ψ) = (p, φ) at hψ
    rw [α.angularToSymplectic_angleProfile] at hψ; rw [mem_curveSet_iff, ← hψ]

/-! ### Part 2: Central Symmetry, Twist Comparison, and Theorem `\label{4-periodic}` -/

private lemma periodic_deriv_pi {f : ℝ → ℝ} (hper : Function.Periodic f Real.pi) :
    Function.Periodic (deriv f) Real.pi := fun t ↦ by
  rw [← deriv_comp_add_const f Real.pi t]
  exact congrArg (fun g ↦ deriv g t) (funext hper)

private lemma billiardMap_add_pi_of_central {γ : Geometry.SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) (p φ : ℝ) :
    Dynamics.billiardMap γ.h (p, φ + Real.pi) =
      ((Dynamics.billiardMap γ.h (p, φ)).1, (Dynamics.billiardMap γ.h (p, φ)).2 + Real.pi) := by
  have hdper : Function.Periodic (deriv γ.h) Real.pi := periodic_deriv_pi hcs
  have hpred : (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
      Dynamics.bmMomentumP (γ.h (φ + Real.pi + δ)) (deriv γ.h (φ + Real.pi + δ)) δ = p) =
      (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
        Dynamics.bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ = p) := by
    ext δ; rw [show φ + Real.pi + δ = (φ + δ) + Real.pi by ring, hcs (φ + δ), hdper (φ + δ)]
  have hang : Dynamics.angularOfSymplectic γ.h (p, φ + Real.pi) =
      ((Dynamics.angularOfSymplectic γ.h (p, φ)).1 + Real.pi,
        (Dynamics.angularOfSymplectic γ.h (p, φ)).2) := by
    rw [Dynamics.angularOfSymplectic_def, Dynamics.angularOfSymplectic_def]; dsimp only
    have hcongr : (∃ δ, δ ∈ Ioo 0 Real.pi ∧
        Dynamics.bmMomentumP (γ.h (φ + Real.pi + δ)) (deriv γ.h (φ + Real.pi + δ)) δ = p) ↔
        (∃ δ, δ ∈ Ioo 0 Real.pi ∧
          Dynamics.bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ = p) := by simp_rw [hpred]
    by_cases hex : ∃ δ, δ ∈ Ioo 0 Real.pi ∧
        Dynamics.bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ = p
    · have hex' := hcongr.mpr hex
      rw [dite_eq_left_of_eq_true (eq_true hex'), dite_eq_left_of_eq_true (eq_true hex)]
      have hchoose : Classical.choose hex' = Classical.choose hex := by simp_rw [hpred]
      rw [hchoose]; ext <;> [ (dsimp only; ring); rfl]
    · have hex' : ¬ ∃ δ, δ ∈ Ioo 0 Real.pi ∧
          Dynamics.bmMomentumP (γ.h (φ + Real.pi + δ)) (deriv γ.h (φ + Real.pi + δ)) δ = p :=
        fun h1 ↦ hex (hcongr.mp h1)
      rw [dite_eq_right_of_eq_false (eq_false hex'), dite_eq_right_of_eq_false (eq_false hex)]
  rw [Dynamics.billiardMap_apply, hang, Dynamics.angularToNextSymplectic_apply,
    Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply, hcs, hdper]
  ext <;> [rfl; (dsimp only; ring)]

private lemma iterate_billiardMap_add_pi_of_central {γ : Geometry.SupportConvexCurve}
    (hcs : γ.IsCentrallySymmetric) (n : ℕ) (p φ : ℝ) :
    (Dynamics.billiardMap γ.h)^[n] (p, φ + Real.pi) =
      (((Dynamics.billiardMap γ.h)^[n] (p, φ)).1,
        ((Dynamics.billiardMap γ.h)^[n] (p, φ)).2 + Real.pi) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      billiardMap_add_pi_of_central hcs]

/-- Shift of a `4`-periodic invariant curve by `π` in the angle coordinate, for centrally symmetric
`γ`. -/
noncomputable def shiftPi {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) : FourPeriodicInvariantCurve γ where
  pα := fun φ ↦ α.pα (φ + Real.pi)
  continuous_pα := α.continuous_pα.comp (continuous_id.add continuous_const)
  periodic_pα := fun φ ↦ by
    dsimp only
    rw [show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring, α.periodic_pα]
  mem_phaseSpace := fun φ ↦ by
    have hmem := α.mem_phaseSpace (φ + Real.pi)
    rw [Dynamics.mem_billiardPhaseSpace_iff] at hmem ⊢
    have h1 : γ.h (φ + Real.pi + Real.pi) = γ.h (φ + Real.pi) := by
      rw [show φ + Real.pi + Real.pi = φ + 2 * Real.pi by ring, γ.periodic_h, hcs]
    rw [hcs] at hmem; exact ⟨h1 ▸ hmem.1, hcs φ ▸ hmem.2⟩
  invariant := fun φ ↦ by
    have hinv := α.invariant (φ + Real.pi)
    have hT := billiardMap_add_pi_of_central hcs (α.pα (φ + Real.pi)) φ
    rw [hT] at hinv
    exact hinv
  four_periodic := fun φ ↦ by
    have h4 := α.four_periodic (φ + Real.pi)
    rw [iterate_billiardMap_add_pi_of_central hcs 4 (α.pα (φ + Real.pi)) φ] at h4
    obtain ⟨h4_fst, h4_snd⟩ := Prod.mk.inj h4
    exact Prod.ext h4_fst (by linarith)

/-- `pα` is `π`-periodic for every centrally symmetric billiard table `γ` admitting a `4`-periodic
invariant graph `α` (Step A1 of Theorem `\label{4-periodic}`). -/
theorem periodic_pi_pα {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    Function.Periodic α.pα Real.pi := by
  let α₂ := α.shiftPi hcs
  let pMax : ℝ → ℝ := fun φ ↦ max (α.pα φ) (α₂.pα φ)
  have hpMax_mem : ∀ φ, (pMax φ, φ) ∈ Dynamics.billiardPhaseSpace γ.h := fun φ ↦ by
    rcases le_total (α.pα φ) (α₂.pα φ) with hle | hge
    · simpa [pMax, max_eq_right hle] using α₂.mem_phaseSpace φ
    · simpa [pMax, max_eq_left hge] using α.mem_phaseSpace φ
  have hU_α := graph_phaseSpace_invariant_above α.pα α.continuous_pα α.mem_phaseSpace
    α.invariant α.bijective_stepAngle
  have hU_α₂ := graph_phaseSpace_invariant_above α₂.pα α₂.continuous_pα α₂.mem_phaseSpace
    α₂.invariant α₂.bijective_stepAngle
  have hpMax_inv : ∀ φ,
      (Dynamics.billiardMap γ.h (pMax φ, φ)).1 =
        pMax (Dynamics.billiardMap γ.h (pMax φ, φ)).2 := fun φ ↦ by
    rcases le_total (α.pα φ) (α₂.pα φ) with hle | hge
    · rw [show pMax φ = α₂.pα φ from max_eq_right hle]
      have hTw := α₂.invariant φ
      have hle_step : α.pα (Dynamics.billiardMap γ.h (α₂.pα φ, φ)).2 ≤
          α₂.pα (Dynamics.billiardMap γ.h (α₂.pα φ, φ)).2 := by
        rcases hle.eq_or_lt with heq | hlt
        · have hTw' : (Dynamics.billiardMap γ.h (α₂.pα φ, φ)).1 =
              α.pα (Dynamics.billiardMap γ.h (α₂.pα φ, φ)).2 := by
            rw [← heq]; exact α.invariant φ
          linarith
        · have hlt' := (hU_α (α₂.pα φ, φ) (α₂.mem_phaseSpace φ)).mp hlt
          rw [hTw] at hlt'; exact hlt'.le
      rw [hTw]; exact (max_eq_right hle_step).symm
    · rw [show pMax φ = α.pα φ from max_eq_left hge]
      have hTw := α.invariant φ
      have hle_step : α₂.pα (Dynamics.billiardMap γ.h (α.pα φ, φ)).2 ≤
          α.pα (Dynamics.billiardMap γ.h (α.pα φ, φ)).2 := by
        rcases hge.eq_or_lt with heq | hlt
        · have hTw' : (Dynamics.billiardMap γ.h (α.pα φ, φ)).1 =
              α₂.pα (Dynamics.billiardMap γ.h (α.pα φ, φ)).2 := by
            rw [← heq]; exact α₂.invariant φ
          linarith
        · have hlt' := (hU_α₂ (α.pα φ, φ) (α.mem_phaseSpace φ)).mp hlt
          rw [hTw] at hlt'; exact hlt'.le
      rw [hTw]; exact (max_eq_left hle_step).symm
  let fMax : ℝ → ℝ := fun φ ↦ (Dynamics.billiardMap γ.h (pMax φ, φ)).2
  have hfMax_iter : ∀ n φ, (Dynamics.billiardMap γ.h)^[n] (pMax φ, φ) =
      (pMax (fMax^[n] φ), fMax^[n] φ) := fun n φ ↦ by
    induction n generalizing φ with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show Dynamics.billiardMap γ.h (pMax φ, φ) = (pMax (fMax φ), fMax φ) from
          Prod.ext (hpMax_inv φ) rfl, ih]
  have hfMax_4 : ∀ φ, fMax^[4] φ = φ + 2 * Real.pi := fun φ ↦ by
    have h4 : (Dynamics.billiardMap γ.h)^[4] (pMax φ, φ) = (pMax φ, φ + 2 * Real.pi) := by
      rcases le_total (α.pα φ) (α₂.pα φ) with hle | hge
      · simpa [pMax, max_eq_right hle] using α₂.four_periodic φ
      · simpa [pMax, max_eq_left hge] using α.four_periodic φ
    have hs := congrArg Prod.snd h4; rwa [hfMax_iter 4 φ] at hs
  have hle_step : ∀ φ, fMax φ ≤ α.stepAngle φ := fun φ ↦ by
    rcases eq_or_lt_of_le (le_max_left (α.pα φ) (α₂.pα φ) : α.pα φ ≤ pMax φ) with heq | hlt
    · change (Dynamics.billiardMap γ.h (pMax φ, φ)).2 ≤ α.stepAngle φ
      rw [show pMax φ = α.pα φ from heq.symm]; rfl
    · exact (billiardMap_snd_strictAnti_fst (α.mem_phaseSpace φ) (hpMax_mem φ) hlt).le
  have hle_step2 : ∀ φ, fMax φ ≤ α₂.stepAngle φ := fun φ ↦ by
    rcases eq_or_lt_of_le (le_max_right (α.pα φ) (α₂.pα φ) : α₂.pα φ ≤ pMax φ) with heq | hlt
    · change (Dynamics.billiardMap γ.h (pMax φ, φ)).2 ≤ α₂.stepAngle φ
      rw [show pMax φ = α₂.pα φ from heq.symm]; rfl
    · exact (billiardMap_snd_strictAnti_fst (α₂.mem_phaseSpace φ) (hpMax_mem φ) hlt).le
  have hα_le_pMax : ∀ φ, α.pα φ = pMax φ := fun φ ↦ by
    by_contra hne
    have h1 := billiardMap_snd_strictAnti_fst (α.mem_phaseSpace φ) (hpMax_mem φ)
      (lt_of_le_of_ne (le_max_left _ _) hne)
    have h2 : fMax^[2] φ < α.stepAngle^[2] φ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact lt_of_le_of_lt (hle_step _) (α.strictMono_stepAngle h1)
    have h3 : fMax^[3] φ < α.stepAngle^[3] φ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact lt_of_le_of_lt (hle_step _) (α.strictMono_stepAngle h2)
    have h4 : fMax^[4] φ < α.stepAngle^[4] φ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact lt_of_le_of_lt (hle_step _) (α.strictMono_stepAngle h3)
    rw [hfMax_4, α.iterate_four_stepAngle] at h4; exact lt_irrefl _ h4
  have hα₂_le_pMax : ∀ φ, α₂.pα φ = pMax φ := fun φ ↦ by
    by_contra hne
    have h1 := billiardMap_snd_strictAnti_fst (α₂.mem_phaseSpace φ) (hpMax_mem φ)
      (lt_of_le_of_ne (le_max_right _ _) hne)
    have h2 : fMax^[2] φ < α₂.stepAngle^[2] φ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact lt_of_le_of_lt (hle_step2 _) (α₂.strictMono_stepAngle h1)
    have h3 : fMax^[3] φ < α₂.stepAngle^[3] φ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact lt_of_le_of_lt (hle_step2 _) (α₂.strictMono_stepAngle h2)
    have h4 : fMax^[4] φ < α₂.stepAngle^[4] φ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact lt_of_le_of_lt (hle_step2 _) (α₂.strictMono_stepAngle h3)
    rw [hfMax_4, α₂.iterate_four_stepAngle] at h4; exact lt_irrefl _ h4
  intro φ; exact (hα₂_le_pMax φ).trans (hα_le_pMax φ).symm

/-- For centrally symmetric `γ`, `stepAngle (φ + π) = stepAngle φ + π`. -/
theorem stepAngle_add_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (φ : ℝ) :
    α.stepAngle (φ + Real.pi) = α.stepAngle φ + Real.pi := by
  rw [stepAngle_apply, α.periodic_pi_pα hcs φ, billiardMap_add_pi_of_central hcs]; rfl

/-- For centrally symmetric `γ`, the second iterate of `stepAngle` is `φ ↦ φ + π`
(Step A2 of Theorem `\label{4-periodic}`). -/
theorem iterate_two_stepAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (φ : ℝ) :
    α.stepAngle^[2] φ = φ + Real.pi := by
  have h2_comm : ∀ θ, α.stepAngle^[2] (θ + Real.pi) = α.stepAngle^[2] θ + Real.pi := fun θ ↦ by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, α.stepAngle_add_pi hcs]
  rcases lt_trichotomy (α.stepAngle^[2] φ) (φ + Real.pi) with hlt | heq | hgt
  · exfalso
    have h4 := (α.strictMono_stepAngle.comp α.strictMono_stepAngle) hlt
    change α.stepAngle^[2] (α.stepAngle^[2] φ) < α.stepAngle^[2] (φ + Real.pi) at h4
    rw [← Function.iterate_add_apply α.stepAngle 2 2 φ, h2_comm] at h4
    linarith [α.iterate_four_stepAngle φ]
  · exact heq
  · exfalso
    have h4 := (α.strictMono_stepAngle.comp α.strictMono_stepAngle) hgt
    change α.stepAngle^[2] (φ + Real.pi) < α.stepAngle^[2] (α.stepAngle^[2] φ) at h4
    rw [← Function.iterate_add_apply α.stepAngle 2 2 φ, h2_comm] at h4
    linarith [α.iterate_four_stepAngle φ]

/-- For centrally symmetric `γ`, `T_h^2(pα φ, φ) = (pα φ, φ + π)`. -/
theorem iterate_two_billiardMap_graph {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (φ : ℝ) :
    (Dynamics.billiardMap γ.h)^[2] (α.pα φ, φ) = (α.pα φ, φ + Real.pi) := by
  rw [α.iterate_billiardMap_graph 2 φ, α.iterate_two_stepAngle hcs φ, α.periodic_pi_pα hcs φ]

/-- `psiOfPhi (φ + π) = psiOfPhi φ + π` for centrally symmetric `γ`. -/
theorem psiOfPhi_add_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (φ : ℝ) :
    α.psiOfPhi (φ + Real.pi) = α.psiOfPhi φ + Real.pi := by
  simp only [psiOfPhi_apply, α.stepAngle_add_pi hcs]; ring

/-- `phiOfPsi (ψ + π) = phiOfPsi ψ + π` for centrally symmetric `γ`. -/
theorem phiOfPsi_add_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    α.phiOfPsi (ψ + Real.pi) = α.phiOfPsi ψ + Real.pi := by
  apply α.strictMono_psiOfPhi.injective
  rw [α.psiOfPhi_phiOfPsi, α.psiOfPhi_add_pi hcs, α.psiOfPhi_phiOfPsi]

/-- **Theorem `\label{4-periodic}`, item (A)**: `α.angleProfile` is `π`-periodic when `γ` is
centrally symmetric. -/
theorem angleProfile_periodic_pi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    Function.Periodic α.angleProfile Real.pi := fun ψ ↦ by
  simp only [angleProfile_apply, α.phiOfPsi_add_pi hcs, α.stepAngle_add_pi hcs]; ring

/-- The sequence of outer-normal reflection angles along the orbit starting at `(ψ, d(ψ))`. -/
noncomputable def orbitNormalAngle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) (n : ℕ) : ℝ :=
  α.psiOfPhi (α.stepAngle^[n] (α.phiOfPsi ψ))

/-- Definitional unfolding of `FourPeriodicInvariantCurve.orbitNormalAngle`. -/
theorem orbitNormalAngle_def {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) (n : ℕ) :
    α.orbitNormalAngle ψ n = α.psiOfPhi (α.stepAngle^[n] (α.phiOfPsi ψ)) := rfl

/-- At `n = 0`, `orbitNormalAngle ψ 0 = ψ`. -/
@[simp, grind =]
theorem orbitNormalAngle_zero {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) : α.orbitNormalAngle ψ 0 = ψ := by
  rw [orbitNormalAngle_def, Function.iterate_zero_apply, α.psiOfPhi_phiOfPsi]

/-- Incoming line angle along the orbit equals `orbitNormalAngle ψ n - d(orbitNormalAngle ψ n)`. -/
theorem stepAngle_iterate_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) (n : ℕ) :
    α.stepAngle^[n] (α.phiOfPsi ψ) = α.phiOfPsi (α.orbitNormalAngle ψ n) := by
  rw [orbitNormalAngle_def, α.phiOfPsi_psiOfPhi]

/-- Step relation `orbitNormalAngle ψ (n + 1) - d(orbitNormalAngle ψ (n + 1)) =
orbitNormalAngle ψ n + d(orbitNormalAngle ψ n)`. -/
theorem orbitNormalAngle_succ {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (ψ : ℝ) (n : ℕ) :
    α.orbitNormalAngle ψ (n + 1) - α.angleProfile (α.orbitNormalAngle ψ (n + 1)) =
      α.orbitNormalAngle ψ n + α.angleProfile (α.orbitNormalAngle ψ n) := by
  rw [α.sub_angleProfile_eq, α.add_angleProfile_eq, ← α.stepAngle_iterate_eq,
    ← α.stepAngle_iterate_eq, Function.iterate_succ_apply']

/-- For centrally symmetric `γ`, `orbitNormalAngle ψ (n + 2) = orbitNormalAngle ψ n + π`. -/
theorem orbitNormalAngle_add_two {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) (n : ℕ) :
    α.orbitNormalAngle ψ (n + 2) = α.orbitNormalAngle ψ n + Real.pi := by
  rw [orbitNormalAngle_def, add_comm n 2, Function.iterate_add_apply,
    α.iterate_two_stepAngle hcs, α.psiOfPhi_add_pi hcs, ← orbitNormalAngle_def]

/-- **Theorem `\label{4-periodic}`, item (A)**: the four reflection vertices
`P_k = γ.point (orbitNormalAngle ψ k)` (`k = 0, 1, 2, 3`) form a central parallelogram:
`P₂ = -P₀`, `P₃ = -P₁`, and `P₁ - P₀ = P₂ - P₃`. -/
theorem orbit_vertices_parallelogram {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    γ.point (α.orbitNormalAngle ψ 2) = -γ.point (α.orbitNormalAngle ψ 0) ∧
      γ.point (α.orbitNormalAngle ψ 3) = -γ.point (α.orbitNormalAngle ψ 1) ∧
      γ.point (α.orbitNormalAngle ψ 1) - γ.point (α.orbitNormalAngle ψ 0) =
        γ.point (α.orbitNormalAngle ψ 2) - γ.point (α.orbitNormalAngle ψ 3) := by
  have hneg := γ.isCentrallySymmetric_iff_point_add_pi_eq_neg.mp hcs
  have h2 : γ.point (α.orbitNormalAngle ψ 2) = -γ.point (α.orbitNormalAngle ψ 0) := by
    rw [show α.orbitNormalAngle ψ 2 = α.orbitNormalAngle ψ 0 + Real.pi from
      α.orbitNormalAngle_add_two hcs ψ 0]
    exact hneg (α.orbitNormalAngle ψ 0)
  have h3 : γ.point (α.orbitNormalAngle ψ 3) = -γ.point (α.orbitNormalAngle ψ 1) := by
    rw [show α.orbitNormalAngle ψ 3 = α.orbitNormalAngle ψ 1 + Real.pi from
      α.orbitNormalAngle_add_two hcs ψ 1]
    exact hneg (α.orbitNormalAngle ψ 1)
  refine ⟨h2, h3, ?_⟩; rw [h2, h3]; abel

/-- **Theorem `\label{4-periodic}`, item (B)**: for centrally symmetric `γ`, consecutive outer
normal angles advance by `π / 2`. -/
theorem orbitNormalAngle_one_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    α.orbitNormalAngle ψ 1 = ψ + Real.pi / 2 := by
  set ψ₁ := α.orbitNormalAngle ψ 1
  set ψ₂ := α.orbitNormalAngle ψ 2
  have hψ₂ : ψ₂ = ψ + Real.pi := by
    rw [show ψ₂ = α.orbitNormalAngle ψ (0 + 2) from rfl, α.orbitNormalAngle_add_two hcs ψ 0,
      α.orbitNormalAngle_zero]
  have hφ1 : ψ₁ - α.angleProfile ψ₁ = ψ + α.angleProfile ψ := by
    simpa using α.orbitNormalAngle_succ ψ 0
  have hφ2 : ψ₂ - α.angleProfile ψ₂ = ψ₁ + α.angleProfile ψ₁ := α.orbitNormalAngle_succ ψ 1
  rw [hψ₂, α.angleProfile_periodic_pi hcs ψ] at hφ2; linarith

/-- **Theorem `\label{4-periodic}`, item (B)**: consecutive unit outer normals along an orbit of
`α` are orthogonal, and opposite tangent directions coincide up to sign (forming a rectangle). -/
theorem orthoptic_rectangle {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    ⟪Geometry.unitOuterNormal (α.orbitNormalAngle ψ 0),
        Geometry.unitOuterNormal (α.orbitNormalAngle ψ 1)⟫ = 0 ∧
      ⟪Geometry.unitOuterNormal (α.orbitNormalAngle ψ 1),
        Geometry.unitOuterNormal (α.orbitNormalAngle ψ 2)⟫ = 0 ∧
      Geometry.unitTangent (α.orbitNormalAngle ψ 2) =
        -Geometry.unitTangent (α.orbitNormalAngle ψ 0) ∧
      Geometry.unitTangent (α.orbitNormalAngle ψ 3) =
        -Geometry.unitTangent (α.orbitNormalAngle ψ 1) := by
  have h1 := α.orbitNormalAngle_one_eq hcs ψ
  have h2 : α.orbitNormalAngle ψ 2 = ψ + Real.pi := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, α.orbitNormalAngle_add_two hcs ψ 0, α.orbitNormalAngle_zero]
  have h3 : α.orbitNormalAngle ψ 3 = ψ + Real.pi / 2 + Real.pi := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, α.orbitNormalAngle_add_two hcs ψ 1, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [α.orbitNormalAngle_zero, h1, Geometry.inner_unitOuterNormal_unitOuterNormal]; simp
  · rw [h1, h2, Geometry.inner_unitOuterNormal_unitOuterNormal,
      show ψ + Real.pi - (ψ + Real.pi / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [h2, α.orbitNormalAngle_zero, Geometry.unitTangent_add_pi]
  · rw [h3, h1, Geometry.unitTangent_add_pi]

/-- **Theorem `\label{4-periodic}`, item (C)**: `α.angleProfile ψ ∈ (0, π / 2)` for all `ψ`. -/
theorem angleProfile_mem_Ioo_pi_div_two {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    α.angleProfile ψ ∈ Ioo 0 (Real.pi / 2) := by
  have hφ : α.orbitNormalAngle ψ 1 - α.angleProfile (α.orbitNormalAngle ψ 1) =
      ψ + α.angleProfile ψ := by
    simpa using α.orbitNormalAngle_succ ψ 0
  rw [α.orbitNormalAngle_one_eq hcs ψ] at hφ
  exact ⟨(α.angleProfile_mem_Ioo ψ).1, by linarith [(α.angleProfile_mem_Ioo (ψ + Real.pi / 2)).1]⟩

/-- **Theorem `\label{4-periodic}`, item (C)**:
`α.angleProfile (ψ + π / 2) = π / 2 - α.angleProfile ψ`. -/
theorem angleProfile_quarter_turn {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    α.angleProfile (ψ + Real.pi / 2) = Real.pi / 2 - α.angleProfile ψ := by
  have hφ : α.orbitNormalAngle ψ 1 - α.angleProfile (α.orbitNormalAngle ψ 1) =
      ψ + α.angleProfile ψ := by
    simpa using α.orbitNormalAngle_succ ψ 0
  rw [α.orbitNormalAngle_one_eq hcs ψ] at hφ; linarith

private lemma momentum_matching_step {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    Dynamics.bmMomentumPPrime (γ.h ψ) (deriv γ.h ψ) (α.angleProfile ψ) =
      Dynamics.bmMomentumP (γ.h (ψ + Real.pi / 2)) (deriv γ.h (ψ + Real.pi / 2))
        (α.angleProfile (ψ + Real.pi / 2)) := by
  have heq : α.stepAngle (α.phiOfPsi ψ) = α.phiOfPsi (ψ + Real.pi / 2) := by
    rw [← α.add_angleProfile_eq ψ, ← α.sub_angleProfile_eq (ψ + Real.pi / 2),
      α.angleProfile_quarter_turn hcs ψ]; ring
  have hf1 := congrArg Prod.fst (α.angularToNextSymplectic_angleProfile ψ)
  have hf2 := congrArg Prod.fst (α.angularToSymplectic_angleProfile (ψ + Real.pi / 2))
  simp only [Dynamics.angularToNextSymplectic_apply] at hf1
  simp only [Dynamics.angularToSymplectic_apply] at hf2
  rw [hf1, hf2, heq]

/-- Orthogonal-support identity `γ.h ψ * cos(d ψ) = γ.h (ψ + π / 2) * sin(d ψ)` along `α`. -/
theorem h_mul_cos_eq_h_shift_mul_sin {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    γ.h ψ * Real.cos (α.angleProfile ψ) =
      γ.h (ψ + Real.pi / 2) * Real.sin (α.angleProfile ψ) := by
  have hp1 := α.momentum_matching_step hcs ψ
  have hp2 := α.momentum_matching_step hcs (ψ + Real.pi / 2)
  have hqt := α.angleProfile_quarter_turn hcs ψ
  rw [Dynamics.bmMomentumPPrime_apply, Dynamics.bmMomentumP_apply, hqt,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hp1
  rw [Dynamics.bmMomentumPPrime_apply, Dynamics.bmMomentumP_apply,
    show ψ + Real.pi / 2 + Real.pi / 2 = ψ + Real.pi by ring, hqt,
    α.angleProfile_periodic_pi hcs ψ, hcs ψ, (periodic_deriv_pi hcs) ψ,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hp2
  linarith

/-- Derivative-relation identity `deriv γ.h ψ * sin(d ψ) = -deriv γ.h (ψ + π / 2) * cos(d ψ)`
along `α`. -/
theorem deriv_h_mul_sin_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    deriv γ.h ψ * Real.sin (α.angleProfile ψ) =
      -deriv γ.h (ψ + Real.pi / 2) * Real.cos (α.angleProfile ψ) := by
  have hp1 := α.momentum_matching_step hcs ψ
  rw [Dynamics.bmMomentumPPrime_apply, Dynamics.bmMomentumP_apply,
    α.angleProfile_quarter_turn hcs ψ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hp1
  linarith [α.h_mul_cos_eq_h_shift_mul_sin hcs ψ]

/-- **Theorem `\label{4-periodic}`, item (D)**:
`tan (α.angleProfile ψ) = γ.h ψ / γ.h (ψ + π / 2)`. -/
theorem tan_angleProfile_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    Real.tan (α.angleProfile ψ) = γ.h ψ / γ.h (ψ + Real.pi / 2) := by
  have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψ
  have hcos : Real.cos (α.angleProfile ψ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hd.1, Real.pi_pos], hd.2⟩).ne'
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos (hcs.h_pos (ψ + Real.pi / 2)).ne']
  calc Real.sin (α.angleProfile ψ) * γ.h (ψ + Real.pi / 2)
      = γ.h (ψ + Real.pi / 2) * Real.sin (α.angleProfile ψ) := by ring
    _ = γ.h ψ * Real.cos (α.angleProfile ψ) := (α.h_mul_cos_eq_h_shift_mul_sin hcs ψ).symm

/-- **Theorem `\label{4-periodic}`, item (D)**: `deriv γ.h ψ * tan (α.angleProfile ψ) =
-deriv γ.h (ψ + π / 2)`. -/
theorem deriv_h_mul_tan_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    deriv γ.h ψ * Real.tan (α.angleProfile ψ) = -deriv γ.h (ψ + Real.pi / 2) := by
  have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψ
  have hcos : Real.cos (α.angleProfile ψ) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hd.1, Real.pi_pos], hd.2⟩).ne'
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_eq_iff hcos]
  exact α.deriv_h_mul_sin_eq hcs ψ

/-- **Theorem `\label{4-periodic}`, item (D)** (division form):
`tan (α.angleProfile ψ) = -deriv γ.h (ψ + π / 2) / deriv γ.h ψ` when `deriv γ.h ψ ≠ 0`. -/
theorem tan_angleProfile_eq_neg_div {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) {ψ : ℝ}
    (hdh : deriv γ.h ψ ≠ 0) :
    Real.tan (α.angleProfile ψ) = -deriv γ.h (ψ + Real.pi / 2) / deriv γ.h ψ := by
  rw [← α.deriv_h_mul_tan_angleProfile hcs ψ, mul_div_cancel_left₀ _ hdh]

/-- The constant orthoptic radius `R = √(h(0)² + h(π / 2)²)` of `γ`. -/
noncomputable def orthopticRadius (γ : Geometry.SupportConvexCurve) : ℝ :=
  Real.sqrt (γ.h 0 ^ 2 + γ.h (Real.pi / 2) ^ 2)

/-- Definitional unfolding of `FourPeriodicInvariantCurve.orthopticRadius`. -/
theorem orthopticRadius_def (γ : Geometry.SupportConvexCurve) :
    orthopticRadius γ = Real.sqrt (γ.h 0 ^ 2 + γ.h (Real.pi / 2) ^ 2) := rfl

/-- Strict positivity of `orthopticRadius γ` for centrally symmetric `γ`. -/
theorem orthopticRadius_pos {γ : Geometry.SupportConvexCurve} (hcs : γ.IsCentrallySymmetric) :
    0 < orthopticRadius γ := by
  rw [orthopticRadius_def]
  exact Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos (hcs.h_pos 0))
    (sq_pos_of_pos (hcs.h_pos (Real.pi / 2))))

/-- **Theorem `\label{4-periodic}`, item (D)**: `γ.h ψ ^ 2 + γ.h (ψ + π / 2) ^ 2 = R ^ 2`
for `R = orthopticRadius γ`. -/
theorem h_sq_add_shift_eq_orthopticRadius {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    γ.h ψ ^ 2 + γ.h (ψ + Real.pi / 2) ^ 2 = orthopticRadius γ ^ 2 := by
  let s : ℝ → ℝ := fun t ↦ γ.h t ^ 2 + γ.h (t + Real.pi / 2) ^ 2
  have hs_deriv : ∀ t : ℝ, HasDerivAt s 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ γ.h u ^ 2) (2 * γ.h t * deriv γ.h t) t :=
      (((γ.contDiff_h.differentiable two_ne_zero t).hasDerivAt).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u ↦ γ.h (u + Real.pi / 2) ^ 2)
        (2 * γ.h (t + Real.pi / 2) * deriv γ.h (t + Real.pi / 2)) t :=
      ((((γ.contDiff_h.differentiable two_ne_zero
        (t + Real.pi / 2)).hasDerivAt).comp_add_const t (Real.pi / 2)).pow 2).congr_deriv
        (by ring)
    refine (h1.add h2).congr_deriv ?_
    have hd := α.angleProfile_mem_Ioo_pi_div_two hcs t
    have hcos_pos : 0 < Real.cos (α.angleProfile t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hd.1, Real.pi_pos], hd.2⟩
    have hsin_pos : 0 < Real.sin (α.angleProfile t) :=
      Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2, Real.pi_pos])
    have he1 := α.h_mul_cos_eq_h_shift_mul_sin hcs t
    have he2 := α.deriv_h_mul_sin_eq hcs t
    have hmul : (γ.h t * deriv γ.h t + γ.h (t + Real.pi / 2) * deriv γ.h (t + Real.pi / 2)) *
        (Real.cos (α.angleProfile t) * Real.sin (α.angleProfile t)) = 0 := by
      calc (γ.h t * deriv γ.h t + γ.h (t + Real.pi / 2) * deriv γ.h (t + Real.pi / 2)) *
            (Real.cos (α.angleProfile t) * Real.sin (α.angleProfile t))
          = (γ.h t * Real.cos (α.angleProfile t)) * (deriv γ.h t * Real.sin (α.angleProfile t)) +
            (γ.h (t + Real.pi / 2) * Real.sin (α.angleProfile t)) *
              (deriv γ.h (t + Real.pi / 2) * Real.cos (α.angleProfile t)) := by ring
        _ = (γ.h (t + Real.pi / 2) * Real.sin (α.angleProfile t)) *
              (-deriv γ.h (t + Real.pi / 2) * Real.cos (α.angleProfile t)) +
            (γ.h (t + Real.pi / 2) * Real.sin (α.angleProfile t)) *
              (deriv γ.h (t + Real.pi / 2) * Real.cos (α.angleProfile t)) := by rw [he1, he2]
        _ = 0 := by ring
    have hzero := (mul_eq_zero.mp hmul).resolve_right (mul_pos hcos_pos hsin_pos).ne'
    linarith
  have hs_const := is_const_of_deriv_eq_zero (fun t ↦ (hs_deriv t).differentiableAt)
    (fun t ↦ (hs_deriv t).deriv) ψ 0
  have hs0 : s 0 = orthopticRadius γ ^ 2 := by
    rw [orthopticRadius_def, Real.sq_sqrt (by positivity)]; simp [s]
  exact hs_const.trans hs0

/-- **Corollary `\label{relations1}`**: `γ.h ψ = orthopticRadius γ * sin (α.angleProfile ψ)`. -/
theorem h_eq_orthopticRadius_mul_sin {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    γ.h ψ = orthopticRadius γ * Real.sin (α.angleProfile ψ) := by
  have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψ
  have hsin_pos : 0 < Real.sin (α.angleProfile ψ) :=
    Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2, Real.pi_pos])
  have hrel := α.h_mul_cos_eq_h_shift_mul_sin hcs ψ
  have hpyth := α.h_sq_add_shift_eq_orthopticRadius hcs ψ
  have hcs_pyth : Real.sin (α.angleProfile ψ) ^ 2 + Real.cos (α.angleProfile ψ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hsq : γ.h ψ ^ 2 = (orthopticRadius γ * Real.sin (α.angleProfile ψ)) ^ 2 := by
    have h1 : γ.h ψ ^ 2 * Real.sin (α.angleProfile ψ) ^ 2 +
        (γ.h (ψ + Real.pi / 2) * Real.sin (α.angleProfile ψ)) ^ 2 =
        orthopticRadius γ ^ 2 * Real.sin (α.angleProfile ψ) ^ 2 := by nlinarith
    rw [← hrel] at h1; nlinarith
  have hpos1 : 0 < γ.h ψ := hcs.h_pos ψ
  have hpos2 : 0 < orthopticRadius γ * Real.sin (α.angleProfile ψ) :=
    mul_pos (orthopticRadius_pos hcs) hsin_pos
  nlinarith

/-- **Corollary `\label{relations1}`**:
`γ.h (ψ + π / 2) = orthopticRadius γ * cos (α.angleProfile ψ)`. -/
theorem h_shift_eq_orthopticRadius_mul_cos {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    γ.h (ψ + Real.pi / 2) = orthopticRadius γ * Real.cos (α.angleProfile ψ) := by
  have h := α.h_eq_orthopticRadius_mul_sin hcs (ψ + Real.pi / 2)
  rwa [α.angleProfile_quarter_turn hcs ψ, Real.sin_pi_div_two_sub] at h

/-- **Corollary 2.3 (smoothness of `d`)**: `α.angleProfile` equals
`arctan (γ.h ψ / γ.h (ψ + π / 2))`. -/
theorem angleProfile_eq_arctan {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    α.angleProfile ψ = Real.arctan (γ.h ψ / γ.h (ψ + Real.pi / 2)) := by
  have hd := α.angleProfile_mem_Ioo_pi_div_two hcs ψ
  rw [← α.tan_angleProfile_eq hcs ψ, Real.arctan_tan (by linarith [hd.1, Real.pi_pos])
    (by linarith [hd.2, Real.pi_pos])]

/-- **Corollary 2.3 (smoothness of `d`)**: `ContDiff ℝ 2 α.angleProfile`. -/
theorem contDiff_angleProfile {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    ContDiff ℝ 2 α.angleProfile := by
  rw [show α.angleProfile = fun ψ ↦ Real.arctan (γ.h ψ / γ.h (ψ + Real.pi / 2)) from
    funext (α.angleProfile_eq_arctan hcs)]
  have hh2 : ContDiff ℝ 2 γ.h := γ.contDiff_h
  have hsh : ContDiff ℝ 2 (fun ψ : ℝ ↦ γ.h (ψ + Real.pi / 2)) :=
    hh2.comp (contDiff_id.add contDiff_const)
  exact (hh2.div hsh fun ψ ↦ (hcs.h_pos (ψ + Real.pi / 2)).ne').arctan

/-- Strict derivative bound `|deriv α.angleProfile ψ| < 1` for centrally symmetric `γ`. -/
theorem abs_deriv_angleProfile_lt_one {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    |deriv α.angleProfile ψ| < 1 := by
  have hd2 : ContDiff ℝ 2 α.angleProfile := α.contDiff_angleProfile hcs
  have hdiff_d : Differentiable ℝ α.angleProfile :=
    (hd2.of_le one_le_two).differentiable one_ne_zero
  have hdiff_d' : Differentiable ℝ (deriv α.angleProfile) :=
    ((contDiff_succ_iff_deriv.mp hd2).2.2).differentiable one_ne_zero
  have hmono_sub : Monotone (fun t ↦ t - α.angleProfile t) := fun t₁ t₂ hle ↦ by
    simp only [α.sub_angleProfile_eq]; exact α.strictMono_phiOfPsi.monotone hle
  have hmono_add : Monotone (fun t ↦ t + α.angleProfile t) := fun t₁ t₂ hle ↦ by
    simp only [α.add_angleProfile_eq]
    exact (α.strictMono_stepAngle.comp α.strictMono_phiOfPsi).monotone hle
  have hle_one : ∀ t : ℝ, |deriv α.angleProfile t| ≤ 1 := fun t ↦ by
    have hsub_nn : 0 ≤ 1 - deriv α.angleProfile t :=
      ((hasDerivAt_id t).sub (hdiff_d t).hasDerivAt).deriv ▸
        hmono_sub.deriv_nonneg (x := t)
    have hadd_nn : 0 ≤ 1 + deriv α.angleProfile t :=
      ((hasDerivAt_id t).add (hdiff_d t).hasDerivAt).deriv ▸
        hmono_add.deriv_nonneg (x := t)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hρ_formula : ∀ t : ℝ,
      γ.radiusOfCurvature t =
        orthopticRadius γ *
          (Real.cos (α.angleProfile t) * deriv (deriv α.angleProfile) t +
            Real.sin (α.angleProfile t) * (1 - deriv α.angleProfile t ^ 2)) := fun t ↦ by
    have h1 : ∀ u, HasDerivAt γ.h (orthopticRadius γ * Real.cos (α.angleProfile u) *
        deriv α.angleProfile u) u := fun u ↦ by
      rw [show γ.h = fun x ↦ orthopticRadius γ * Real.sin (α.angleProfile x) from
        funext (α.h_eq_orthopticRadius_mul_sin hcs)]
      exact (((Real.hasDerivAt_sin (α.angleProfile u)).comp u
        (hdiff_d u).hasDerivAt).const_mul (orthopticRadius γ)).congr_deriv (by ring)
    have hd1 : deriv γ.h = fun u ↦
        orthopticRadius γ * (Real.cos (α.angleProfile u) * deriv α.angleProfile u) :=
      funext fun u ↦ by rw [(h1 u).deriv]; ring
    have h2 : HasDerivAt (deriv γ.h)
        (orthopticRadius γ * (Real.cos (α.angleProfile t) * deriv (deriv α.angleProfile) t -
          Real.sin (α.angleProfile t) * deriv α.angleProfile t ^ 2)) t := by
      rw [hd1]
      have hcos : HasDerivAt (fun u ↦ Real.cos (α.angleProfile u))
          (-Real.sin (α.angleProfile t) * deriv α.angleProfile t) t :=
        (Real.hasDerivAt_cos (α.angleProfile t)).comp t (hdiff_d t).hasDerivAt
      refine ((hcos.mul (hdiff_d' t).hasDerivAt).const_mul (orthopticRadius γ)).congr_deriv ?_
      change orthopticRadius γ * (-Real.sin (α.angleProfile t) * deriv α.angleProfile t *
          deriv α.angleProfile t + Real.cos (α.angleProfile t) * deriv (deriv α.angleProfile) t) =
        orthopticRadius γ * (Real.cos (α.angleProfile t) * deriv (deriv α.angleProfile) t -
          Real.sin (α.angleProfile t) * deriv α.angleProfile t ^ 2)
      ring
    rw [γ.radiusOfCurvature_apply, α.h_eq_orthopticRadius_mul_sin hcs t, h2.deriv]; ring
  by_contra hnot; push Not at hnot
  have heq1 : |deriv α.angleProfile ψ| = 1 := le_antisymm (hle_one ψ) hnot
  have hsq1 : deriv α.angleProfile ψ ^ 2 = 1 := by
    rcases eq_or_eq_neg_of_abs_eq heq1 with h | h <;> rw [h] <;> ring
  have hdd_zero : deriv (deriv α.angleProfile) ψ = 0 := by
    have hmax : IsMaxOn (fun t ↦ (deriv α.angleProfile t) ^ 2) univ ψ := fun t _ ↦ by
      have ht := abs_le.mp (hle_one t)
      have hsq_le : deriv α.angleProfile t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      change deriv α.angleProfile t ^ 2 ≤ deriv α.angleProfile ψ ^ 2
      linarith [hsq1]
    have hd_sq : HasDerivAt (fun t ↦ (deriv α.angleProfile t) ^ 2)
        (2 * deriv α.angleProfile ψ * deriv (deriv α.angleProfile) ψ) ψ :=
      ((hdiff_d' ψ).hasDerivAt.pow 2).congr_deriv (by ring)
    have hzero := (hmax.isLocalMax (by simp)).hasDerivAt_eq_zero hd_sq
    have hne : 2 * deriv α.angleProfile ψ ≠ 0 := by
      rcases eq_or_eq_neg_of_abs_eq heq1 with h | h <;> rw [h] <;> norm_num
    exact (mul_eq_zero.mp hzero).resolve_left hne
  have hρ_val := hρ_formula ψ
  rw [hdd_zero] at hρ_val
  have h0 : γ.radiusOfCurvature ψ = 0 := by
    rw [hρ_val, mul_zero, zero_add]
    have h1sub : 1 - deriv α.angleProfile ψ ^ 2 = 0 := by linarith [hsq1]
    rw [h1sub, mul_zero, mul_zero]
  exact absurd h0 (γ.radiusOfCurvature_pos ψ).ne'

/-- Along `α`, `phiOfPsi` is a `C¹` diffeomorphism (`ContDiff ℝ 1 α.phiOfPsi` and `deriv > 0`). -/
theorem contDiff_phiOfPsi {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    ContDiff ℝ 1 α.phiOfPsi ∧ ∀ ψ : ℝ, 0 < deriv α.phiOfPsi ψ := by
  have hd1 : ContDiff ℝ 1 α.angleProfile := (α.contDiff_angleProfile hcs).of_le one_le_two
  have hsub : α.phiOfPsi = fun ψ ↦ ψ - α.angleProfile ψ :=
    funext fun ψ ↦ (α.sub_angleProfile_eq ψ).symm
  refine ⟨by rw [hsub]; exact contDiff_id.sub hd1, fun ψ ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ α.angleProfile ψ := (hd1.differentiable one_ne_zero) ψ
  have hd_val : HasDerivAt α.phiOfPsi (1 - deriv α.angleProfile ψ) ψ := by
    rw [hsub]; exact (hasDerivAt_id ψ).sub hdiff.hasDerivAt
  rw [hd_val.deriv]; linarith [(abs_lt.mp (α.abs_deriv_angleProfile_lt_one hcs ψ)).2]

/-- **Corollary 2.3 (smoothness of `α`)**: `ContDiff ℝ 1 α.pα` when `γ` is centrally symmetric. -/
theorem contDiff_pα {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) : ContDiff ℝ 1 α.pα := by
  have hd1 : ContDiff ℝ 1 α.angleProfile := (α.contDiff_angleProfile hcs).of_le one_le_two
  have h_eq : ∀ ψ : ℝ, α.pα (α.phiOfPsi ψ) =
      (Dynamics.angularToSymplectic γ.h (ψ, α.angleProfile ψ)).1 := fun ψ ↦ by
    rw [α.angularToSymplectic_angleProfile]
  obtain ⟨hφ_cd, hφ_pos⟩ := α.contDiff_phiOfPsi hcs
  rw [contDiff_iff_contDiffAt]
  intro φ
  set ψ := α.psiOfPhi φ
  have hφ_at : α.phiOfPsi ψ = φ := α.phiOfPsi_psiOfPhi φ
  have hd_at : HasDerivAt α.phiOfPsi (deriv α.phiOfPsi ψ) ψ :=
    ((hφ_cd.differentiable one_ne_zero) ψ).hasDerivAt
  have hne : deriv α.phiOfPsi ψ ≠ 0 := (hφ_pos ψ).ne'
  have h_inv_at : ContDiffAt ℝ 1 α.psiOfPhi φ := by
    have hca := hφ_cd.contDiffAt (x := ψ)
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv α.phiOfPsi ψ) hne)
    have hf : HasFDerivAt α.phiOfPsi (f' : ℝ →L[ℝ] ℝ) ψ := hd_at
    have hstrict := hca.hasStrictFDerivAt hf one_ne_zero
    have hloc := hca.to_localInverse hf one_ne_zero
    have hev : α.psiOfPhi =ᶠ[𝓝 φ] hca.localInverse hf one_ne_zero := by
      have hright : ∀ᶠ x in 𝓝 (α.phiOfPsi ψ),
          α.phiOfPsi (hca.localInverse hf one_ne_zero x) = x :=
        hstrict.eventually_right_inverse
      rw [hφ_at] at hright
      filter_upwards [hright] with x hx
      have hinv := congrArg α.psiOfPhi hx
      change α.psiOfPhi (α.phiOfPsi (hca.localInverse hf one_ne_zero x)) = α.psiOfPhi x at hinv
      rw [α.psiOfPhi_phiOfPsi] at hinv
      exact hinv.symm
    rw [← hφ_at]
    exact hloc.congr_of_eventuallyEq (hφ_at ▸ hev)
  have h_prof_at : ContDiffAt ℝ 1 (α.angleProfile ∘ α.psiOfPhi) φ := by
    have hcd_prof : ContDiffAt ℝ 1 α.angleProfile (α.psiOfPhi φ) := hd1.contDiffAt
    exact hcd_prof.comp φ h_inv_at
  have h_ang_at : ContDiffAt ℝ 1 (fun x ↦ (α.psiOfPhi x, α.angleProfile (α.psiOfPhi x))) φ :=
    h_inv_at.prodMk h_prof_at
  have hcomp : ContDiffAt ℝ 1
      (fun x ↦
        (Dynamics.angularToSymplectic γ.h (α.psiOfPhi x, α.angleProfile (α.psiOfPhi x))).1)
      φ :=
    contDiff_fst.contDiffAt.comp φ
      ((Dynamics.contDiff_angularToSymplectic γ.contDiff_h).contDiffAt.comp φ h_ang_at)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  change α.pα x =
    (Dynamics.angularToSymplectic γ.h (α.psiOfPhi x, α.angleProfile (α.psiOfPhi x))).1
  rw [← h_eq (α.psiOfPhi x), α.phiOfPsi_psiOfPhi]

/-- Tangent invariance along `α`: differentiating `T(pα φ, φ) = (pα (stepAngle φ), stepAngle φ)`
shows that `(deriv α.pα φ, 1)` is mapped by `DT(pα φ, φ)` to
`deriv α.stepAngle φ • (deriv α.pα (α.stepAngle φ), 1)` with
`deriv α.stepAngle φ = (1 + deriv α.angleProfile ψ) / (1 - deriv α.angleProfile ψ) > 0`. -/
theorem tangent_invariant {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (φ : ℝ) :
    let ψ := α.psiOfPhi φ
    fderiv ℝ (Dynamics.billiardMap γ.h) (α.pα φ, φ) (deriv α.pα φ, 1) =
        deriv α.stepAngle φ • (deriv α.pα (α.stepAngle φ), 1) ∧
      deriv α.stepAngle φ =
        (1 + deriv α.angleProfile ψ) / (1 - deriv α.angleProfile ψ) ∧
      0 < deriv α.stepAngle φ := by
  have hd1 : ContDiff ℝ 1 α.angleProfile := (α.contDiff_angleProfile hcs).of_le one_le_two
  have hp1 : ContDiff ℝ 1 α.pα := α.contDiff_pα hcs
  have hdiff_d : DifferentiableAt ℝ α.angleProfile (α.psiOfPhi φ) :=
    (hd1.differentiable one_ne_zero) (α.psiOfPhi φ)
  have hdiff_p : DifferentiableAt ℝ α.pα φ := (hp1.differentiable one_ne_zero) φ
  have hdiff_p1 : DifferentiableAt ℝ α.pα (α.stepAngle φ) :=
    (hp1.differentiable one_ne_zero) (α.stepAngle φ)
  have hdiff_T : DifferentiableAt ℝ (Dynamics.billiardMap γ.h) (α.pα φ, φ) :=
    ((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      ((Dynamics.isOpen_billiardPhaseSpace γ.continuous_h).mem_nhds
        (α.mem_phaseSpace φ))).differentiableAt one_ne_zero
  have hgraph_d : HasDerivAt (fun t : ℝ ↦ (α.pα t, t)) (deriv α.pα φ, (1 : ℝ)) φ :=
    hdiff_p.hasDerivAt.prodMk (hasDerivAt_id φ)
  have hT_comp : HasDerivAt (fun t ↦ Dynamics.billiardMap γ.h (α.pα t, t))
      (fderiv ℝ (Dynamics.billiardMap γ.h) (α.pα φ, φ) (deriv α.pα φ, 1)) φ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (α.pα t, t)) φ hdiff_T.hasFDerivAt hgraph_d
  have hstep_diff : DifferentiableAt ℝ α.stepAngle φ := hT_comp.differentiableAt.snd
  have hrhs_d : HasDerivAt (fun t ↦ (α.pα (α.stepAngle t), α.stepAngle t))
      (deriv α.stepAngle φ • (deriv α.pα (α.stepAngle φ), 1)) φ := by
    have hp1_comp : HasDerivAt (fun t ↦ α.pα (α.stepAngle t))
        (deriv α.pα (α.stepAngle φ) * deriv α.stepAngle φ) φ :=
      HasDerivAt.comp φ hdiff_p1.hasDerivAt hstep_diff.hasDerivAt
    exact (hp1_comp.prodMk hstep_diff.hasDerivAt).congr_deriv (by ext <;> simp [mul_comm])
  have hvec := hT_comp.unique ((funext α.billiardMap_graph) ▸ hrhs_d)
  have hsub_d : HasDerivAt (fun ψ ↦ ψ - α.angleProfile ψ)
      (1 - deriv α.angleProfile (α.psiOfPhi φ)) (α.psiOfPhi φ) :=
    (hasDerivAt_id _).sub hdiff_d.hasDerivAt
  have hadd_d : HasDerivAt (fun ψ ↦ ψ + α.angleProfile ψ)
      (1 + deriv α.angleProfile (α.psiOfPhi φ)) (α.psiOfPhi φ) :=
    (hasDerivAt_id _).add hdiff_d.hasDerivAt
  have hstep_comp : (fun ψ ↦ α.stepAngle (α.phiOfPsi ψ)) = fun ψ ↦ ψ + α.angleProfile ψ :=
    funext fun ψ ↦ (α.add_angleProfile_eq ψ).symm
  have hphi_comp : α.phiOfPsi = fun ψ ↦ ψ - α.angleProfile ψ :=
    funext fun ψ ↦ (α.sub_angleProfile_eq ψ).symm
  have hchain : HasDerivAt (fun ψ ↦ α.stepAngle (α.phiOfPsi ψ))
      (deriv α.stepAngle φ * (1 - deriv α.angleProfile (α.psiOfPhi φ))) (α.psiOfPhi φ) := by
    have hphi_at : HasDerivAt α.phiOfPsi (1 - deriv α.angleProfile (α.psiOfPhi φ))
        (α.psiOfPhi φ) := by rw [hphi_comp]; exact hsub_d
    have hs_at : HasDerivAt α.stepAngle (deriv α.stepAngle φ) (α.phiOfPsi (α.psiOfPhi φ)) := by
      rw [α.phiOfPsi_psiOfPhi]; exact hstep_diff.hasDerivAt
    exact hs_at.comp (α.psiOfPhi φ) hphi_at
  have heq_d := (hstep_comp ▸ hchain).unique hadd_d
  have hbound := abs_lt.mp (α.abs_deriv_angleProfile_lt_one hcs (α.psiOfPhi φ))
  have hdenom_pos : 0 < 1 - deriv α.angleProfile (α.psiOfPhi φ) := by linarith [hbound.2]
  have hnum_pos : 0 < 1 + deriv α.angleProfile (α.psiOfPhi φ) := by linarith [hbound.1]
  have hderiv_eq : deriv α.stepAngle φ =
      (1 + deriv α.angleProfile (α.psiOfPhi φ)) / (1 - deriv α.angleProfile (α.psiOfPhi φ)) :=
    (eq_div_iff hdenom_pos.ne').mpr heq_d
  exact ⟨hvec, hderiv_eq, hderiv_eq ▸ div_pos hnum_pos hdenom_pos⟩

end FourPeriodicInvariantCurve

end Papers.arxiv_2209_12743

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2209_12743.ArclengthHopf
public import Papers.arxiv_2209_12743.ArclengthSymplectic
public import Papers.arxiv_2209_12743.EffectiveRigidity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equivalence of Locally Maximizing Orbits and Section 1 Arclength Rigidity

This module establishes the Section 1 equivalence between the chord-length variational principle
$\mathcal{L}\{s_n\}$ and the $(p, \varphi)$ generating-function variational principle
$\mathcal{S}\{\varphi_n\}$ (Bialy–Tsodikovich Theorem 1.1: $\mathcal{M}_L = \mathcal{M}_S$),
proves the measure-preserving equivalence between `(p, φ)` period strips and `(cos δ, s)` arclength
period strips, lifts the Section 1 effective rigidity and no-conjugate-point theorems to
$\mathcal{M}_L$ and $\{s = \mathrm{const}\}$, and gives concrete circle and ellipse witnesses for
Misha Bialy's paper *Effective rigidity away from the boundary for centrally-symmetric billiards*
(`arXiv:2209.12743`).

## Main declarations

- `isLocallyMaxOrbit_iff_exists_pos_jacobiField`,
  `isLocallyMaxOrbitL_iff_exists_pos_chordJacobiField`,
  `isLocallyMaxOrbitL_iff_isLocallyMaxOrbit`, `locallyMaxSetL_eq_locallyMaxSet`:
  positive Jacobi field characterizations and $\mathcal{M}_L = \mathcal{M}_S$.
- `locallyMaxBetweenRegionL`, `nonMaximizingBetweenRegionL`,
  `volume_image_arclengthBirkhoffCoord_nonMaximizingBetweenRegionL`,
  `volume_arclengthStrip_eq_volume_phaseStrip`: $\mathcal{M}_{\mathcal{B},L}$,
  $\Delta_{\mathcal{B},L}$, and $(\cos\delta, s)$ period-strip measure equivalence.
- `effective_rigidity_isoperimetric_defect_L`, `effective_rigidity_isoperimetric_defect_arclength`,
  `effective_rigidity_isoperimetric_defect_arclengthStrip`,
  `nonMaximizingBetweenRegionL_eq_empty_iff_isCircle`,
  `locallyMaxBetweenRegionL_eq_betweenRegion_iff_isCircle`,
  `not_hasNoArclengthConjugatePoints_betweenRegion_of_not_isCircle`,
  `exists_arclength_conjugate_point_in_betweenRegion_of_not_isCircle`: Section 1 main theorems.
- `circle_nonMaximizingBetweenRegionL_eq_empty`,
  `ellipse_nonMaximizingBetweenRegionL_nonempty_of_ne`,
  `ellipse_exists_arclength_conjugate_point_of_ne`: concrete circle and ellipse witnesses.
-/

public section

namespace Papers.arxiv_2209_12743

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

/-! ### Part 1: Bialy–Tsodikovich Theorem 1.1 and `M_L = M_S` -/

/-- A point `z` generates a locally maximizing `S`-orbit iff `z ∈ Dynamics.billiardPhaseSpace γ.h`
and its orbit carries a strictly positive discrete $S$-Jacobi field `u`. -/
theorem isLocallyMaxOrbit_iff_exists_pos_jacobiField (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} :
    Dynamics.IsLocallyMaxOrbit γ.h z ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h ∧
        ∃ u : ℤ → ℝ, (∀ n : ℤ, 0 < u n) ∧ Dynamics.IsJacobiField γ.h z u := by
  refine ⟨fun hz ↦ ⟨hz.1, exists_pos_jacobiField_of_isLocallyMaxOrbit γ hz⟩, ?_⟩
  rintro ⟨hzP, u, hu_pos, hu_jac⟩
  exact Dynamics.isLocallyMaxOrbit_of_forall_jacobiQuadForm_neg
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP
    fun M K hK v hv ↦ Dynamics.jacobiQuadForm_neg_of_pos_jacobiField
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP hu_jac hu_pos M hK hv

/-- A point `z` generates a locally maximizing `L`-orbit iff `z ∈ Dynamics.billiardPhaseSpace γ.h`
and its orbit carries a strictly positive discrete $L$-Jacobi field `w`. -/
theorem isLocallyMaxOrbitL_iff_exists_pos_chordJacobiField (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} :
    IsLocallyMaxOrbitL γ z ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h ∧
        ∃ w : ℤ → ℝ, (∀ n : ℤ, 0 < w n) ∧ IsChordJacobiField γ z w := by
  refine ⟨fun hz ↦ ⟨hz.1, exists_pos_chordJacobiField_of_isLocallyMaxOrbitL γ hz⟩, ?_⟩
  rintro ⟨hzP, w, hw_pos, hw_jac⟩
  exact isLocallyMaxOrbitL_of_forall_chordJacobiQuadForm_neg hzP
    fun M K hK v hv ↦ chordJacobiQuadForm_neg_of_pos_chordJacobiField hzP hw_jac hw_pos M hK hv

private noncomputable def tangentOrbitPos (γ : Geometry.SupportConvexCurve)
    (z V₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => V₀
  | k + 1 => fderiv ℝ (Dynamics.billiardMap γ.h) (Dynamics.billiardOrbit γ.h z k)
      (tangentOrbitPos γ z V₀ k)

private noncomputable def tangentOrbitNeg (γ : Geometry.SupportConvexCurve)
    (z V₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => V₀
  | k + 1 => fderiv ℝ (Dynamics.billiardMapInv γ.h) (Dynamics.billiardOrbit γ.h z (-(k : ℤ)))
      (tangentOrbitNeg γ z V₀ k)

private noncomputable def tangentOrbit (γ : Geometry.SupportConvexCurve)
    (z V₀ : ℝ × ℝ) (n : ℤ) : ℝ × ℝ :=
  if 0 ≤ n then tangentOrbitPos γ z V₀ n.toNat else tangentOrbitNeg γ z V₀ (-n).toNat

private lemma fderiv_billiardMap_comp_billiardMapInv (γ : Geometry.SupportConvexCurve)
    {y : ℝ × ℝ} (hy : y ∈ Dynamics.billiardPhaseSpace γ.h) (v : ℝ × ℝ) :
    fderiv ℝ (Dynamics.billiardMap γ.h) (Dynamics.billiardMapInv γ.h y)
      (fderiv ℝ (Dynamics.billiardMapInv γ.h) y v) = v := by
  have hopen := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  have hy' : Dynamics.billiardMapInv γ.h y ∈ Dynamics.billiardPhaseSpace γ.h :=
    (Dynamics.bijOn_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hy
  have hT : HasFDerivAt (Dynamics.billiardMap γ.h)
      (fderiv ℝ (Dynamics.billiardMap γ.h) (Dynamics.billiardMapInv γ.h y))
      (Dynamics.billiardMapInv γ.h y) :=
    (((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hopen.mem_nhds hy')).differentiableAt one_ne_zero).hasFDerivAt
  have hTi : HasFDerivAt (Dynamics.billiardMapInv γ.h)
      (fderiv ℝ (Dynamics.billiardMapInv γ.h) y) y :=
    (((Dynamics.contDiffOn_billiardMapInv γ.contDiff_h γ.periodic_h
      γ.radiusOfCurvature_pos).contDiffAt (hopen.mem_nhds hy)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hid : (fun x ↦ Dynamics.billiardMap γ.h (Dynamics.billiardMapInv γ.h x)) =ᶠ[𝓝 y] id := by
    filter_upwards [hopen.mem_nhds hy] with x hx
    exact Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hx
  have hcomp := (hT.comp y hTi).unique ((hasFDerivAt_id y).congr_of_eventuallyEq hid)
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomp v

private lemma tangentOrbit_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (V₀ : ℝ × ℝ) (n : ℤ) :
    tangentOrbit γ z V₀ (n + 1) =
      fderiv ℝ (Dynamics.billiardMap γ.h) (Dynamics.billiardOrbit γ.h z n)
        (tangentOrbit γ z V₀ n) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    dsimp only [tangentOrbit]; split_ifs <;> try omega
    rw [Int.toNat_natCast, show ((k : ℤ) + 1).toNat = k + 1 by omega]; rfl
  · obtain ⟨m, hm1, hm⟩ : ∃ m : ℕ, n + 1 = -(m : ℤ) ∧ n = -((m + 1 : ℕ) : ℤ) :=
      ⟨(-(n + 1)).toNat, by omega, by omega⟩
    have hsucc : tangentOrbit γ z V₀ (n + 1) = tangentOrbitNeg γ z V₀ m := by
      rw [hm1]; rcases m with _ | m'
      · simp [tangentOrbit, tangentOrbitPos, tangentOrbitNeg]
      · dsimp only [tangentOrbit]; split_ifs <;> try omega
        rw [show (- -((m' + 1 : ℕ) : ℤ)).toNat = m' + 1 by omega]
    have hcurr : tangentOrbit γ z V₀ n =
        fderiv ℝ (Dynamics.billiardMapInv γ.h) (Dynamics.billiardOrbit γ.h z (n + 1))
          (tangentOrbit γ z V₀ (n + 1)) := by
      rw [hsucc, hm1]; conv_lhs => rw [hm]; dsimp only [tangentOrbit]
      split_ifs <;> try omega
      rw [show (- -((m + 1 : ℕ) : ℤ)).toNat = m + 1 by omega]; rfl
    have hinv : Dynamics.billiardMapInv γ.h (Dynamics.billiardOrbit γ.h z (n + 1)) =
        Dynamics.billiardOrbit γ.h z n := by
      simpa [add_sub_cancel_right] using (Dynamics.billiardOrbit_sub_one
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz (n + 1)).symm
    rw [hcurr, ← hinv, fderiv_billiardMap_comp_billiardMapInv γ
      (Dynamics.billiardOrbit_mem_phaseSpace
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz (n + 1))]

private lemma eq_of_isChordJacobiField (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) {w₁ w₂ : ℤ → ℝ}
    (hw₁ : IsChordJacobiField γ z w₁) (hw₂ : IsChordJacobiField γ z w₂)
    (h0 : w₁ 0 = w₂ 0) (h1 : w₁ 1 = w₂ 1) (n : ℤ) : w₁ n = w₂ n := by
  have hpos : ∀ k : ℕ, w₁ k = w₂ k ∧ w₁ ((k : ℤ) + 1) = w₂ ((k : ℤ) + 1) := by
    intro k; induction k with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using ih.2, ?_⟩
      have he₁ := hw₁ ((k : ℤ) + 1); have he₂ := hw₂ ((k : ℤ) + 1)
      have hsub : (k : ℤ) + 1 - 1 = k := by ring
      have hadd : (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hsub, hadd, ih.1, ih.2] at he₁; rw [hsub, hadd] at he₂
      exact mul_left_cancel₀ (chordJacobiOff_pos γ hz ((k : ℤ) + 1)).ne' (by linarith)
  have hneg : ∀ k : ℕ, w₁ (-(k : ℤ)) = w₂ (-(k : ℤ)) ∧ w₁ (-(k : ℤ) + 1) = w₂ (-(k : ℤ) + 1) := by
    intro k; induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      have hk1 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      have hk2 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      refine ⟨?_, by rw [hk2]; exact ih.1⟩
      have he₁ := hw₁ (-(k : ℤ)); have he₂ := hw₂ (-(k : ℤ))
      rw [ih.1, ih.2] at he₁; rw [hk1]
      exact mul_left_cancel₀ (chordJacobiOff_pos γ hz (-(k : ℤ) - 1)).ne' (by linarith)
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; exact (hpos n).1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩; exact (hneg k).1

/-- Full equivalence between locally maximizing orbits for the chord-length functional `L` and
locally maximizing orbits for the $(p, \varphi)$ generating function `S` (Bialy–Tsodikovich
Theorem 1.1): $\mathcal{M}_L = \mathcal{M}_S$. -/
theorem isLocallyMaxOrbitL_iff_isLocallyMaxOrbit (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    IsLocallyMaxOrbitL γ z ↔ Dynamics.IsLocallyMaxOrbit γ.h z := by
  constructor
  · intro hzL
    obtain ⟨hzP, w, hw_pos, hw_jac⟩ := (isLocallyMaxOrbitL_iff_exists_pos_chordJacobiField γ).mp hzL
    let z_ : ℤ → ℝ × ℝ := fun n ↦ Dynamics.billiardOrbit γ.h z n
    have hz_orb : ∀ n : ℤ, z_ n ∈ Dynamics.billiardPhaseSpace γ.h := fun n ↦
      Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP n
    have hz_step : ∀ n : ℤ, Dynamics.billiardMap γ.h (z_ n) = z_ (n + 1) := fun n ↦
      (Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP n).symm
    have hz0 : z_ 0 = z := Dynamics.billiardOrbit_zero γ.h z
    have hsin_pos : ∀ n : ℤ, 0 < Real.sin (Dynamics.angularOfSymplectic γ.h (z_ n)).2 := fun n ↦
      have hδ := (Dynamics.angularToSymplectic_angularOfSymplectic
        γ.contDiff_h γ.radiusOfCurvature_pos (hz_orb n)).1
      Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
    have hℓ_pos : ∀ n : ℤ, 0 < chordStepLength γ (z_ n) := fun n ↦ by
      rw [chordStepLength_apply]; exact (chord_vec_eq_length_smul_unitTangent γ (hz_orb n)).2.2.2.1
    let ψ₀ := (Dynamics.angularOfSymplectic γ.h z).1
    let δm1 := (Dynamics.angularOfSymplectic γ.h (z_ (-1))).2
    let δ₀ := (Dynamics.angularOfSymplectic γ.h z).2
    let δ₁ := (Dynamics.angularOfSymplectic γ.h (z_ 1)).2
    let u₀ := (w (-1) * Real.sin δm1 + w 0 * Real.sin δ₀) / chordStepLength γ (z_ (-1))
    let u₁ := (w 0 * Real.sin δ₀ + w 1 * Real.sin δ₁) / chordStepLength γ z
    have hu_sum : u₀ + u₁ = 2 * γ.curvature ψ₀ * w 0 := by
      have hj0 := hw_jac 0
      rw [show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring,
        chordJacobiOff_apply, chordJacobiDiag_apply, chordJacobiOff_apply] at hj0
      change chordL12 γ (z_ (-1)) * w (-1) + (chordL22 γ (z_ (-1)) + chordL11 γ (z_ 0)) * w 0 +
          chordL12 γ (z_ 0) * w 1 = 0 at hj0
      have hTm1 : Dynamics.billiardMap γ.h (z_ (-1)) = z := by simpa [hz0] using hz_step (-1)
      have hT0 : Dynamics.billiardMap γ.h z = z_ 1 := by simpa [hz0] using hz_step 0
      rw [hz0, chordL12_apply, chordL22_apply, chordL11_apply, chordL12_apply, hTm1, hT0] at hj0
      change (Real.sin δm1 * Real.sin δ₀ / chordStepLength γ (z_ (-1))) * w (-1) +
          ((Real.sin δ₀ ^ 2 / chordStepLength γ (z_ (-1)) - γ.curvature ψ₀ * Real.sin δ₀) +
            (Real.sin δ₀ ^ 2 / chordStepLength γ z - γ.curvature ψ₀ * Real.sin δ₀)) * w 0 +
          (Real.sin δ₀ * Real.sin δ₁ / chordStepLength γ z) * w 1 = 0 at hj0
      have hfact : Real.sin δ₀ * (u₀ + u₁ - 2 * γ.curvature ψ₀ * w 0) = 0 := by
        have hℓm1 := (hℓ_pos (-1)).ne'
        have hℓ0 : chordStepLength γ z ≠ 0 := by simpa [hz0] using (hℓ_pos 0).ne'
        dsimp only [u₀, u₁]; rw [← hj0]; field_simp [hℓm1, hℓ0]; ring
      linarith [(mul_eq_zero.mp hfact).resolve_left (by simpa [hz0] using (hsin_pos 0).ne')]
    let V₀ : ℝ × ℝ := (-Dynamics.billiardS11 γ.h z * u₀ - Dynamics.billiardS12 γ.h z * u₁, u₀)
    let V := tangentOrbit γ z V₀
    have hV_step : ∀ n : ℤ, V (n + 1) = fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n) :=
      tangentOrbit_step γ hzP V₀
    have hV0 : V 0 = V₀ := by simp [V, tangentOrbit, tangentOrbitPos]
    have hDT0_snd : (fderiv ℝ (Dynamics.billiardMap γ.h) z V₀).2 = u₁ := by
      rw [Dynamics.fderiv_billiardMap_snd γ.contDiff_h γ.radiusOfCurvature_pos hzP V₀]
      have hb_ne := (Dynamics.billiardS12_pos γ.contDiff_h γ.radiusOfCurvature_pos hzP).ne'
      dsimp only [V₀]; field_simp [hb_ne]; ring
    let w' : ℤ → ℝ := fun n ↦ fderiv ℝ (arclengthCoord γ) (z_ n) (V n)
    have hw'0 : w' 0 = w 0 := by
      have hds := (hasFDerivAt_arclengthCoord γ hzP).2 V₀
      change fderiv ℝ (arclengthCoord γ) z V₀ =
        γ.radiusOfCurvature ψ₀ / 2 * (V₀.2 + (fderiv ℝ (Dynamics.billiardMap γ.h) z V₀).2) at hds
      have hV0_snd : V₀.2 = u₀ := rfl
      rw [show w' 0 = fderiv ℝ (arclengthCoord γ) z V₀ by simp [w', hV0, hz0], hds, hV0_snd,
        hDT0_snd, hu_sum, γ.curvature_apply]
      field_simp [(γ.radiusOfCurvature_pos ψ₀).ne']
    have hw'1 : w' 1 = w 1 := by
      have hbr := chordStepLength_mul_fderiv_billiardMap_snd γ hzP V₀
      have hz1 : Dynamics.billiardMap γ.h z = z_ 1 := by simpa [hz0] using hz_step 0
      have hV1 : fderiv ℝ (Dynamics.billiardMap γ.h) z V₀ = V 1 := by
        simpa [hz0, hV0] using (hV_step 0).symm
      rw [hDT0_snd, hz1, hV1] at hbr
      change chordStepLength γ z * u₁ =
        fderiv ℝ (arclengthCoord γ) z V₀ * Real.sin δ₀ + w' 1 * Real.sin δ₁ at hbr
      have hds0 : fderiv ℝ (arclengthCoord γ) z V₀ = w 0 := by simpa [w', hV0, hz0] using hw'0
      have hℓ0 : chordStepLength γ z ≠ 0 := by simpa [hz0] using (hℓ_pos 0).ne'
      have hlhs : chordStepLength γ z * u₁ = w 0 * Real.sin δ₀ + w 1 * Real.sin δ₁ := by
        dsimp only [u₁]; exact mul_div_cancel₀ _ hℓ0
      rw [hds0, hlhs] at hbr
      exact mul_right_cancel₀ (hsin_pos 1).ne' (by linarith)
    have hw'_eq : ∀ n : ℤ, w' n = w n := eq_of_isChordJacobiField γ hzP
      (isChordJacobiField_of_tangentOrbit hzP hV_step) hw_jac hw'0 hw'1
    have hV_snd_pos : ∀ m : ℤ, 0 < (V m).2 := fun m ↦ by
      set n := m - 1
      have hbr := chordStepLength_mul_fderiv_billiardMap_snd γ (hz_orb n) (V n)
      rw [hz_step n, ← hV_step n] at hbr
      change chordStepLength γ (z_ n) * (V (n + 1)).2 =
        w' n * Real.sin (Dynamics.angularOfSymplectic γ.h (z_ n)).2 +
          w' (n + 1) * Real.sin (Dynamics.angularOfSymplectic γ.h (z_ (n + 1))).2 at hbr
      rw [hw'_eq n, hw'_eq (n + 1)] at hbr
      have hrhs : 0 < chordStepLength γ (z_ n) * (V (n + 1)).2 := by
        rw [hbr]; exact add_pos (mul_pos (hw_pos n) (hsin_pos n)) (mul_pos (hw_pos _) (hsin_pos _))
      rw [show n + 1 = m by ring] at hrhs
      exact pos_of_mul_pos_right hrhs (hℓ_pos n).le
    exact (isLocallyMaxOrbit_iff_exists_pos_jacobiField γ).mpr ⟨hzP, _, hV_snd_pos,
      Dynamics.isJacobiField_of_tangentOrbit
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP hV_step⟩
  · intro hzS
    obtain ⟨hzP, u, hu_pos, hu_jac⟩ := (isLocallyMaxOrbit_iff_exists_pos_jacobiField γ).mp hzS
    let z_ : ℤ → ℝ × ℝ := fun n ↦ Dynamics.billiardOrbit γ.h z n
    have hz_orb : ∀ n : ℤ, z_ n ∈ Dynamics.billiardPhaseSpace γ.h := fun n ↦
      Dynamics.billiardOrbit_mem_phaseSpace γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP n
    let V : ℤ → ℝ × ℝ := fun n ↦
      (-Dynamics.billiardS11 γ.h (z_ n) * u n - Dynamics.billiardS12 γ.h (z_ n) * u (n + 1), u n)
    have hV_step : ∀ n : ℤ, V (n + 1) = fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n) := by
      intro n
      obtain ⟨hgen1, hgen2⟩ := Dynamics.fderiv_billiardMap_generating
        γ.contDiff_h γ.radiusOfCurvature_pos (hz_orb n) (V n)
      have hsnd : (fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n)).2 = u (n + 1) := by
        change (-Dynamics.billiardS11 γ.h (z_ n) * u n -
            Dynamics.billiardS12 γ.h (z_ n) * u (n + 1)) =
          -Dynamics.billiardS11 γ.h (z_ n) * u n -
            Dynamics.billiardS12 γ.h (z_ n) * (fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n)).2
          at hgen1
        exact mul_left_cancel₀ (Dynamics.billiardS12_pos
          γ.contDiff_h γ.radiusOfCurvature_pos (hz_orb n)).ne' (by linarith)
      have hfst : (fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n)).1 =
          -Dynamics.billiardS11 γ.h (z_ (n + 1)) * u (n + 1) -
            Dynamics.billiardS12 γ.h (z_ (n + 1)) * u (n + 1 + 1) := by
        have hj := hu_jac (n + 1)
        simp only [Dynamics.jacobiOff_apply, Dynamics.jacobiDiag_apply,
          show n + 1 - 1 = n by ring] at hj
        change Dynamics.billiardS12 γ.h (z_ n) * u n +
            (Dynamics.billiardS22 γ.h (z_ n) + Dynamics.billiardS11 γ.h (z_ (n + 1))) * u (n + 1) +
            Dynamics.billiardS12 γ.h (z_ (n + 1)) * u (n + 1 + 1) = 0 at hj
        change (fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n)).1 =
          Dynamics.billiardS12 γ.h (z_ n) * u n + Dynamics.billiardS22 γ.h (z_ n) *
            (fderiv ℝ (Dynamics.billiardMap γ.h) (z_ n) (V n)).2 at hgen2
        rw [hsnd] at hgen2; linarith
      exact Prod.ext hfst.symm hsnd.symm
    let w : ℤ → ℝ := fun n ↦ fderiv ℝ (arclengthCoord γ) (z_ n) (V n)
    have hw_pos : ∀ n : ℤ, 0 < w n := fun n ↦ by
      have hw_eq : w n = (γ.radiusOfCurvature (Dynamics.angularOfSymplectic γ.h (z_ n)).1 / 2) *
          (u n + u (n + 1)) := by
        change fderiv ℝ (arclengthCoord γ) (z_ n) (V n) = _
        rw [(hasFDerivAt_arclengthCoord γ (hz_orb n)).2 (V n), ← hV_step n]
      rw [hw_eq]
      exact mul_pos (div_pos (γ.radiusOfCurvature_pos _) zero_lt_two)
        (add_pos (hu_pos n) (hu_pos _))
    exact (isLocallyMaxOrbitL_iff_exists_pos_chordJacobiField γ).mpr
      ⟨hzP, w, hw_pos, isChordJacobiField_of_tangentOrbit hzP hV_step⟩

/-- Set equality $\mathcal{M}_L = \mathcal{M}_S$ of locally maximizing billiard orbits. -/
theorem locallyMaxSetL_eq_locallyMaxSet (γ : Geometry.SupportConvexCurve) :
    locallyMaxSetL γ = Dynamics.locallyMaxSet γ.h := by
  ext z; exact isLocallyMaxOrbitL_iff_isLocallyMaxOrbit γ z

/-! ### Part 2: Section 1 Sets `M_{B,L}`, `Δ_{B,L}`, and `(cos δ, s)` Measure Equivalence -/

/-- Locally maximizing subset $\mathcal{M}_{\mathcal{B}, L} := \mathcal{M}_L \cap \mathcal{B}$
of `betweenRegion γ α`. -/
@[expose] def locallyMaxBetweenRegionL (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) : Set (ℝ × ℝ) :=
  locallyMaxSetL γ ∩ betweenRegion γ α

/-- Definitional unfolding of `locallyMaxBetweenRegionL`. -/
theorem locallyMaxBetweenRegionL_def (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) :
    locallyMaxBetweenRegionL γ α = locallyMaxSetL γ ∩ betweenRegion γ α := rfl

/-- Membership criterion for `locallyMaxBetweenRegionL`. -/
@[simp, grind =]
theorem mem_locallyMaxBetweenRegionL_iff {γ : Geometry.SupportConvexCurve}
    {α : FourPeriodicInvariantCurve γ} {z : ℝ × ℝ} :
    z ∈ locallyMaxBetweenRegionL γ α ↔ z ∈ locallyMaxSetL γ ∧ z ∈ betweenRegion γ α := Iff.rfl

/-- Non-maximizing complement $\Delta_{\mathcal{B}, L} := \mathcal{B} \setminus
\mathcal{M}_{\mathcal{B}, L}$ inside `betweenRegion γ α`. -/
@[expose] def nonMaximizingBetweenRegionL (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) : Set (ℝ × ℝ) :=
  betweenRegion γ α \ locallyMaxBetweenRegionL γ α

/-- Definitional unfolding of `nonMaximizingBetweenRegionL`. -/
theorem nonMaximizingBetweenRegionL_def (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) :
    nonMaximizingBetweenRegionL γ α = betweenRegion γ α \ locallyMaxBetweenRegionL γ α := rfl

/-- Membership criterion for `nonMaximizingBetweenRegionL`. -/
@[simp, grind =]
theorem mem_nonMaximizingBetweenRegionL_iff {γ : Geometry.SupportConvexCurve}
    {α : FourPeriodicInvariantCurve γ} {z : ℝ × ℝ} :
    z ∈ nonMaximizingBetweenRegionL γ α ↔ z ∈ betweenRegion γ α ∧ z ∉ locallyMaxSetL γ := by
  simp [nonMaximizingBetweenRegionL_def, locallyMaxBetweenRegionL_def]

/-- Equality `locallyMaxBetweenRegionL γ α = locallyMaxBetweenRegion γ α`. -/
theorem locallyMaxBetweenRegionL_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    locallyMaxBetweenRegionL γ α = locallyMaxBetweenRegion γ α := by
  rw [locallyMaxBetweenRegionL_def, locallyMaxBetweenRegion_def, locallyMaxSetL_eq_locallyMaxSet]

/-- Equality `nonMaximizingBetweenRegionL γ α = nonMaximizingBetweenRegion γ α`. -/
theorem nonMaximizingBetweenRegionL_eq {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    nonMaximizingBetweenRegionL γ α = nonMaximizingBetweenRegion γ α := by
  rw [nonMaximizingBetweenRegionL_def, nonMaximizingBetweenRegion_def, locallyMaxBetweenRegionL_eq]

/-- `locallyMaxBetweenRegionL γ α` is Borel measurable. -/
theorem measurableSet_locallyMaxBetweenRegionL {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : MeasurableSet (locallyMaxBetweenRegionL γ α) := by
  rw [locallyMaxBetweenRegionL_eq]; exact measurableSet_locallyMaxBetweenRegion α

/-- `nonMaximizingBetweenRegionL γ α` is Borel measurable. -/
theorem measurableSet_nonMaximizingBetweenRegionL {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : MeasurableSet (nonMaximizingBetweenRegionL γ α) := by
  rw [nonMaximizingBetweenRegionL_eq]; exact measurableSet_nonMaximizingBetweenRegion α

/-- Lebesgue measure equivalence on the `(p, φ)` period strip of $\Delta_{\mathcal{B},L}$ under
`arclengthBirkhoffCoord γ`. -/
theorem volume_image_arclengthBirkhoffCoord_nonMaximizingBetweenRegionL
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    MeasureTheory.volume
        (arclengthBirkhoffCoord γ '' phaseStrip (nonMaximizingBetweenRegionL γ α)) =
      MeasureTheory.volume (phaseStrip (nonMaximizingBetweenRegion γ α)) := by
  rw [nonMaximizingBetweenRegionL_eq]
  exact volume_image_arclengthBirkhoffCoord γ
    ((measurableSet_nonMaximizingBetweenRegion α).inter
      (measurableSet_Ico.preimage continuous_snd.measurable))
    fun z hz ↦ hz.1.1.1

private lemma arclengthBirkhoffCoord_add_two_pi (γ : Geometry.SupportConvexCurve) {p φ : ℝ}
    (hz : (p, φ) ∈ Dynamics.billiardPhaseSpace γ.h) :
    arclengthBirkhoffCoord γ (p, φ + 2 * Real.pi) =
      ((arclengthBirkhoffCoord γ (p, φ)).1, (arclengthBirkhoffCoord γ (p, φ)).2 + γ.perimeter) := by
  let q := Dynamics.angularOfSymplectic γ.h (p, φ)
  obtain ⟨hq, hqz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz
  have hΦ_shift : Dynamics.angularToSymplectic γ.h (q.1 + 2 * Real.pi, q.2) =
      (p, φ + 2 * Real.pi) := by
    have h1 : Dynamics.angularToSymplectic γ.h (q.1 + 2 * Real.pi, q.2) =
        ((Dynamics.angularToSymplectic γ.h q).1, (Dynamics.angularToSymplectic γ.h q).2 +
          2 * Real.pi) := by
      simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply,
        γ.periodic_h q.1, γ.periodic_deriv_h q.1]
      ext <;> [rfl; ring]
    rw [h1, hqz]
  have hΦ0 : arclengthBirkhoffCoord γ (p, φ) = (Real.cos q.2, arclengthParam γ q.1) := by
    rw [← hqz]; exact arclengthBirkhoffCoord_angularToSymplectic γ hq
  have hq_shift : (q.1 + 2 * Real.pi, q.2) ∈ Dynamics.angularStrip := hq
  rw [← hΦ_shift, arclengthBirkhoffCoord_angularToSymplectic γ hq_shift, hΦ0,
    arclengthParam_add_two_pi]

private lemma arclengthBirkhoffCoord_add_two_pi_int_mul (γ : Geometry.SupportConvexCurve)
    {p φ : ℝ} (hz : (p, φ) ∈ Dynamics.billiardPhaseSpace γ.h) (k : ℤ) :
    (p, φ + (k : ℝ) * (2 * Real.pi)) ∈ Dynamics.billiardPhaseSpace γ.h ∧
      arclengthBirkhoffCoord γ (p, φ + (k : ℝ) * (2 * Real.pi)) =
        ((arclengthBirkhoffCoord γ (p, φ)).1,
          (arclengthBirkhoffCoord γ (p, φ)).2 + (k : ℝ) * γ.perimeter) := by
  induction k using Int.induction_on with
  | zero => simp [hz]
  | succ k ih =>
    have hk : φ + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (φ + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      simp only [Int.cast_add, Int.cast_one]; ring
    rw [hk]
    refine ⟨(Dynamics.mem_billiardPhaseSpace_add_two_pi γ.periodic_h _ _).mpr ih.1, ?_⟩
    rw [arclengthBirkhoffCoord_add_two_pi γ ih.1, ih.2]
    ext <;> [rfl; (dsimp only; simp only [Int.cast_add, Int.cast_one]; ring)]
  | pred k ih =>
    simp only [Int.cast_neg] at ih
    have hk : (φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        φ + -((k : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
    have hz_prev : (p, φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) ∈
        Dynamics.billiardPhaseSpace γ.h :=
      (Dynamics.mem_billiardPhaseSpace_add_two_pi γ.periodic_h _ _).mp (hk ▸ ih.1)
    have hstep := arclengthBirkhoffCoord_add_two_pi γ hz_prev
    rw [hk, ih.2] at hstep
    refine ⟨hz_prev, ?_⟩
    ext
    · exact (congrArg Prod.fst hstep).symm
    · have hs := congrArg Prod.snd hstep
      dsimp only at hs ⊢; simp only [Int.cast_sub, Int.cast_neg, Int.cast_one] at hs ⊢; linarith

private lemma set_add_two_pi_int_mul_iff {S : Set (ℝ × ℝ)}
    (hS_per : ∀ p φ : ℝ, (p, φ + 2 * Real.pi) ∈ S ↔ (p, φ) ∈ S) (p φ : ℝ) (k : ℤ) :
    (p, φ + (k : ℝ) * (2 * Real.pi)) ∈ S ↔ (p, φ) ∈ S := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show φ + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      (φ + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by
        simp only [Int.cast_add, Int.cast_one]; ring, hS_per, ih]
  | pred k ih =>
    simp only [Int.cast_neg] at ih
    have hk : (φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        φ + -((k : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
    rw [← ih, ← hk, hS_per]

private lemma differentiableAt_arclengthBirkhoffCoord' (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    DifferentiableAt ℝ (arclengthBirkhoffCoord γ) z := by
  have hang_diff : DifferentiableAt ℝ (Dynamics.angularOfSymplectic γ.h) z :=
    ((Dynamics.contDiffOn_angularOfSymplectic γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      ((Dynamics.isOpen_billiardPhaseSpace γ.continuous_h).mem_nhds hz)).differentiableAt
      one_ne_zero
  exact (Real.differentiableAt_cos.comp z hang_diff.snd).prodMk
    (hasFDerivAt_arclengthCoord γ hz).1

/-- Exact Lebesgue measure equivalence between the arclength period strip
`{w ∈ arclengthBirkhoffCoord γ '' S | w.2 ∈ [0, γ.perimeter)}` and the symplectic period strip
`phaseStrip S = {z ∈ S | z.2 ∈ [0, 2π)}` for any `2π`-periodic measurable `S`. -/
theorem volume_arclengthStrip_eq_volume_phaseStrip (γ : Geometry.SupportConvexCurve)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Dynamics.billiardPhaseSpace γ.h)
    (hS_per : ∀ p φ : ℝ, (p, φ + 2 * Real.pi) ∈ S ↔ (p, φ) ∈ S) :
    MeasureTheory.volume
        {w ∈ arclengthBirkhoffCoord γ '' S | w.2 ∈ Set.Ico 0 γ.perimeter} =
      MeasureTheory.volume (phaseStrip S) := by
  let Φ := arclengthBirkhoffCoord γ; let S₀ := phaseStrip S; let P := γ.perimeter
  have hP_pos : 0 < P := γ.perimeter_pos
  have hS₀_meas : MeasurableSet S₀ :=
    hS_meas.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hS₀_sub : S₀ ⊆ Dynamics.billiardPhaseSpace γ.h := fun z hz ↦ hS_sub hz.1
  have himg_meas : MeasurableSet (Φ '' S₀) :=
    measurable_image_of_fderivWithin hS₀_meas (fun z hz ↦
      (differentiableAt_arclengthBirkhoffCoord' γ (hS₀_sub hz)).hasFDerivAt.hasFDerivWithinAt)
      ((injOn_arclengthBirkhoffCoord γ).mono hS₀_sub)
  have hstrip_range : ∀ z ∈ S₀, (Φ z).2 ∈ Ioo 0 (2 * P) := fun z hz ↦ by
    obtain ⟨hq, hqz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos (hS₀_sub hz)
    have hφ : z.2 = (Dynamics.angularOfSymplectic γ.h z).1 -
        (Dynamics.angularOfSymplectic γ.h z).2 := by
      simpa [Dynamics.angularToSymplectic_apply] using (congrArg Prod.snd hqz).symm
    have hψ_range : (Dynamics.angularOfSymplectic γ.h z).1 ∈ Ioo 0 (4 * Real.pi) :=
      ⟨by linarith [hz.2.1, hq.1], by linarith [hz.2.2, hq.2, Real.pi_pos]⟩
    have h4pi : arclengthParam γ (4 * Real.pi) = 2 * P := by
      rw [show (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, arclengthParam_add_two_pi,
        show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, arclengthParam_add_two_pi,
        arclengthParam_zero]
      change 0 + P + P = 2 * P; ring
    change (arclengthBirkhoffCoord γ z).2 ∈ Ioo 0 (2 * P)
    rw [arclengthBirkhoffCoord_apply, arclengthCoord_apply]
    exact ⟨by simpa only [arclengthParam_zero] using strictMono_arclengthParam γ hψ_range.1,
      by simpa only [h4pi] using strictMono_arclengthParam γ hψ_range.2⟩
  let A₁ : Set (ℝ × ℝ) := {w ∈ Φ '' S₀ | w.2 ∈ Ico 0 P}
  let A₂ : Set (ℝ × ℝ) := {w ∈ Φ '' S₀ | w.2 ∈ Ico P (2 * P)}
  have hA₂_meas : MeasurableSet A₂ :=
    himg_meas.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hunion_img : Φ '' S₀ = A₁ ∪ A₂ := by
    ext w; refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    rintro ⟨z, hz, rfl⟩; have hr := hstrip_range z hz
    rcases lt_or_ge (Φ z).2 P with hlt | hge
    · exact Or.inl ⟨⟨z, hz, rfl⟩, ⟨hr.1.le, hlt⟩⟩
    · exact Or.inr ⟨⟨z, hz, rfl⟩, ⟨hge, hr.2⟩⟩
  have hdisj_img : Disjoint A₁ A₂ :=
    disjoint_left.mpr fun w h1 h2 ↦ not_lt_of_ge h2.2.1 h1.2.2
  let σ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 - P)
  have hσ_mp : MeasurePreserving σ volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume P)
  have hσ_emb : MeasurableEmbedding σ :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subRight P)).measurableEmbedding
  let W₂ : Set (ℝ × ℝ) := σ '' A₂
  have hW₂_meas : MeasurableSet W₂ := hσ_emb.measurableSet_image.mpr hA₂_meas
  have hW₂_vol : volume W₂ = volume A₂ := by
    change volume (σ '' A₂) = volume A₂
    conv_lhs => rw [← hσ_mp.map_eq]; rw [hσ_emb.map_apply, hσ_emb.injective.preimage_image]
  let W : Set (ℝ × ℝ) := {w ∈ Φ '' S | w.2 ∈ Ico 0 P}
  have hshift_sub : ∀ {z : ℝ × ℝ}, z ∈ S₀ →
      (z.1, z.2 - 2 * Real.pi) ∈ S ∧ Φ (z.1, z.2 - 2 * Real.pi) = σ (Φ z) := fun {z} hz ↦ by
    have hzS' : (z.1, z.2 - 2 * Real.pi) ∈ S :=
      (hS_per z.1 (z.2 - 2 * Real.pi)).mp (by simpa [sub_add_cancel] using hz.1)
    have hΦ_step :=
      arclengthBirkhoffCoord_add_two_pi γ (hS_sub hzS'); rw [sub_add_cancel] at hΦ_step
    refine ⟨hzS', ?_⟩; ext <;>
      [exact (congrArg Prod.fst hΦ_step).symm;
        (have hs := congrArg Prod.snd hΦ_step; dsimp only [σ] at hs ⊢; linarith)]
  have hW_eq : W = A₁ ∪ W₂ := by
    ext w; constructor
    · rintro ⟨⟨z, hzS, rfl⟩, hw_ico⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊z.2 / (2 * Real.pi)⌋; let φ₀ : ℝ := z.2 - (k : ℝ) * (2 * Real.pi)
      have hφ₀_ico : φ₀ ∈ Ico 0 (2 * Real.pi) :=
        ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le (z.2 / (2 * Real.pi)))),
          sub_lt_iff_lt_add'.mpr (by
            have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (z.2 / (2 * Real.pi)))
            linarith)⟩
      have hz_eq : z = (z.1, φ₀ + (k : ℝ) * (2 * Real.pi)) := by
        ext <;> [rfl; (dsimp only [φ₀]; ring)]
      have hz₀S : (z.1, φ₀) ∈ S :=
        (set_add_two_pi_int_mul_iff hS_per z.1 φ₀ k).mp (hz_eq ▸ hzS)
      have hz₀ : (z.1, φ₀) ∈ S₀ := ⟨hz₀S, hφ₀_ico⟩
      have hΦ_k := (arclengthBirkhoffCoord_add_two_pi_int_mul γ (hS_sub hz₀S) k).2
      rw [← hz_eq] at hΦ_k
      have hr₀ := hstrip_range (z.1, φ₀) hz₀
      have hΦ2 : (Φ z).2 = (Φ (z.1, φ₀)).2 + (k : ℝ) * P := congrArg Prod.snd hΦ_k
      have hk_range : k = 0 ∨ k = -1 := by
        have hk_lt1 : k < 1 := by
          by_contra hge
          have hPmul : P ≤ (k : ℝ) * P :=
            le_mul_of_one_le_left hP_pos.le (by exact_mod_cast (not_lt.mp hge))
          linarith [hw_ico.2, hr₀.1]
        have hk_gt : -2 < k := by
          by_contra hle
          have hPmul : (k : ℝ) * P ≤ -2 * P := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show k ≤ -2 by omega)) hP_pos.le
          linarith [hw_ico.1, hr₀.2]
        omega
      rcases hk_range with hk0 | hk1
      · rw [hk0] at hz_eq; simp only [Int.cast_zero, zero_mul, add_zero] at hz_eq
        rw [← hz_eq] at hz₀; exact Or.inl ⟨⟨z, hz₀, rfl⟩, hw_ico⟩
      · rw [hk1] at hΦ_k hΦ2; push_cast at hΦ2
        refine Or.inr ⟨Φ (z.1, φ₀), ⟨⟨(z.1, φ₀), hz₀, rfl⟩,
          ⟨by linarith [hw_ico.1, hΦ2], by linarith [hw_ico.2, hΦ2]⟩⟩, ?_⟩
        ext <;> [exact (congrArg Prod.fst hΦ_k).symm; (dsimp only [σ]; linarith)]
    · rintro (⟨⟨z, hz₀, rfl⟩, hw_ico⟩ | ⟨u, ⟨⟨z, hz₀, rfl⟩, hu_ico⟩, rfl⟩)
      · exact ⟨⟨z, hz₀.1, rfl⟩, hw_ico⟩
      · obtain ⟨hzS', hΦ'⟩ := hshift_sub hz₀
        exact ⟨⟨(z.1, z.2 - 2 * Real.pi), hzS', hΦ'⟩,
          ⟨sub_nonneg.mpr hu_ico.1, by linarith [hu_ico.2]⟩⟩
  have hdisj_W : Disjoint A₁ W₂ := by
    refine disjoint_left.mpr fun w h1 h2 ↦ ?_
    rcases h1.1 with ⟨z₁, hz₁, rfl⟩; rcases h2 with ⟨u, ⟨⟨z₂, hz₂, rfl⟩, hu_ico⟩, hu_eq⟩
    obtain ⟨hz₂'S, hΦ'⟩ := hshift_sub hz₂
    have heq_pts := (injOn_arclengthBirkhoffCoord γ) (hS₀_sub hz₁) (hS_sub hz₂'S)
      (hΦ'.trans hu_eq).symm
    have hsnd := congrArg Prod.snd heq_pts; dsimp only at hsnd; linarith [hz₁.2.1, hz₂.2.2]
  calc volume W = volume (A₁ ∪ W₂) := by rw [hW_eq]
    _ = volume A₁ + volume W₂ := measure_union hdisj_W hW₂_meas
    _ = volume A₁ + volume A₂ := by rw [hW₂_vol]
    _ = volume (A₁ ∪ A₂) := (measure_union hdisj_img hA₂_meas).symm
    _ = volume (Φ '' S₀) := by rw [← hunion_img]
    _ = volume S₀ := volume_image_arclengthBirkhoffCoord γ hS₀_meas hS₀_sub

/-! ### Part 3: Section 1 Main Rigidity Theorems for `M_L` and `{s = const}` -/

/-- **Theorem `\label{main1}` (`M_L` form)**: effective isoperimetric-defect lower bound for
$\Delta_{\mathcal{B}, L} = \mathcal{B} \setminus \mathcal{M}_{\mathcal{B}, L}$ on the `(p, φ)`
period strip. -/
theorem effective_rigidity_isoperimetric_defect_L
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    (3 * γ.minCurvature / 16) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      (MeasureTheory.volume (phaseStrip (nonMaximizingBetweenRegionL γ α))).toReal := by
  rw [nonMaximizingBetweenRegionL_eq]; exact effective_rigidity_isoperimetric_defect α hcs

/-- **Theorem `\label{main1}` (`(cos δ, s)` period-strip image form)**: effective
isoperimetric-defect lower bound for the `(cos δ, s)` image of `phaseStrip Δ_{B,L}`. -/
theorem effective_rigidity_isoperimetric_defect_arclength
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    (3 * γ.minCurvature / 16) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      (MeasureTheory.volume
        (arclengthBirkhoffCoord γ '' phaseStrip (nonMaximizingBetweenRegionL γ α))).toReal := by
  rw [volume_image_arclengthBirkhoffCoord_nonMaximizingBetweenRegionL]
  exact effective_rigidity_isoperimetric_defect α hcs

/-- **Theorem `\label{main1}` (`(cos δ, s)` fundamental domain `s ∈ [0, P)` form)**: effective
isoperimetric-defect lower bound for `{w ∈ arclengthBirkhoffCoord γ '' Δ_{B,L} | w.2 ∈ [0, P)}`. -/
theorem effective_rigidity_isoperimetric_defect_arclengthStrip
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    (3 * γ.minCurvature / 16) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      (MeasureTheory.volume
        {w ∈ arclengthBirkhoffCoord γ '' nonMaximizingBetweenRegionL γ α |
          w.2 ∈ Set.Ico 0 γ.perimeter}).toReal := by
  rw [nonMaximizingBetweenRegionL_eq,
    volume_arclengthStrip_eq_volume_phaseStrip γ
      (measurableSet_nonMaximizingBetweenRegion α)
      (nonMaximizingBetweenRegion_subset_phaseSpace α)
      (nonMaximizingBetweenRegion_periodic α)]
  exact effective_rigidity_isoperimetric_defect α hcs

/-- **Corollary `\label{circle}` (`Δ_{B,L}` empty complement form)**:
`nonMaximizingBetweenRegionL γ α = ∅ ↔ γ.IsCircle`. -/
theorem nonMaximizingBetweenRegionL_eq_empty_iff_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    nonMaximizingBetweenRegionL γ α = ∅ ↔ γ.IsCircle := by
  rw [nonMaximizingBetweenRegionL_eq]; exact nonMaximizingBetweenRegion_eq_empty_iff_isCircle α hcs

/-- **Corollary `\label{circle}` (`M_{B,L}` full occupation form)**:
`locallyMaxBetweenRegionL γ α = betweenRegion γ α ↔ γ.IsCircle`. -/
theorem locallyMaxBetweenRegionL_eq_betweenRegion_iff_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    locallyMaxBetweenRegionL γ α = betweenRegion γ α ↔ γ.IsCircle := by
  rw [locallyMaxBetweenRegionL_eq]
  exact locallyMaxBetweenRegion_eq_betweenRegion_iff_isCircle α hcs

private lemma curveSet_subset_locallyMaxSetL {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) :
    α.curveSet ⊆ locallyMaxSetL γ := by
  have hC_sub : α.curveSet ⊆ Dynamics.billiardPhaseSpace γ.h := by
    rintro ⟨p, φ⟩ hz; rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz
    dsimp only at hz; subst hz; exact α.mem_phaseSpace φ
  have hC_inv : ∀ z ∈ α.curveSet, Dynamics.billiardMap γ.h z ∈ α.curveSet ∧
      Dynamics.billiardMapInv γ.h z ∈ α.curveSet := fun ⟨p, φ⟩ hz ↦ by
    rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz; dsimp only at hz; subst hz
    refine ⟨by rw [FourPeriodicInvariantCurve.mem_curveSet_iff, α.billiardMap_graph], ?_⟩
    obtain ⟨φ₀, hφ₀⟩ := α.bijective_stepAngle.surjective φ
    have hT₀ : Dynamics.billiardMap γ.h (α.pα φ₀, φ₀) = (α.pα φ, φ) := by
      rw [α.billiardMap_graph, hφ₀]
    rw [← hT₀, Dynamics.billiardMapInv_billiardMap
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos (α.mem_phaseSpace φ₀),
      FourPeriodicInvariantCurve.mem_curveSet_iff]
  have hsub := Dynamics.isLocallyMaxOrbit_of_invariant_nonvertical_lineField
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hC_sub hC_inv (w := fun z ↦ deriv α.pα z.2)
    (fun ⟨p, φ⟩ hz ↦ by
      rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz; dsimp only at hz; subst hz
      obtain ⟨hvec, _, hpos⟩ := α.tangent_invariant hcs φ
      have hsnd : (fderiv ℝ (Dynamics.billiardMap γ.h) (α.pα φ, φ) (deriv α.pα φ, 1)).2 =
          deriv α.stepAngle φ := by simpa using congrArg Prod.snd hvec
      rwa [hsnd])
    (fun ⟨p, φ⟩ hz ↦ by
      rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz; dsimp only at hz; subst hz
      obtain ⟨hvec, _, _⟩ := α.tangent_invariant hcs φ
      have h1 := congrArg Prod.fst hvec; have h2 := congrArg Prod.snd hvec
      dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      rw [α.billiardMap_graph, h1, h2]; ring)
  rwa [locallyMaxSetL_eq_locallyMaxSet]

/-- **Corollary `\label{cor:vertical}` (`{s = const}` form)**: if $\gamma$ is centrally symmetric
and not a circle, then $\mathcal{B}$ cannot satisfy
`HasNoArclengthConjugatePoints γ (betweenRegion γ α)`. -/
theorem not_hasNoArclengthConjugatePoints_betweenRegion_of_not_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) (hnot : ¬ γ.IsCircle) :
    ¬ HasNoArclengthConjugatePoints γ (betweenRegion γ α) := by
  intro hnoconj
  have hB_inv : ∀ z ∈ betweenRegion γ α,
      Dynamics.billiardMap γ.h z ∈ betweenRegion γ α ∧
        Dynamics.billiardMapInv γ.h z ∈ betweenRegion γ α := fun z hz ↦
    ⟨(betweenRegion_invariant α z).mp hz,
      (betweenRegion_invariant α (Dynamics.billiardMapInv γ.h z)).mpr
        (by rwa [Dynamics.billiardMap_billiardMapInv
          γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1])⟩
  have h0_mem : (α.pα 0, (0 : ℝ)) ∈ α.curveSet :=
    (FourPeriodicInvariantCurve.mem_curveSet_iff α).mpr rfl
  have hbase : ∃ z₀ ∈ betweenRegion γ α, z₀ ∈ locallyMaxSetL γ :=
    ⟨(α.pα 0, 0), curveSet_subset_betweenRegion α hcs h0_mem,
      curveSet_subset_locallyMaxSetL α hcs h0_mem⟩
  have hsub := isLocallyMaxOrbitL_of_connected_no_arclengthConjugate γ
    (betweenRegion_subset_phaseSpace γ α) (isConnected_betweenRegion α hcs) hB_inv hbase hnoconj
  exact hnot ((locallyMaxBetweenRegionL_eq_betweenRegion_iff_isCircle α hcs).mp
    (subset_antisymm (fun z hz ↦ hz.2) fun z hz ↦ ⟨hsub hz, hz⟩))

/-- **Corollary `\label{cor:vertical}` (explicit conjugate-point witness along `{s = const}`)**:
if $\gamma$ is centrally symmetric and not a circle, then there exist $z \in \mathcal{B}$ and
$n \ge 1$ such that $ds(T^n z)(DT^n(z) V_{\mathrm{vert}}(z)) = 0$. -/
theorem exists_arclength_conjugate_point_in_betweenRegion_of_not_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) (hnot : ¬ γ.IsCircle) :
    ∃ z ∈ betweenRegion γ α, ∃ n : ℕ, 1 ≤ n ∧
      fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[n] z)
        (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z (arclengthVerticalVec γ z)) = 0 := by
  by_contra hno
  push Not at hno
  exact not_hasNoArclengthConjugatePoints_betweenRegion_of_not_isCircle α hcs hnot
    ((hasNoArclengthConjugatePoints_iff_verticalVec (betweenRegion_subset_phaseSpace γ α)).mpr hno)

/-! ### Part 4: Concrete Circle and Ellipse Witnesses -/

/-- For a circle of radius `r > 0`, the arclength non-maximizing set $\Delta_{\mathcal{B},L}$
is empty. -/
theorem circle_nonMaximizingBetweenRegionL_eq_empty (r : ℝ) (hr : 0 < r) :
    nonMaximizingBetweenRegionL (Geometry.SupportConvexCurve.circle r hr)
      (circleFourPeriodicCurve r hr) = ∅ := by
  rw [nonMaximizingBetweenRegionL_eq]; exact circle_nonMaximizingBetweenRegion_eq_empty r hr

/-- Non-degenerate witness: for any non-circular ellipse (`a ≠ b`), the arclength non-maximizing
set $\Delta_{\mathcal{B},L}$ inside `betweenRegion` is nonempty. -/
theorem ellipse_nonMaximizingBetweenRegionL_nonempty_of_ne
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (nonMaximizingBetweenRegionL (Geometry.SupportConvexCurve.ellipse a b ha hb)
      (ellipseFourPeriodicCurve a b ha hb)).Nonempty := by
  rw [nonMaximizingBetweenRegionL_eq]
  exact ellipse_nonMaximizingBetweenRegion_nonempty_of_ne a b ha hb hne

/-- Non-degenerate witness: for any non-circular ellipse (`a ≠ b`), `betweenRegion` contains an
arclength conjugate point with respect to the `{s = const}` vertical foliation. -/
theorem ellipse_exists_arclength_conjugate_point_of_ne
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let γ := Geometry.SupportConvexCurve.ellipse a b ha hb
    ∃ z ∈ betweenRegion γ (ellipseFourPeriodicCurve a b ha hb), ∃ n : ℕ, 1 ≤ n ∧
      fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[n] z)
        (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z (arclengthVerticalVec γ z)) = 0 :=
  exists_arclength_conjugate_point_in_betweenRegion_of_not_isCircle
    (ellipseFourPeriodicCurve a b ha hb)
    (Geometry.SupportConvexCurve.ellipse_isCentrallySymmetric a b ha hb)
    (Geometry.SupportConvexCurve.not_isCircle_ellipse_of_ne a b ha hb hne)

end Papers.arxiv_2209_12743

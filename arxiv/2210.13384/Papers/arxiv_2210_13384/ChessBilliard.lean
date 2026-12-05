module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13384.ChessBilliardMap

import PaperLib.Dynamics.Circle.TranslationQuasimorphism

/-!
# The Chess Billiard Rotation Number in the Square (`arXiv:2210.13384`)

Formalization of the rotation number theory from Section 2.1 of Sally Zhu (under the direction of
Zhenhao Li), *On the Smoothness and Regularity of the Chess Billiard Flow and the Poincaré Problem*
(`arXiv:2210.13384v1`, `paper.tex`, lines 85–141): conjugacy
invariance of the circle rotation number, existence and full parameterization invariance of the
cumulative boundary-distance rotation limit (Proposition 2.1, Brin–Stuck), and the explicit
rotation number formula $r(\lambda) = \lambda / (\sqrt{1 - \lambda^2} + \lambda)$ (Proposition
2.2).

## Main declarations

- `Papers.arxiv_2210_13384.circleRotationNumber_conj`,
  `Papers.arxiv_2210_13384.tendsto_lift_iterate_div_eq_translationNumber`: conjugacy invariance
  of the circle rotation number and orbit-drift limit along degree-$1$ lifts.
- `Papers.arxiv_2210_13384.chessBilliardStepDist`,
  `Papers.arxiv_2210_13384.chessBilliardTravelDist`,
  `Papers.arxiv_2210_13384.paramBilliardStepDist`,
  `Papers.arxiv_2210_13384.paramBilliardTravelDist`,
  `Papers.arxiv_2210_13384.tendsto_chessBilliardTravelDist_div`,
  `Papers.arxiv_2210_13384.tendsto_paramBilliardTravelDist_div`: cumulative boundary distance
  for both Euclidean arc-length and arbitrary orientation-preserving boundary parameterizations,
  together with existence and full parameterization invariance of the rotation limit.
- `Papers.arxiv_2210_13384.chessBilliard_rotationNumber_eq`,
  `Papers.arxiv_2210_13384.tendsto_chessBilliardTravelDist_div_eq`,
  `Papers.arxiv_2210_13384.tendsto_paramBilliardTravelDist_div_eq`: explicit formula for the
  rotation number of the chess billiard map in the square and concrete periodic sanity checks.

## Source correspondence

- `arXiv:2210.13384v1` (`paper.tex`, Section 2.1, lines 85–141):
  - Eq. (1) (lines 86–90): `Papers.arxiv_2210_13384.chessBilliardTravelDist`,
    `Papers.arxiv_2210_13384.paramBilliardTravelDist`.
  - Proposition 2.1 (Brin–Stuck, lines 91–95):
    `Papers.arxiv_2210_13384.circleRotationNumber_conj`,
    `Papers.arxiv_2210_13384.tendsto_lift_iterate_div_eq_translationNumber`,
    `Papers.arxiv_2210_13384.tendsto_chessBilliardTravelDist_div`,
    `Papers.arxiv_2210_13384.tendsto_paramBilliardTravelDist_div`.
  - Proposition 2.2 (lines 99–141):
    `Papers.arxiv_2210_13384.chessBilliard_rotationNumber_eq`,
    `Papers.arxiv_2210_13384.tendsto_chessBilliardTravelDist_div_eq`,
    `Papers.arxiv_2210_13384.tendsto_paramBilliardTravelDist_div_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13384

open Filter Function Set
open scoped Topology
section BrinStuckRotationInvariance

private noncomputable def unitLiftOfHomeoLift (H : ℝ ≃ₜ ℝ) (hsm : StrictMono H)
    (hper : ∀ x : ℝ, H (x + 1) = H x + 1) : Units CircleDeg1Lift where
  val := ⟨⟨H, hsm.monotone⟩, hper⟩
  inv :=
    { toFun := H.symm
      monotone' := fun _ _ hab ↦ by
        by_contra hlt
        exact hab.not_gt (by simpa only [H.apply_symm_apply] using hsm (lt_of_not_ge hlt))
      map_add_one' := fun y ↦ H.injective (by rw [H.apply_symm_apply, hper, H.apply_symm_apply]) }
  val_inv := CircleDeg1Lift.ext H.apply_symm_apply
  inv_val := CircleDeg1Lift.ext H.symm_apply_apply

/-- Topological conjugacy invariance of the Poincaré rotation number under orientation-preserving
circle homeomorphisms (`Proposition 2.1`, Brin–Stuck). -/
theorem circleRotationNumber_conj {f ψ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : Dynamics.IsOrientationPreservingCircleHomeo f)
    (hψ : Dynamics.IsOrientationPreservingCircleHomeo ψ) :
    Dynamics.circleRotationNumber (ψ.trans (f.trans ψ.symm)) =
      Dynamics.circleRotationNumber f := by
  obtain ⟨F, hFL, hF_sm, hF_per⟩ :=
    (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo f).mpr hf
  obtain ⟨Ψ, hΨL, hΨ_sm, hΨ_per⟩ :=
    (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo ψ).mpr hψ
  let uF := unitLiftOfHomeoLift F hF_sm hF_per; let uΨ := unitLiftOfHomeoLift Ψ hΨ_sm hΨ_per
  have huF : CircleDeg1Lift.toUnitAddCircleHomeo uF = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toUnitAddCircleHomeo_coe]; exact hFL.semiconj x
  have huΨ_symm : ∀ y : ℝ, ψ.symm (y : UnitAddCircle) = (Ψ.symm y : UnitAddCircle) := fun y ↦ by
    apply ψ.injective; rw [ψ.apply_symm_apply, ← hΨL.semiconj (Ψ.symm y), Ψ.apply_symm_apply]
  have hconj : CircleDeg1Lift.toUnitAddCircleHomeo (uΨ⁻¹ * uF * uΨ) = ψ.trans (f.trans ψ.symm) := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toUnitAddCircleHomeo_coe, Units.val_mul, Units.val_mul,
      CircleDeg1Lift.mul_apply, CircleDeg1Lift.mul_apply]
    change (Ψ.symm (F (Ψ x)) : UnitAddCircle) = ψ.symm (f (ψ (x : UnitAddCircle)))
    rw [← huΨ_symm (F (Ψ x)), hFL.semiconj (Ψ x), hΨL.semiconj x]
  rw [← hconj, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo,
    CircleDeg1Lift.unitTranslationNumber_apply, Units.val_mul, Units.val_mul,
    CircleDeg1Lift.translationNumber_conj_eq', ← CircleDeg1Lift.unitTranslationNumber_apply uF,
    ← CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo uF, huF]

/-- Orbit-drift limit for any continuous degree-$1$ lift `F` of an orientation-preserving circle
homeomorphism `f`: for every `x₀ : ℝ`, `(F^[k] x₀ - x₀) / k` converges to `F.translationNumber`,
whose fractional part equals `Dynamics.circleRotationNumber f`. -/
theorem tendsto_lift_iterate_div_eq_translationNumber {f : UnitAddCircle → UnitAddCircle}
    (hf : Dynamics.IsOrientationPreservingCircleHomeo f) {F : CircleDeg1Lift}
    (hF : Continuous F) (hlift : F.toCircle = f) (x₀ : ℝ) :
    Tendsto (fun k : ℕ ↦ (F^[k] x₀ - x₀) / (k : ℝ)) atTop (𝓝 F.translationNumber) ∧
      Int.fract F.translationNumber = Dynamics.circleRotationNumber f := by
  refine ⟨by simpa only [F.coe_pow] using F.tendsto_translationNumber x₀, ?_⟩
  have h1 := CircleDeg1Lift.int_fract_translationNumber_eq_of_toCircle_eq hF
    (hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2)
    (hlift.trans hf.toCircle_lift.symm)
  rw [h1]; have h2 := hf.lift.circleRotationNumber_toCircle hf.bijective_lift
  rw [hf.toCircle_lift] at h2; exact h2.symm

/-- Single-step counterclockwise normalized Euclidean arc-length traveled along `arcSquareParam L`
in one application of `chessBilliardMap`. -/
noncomputable def chessBilliardStepDist (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (q : squareBoundary L) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0
    (arcSquareParam L hL (chessBilliardMap L lam hL hlam0 hlam1 q) -
      arcSquareParam L hL q) : ℝ)

/-- Cumulative fractional boundary distance traveled along `arcSquareParam L` over $k$ iterations
of `chessBilliardMap` starting from $p \in \partial([0, L]^2)$ (corresponding to $d_t$ in Eq.
(1)). -/
noncomputable def chessBilliardTravelDist (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (p : squareBoundary L) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    chessBilliardStepDist L lam hL hlam0 hlam1 ((chessBilliardMap L lam hL hlam0 hlam1)^[j] p)

/-- Single-step counterclockwise fractional distance traveled along an arbitrary circle
parameterization `Ψ : squareBoundary L ≃ₜ UnitAddCircle` in one application of
`chessBilliardMap`. -/
noncomputable def paramBilliardStepDist (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle) (q : squareBoundary L) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0
    (Ψ (chessBilliardMap L lam hL hlam0 hlam1 q) - Ψ q) : ℝ)

/-- Cumulative fractional boundary distance traveled along an arbitrary circle parameterization
`Ψ : squareBoundary L ≃ₜ UnitAddCircle` over $k$ iterations of `chessBilliardMap` starting from
$p \in \partial([0, L]^2)$. -/
noncomputable def paramBilliardTravelDist (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle) (p : squareBoundary L) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    paramBilliardStepDist L lam hL hlam0 hlam1 Ψ ((chessBilliardMap L lam hL hlam0 hlam1)^[j] p)

private lemma chessBilliardRotAngle_mem_Ioo {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    lam / (Real.sqrt (1 - lam ^ 2) + lam) ∈ Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact ⟨div_pos hlam0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma exists_chessBilliardStepLift (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    let A := arcSquareParam L hL
    let f := A.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans A)
    ∃ F : CircleDeg1Lift, Continuous F ∧ F.toCircle = ⇑f ∧
      (∀ x : ℝ, x < F x ∧ F x < x + 1) := by
  set A := arcSquareParam L hL; set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ; set r := lam / (Real.sqrt (1 - lam ^ 2) + lam)
  have hr := chessBilliardRotAngle_mem_Ioo hlam0 hlam1
  obtain ⟨H, hHL, hH_sm, hH_per⟩ := hasDegPosOneLift_weightedSquareParam_transition hL one_pos hρ
  have hHsymm_sm : StrictMono H.symm := fun a b hab ↦ by
    by_contra hle; exact hab.not_ge
      (by simpa only [H.apply_symm_apply] using hH_sm.monotone (le_of_not_gt hle))
  have hHsymm_per : ∀ y : ℝ, H.symm (y + 1) = H.symm y + 1 := fun y ↦
    H.injective (by rw [H.apply_symm_apply, hH_per, H.apply_symm_apply])
  let Ffun : ℝ → ℝ := fun x ↦ H.symm (H x + r)
  have hF_sm : StrictMono Ffun := fun _ _ hab ↦ hHsymm_sm (by linarith [hH_sm hab])
  have hF_per : ∀ x : ℝ, Ffun (x + 1) = Ffun x + 1 := fun x ↦ by
    dsimp only [Ffun]; rw [hH_per, add_right_comm, hHsymm_per]
  let F : CircleDeg1Lift := ⟨⟨Ffun, hF_sm.monotone⟩, hF_per⟩
  refine ⟨F, H.symm.continuous.comp (H.continuous.add continuous_const), ?_, fun x ↦ ?_⟩
  · ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [F.toCircle_coe]
    have hinv : ∀ y : ℝ, (H.symm y : UnitAddCircle) = A (Φ.symm (y : UnitAddCircle)) := fun y ↦ by
      apply (A.symm.trans Φ).injective
      simp only [Homeomorph.trans_apply, A.symm_apply_apply, Φ.apply_symm_apply]
      have hsem := hHL.semiconj (H.symm y)
      rw [H.apply_symm_apply] at hsem
      dsimp only [Homeomorph.trans_apply] at hsem
      rw [← arcSquareParam_def L hL] at hsem
      exact hsem.symm
    change (H.symm (H x + r) : UnitAddCircle) =
      A (chessBilliardMap L lam hL hlam0 hlam1 (A.symm (x : UnitAddCircle)))
    have hsemx : (H x : UnitAddCircle) = Φ (A.symm (x : UnitAddCircle)) := by
      have h := hHL.semiconj x
      dsimp only [Homeomorph.trans_apply] at h
      rw [← arcSquareParam_def L hL] at h
      exact h
    rw [hinv, add_comm (H x) r, AddCircle.coe_add, hsemx]
    have hrot_eq : ((r : ℝ) : UnitAddCircle) + Φ (A.symm (x : UnitAddCircle)) =
        Dynamics.circleRotation r (Φ (A.symm (x : UnitAddCircle))) := by
      obtain ⟨y, _, hy⟩ := AddCircle.eq_coe_Ico (Φ (A.symm (x : UnitAddCircle)))
      rw [← hy, Dynamics.circleRotation_coe, AddCircle.coe_add]
    have hconj := congr_fun (weightedSquareParam_conj_chessBilliardHomeo L lam hL hlam0 hlam1)
      (Φ (A.symm (x : UnitAddCircle)))
    dsimp only [comp_apply] at hconj
    rw [Φ.symm_apply_apply] at hconj
    rw [hrot_eq, ← hconj, Φ.symm_apply_apply]
  · change x < Ffun x ∧ Ffun x < x + 1
    exact ⟨by simpa only [Ffun, H.symm_apply_apply] using
        hHsymm_sm (lt_add_of_pos_right (H x) hr.1),
      by have h1 : H x + r < H (x + 1) := by rw [hH_per x]; linarith [hr.2]
         simpa only [Ffun, H.symm_apply_apply] using hHsymm_sm h1⟩

private lemma exists_paramBilliardStepLift (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle)
    (hΨ : Dynamics.IsOrientationPreservingCircleHomeo (Ψ.symm.trans (arcSquareParam L hL))) :
    let f := Ψ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Ψ)
    ∃ F : CircleDeg1Lift, Continuous F ∧ F.toCircle = ⇑f ∧
      (∀ x : ℝ, x < F x ∧ F x < x + 1) := by
  set A := arcSquareParam L hL
  set B := chessBilliardHomeo L lam hL hlam0 hlam1
  obtain ⟨F_A, hF_Ac, hF_Alift, hF_Astep⟩ := exists_chessBilliardStepLift L lam hL hlam0 hlam1
  obtain ⟨G, hGL, hG_sm, hG_per⟩ :=
    (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo (Ψ.symm.trans A)).mpr hΨ
  have hGsymm_sm : StrictMono G.symm := fun a b hab ↦ by
    by_contra hle; exact hab.not_ge
      (by simpa only [G.apply_symm_apply] using hG_sm.monotone (le_of_not_gt hle))
  have hGsymm_per : ∀ y : ℝ, G.symm (y + 1) = G.symm y + 1 := fun y ↦
    G.injective (by rw [G.apply_symm_apply, hG_per, G.apply_symm_apply])
  let Ffun : ℝ → ℝ := fun x ↦ G.symm (F_A (G x))
  have hF_mono : Monotone Ffun := fun _ _ hab ↦
    hGsymm_sm.monotone (F_A.monotone (hG_sm.monotone hab))
  have hF_per : ∀ x : ℝ, Ffun (x + 1) = Ffun x + 1 := fun x ↦ by
    dsimp only [Ffun]; rw [hG_per, F_A.map_add_one, hGsymm_per]
  let F : CircleDeg1Lift := ⟨⟨Ffun, hF_mono⟩, hF_per⟩
  refine ⟨F, G.symm.continuous.comp (hF_Ac.comp G.continuous), ?_, fun x ↦ ?_⟩
  · ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [F.toCircle_coe]
    have hinv : ∀ y : ℝ, (G.symm y : UnitAddCircle) = Ψ (A.symm (y : UnitAddCircle)) := fun y ↦ by
      apply (Ψ.symm.trans A).injective
      simp only [Homeomorph.trans_apply, Ψ.symm_apply_apply, A.apply_symm_apply]
      have hsem := hGL.semiconj (G.symm y)
      rw [G.apply_symm_apply] at hsem
      exact hsem.symm
    change (G.symm (F_A (G x)) : UnitAddCircle) = Ψ (B (Ψ.symm (x : UnitAddCircle)))
    rw [hinv, ← F_A.toCircle_coe, hF_Alift]
    change Ψ (A.symm (A (B (A.symm (G x : UnitAddCircle))))) = Ψ (B (Ψ.symm (x : UnitAddCircle)))
    rw [A.symm_apply_apply, hGL.semiconj x]
    change Ψ (B (A.symm (A (Ψ.symm (x : UnitAddCircle))))) = Ψ (B (Ψ.symm (x : UnitAddCircle)))
    rw [A.symm_apply_apply]
  · change x < Ffun x ∧ Ffun x < x + 1
    exact ⟨by simpa only [Ffun, G.symm_apply_apply] using hGsymm_sm (hF_Astep (G x)).1,
      by have h1 : F_A (G x) < G (x + 1) := by rw [hG_per x]; exact (hF_Astep (G x)).2
         simpa only [Ffun, G.symm_apply_apply] using hGsymm_sm h1⟩

private lemma paramBilliardTravelDist_eq_lift_sub (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle) {F : CircleDeg1Lift}
    (hlift : F.toCircle = ⇑(Ψ.symm.trans
      ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Ψ)))
    (hstep : ∀ x : ℝ, x < F x ∧ F x < x + 1) (p : squareBoundary L) (x₀ : ℝ)
    (hx₀ : (x₀ : UnitAddCircle) = Ψ p) (k : ℕ) :
    paramBilliardTravelDist L lam hL hlam0 hlam1 Ψ p k = F^[k] x₀ - x₀ := by
  set b := chessBilliardMap L lam hL hlam0 hlam1
  have hiter : ∀ j : ℕ, (F^[j] x₀ : UnitAddCircle) = Ψ (b^[j] p) := fun j ↦ by
    induction j with
    | zero => simpa using hx₀
    | succ m ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← F.toCircle_coe, hlift, ih]
      change Ψ (b (Ψ.symm (Ψ (b^[m] p)))) = Ψ (b (b^[m] p))
      rw [Ψ.symm_apply_apply]
  have hstep_j : ∀ j : ℕ,
      paramBilliardStepDist L lam hL hlam0 hlam1 Ψ (b^[j] p) = F^[j + 1] x₀ - F^[j] x₀ := fun j ↦ by
    have hmem : F (F^[j] x₀) - F^[j] x₀ ∈ Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]; exact ⟨sub_pos.mpr (hstep _).1 |>.le, by linarith [(hstep (F^[j] x₀)).2]⟩
    have hcoe : ((F (F^[j] x₀) - F^[j] x₀ : ℝ) : UnitAddCircle) =
        Ψ (b (b^[j] p)) - Ψ (b^[j] p) := by
      rw [AddCircle.coe_sub, ← F.toCircle_coe, hlift, hiter j]
      change Ψ (b (Ψ.symm (Ψ (b^[j] p)))) - Ψ (b^[j] p) = _
      rw [Ψ.symm_apply_apply]
    rw [paramBilliardStepDist, ← hcoe, AddCircle.equivIco_coe_of_mem hmem, iterate_succ_apply']
  rw [paramBilliardTravelDist]
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, hstep_j m]; ring

private lemma chessBilliardTravelDist_eq_lift_sub (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {F : CircleDeg1Lift}
    (hlift : F.toCircle = ⇑((arcSquareParam L hL).symm.trans
      ((chessBilliardHomeo L lam hL hlam0 hlam1).trans (arcSquareParam L hL))))
    (hstep : ∀ x : ℝ, x < F x ∧ F x < x + 1) (p : squareBoundary L) (x₀ : ℝ)
    (hx₀ : (x₀ : UnitAddCircle) = arcSquareParam L hL p) (k : ℕ) :
    chessBilliardTravelDist L lam hL hlam0 hlam1 p k = F^[k] x₀ - x₀ :=
  paramBilliardTravelDist_eq_lift_sub L lam hL hlam0 hlam1 (arcSquareParam L hL) hlift hstep p x₀
    hx₀ k

private lemma weightedConj_eq_circleRotation (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    let Φ := weightedSquareParam L (chessSlope lam) hL (chessSlope_pos hlam0 hlam1)
    Φ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Φ) =
      (Dynamics.isOrientationPreservingCircleHomeo_circleRotation
        (lam / (Real.sqrt (1 - lam ^ 2) + lam))).toHomeomorph := by
  ext z
  simpa [Homeomorph.trans_apply] using
    congr_fun (weightedSquareParam_conj_chessBilliardHomeo L lam hL hlam0 hlam1) z

private lemma isOrientationPreservingCircleHomeo_arcConj (L lam : ℝ) (hL : 0 < L)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Dynamics.IsOrientationPreservingCircleHomeo
      ((arcSquareParam L hL).symm.trans
        ((chessBilliardHomeo L lam hL hlam0 hlam1).trans (arcSquareParam L hL))) := by
  set A := arcSquareParam L hL; set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ; set r := lam / (Real.sqrt (1 - lam ^ 2) + lam)
  let ψ := A.symm.trans Φ
  have h1 : Dynamics.HasDegPosOneLift ψ :=
    (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo ψ).mpr
      (isOrientationPreservingCircleHomeo_weightedSquareParam_transition hL one_pos hρ)
  have h2 : Dynamics.HasDegPosOneLift
      (Φ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Φ)) := by
    rw [weightedConj_eq_circleRotation L lam hL hlam0 hlam1]
    exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mpr
      (by simpa using Dynamics.isOrientationPreservingCircleHomeo_circleRotation r)
  have hA_conj : A.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans A) =
      ψ.trans ((Φ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Φ)).trans
        ψ.symm) := by ext z; simp [ψ, Homeomorph.trans_apply]
  rw [hA_conj]
  exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mp
    (Dynamics.hasDegPosOneLift_trans h1 (Dynamics.hasDegPosOneLift_trans h2
      (Dynamics.hasDegPosOneLift_symm h1)))

private lemma isOrientationPreservingCircleHomeo_paramConj (L lam : ℝ) (hL : 0 < L)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle)
    (hΨ : Dynamics.IsOrientationPreservingCircleHomeo (Ψ.symm.trans (arcSquareParam L hL))) :
    Dynamics.IsOrientationPreservingCircleHomeo
      (Ψ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Ψ)) := by
  set A := arcSquareParam L hL; set B := chessBilliardHomeo L lam hL hlam0 hlam1
  have h1 : Dynamics.HasDegPosOneLift (Ψ.symm.trans A) :=
    (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mpr hΨ
  have h2 : Dynamics.HasDegPosOneLift (A.symm.trans (B.trans A)) :=
    (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mpr
      (isOrientationPreservingCircleHomeo_arcConj L lam hL hlam0 hlam1)
  have hconj_eq :
      (Ψ.symm.trans A).trans ((A.symm.trans (B.trans A)).trans (Ψ.symm.trans A).symm) =
        Ψ.symm.trans (B.trans Ψ) := by ext z; simp [Homeomorph.trans_apply]
  rw [← hconj_eq]
  exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mp
    (Dynamics.hasDegPosOneLift_trans h1 (Dynamics.hasDegPosOneLift_trans h2
      (Dynamics.hasDegPosOneLift_symm h1)))

/-- Existence and invariance of the rotation number limit (`Proposition 2.1`, Brin–Stuck; Eq.
(1)): for every starting point $p \in \partial([0, L]^2)$ and every
orientation-preserving circle parameterization $\Psi : \partial([0, L]^2) \simeq_t \mathbb{S}^1$,
$d_t(p, k) / k$ converges to the circle rotation number of $\Psi \circ b \circ \Psi^{-1}$. -/
theorem tendsto_chessBilliardTravelDist_div (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle)
    (hΨ : Dynamics.IsOrientationPreservingCircleHomeo (Ψ.symm.trans (arcSquareParam L hL)))
    (p : squareBoundary L) :
    Tendsto (fun k : ℕ ↦ chessBilliardTravelDist L lam hL hlam0 hlam1 p k / (k : ℝ)) atTop
      (𝓝 (Dynamics.circleRotationNumber
        (Ψ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Ψ)))) := by
  set A := arcSquareParam L hL; set B := chessBilliardHomeo L lam hL hlam0 hlam1
  obtain ⟨F, hFc, hFlift, hFstep⟩ := exists_chessBilliardStepLift L lam hL hlam0 hlam1
  obtain ⟨x₀, -, hx₀⟩ := AddCircle.eq_coe_Ico (A p)
  have htravel : ∀ k : ℕ, chessBilliardTravelDist L lam hL hlam0 hlam1 p k = F^[k] x₀ - x₀ :=
    chessBilliardTravelDist_eq_lift_sub L lam hL hlam0 hlam1 hFlift hFstep p x₀ hx₀
  have hA_op := isOrientationPreservingCircleHomeo_arcConj L lam hL hlam0 hlam1
  have hlim := tendsto_lift_iterate_div_eq_translationNumber hA_op hFc hFlift x₀
  have hfract : Int.fract F.translationNumber = F.translationNumber := Int.fract_eq_self.mpr
    ⟨(F.lt_translationNumber_of_forall_add_lt hFc fun x ↦ by linarith [(hFstep x).1]).le,
      F.translationNumber_lt_of_forall_lt_add hFc fun x ↦ (hFstep x).2⟩
  have hconj_eq : (Ψ.symm.trans A).trans ((A.symm.trans (B.trans A)).trans (Ψ.symm.trans A).symm) =
      Ψ.symm.trans (B.trans Ψ) := by ext z; simp [Homeomorph.trans_apply]
  rw [← hconj_eq, circleRotationNumber_conj hA_op hΨ, ← hlim.2, hfract]
  simpa only [htravel] using hlim.1

/-- Full parameterization-independent rotation limit: for every starting point
$p \in \partial([0, L]^2)$ and every orientation-preserving circle parameterization
$\Psi : \partial([0, L]^2) \simeq_t \mathbb{S}^1$, the cumulative fractional distance
`paramBilliardTravelDist` measured along $\Psi$ satisfies $d_{\Psi}(p, k) / k \to
\mathrm{circleRotationNumber}(\Psi \circ b \circ \Psi^{-1})$. -/
theorem tendsto_paramBilliardTravelDist_div (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle)
    (hΨ : Dynamics.IsOrientationPreservingCircleHomeo (Ψ.symm.trans (arcSquareParam L hL)))
    (p : squareBoundary L) :
    Tendsto (fun k : ℕ ↦ paramBilliardTravelDist L lam hL hlam0 hlam1 Ψ p k / (k : ℝ)) atTop
      (𝓝 (Dynamics.circleRotationNumber
        (Ψ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Ψ)))) := by
  obtain ⟨F, hFc, hFlift, hFstep⟩ := exists_paramBilliardStepLift L lam hL hlam0 hlam1 Ψ hΨ
  obtain ⟨x₀, -, hx₀⟩ := AddCircle.eq_coe_Ico (Ψ p)
  have htravel : ∀ k : ℕ, paramBilliardTravelDist L lam hL hlam0 hlam1 Ψ p k = F^[k] x₀ - x₀ :=
    paramBilliardTravelDist_eq_lift_sub L lam hL hlam0 hlam1 Ψ hFlift hFstep p x₀ hx₀
  have hΨ_op := isOrientationPreservingCircleHomeo_paramConj L lam hL hlam0 hlam1 Ψ hΨ
  have hlim := tendsto_lift_iterate_div_eq_translationNumber hΨ_op hFc hFlift x₀
  have hfract : Int.fract F.translationNumber = F.translationNumber := Int.fract_eq_self.mpr
    ⟨(F.lt_translationNumber_of_forall_add_lt hFc fun x ↦ by linarith [(hFstep x).1]).le,
      F.translationNumber_lt_of_forall_lt_add hFc fun x ↦ (hFstep x).2⟩
  rw [← hlim.2, hfract]
  simpa only [htravel] using hlim.1
end BrinStuckRotationInvariance
section ExplicitRotationNumber

/-- Explicit formula for the rotation number of the chess billiard map in the square
(`Proposition 2.2`): for any $L > 0$, $\lambda \in (0, 1)$, and any
orientation-preserving parameterization $\Psi : \partial([0, L]^2) \simeq_t \mathbb{S}^1$, the
rotation number equals $\lambda / (\sqrt{1 - \lambda^2} + \lambda)$. -/
theorem chessBilliard_rotationNumber_eq (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle)
    (hΨ : Dynamics.IsOrientationPreservingCircleHomeo (Ψ.symm.trans (arcSquareParam L hL))) :
    Dynamics.circleRotationNumber
        (Ψ.symm.trans ((chessBilliardHomeo L lam hL hlam0 hlam1).trans Ψ)) =
      lam / (Real.sqrt (1 - lam ^ 2) + lam) := by
  set A := arcSquareParam L hL; set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ; set B := chessBilliardHomeo L lam hL hlam0 hlam1
  set r := lam / (Real.sqrt (1 - lam ^ 2) + lam)
  have hr := chessBilliardRotAngle_mem_Ioo hlam0 hlam1
  let Rhomeo : UnitAddCircle ≃ₜ UnitAddCircle :=
    (Dynamics.isOrientationPreservingCircleHomeo_circleRotation r).toHomeomorph
  have hΦ_conj : Φ.symm.trans (B.trans Φ) = Rhomeo :=
    weightedConj_eq_circleRotation L lam hL hlam0 hlam1
  have hR_op : Dynamics.IsOrientationPreservingCircleHomeo Rhomeo := by
    simpa [Rhomeo] using Dynamics.isOrientationPreservingCircleHomeo_circleRotation r
  let χ : UnitAddCircle ≃ₜ UnitAddCircle := (Ψ.symm.trans A).trans (A.symm.trans Φ)
  have hχ : Dynamics.IsOrientationPreservingCircleHomeo χ := by
    have h1 := (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mpr hΨ
    have h2 := (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mpr
      (isOrientationPreservingCircleHomeo_weightedSquareParam_transition hL one_pos hρ)
    exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mp
      (Dynamics.hasDegPosOneLift_trans h1 h2)
  have hconj : χ.trans ((Φ.symm.trans (B.trans Φ)).trans χ.symm) = Ψ.symm.trans (B.trans Ψ) := by
    ext z; simp [χ, Homeomorph.trans_apply]
  rw [← hconj, circleRotationNumber_conj (hΦ_conj ▸ hR_op) hχ, hΦ_conj]
  change Dynamics.circleRotationNumber (Dynamics.circleRotation r) = r
  rw [Dynamics.circleRotationNumber_circleRotation, Int.fract_eq_self.mpr ⟨hr.1.le, hr.2⟩]

/-- Explicit rotation-number limit (`Proposition 2.2` and Eq. (1)): for every
$p \in \partial([0, L]^2)$, $d_t(p, k) / k \to \lambda / (\sqrt{1 - \lambda^2} + \lambda)$. -/
theorem tendsto_chessBilliardTravelDist_div_eq (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (p : squareBoundary L) :
    Tendsto (fun k : ℕ ↦ chessBilliardTravelDist L lam hL hlam0 hlam1 p k / (k : ℝ)) atTop
      (𝓝 (lam / (Real.sqrt (1 - lam ^ 2) + lam))) := by
  have hid : Dynamics.IsOrientationPreservingCircleHomeo
      ((arcSquareParam L hL).symm.trans (arcSquareParam L hL)) := by
    rw [Homeomorph.symm_trans_self]
    exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo _).mp
      Dynamics.hasDegPosOneLift_refl
  have h1 := tendsto_chessBilliardTravelDist_div L lam hL hlam0 hlam1 (arcSquareParam L hL) hid p
  rwa [chessBilliard_rotationNumber_eq L lam hL hlam0 hlam1 (arcSquareParam L hL) hid] at h1

/-- Explicit parameterization-independent rotation-number limit: for every starting point
$p \in \partial([0, L]^2)$ and every orientation-preserving circle parameterization
$\Psi : \partial([0, L]^2) \simeq_t \mathbb{S}^1$, the cumulative fractional distance along $\Psi$
satisfies $d_{\Psi}(p, k) / k \to \lambda / (\sqrt{1 - \lambda^2} + \lambda)$. -/
theorem tendsto_paramBilliardTravelDist_div_eq (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (Ψ : squareBoundary L ≃ₜ UnitAddCircle)
    (hΨ : Dynamics.IsOrientationPreservingCircleHomeo (Ψ.symm.trans (arcSquareParam L hL)))
    (p : squareBoundary L) :
    Tendsto (fun k : ℕ ↦ paramBilliardTravelDist L lam hL hlam0 hlam1 Ψ p k / (k : ℝ)) atTop
      (𝓝 (lam / (Real.sqrt (1 - lam ^ 2) + lam))) := by
  have h1 := tendsto_paramBilliardTravelDist_div L lam hL hlam0 hlam1 Ψ hΨ p
  rwa [chessBilliard_rotationNumber_eq L lam hL hlam0 hlam1 Ψ hΨ] at h1

private lemma weightedSquareParam_iterate_chessBilliardMap (L lam : ℝ) (hL : 0 < L)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (p : squareBoundary L) (k : ℕ) :
    let ρ := chessSlope lam
    let Φ := weightedSquareParam L ρ hL (chessSlope_pos hlam0 hlam1)
    Φ ((chessBilliardMap L lam hL hlam0 hlam1)^[k] p) =
      (Dynamics.circleRotation (lam / (Real.sqrt (1 - lam ^ 2) + lam)))^[k] (Φ p) := by
  set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']; rw [← ih]
    have h := congr_fun (weightedSquareParam_conj_chessBilliardHomeo L lam hL hlam0 hlam1)
      (Φ ((chessBilliardMap L lam hL hlam0 hlam1)^[m] p))
    dsimp only [comp_apply] at h; rwa [Φ.symm_apply_apply] at h

/-- Sanity check: for $\lambda = 1 / \sqrt{2}$, the rotation number is $1 / 2$ and every boundary
point has period $2$ under `chessBilliardMap`. -/
theorem chessBilliard_inv_sqrt_two_period_two (L : ℝ) (hL : 0 < L) :
    let lam : ℝ := 1 / Real.sqrt 2
    let h0 : 0 < lam := by positivity
    let h1 : lam < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
      (Real.lt_sqrt_of_sq_lt (by norm_num))
    lam / (Real.sqrt (1 - lam ^ 2) + lam) = 1 / 2 ∧
      ∀ p : squareBoundary L, (chessBilliardMap L lam hL h0 h1)^[2] p = p := by
  dsimp only
  have h0 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have h1 : (1 / Real.sqrt 2 : ℝ) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hsq : Real.sqrt (1 - (1 / Real.sqrt 2 : ℝ) ^ 2) = 1 / Real.sqrt 2 := by
    have hsub : 1 - (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [hsub, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hr : (1 / Real.sqrt 2 : ℝ) / (Real.sqrt (1 - (1 / Real.sqrt 2 : ℝ) ^ 2) +
      1 / Real.sqrt 2) = 1 / 2 := by
    rw [hsq]; field_simp [h0.ne']; norm_num
  refine ⟨hr, fun p ↦ ?_⟩
  set Φ := weightedSquareParam L (chessSlope (1 / Real.sqrt 2)) hL (chessSlope_pos h0 h1)
  apply Φ.injective
  rw [weightedSquareParam_iterate_chessBilliardMap L (1 / Real.sqrt 2) hL _ _ p 2, hr]
  obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (Φ p); rw [← hx, Dynamics.circleRotation_iterate_coe]
  push_cast; rw [show (2 : ℝ) * (1 / 2) + x = x + 1 by ring, AddCircle.coe_add_period]

/-- Sanity check: for $\lambda = 3 / 5$, the rotation number is $3 / 7$ and every boundary point
has period $7$ under `chessBilliardMap`. -/
theorem chessBilliard_three_fifths_period_seven (L : ℝ) (hL : 0 < L) :
    let lam : ℝ := 3 / 5
    let h0 : 0 < lam := by norm_num
    let h1 : lam < 1 := by norm_num
    lam / (Real.sqrt (1 - lam ^ 2) + lam) = 3 / 7 ∧
      ∀ p : squareBoundary L, (chessBilliardMap L lam hL h0 h1)^[7] p = p := by
  have h0 : (0 : ℝ) < 3 / 5 := by norm_num
  have h1 : (3 / 5 : ℝ) < 1 := by norm_num
  have hsq : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : (3 / 5 : ℝ) / (Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) + 3 / 5) = 3 / 7 := by
    rw [hsq]; norm_num
  refine ⟨hr, fun p ↦ ?_⟩
  set Φ := weightedSquareParam L (chessSlope (3 / 5)) hL (chessSlope_pos h0 h1); apply Φ.injective
  rw [weightedSquareParam_iterate_chessBilliardMap L (3 / 5) hL _ _ p 7, hr]
  obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (Φ p); rw [← hx, Dynamics.circleRotation_iterate_coe]
  push_cast
  rw [show (7 : ℝ) * (3 / 7) + x = x + ((3 : ℤ) • (1 : ℝ)) by
      rw [zsmul_eq_mul]; push_cast; ring,
    AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Negative sanity check: for any $L > 0$ and $\lambda \in (0, 1)$, `chessBilliardMap` has no
fixed points on $\partial([0, L]^2)$. -/
theorem chessBilliardMap_ne_self (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (p : squareBoundary L) : chessBilliardMap L lam hL hlam0 hlam1 p ≠ p := by
  set Φ := weightedSquareParam L (chessSlope lam) hL (chessSlope_pos hlam0 hlam1)
  have hr := chessBilliardRotAngle_mem_Ioo hlam0 hlam1; intro heq
  have hrot := congr_fun (weightedSquareParam_conj_chessBilliardHomeo L lam hL hlam0 hlam1) (Φ p)
  dsimp only [comp_apply] at hrot; rw [Φ.symm_apply_apply, heq] at hrot
  obtain ⟨x, -, hx⟩ := AddCircle.eq_coe_Ico (Φ p)
  rw [← hx, Dynamics.circleRotation_coe, AddCircle.coe_add, eq_comm, add_eq_right] at hrot
  have h0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) ⟨hr.1.le, hr.2⟩).mp hrot
  linarith [hr.1]
end ExplicitRotationNumber
end Papers.arxiv_2210_13384

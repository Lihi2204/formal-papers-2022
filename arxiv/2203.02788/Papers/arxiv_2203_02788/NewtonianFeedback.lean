module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.SizeBounds
public import Papers.arxiv_2203_02788.TrajectoryBounds

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Newtonian Cruise Controller Feedback Laws and Well-Posedness (`arXiv:2203.02788`)

Formalizes the Newtonian Cruise Controller (NCC) feedback laws, inviscid viscosity-independence,
gain bounds, $C^1$ closed-loop regularity on $\Omega$, CLF dissipation, exponential speed
comparison, global forward well-posedness on $[0, \infty)$, and explicit non-decreasing control
envelopes $Q_3, Q_4$ under standard Lean axioms.

## Main declarations
* `nccLatTerm`, `nccLambda`, `nccGainK`, `nccAccel`, `nccSteer`, `nccVectorField`,
  `nccAccel_congr_of_isInviscid`, `nccSteer_congr_of_isInviscid`, `nccLambda_bounds_of_gainK`,
  `inv_vMax_cos_sub_vStar_le`, `monotone_nccHeadingDenomBound`, `nccLambdaBound`, `nccTheta`,
  `monotone_nccTheta`, `nccGainK_le_nccTheta`, `contDiffOn_nccVectorField`, `nccDissipation`,
  `hasDerivWithinAt_newtonianCLF_ncc`, `hasDerivAt_newtonianCLF_ncc`, `newtonianCLF_le_init`,
  `nccAccel_bounds_of_roadDomain`, `ncc_speed_exp_bounds`, `exists_unique_ncc_global_solution`,
  `nccBoundQ3`, `nccBoundQ4`, `abs_nccAccel_le_nccBoundQ3`, `abs_nccSteer_le_nccBoundQ4`.

## Source correspondence & errata
From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
`\eqref{GrindEQ__3_11_}`–`\eqref{GrindEQ__3_17_}`, line 211, and
`\eqref{GrindEQ__5_40_}`–`\eqref{GrindEQ__5_57_}`. Source discrepancies: None.
-/
public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter Set Topology
open scoped BigOperators
/-! ### 1. Newtonian Feedback Laws and Inviscid Independence -/
section FeedbackLaws
variable {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
/-- Lateral damping and viscous coupling term `Z_i(w)` in the Newtonian steering law. -/
def nccLatTerm (μ₁ : ℝ) (g₂ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) : ℝ :=
  -μ₁ * speed w i * Real.sin (heading w i) +
    viscCoupling G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w i
/-- Longitudinal potential-minus-viscosity coupling term `Λ_i(w)` in the Newtonian acceleration. -/
def nccLambda (g₁ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) : ℝ :=
  longForce G P w i - viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w i
/-- State-dependent longitudinal gain `k_i(w)` of the Newtonian cruise controller. -/
def nccGainK (μ₂ : ℝ) (r g₁ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) : ℝ :=
  μ₂ + nccLambda G P g₁ w i / G.vStar + (G.vMax * Real.cos (heading w i) /
    (G.vStar * (G.vMax * Real.cos (heading w i) - G.vStar))) * r (-nccLambda G P g₁ w i)
/-- Longitudinal acceleration feedback law `F_i(w)` of the Newtonian cruise controller. -/
def nccAccel (μ₂ : ℝ) (r g₁ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) : ℝ :=
  -(1 / Real.cos (heading w i)) * (nccGainK G P μ₂ r g₁ w i *
    (speed w i * Real.cos (heading w i) - G.vStar) + nccLambda G P g₁ w i)
/-- Angular-rate steering feedback law `u_i(w)` of the Newtonian cruise controller. -/
def nccSteer (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) : ℝ :=
  (nccLatTerm G P μ₁ g₂ w i - deriv (P.U i) (posY w i) - latForce G P w i -
    b * Real.sin (heading w i) * nccAccel G P μ₂ r g₁ w i) * (steerBaseDenom G A b w i)⁻¹
/-- Closed-loop autonomous vector field on `TrafficState n` for the Newtonian cruise controller. -/
def nccVectorField (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : TrafficState n) : TrafficState n :=
  mkTrafficState (fun i ↦ speed w i * Real.cos (heading w i))
    (fun i ↦ speed w i * Real.sin (heading w i))
    (nccSteer G P A b μ₁ μ₂ r g₁ g₂ w) (nccAccel G P μ₂ r g₁ w)
lemma nccLatTerm_def (μ₁ : ℝ) (g₂ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) :
    nccLatTerm G P μ₁ g₂ w i = -μ₁ * speed w i * Real.sin (heading w i) +
      viscCoupling G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w i := by rfl
lemma nccLambda_def (g₁ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) :
    nccLambda G P g₁ w i = longForce G P w i -
      viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w i := by rfl
lemma nccGainK_def (μ₂ : ℝ) (r g₁ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) :
    nccGainK G P μ₂ r g₁ w i = μ₂ + nccLambda G P g₁ w i / G.vStar +
      (G.vMax * Real.cos (heading w i) / (G.vStar * (G.vMax * Real.cos (heading w i) - G.vStar))) *
        r (-nccLambda G P g₁ w i) := by rfl
lemma nccAccel_def (μ₂ : ℝ) (r g₁ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) :
    nccAccel G P μ₂ r g₁ w i = -(1 / Real.cos (heading w i)) * (nccGainK G P μ₂ r g₁ w i *
      (speed w i * Real.cos (heading w i) - G.vStar) + nccLambda G P g₁ w i) := by rfl
lemma nccSteer_def (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : TrafficState n) (i : Fin n) :
    nccSteer G P A b μ₁ μ₂ r g₁ g₂ w i = (nccLatTerm G P μ₁ g₂ w i - deriv (P.U i) (posY w i) -
      latForce G P w i - b * Real.sin (heading w i) * nccAccel G P μ₂ r g₁ w i) *
      (steerBaseDenom G A b w i)⁻¹ := by rfl
lemma nccVectorField_def (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : TrafficState n) :
    nccVectorField G P A b μ₁ μ₂ r g₁ g₂ w = mkTrafficState
      (fun i ↦ speed w i * Real.cos (heading w i)) (fun i ↦ speed w i * Real.sin (heading w i))
      (nccSteer G P A b μ₁ μ₂ r g₁ g₂ w) (nccAccel G P μ₂ r g₁ w) := by rfl
section Components
variable (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : TrafficState n) (i : Fin n)
@[simp, grind =] theorem posX_nccVectorField : posX (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ w) i =
    speed w i * Real.cos (heading w i) := by simp [nccVectorField_def]
@[simp, grind =] theorem posY_nccVectorField : posY (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ w) i =
    speed w i * Real.sin (heading w i) := by simp [nccVectorField_def]
@[simp, grind =] theorem heading_nccVectorField :
    heading (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ w) i = nccSteer G P A b μ₁ μ₂ r g₁ g₂ w i := by
  simp [nccVectorField_def]
@[simp, grind =] theorem speed_nccVectorField : speed (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ w) i =
    nccAccel G P μ₂ r g₁ w i := by simp [nccVectorField_def]
end Components
end FeedbackLaws

section GainBoundsAndDissipation
variable {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n} {A b μ₁ μ₂ : ℝ} {r g₁ g₂ : ℝ → ℝ}
private lemma viscCoupling_eq_zero_of_isInviscid (hInv : IsInviscid G P) (h : ℝ → ℝ)
    (z : TrafficState n → Fin n → ℝ) {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    viscCoupling G P h z w i = 0 := by
  rw [viscCoupling_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [(isInviscid_iff G P).mp hInv i j hij _ (((mem_roadDomain_iff G w).mp hw).2 i j hij), zero_mul]
/-- When `IsInviscid G P`, `nccAccel` on `roadDomain G` is independent of `g₁`. -/
theorem nccAccel_congr_of_isInviscid (hInv : IsInviscid G P) (μ₂ : ℝ) (r g₁ g₁' : ℝ → ℝ)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    nccAccel G P μ₂ r g₁ w i = nccAccel G P μ₂ r g₁' w i := by
  simp only [nccAccel_def, nccGainK_def, nccLambda_def,
    viscCoupling_eq_zero_of_isInviscid hInv _ _ hw]
/-- When `IsInviscid G P`, `nccSteer` on `roadDomain G` is independent of `g₁` and `g₂`. -/
theorem nccSteer_congr_of_isInviscid (hInv : IsInviscid G P) (A b μ₁ μ₂ : ℝ)
    (r g₁ g₁' g₂ g₂' : ℝ → ℝ) {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    nccSteer G P A b μ₁ μ₂ r g₁ g₂ w i = nccSteer G P A b μ₁ μ₂ r g₁' g₂' w i := by
  simp only [nccSteer_def, nccLatTerm_def, viscCoupling_eq_zero_of_isInviscid hInv _ _ hw,
    nccAccel_congr_of_isInviscid hInv μ₂ r g₁ g₁' hw]

/-! ### 2. Gain Estimates, Closed-Loop Regularity, and CLF Dissipation -/

private lemma vMax_cos_phi_sub_vStar_pos (hG : IsAdmissibleRoad G) :
    0 < Real.cos G.phi ∧ 0 < G.vMax * Real.cos G.phi - G.vStar := by
  have h := (div_lt_iff₀ hG.vMax_pos).mp hG.vStar_div_vMax_lt_cos_phi
  exact ⟨(div_pos hG.vStar_pos hG.vMax_pos).trans hG.vStar_div_vMax_lt_cos_phi,
    by linarith [show G.vMax * Real.cos G.phi = Real.cos G.phi * G.vMax by ring]⟩
private lemma roadDomain_cos_and_gap_pos (hG : IsAdmissibleRoad G) {w : TrafficState n}
    (hw : w ∈ roadDomain G) (i : Fin n) : 0 < Real.cos (heading w i) ∧
      Real.cos G.phi < Real.cos (heading w i) ∧ 0 < G.vMax * Real.cos (heading w i) - G.vStar := by
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
  obtain ⟨hcos_phi, hgap_phi⟩ := vMax_cos_phi_sub_vStar_pos hG
  have hcos_gt := hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hbox.2.2.1, hbox.2.2.2.1⟩)
  exact ⟨hcos_phi.trans hcos_gt, hcos_gt, by nlinarith [hG.vMax_pos]⟩
private lemma monotone_of_deriv_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_pos : ∀ x, 0 < deriv g x) : Monotone g :=
  monotone_of_deriv_nonneg (hg.differentiable one_ne_zero) fun x ↦ (hg_pos x).le
/-- Lower bound `μ₂ ≤ nccGainK` and two-sided domination of `nccLambda` by `nccGainK`. -/
theorem nccLambda_bounds_of_gainK (P : CruisePotentials n) (g₁ : ℝ → ℝ) (hG : IsAdmissibleRoad G)
    (hμ₂ : 0 < μ₂) (hr_ge : ∀ x, max 0 x ≤ r x) {w : TrafficState n} (hw : w ∈ roadDomain G)
    (i : Fin n) : -(nccGainK G P μ₂ r g₁ w i * (G.vMax * Real.cos (heading w i) - G.vStar)) ≤
      nccLambda G P g₁ w i ∧ nccLambda G P g₁ w i ≤ nccGainK G P μ₂ r g₁ w i * G.vStar ∧
      μ₂ ≤ nccGainK G P μ₂ r g₁ w i := by
  obtain ⟨hcos_pos, -, hgap⟩ := roadDomain_cos_and_gap_pos hG hw i
  have hvS := hG.vStar_pos; let Λ := nccLambda G P g₁ w i
  have hcoef := (div_pos (mul_pos hG.vMax_pos hcos_pos) (mul_pos hvS hgap)).le
  have hk0 : μ₂ + Λ / G.vStar ≤ nccGainK G P μ₂ r g₁ w i := by
    rw [nccGainK_def]; linarith [mul_nonneg hcoef ((le_max_left 0 (-Λ)).trans (hr_ge (-Λ)))]
  have hk1 : μ₂ - Λ / (G.vMax * Real.cos (heading w i) - G.vStar) ≤ nccGainK G P μ₂ r g₁ w i := by
    have hid : μ₂ + Λ / G.vStar + (G.vMax * Real.cos (heading w i) /
        (G.vStar * (G.vMax * Real.cos (heading w i) - G.vStar))) * (-Λ) =
        μ₂ - Λ / (G.vMax * Real.cos (heading w i) - G.vStar) := by
      field_simp [hvS.ne', hgap.ne']; ring
    rw [nccGainK_def, ← hid]
    linarith [mul_le_mul_of_nonneg_left ((le_max_right 0 (-Λ)).trans (hr_ge (-Λ))) hcoef]
  exact ⟨by linarith [(div_le_iff₀ hgap).mp (show -Λ / _ ≤ nccGainK G P μ₂ r g₁ w i by
      rw [neg_div]; linarith)], (div_le_iff₀ hvS).mp (by linarith), (le_total 0 Λ).elim
      (fun h ↦ by linarith [div_nonneg h hvS.le])
      fun h ↦ by linarith [div_nonpos_of_nonpos_of_nonneg h hgap.le]⟩
/-- Sublevel upper bound on `1 / (G.vMax * Real.cos (heading w i) - G.vStar)` on `roadDomain G`. -/
theorem inv_vMax_cos_sub_vStar_le (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G)
    (i : Fin n) : 1 / (G.vMax * Real.cos (heading w i) - G.vStar) ≤
      (A + (1 - Real.cos G.phi) * newtonianCLF G P A b w) / (A * (G.vMax - G.vStar) +
        (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * newtonianCLF G P A b w) := by
  let H := newtonianCLF G P A b w; have hH_nn : 0 ≤ H := newtonianCLF_nonneg hG hP hA hb hw
  have h1c := hG.one_sub_cos_phi_pos; obtain ⟨-, hgap_phi⟩ := vMax_cos_phi_sub_vStar_pos hG
  have hθ_bd := (newtonianCLF_size_bounds hG hP hA hb hw).1 i
  have hω := angleSizeBound_mem_Ico hG hA H
  have hω_pi : angleSizeBound G A H ≤ Real.pi :=
    (hω.2.trans (by linarith [hG.phi_lt_pi_div_two, Real.pi_pos])).le
  have hcos_ge : Real.cos (angleSizeBound G A H) ≤ Real.cos (heading w i) :=
    Real.cos_abs (heading w i) ▸ Real.antitoneOn_cos ⟨abs_nonneg _, hθ_bd.trans hω_pi⟩
      ⟨hω.1, hω_pi⟩ hθ_bd
  have hden_A : 0 < A + (1 - Real.cos G.phi) * H :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg h1c.le hH_nn)
  have hdiv_le : (A * (1 - Real.cos G.phi)) / (A + (1 - Real.cos G.phi) * H) ≤ 1 - Real.cos G.phi :=
    (div_le_iff₀ hden_A).mpr (by nlinarith [sq_nonneg (1 - Real.cos G.phi)])
  have hcos_ω : Real.cos (angleSizeBound G A H) =
      Real.cos G.phi + (A * (1 - Real.cos G.phi)) / (A + (1 - Real.cos G.phi) * H) := by
    rw [angleSizeBound_def, max_eq_left hH_nn, mul_comm H, Real.cos_arccos]
    · linarith [Real.neg_one_le_cos G.phi, div_pos (mul_pos hA h1c) hden_A]
    · linarith
  have hid : G.vMax * (Real.cos G.phi + (A * (1 - Real.cos G.phi)) /
      (A + (1 - Real.cos G.phi) * H)) - G.vStar = (A * (G.vMax - G.vStar) +
        (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * H) /
      (A + (1 - Real.cos G.phi) * H) := by field_simp [hden_A.ne']; ring
  simpa [one_div_div] using one_div_le_one_div_of_le (div_pos (add_pos_of_pos_of_nonneg
    (mul_pos hA (sub_pos.mpr hG.vStar_lt_vMax)) (mul_nonneg (mul_nonneg hgap_phi.le h1c.le) hH_nn))
    hden_A) (by linarith [mul_le_mul_of_nonneg_left (hcos_ω ▸ hcos_ge) hG.vMax_pos.le])
/-- Monotonicity of the rational heading-gap bound. -/
theorem monotone_nccHeadingDenomBound (hG : IsAdmissibleRoad G) (hA : 0 < A) :
    Monotone (fun s : ℝ ↦ (A + (1 - Real.cos G.phi) * max s 0) / (A * (G.vMax - G.vStar) +
      (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * max s 0)) := fun s₁ s₂ hs ↦ by
  obtain ⟨-, hgap_phi⟩ := vMax_cos_phi_sub_vStar_pos hG
  have hden (s : ℝ) : 0 < A * (G.vMax - G.vStar) +
      (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * max s 0 :=
    add_pos_of_pos_of_nonneg (mul_pos hA (sub_pos.mpr hG.vStar_lt_vMax))
      (mul_nonneg (mul_nonneg hgap_phi.le hG.one_sub_cos_phi_pos.le) (le_max_right _ _))
  rw [div_le_div_iff₀ (hden s₁) (hden s₂)]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA.le hG.vMax_pos.le)
    (sq_nonneg (1 - Real.cos G.phi))) (sub_nonneg.mpr (max_le_max_right 0 hs))]
/-- Non-decreasing sublevel upper bound `ψ_i(s)` on `|nccLambda G P g₁ w i|`. -/
def nccLambdaBound (G : RoadGeometry n) (P : CruisePotentials n) (g₁ : ℝ → ℝ) (i : Fin n)
    (s : ℝ) : ℝ := ∑ j ∈ Finset.univ.erase i,
    sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam) +
  max 0 (g₁ G.vMax - g₁ 0) *
    ∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam)
lemma nccLambdaBound_def (G : RoadGeometry n) (P : CruisePotentials n) (g₁ : ℝ → ℝ) (i : Fin n)
    (s : ℝ) : nccLambdaBound G P g₁ i s = ∑ j ∈ Finset.univ.erase i,
      sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam) +
      max 0 (g₁ G.vMax - g₁ 0) * ∑ j ∈ Finset.univ.erase i,
        sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) := by rfl
private lemma sSup_kappa_nonneg (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j)
    (s : ℝ) : 0 ≤ sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) := by
  have hr := distSizeBound_mem_Ioc hP hij s
  exact (hP.kappa_eq_zero_of_lam_le hij le_rfl).symm.trans_le (le_csSup
    (isCompact_Icc.image_of_continuousOn ((hP.kappa_contDiffOn hij).continuousOn.mono
      fun _ hx ↦ hr.1.trans_le hx.1)).bddAbove ⟨P.lam, ⟨hr.2, le_rfl⟩, rfl⟩)
private lemma nccLambdaBound_nonneg_and_mono (hP : IsAdmissiblePotentials G P) (g₁ : ℝ → ℝ)
    (i : Fin n) : (∀ s, 0 ≤ nccLambdaBound G P g₁ i s) ∧ Monotone (nccLambdaBound G P g₁ i) := by
  refine ⟨fun s ↦ add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (mul_nonneg (le_max_left 0 _)
      (Finset.sum_nonneg fun j hj ↦ sSup_kappa_nonneg hP (Finset.mem_erase.mp hj).1.symm s)),
    fun s₁ s₂ hs ↦ add_le_add (Finset.sum_le_sum fun j hj ↦ antitoneOn_sSup_abs_deriv_V hP
      (Finset.mem_erase.mp hj).1.symm (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₂)
      (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₁)
      (antitone_distSizeBound hP (Finset.mem_erase.mp hj).1.symm hs))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ antitoneOn_sSup_kappa hP
        (Finset.mem_erase.mp hj).1.symm
        (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₂)
        (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₁)
        (antitone_distSizeBound hP (Finset.mem_erase.mp hj).1.symm hs)) (le_max_left 0 _))⟩
  have hij := (Finset.mem_erase.mp hj).1.symm; have hr := distSizeBound_mem_Ioc hP hij s
  exact (abs_nonneg (deriv (P.V i j) P.lam)).trans (le_csSup
    (isCompact_Icc.image_of_continuousOn (((contDiffOn_deriv_V hP hij).continuousOn.abs).mono
      fun _ hx ↦ hr.1.trans_le hx.1)).bddAbove ⟨P.lam, ⟨hr.2, le_rfl⟩, rfl⟩)
private lemma abs_viscCoupling_mono_le (hP : IsAdmissiblePotentials G P) {g : ℝ → ℝ}
    (hm : Monotone g) (z : TrafficState n → Fin n → ℝ) {c₁ c₂ s : ℝ} {w : TrafficState n}
    (hw : w ∈ roadDomain G) (hz : ∀ k, z w k ∈ Icc c₁ c₂)
    (hd : ∀ i j, i ≠ j → distSizeBound G P i j s ≤ ellipticalDist G w i j) (i : Fin n) :
    |viscCoupling G P g z w i| ≤ max 0 (g c₂ - g c₁) *
      ∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) := by
  refine (abs_viscCoupling_le hP g z hw (fun _ _ h ↦ distSizeBound_mem_Ioc hP h s) hd i).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_; rw [mul_comm (max 0 _)]
  exact mul_le_mul_of_nonneg_left ((abs_le.mpr ⟨by linarith [hm (hz j).1, hm (hz i).2],
    by linarith [hm (hz j).2, hm (hz i).1]⟩).trans (le_max_right _ _))
    (sSup_kappa_nonneg hP (Finset.mem_erase.mp hj).1.symm s)
/-- Sublevel bound `|nccLambda G P g₁ w i| ≤ nccLambdaBound G P g₁ i s`. -/
theorem abs_nccLambda_le_of_sublevel {s : ℝ} (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x) {w : TrafficState n}
    (hw : w ∈ roadDomain G) (hs : newtonianCLF G P A b w ≤ s) (i : Fin n) :
    |nccLambda G P g₁ w i| ≤ nccLambdaBound G P g₁ i s := by
  have hd_bd := (newtonianCLF_size_bounds_of_le hG hP hA hb hw hs).2.2
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1
  have hvisc := abs_viscCoupling_mono_le hP (monotone_of_deriv_pos hg₁ hg₁_pos)
    (fun s k ↦ speed s k * Real.cos (heading s k)) hw
    (fun k ↦ ⟨mul_nonneg (hbox k).2.2.2.2.1.le (roadDomain_cos_and_gap_pos hG hw k).1.le,
      (mul_le_of_le_one_right (hbox k).2.2.2.2.1.le
        (Real.cos_le_one (heading w k))).trans (hbox k).2.2.2.2.2.le⟩) hd_bd i
  rw [nccLambda_def, nccLambdaBound_def]
  exact (abs_sub_le _ 0 _).trans (by
    rw [sub_zero, zero_sub, abs_neg]
    exact add_le_add (abs_longForce_le hG hP hw (fun _ _ h ↦ distSizeBound_mem_Ioc hP h s) hd_bd i)
      hvisc)
/-- Non-decreasing sublevel upper bound `Θ_i(s)` on the state-dependent gain `nccGainK`. -/
def nccTheta (G : RoadGeometry n) (P : CruisePotentials n) (A μ₂ : ℝ) (r g₁ : ℝ → ℝ)
    (i : Fin n) (s : ℝ) : ℝ := μ₂ + nccLambdaBound G P g₁ i s / G.vStar +
  (G.vMax * (A + (1 - Real.cos G.phi) * max s 0) / (G.vStar * (A * (G.vMax - G.vStar) +
    (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * max s 0))) *
    sSup (r '' Icc (-nccLambdaBound G P g₁ i s) (nccLambdaBound G P g₁ i s))
lemma nccTheta_def (G : RoadGeometry n) (P : CruisePotentials n) (A μ₂ : ℝ) (r g₁ : ℝ → ℝ)
    (i : Fin n) (s : ℝ) : nccTheta G P A μ₂ r g₁ i s = μ₂ + nccLambdaBound G P g₁ i s / G.vStar +
      (G.vMax * (A + (1 - Real.cos G.phi) * max s 0) / (G.vStar * (A * (G.vMax - G.vStar) +
        (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * max s 0))) *
        sSup (r '' Icc (-nccLambdaBound G P g₁ i s) (nccLambdaBound G P g₁ i s)) := by rfl
private def nccRatFactor (G : RoadGeometry n) (A s : ℝ) : ℝ :=
  G.vMax * (A + (1 - Real.cos G.phi) * max s 0) / (G.vStar * (A * (G.vMax - G.vStar) +
    (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * max s 0))
private lemma nccRatFactor_nonneg_and_mono (hG : IsAdmissibleRoad G) (hA : 0 < A) :
    (∀ s, 0 ≤ nccRatFactor G A s) ∧ Monotone (nccRatFactor G A) := by
  obtain ⟨-, hgap_phi⟩ := vMax_cos_phi_sub_vStar_pos hG
  refine ⟨fun s ↦ div_nonneg (mul_nonneg hG.vMax_pos.le
    (add_nonneg hA.le (mul_nonneg hG.one_sub_cos_phi_pos.le (le_max_right _ _))))
    (mul_nonneg hG.vStar_pos.le (add_nonneg (mul_nonneg hA.le (sub_pos.mpr hG.vStar_lt_vMax).le)
      (mul_nonneg (mul_nonneg hgap_phi.le hG.one_sub_cos_phi_pos.le) (le_max_right _ _)))),
    fun s₁ s₂ hs ↦ ?_⟩
  have hrew (s : ℝ) : nccRatFactor G A s = (G.vMax / G.vStar) *
      ((A + (1 - Real.cos G.phi) * max s 0) / (A * (G.vMax - G.vStar) +
        (G.vMax * Real.cos G.phi - G.vStar) * (1 - Real.cos G.phi) * max s 0)) := by
    dsimp [nccRatFactor]; rw [div_mul_div_comm]
  rw [hrew s₁, hrew s₂]; exact mul_le_mul_of_nonneg_left (monotone_nccHeadingDenomBound hG hA hs)
    (div_pos hG.vMax_pos hG.vStar_pos).le
private lemma sSup_r_nonneg_and_mono (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    0 ≤ sSup (r '' Icc (-R₁) R₁) ∧ sSup (r '' Icc (-R₁) R₁) ≤ sSup (r '' Icc (-R₂) R₂) :=
  ⟨(by simpa using hr_ge 0 : 0 ≤ r 0).trans (le_csSup (isCompact_Icc.image hr.continuous).bddAbove
      ⟨0, ⟨by linarith, hR₁⟩, rfl⟩),
    csSup_le_csSup (isCompact_Icc.image hr.continuous).bddAbove ⟨r 0, 0, ⟨by linarith, hR₁⟩, rfl⟩
      (image_mono (Icc_subset_Icc (neg_le_neg hR) hR))⟩
/-- Monotonicity of `nccTheta G P A μ₂ r g₁ i`. -/
theorem monotone_nccTheta (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) (i : Fin n) :
    Monotone (nccTheta G P A μ₂ r g₁ i) := fun s₁ s₂ hs ↦ by
  obtain ⟨hΛ_nn, hΛ_mono⟩ := nccLambdaBound_nonneg_and_mono hP g₁ i
  obtain ⟨hr_nn₁, hr_mono⟩ := sSup_r_nonneg_and_mono hr hr_ge (hΛ_nn s₁) (hΛ_mono hs)
  obtain ⟨hrat_nn, hrat_mono⟩ := nccRatFactor_nonneg_and_mono hG hA
  change _ + _ + nccRatFactor G A s₁ * _ ≤ _ + _ + nccRatFactor G A s₂ * _
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (hΛ_mono hs) hG.vStar_pos.le))
    (mul_le_mul (hrat_mono hs) hr_mono hr_nn₁ (hrat_nn s₂))
/-- Lower bound `μ₂ ≤ nccTheta G P A μ₂ r g₁ i s`. -/
theorem mu2_le_nccTheta (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) (i : Fin n) (s : ℝ) :
    μ₂ ≤ nccTheta G P A μ₂ r g₁ i s := by
  have hΛ_nn := (nccLambdaBound_nonneg_and_mono hP g₁ i).1 s
  change μ₂ ≤ μ₂ + _ + nccRatFactor G A s * _
  linarith [div_nonneg hΛ_nn hG.vStar_pos.le, mul_nonneg ((nccRatFactor_nonneg_and_mono hG hA).1 s)
    (sSup_r_nonneg_and_mono hr hr_ge hΛ_nn le_rfl).1]
/-- Upper bound `nccGainK G P μ₂ r g₁ w i ≤ nccTheta G P A μ₂ r g₁ i (newtonianCLF G P A b w)`. -/
theorem nccGainK_le_nccTheta (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hr : ContDiff ℝ 1 r)
    (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    nccGainK G P μ₂ r g₁ w i ≤ nccTheta G P A μ₂ r g₁ i (newtonianCLF G P A b w) := by
  let H := newtonianCLF G P A b w; have hH_nn : 0 ≤ H := newtonianCLF_nonneg hG hP hA hb hw
  obtain ⟨_, -, hgap⟩ := roadDomain_cos_and_gap_pos hG hw i
  have hΛ_bd := abs_nccLambda_le_of_sublevel hG hP hA hb hg₁ hg₁_pos hw le_rfl i
  have hcoef_le : G.vMax * Real.cos (heading w i) /
      (G.vStar * (G.vMax * Real.cos (heading w i) - G.vStar)) ≤ nccRatFactor G A H := by
    refine (show _ ≤ (G.vMax / G.vStar) * (1 / (G.vMax * Real.cos (heading w i) - G.vStar)) by
      rw [div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hG.vMax_pos.le (Real.cos_le_one _))
        (mul_pos hG.vStar_pos hgap).le).trans ?_
    dsimp [nccRatFactor]; rw [max_eq_left hH_nn, ← div_mul_div_comm]
    exact mul_le_mul_of_nonneg_left (inv_vMax_cos_sub_vStar_le hG hP hA hb hw i)
      (div_pos hG.vMax_pos hG.vStar_pos).le
  change μ₂ + _ + _ ≤ μ₂ + _ + nccRatFactor G A H * _
  exact add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right ((le_abs_self _).trans hΛ_bd) hG.vStar_pos.le))
    (mul_le_mul hcoef_le (le_csSup (isCompact_Icc.image hr.continuous).bddAbove
      ⟨-nccLambda G P g₁ w i, abs_le.mp ((abs_neg _).trans_le hΛ_bd), rfl⟩)
      ((le_max_left 0 _).trans (hr_ge _)) ((nccRatFactor_nonneg_and_mono hG hA).1 H))
private lemma cdOn1 {s : Set (TrafficState n)} {f : TrafficState n → ℝ} (h : ContDiff ℝ ⊤ f) :
    ContDiffOn ℝ 1 f s := (h.of_le le_top).contDiffOn
private lemma contDiffOn_nccLambda (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hg₁ : ContDiff ℝ 1 g₁) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ nccLambda G P g₁ w i) (roadDomain G) := by
  simp_rw [nccLambda_def]; exact (contDiffOn_longForce hG hP i).sub
    (contDiffOn_viscCoupling hG hP hg₁ (fun _ ↦ cdOn1 (by fun_prop)) i)
/-- `nccGainK G P μ₂ r g₁ · i` is `C¹` on `roadDomain G`. -/
theorem contDiffOn_nccGainK (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (μ₂ : ℝ)
    (hr : ContDiff ℝ 1 r) (hg₁ : ContDiff ℝ 1 g₁) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ nccGainK G P μ₂ r g₁ w i) (roadDomain G) := by
  simp_rw [nccGainK_def]; have hΛ := contDiffOn_nccLambda hG hP hg₁ i
  have hcos : ContDiffOn ℝ 1 (fun w : TrafficState n ↦ Real.cos (heading w i)) (roadDomain G) :=
    cdOn1 (by fun_prop)
  exact (contDiffOn_const.add (hΛ.div_const G.vStar)).add (((contDiffOn_const.mul hcos).div
    (contDiffOn_const.mul ((contDiffOn_const.mul hcos).sub contDiffOn_const))
    fun w hw ↦ (mul_pos hG.vStar_pos (roadDomain_cos_and_gap_pos hG hw i).2.2).ne').mul
    (hr.comp_contDiffOn hΛ.neg))
/-- `nccAccel G P μ₂ r g₁ · i` is `C¹` on `roadDomain G`. -/
theorem contDiffOn_nccAccel (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (μ₂ : ℝ)
    (hr : ContDiff ℝ 1 r) (hg₁ : ContDiff ℝ 1 g₁) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ nccAccel G P μ₂ r g₁ w i) (roadDomain G) := by
  simp_rw [nccAccel_def]
  exact ((contDiffOn_const.div (cdOn1 (by fun_prop)) fun w hw ↦
    (roadDomain_cos_and_gap_pos hG hw i).1.ne').neg).mul (((contDiffOn_nccGainK hG hP μ₂ hr hg₁
      i).mul ((cdOn1 (by fun_prop)).sub contDiffOn_const)).add (contDiffOn_nccLambda hG hP hg₁ i))
/-- `nccSteer G P A b μ₁ μ₂ r g₁ g₂ · i` is `C¹` on `roadDomain G`. -/
theorem contDiffOn_nccSteer (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hb : 1 - G.vStar / G.vMax < b) (μ₁ μ₂ : ℝ) (hr : ContDiff ℝ 1 r) (hg₁ : ContDiff ℝ 1 g₁)
    (hg₂ : ContDiff ℝ 1 g₂) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ w i) (roadDomain G) := by
  simp_rw [nccSteer_def, nccLatTerm_def]
  have hU' := (contDiffOn_deriv_U hP i).comp (cdOn1 (by fun_prop)) fun w hw ↦
    ⟨((mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i).1,
      ((mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i).2.1⟩
  exact (((((cdOn1 (by fun_prop)).add
    (contDiffOn_viscCoupling hG hP hg₂ (fun _ ↦ cdOn1 (by fun_prop)) i)).sub hU').sub
    (contDiffOn_latForce hG hP i)).sub ((cdOn1 (by fun_prop)).mul
    (contDiffOn_nccAccel hG hP μ₂ hr hg₁ i))).mul (((contDiffOn_steerBaseDenom hG A b i).of_le
      le_top).inv fun w hw ↦ (steerBaseDenom_pos_and_bound hG hA hb hw i).1.ne')
/-- `nccVectorField G P A b μ₁ μ₂ r g₁ g₂` is `C¹` on `roadDomain G`. -/
theorem contDiffOn_nccVectorField (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (μ₁ μ₂ : ℝ) (hr : ContDiff ℝ 1 r)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) :
    ContDiffOn ℝ 1 (nccVectorField G P A b μ₁ μ₂ r g₁ g₂) (roadDomain G) := by
  rw [funext (nccVectorField_def G P A b μ₁ μ₂ r g₁ g₂)]
  exact contDiffOn_mkTrafficState (fun _ ↦ cdOn1 (by fun_prop)) (fun _ ↦ cdOn1 (by fun_prop))
    (fun i ↦ contDiffOn_nccSteer hG hP hA hb μ₁ μ₂ hr hg₁ hg₂ i)
    (fun i ↦ contDiffOn_nccAccel hG hP μ₂ hr hg₁ i)
/-- Closed-loop CLF dissipation rate `Γ(w)` of the Newtonian cruise controller. -/
def nccDissipation (G : RoadGeometry n) (P : CruisePotentials n) (μ₁ μ₂ : ℝ) (g₁ g₂ : ℝ → ℝ)
    (w : TrafficState n) : ℝ := ∑ i, μ₂ * (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
  ∑ i, μ₁ * (speed w i * Real.sin (heading w i)) ^ 2 +
  viscDissipation G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w +
  viscDissipation G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w
lemma nccDissipation_def (G : RoadGeometry n) (P : CruisePotentials n) (μ₁ μ₂ : ℝ) (g₁ g₂ : ℝ → ℝ)
    (w : TrafficState n) : nccDissipation G P μ₁ μ₂ g₁ g₂ w =
      ∑ i, μ₂ * (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        ∑ i, μ₁ * (speed w i * Real.sin (heading w i)) ^ 2 +
        viscDissipation G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w +
        viscDissipation G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w := by rfl
/-- Nonnegativity of `nccDissipation` on `roadDomain G`. -/
theorem nccDissipation_nonneg (hP : IsAdmissiblePotentials G P) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂ : ContDiff ℝ 1 g₂)
    (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    0 ≤ nccDissipation G P μ₁ μ₂ g₁ g₂ w := by
  rw [nccDissipation_def]
  exact add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hμ₂.le
      (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hμ₁.le (sq_nonneg _)))
    (viscDissipation_nonneg hP (monotone_of_deriv_pos hg₂ hg₂_pos) _ hw))
    (viscDissipation_nonneg hP (monotone_of_deriv_pos hg₁ hg₁_pos) _ hw)
/-- `HasDerivWithinAt` dissipation bound for `newtonianCLF` along a closed-loop NCC trajectory. -/
theorem hasDerivWithinAt_newtonianCLF_ncc (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w : ℝ → TrafficState n} {s : Set ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hdw : HasDerivWithinAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w t)) s t) :
    ∃ H' : ℝ, HasDerivWithinAt (fun τ ↦ newtonianCLF G P A b (w τ)) H' s t ∧
      H' ≤ -nccDissipation G P μ₁ μ₂ g₁ g₂ (w t) ∧ H' ≤ 0 := by
  obtain ⟨hx, hy, hθ, hv⟩ := hasDerivWithinAt_trafficState_iff.mp hdw
  simp only [posX_nccVectorField, posY_nccVectorField, heading_nccVectorField,
    speed_nccVectorField] at hx hy hθ hv
  have hdH := hasDerivWithinAt_newtonianCLF (A := A) (b := b) hG hP hw hx hy hθ hv
  have hrew₁ (i : Fin n) : (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
      (nccAccel G P μ₂ r g₁ (w t) i * Real.cos (heading (w t) i) + longForce G P (w t) i) =
      -(nccGainK G P μ₂ r g₁ (w t) i * (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) ^ 2) +
        (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
          viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) (w t) i := by
    rw [nccAccel_def, nccLambda_def]; field_simp [(roadDomain_cos_and_gap_pos hG hw i).1.ne']; ring
  have hrew₂ (i : Fin n) : speed (w t) i * Real.sin (heading (w t) i) *
      (b * Real.sin (heading (w t) i) * nccAccel G P μ₂ r g₁ (w t) i +
        steerBaseDenom G A b (w t) i * nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) i +
        deriv (P.U i) (posY (w t) i) + latForce G P (w t) i) =
      -(μ₁ * (speed (w t) i * Real.sin (heading (w t) i)) ^ 2) +
      (speed (w t) i * Real.sin (heading (w t) i) - 0) *
        viscCoupling G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) (w t) i := by
    rw [nccSteer_def, nccLatTerm_def]
    field_simp [(steerBaseDenom_pos_and_bound hG hA hb hw i).1.ne']; ring
  have hk_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
    (nccLambda_bounds_of_gainK P g₁ hG hμ₂ hr_ge hw i).2.2
    (sq_nonneg (speed (w t) i * Real.cos (heading (w t) i) - G.vStar))
  have hΓ_nn := nccDissipation_nonneg hP hμ₁ hμ₂ hg₁ hg₁_pos hg₂ hg₂_pos hw
  refine ⟨_, hdH, ?_, ?_⟩ <;> simp_rw [hrew₁, hrew₂, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    <;> rw [sum_sub_mul_viscCoupling hG hP g₁ (fun s k ↦ speed s k * Real.cos (heading s k))
      G.vStar hw, sum_sub_mul_viscCoupling hG hP g₂ (fun s k ↦ speed s k * Real.sin (heading s k))
      0 hw]
  · rw [nccDissipation_def]; linarith
  · rw [nccDissipation_def] at hΓ_nn; linarith
/-- Two-sided `HasDerivAt` dissipation bound for `newtonianCLF` along an NCC trajectory. -/
theorem hasDerivAt_newtonianCLF_ncc (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n} {t : ℝ}
    (hw : w t ∈ roadDomain G)
    (hdw : HasDerivAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w t)) t) :
    ∃ H' : ℝ, HasDerivAt (fun τ ↦ newtonianCLF G P A b (w τ)) H' t ∧
      H' ≤ -nccDissipation G P μ₁ μ₂ g₁ g₂ (w t) ∧ H' ≤ 0 := by
  obtain ⟨H', hd, hle1, hle2⟩ := hasDerivWithinAt_newtonianCLF_ncc hG hP hA hb hμ₁ hμ₂ hr_ge
    hg₁ hg₁_pos hg₂ hg₂_pos hw hdw.hasDerivWithinAt
  exact ⟨H', hasDerivWithinAt_univ.mp hd, hle1, hle2⟩
private lemma contOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w w' : ℝ → E}
    {t : ℝ} (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt w (w' s) (Ici 0) s) :
    ContinuousOn w (Icc 0 t) := fun s hs ↦ hs.1.eq_or_lt.elim
  (fun h ↦ by subst h; exact (hd 0 hs).continuousWithinAt.mono Icc_subset_Ici_self)
  fun hs_pos ↦ ((hd s hs).hasDerivAt (Ici_mem_nhds hs_pos)).continuousAt.continuousWithinAt
private lemma le_init_of_deriv_nonpos {V : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn V (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, ∃ V' : ℝ, HasDerivWithinAt V V' (Ici s) s ∧ V' ≤ 0) : V t ≤ V 0 := by
  classical choose V' hV' using hd
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V' := fun s ↦ if hs : s ∈ Ico 0 t then V' s hs else 0) (lam := 0) hcont
    (fun s hs ↦ by split_ifs; exact (hV' s hs).1)
    (fun s hs ↦ by split_ifs; simpa using (hV' s hs).2) ⟨ht, le_rfl⟩
/-- Energy non-increase `newtonianCLF G P A b (w t) ≤ newtonianCLF G P A b (w 0)` on `[0, t]`. -/
theorem newtonianCLF_le_init (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n} {t : ℝ}
    (hw : ∀ s ∈ Icc 0 t, w s ∈ roadDomain G ∧
      HasDerivWithinAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w s)) (Ici 0) s)
    (ht : 0 ≤ t) : newtonianCLF G P A b (w t) ≤ newtonianCLF G P A b (w 0) := by
  refine le_init_of_deriv_nonpos ht ((contDiffOn_newtonianCLF A b hG hP).continuousOn.comp
    (contOn_Icc fun s hs ↦ (hw s hs).2) fun s hs ↦ (hw s hs).1) fun s hs ↦ ?_
  obtain ⟨H', hd, -, hle0⟩ := hasDerivWithinAt_newtonianCLF_ncc hG hP hA hb hμ₁ hμ₂ hr_ge hg₁
    hg₁_pos hg₂ hg₂_pos (hw s ⟨hs.1, hs.2.le⟩).1
    ((hw s ⟨hs.1, hs.2.le⟩).2.mono (Ici_subset_Ici.mpr hs.1))
  exact ⟨H', hd, hle0⟩

/-! ### 3. Speed Comparison, Global Forward Well-Posedness, and Control Envelopes -/
/-- Pointwise acceleration bounds on `roadDomain G`. -/
theorem nccAccel_bounds_of_roadDomain (P : CruisePotentials n) (g₁ : ℝ → ℝ)
    (hG : IsAdmissibleRoad G) (hμ₂ : 0 < μ₂) (hr_ge : ∀ x, max 0 x ≤ r x)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    -(nccGainK G P μ₂ r g₁ w i * speed w i) ≤ nccAccel G P μ₂ r g₁ w i ∧
      nccAccel G P μ₂ r g₁ w i ≤ nccGainK G P μ₂ r g₁ w i * (G.vMax - speed w i) ∧
      |nccAccel G P μ₂ r g₁ w i| ≤ nccGainK G P μ₂ r g₁ w i * G.vMax := by
  obtain ⟨hΛ_lo, hΛ_hi, hk_ge⟩ := nccLambda_bounds_of_gainK P g₁ hG hμ₂ hr_ge hw i
  have hcos_pos := (roadDomain_cos_and_gap_pos hG hw i).1
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
  have hk_pos : 0 < nccGainK G P μ₂ r g₁ w i := hμ₂.trans_le hk_ge
  have heq : nccAccel G P μ₂ r g₁ w i = -(nccGainK G P μ₂ r g₁ w i *
      (speed w i * Real.cos (heading w i) - G.vStar) + nccLambda G P g₁ w i) /
      Real.cos (heading w i) := by rw [nccAccel_def]; ring
  have hlo : -(nccGainK G P μ₂ r g₁ w i * speed w i) ≤ nccAccel G P μ₂ r g₁ w i := by
    rw [heq, le_div_iff₀ hcos_pos]; linarith
  have hhi : nccAccel G P μ₂ r g₁ w i ≤ nccGainK G P μ₂ r g₁ w i * (G.vMax - speed w i) := by
    rw [heq, div_le_iff₀ hcos_pos]; linarith
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hbox.2.2.2.2.2.le hk_pos.le],
    by linarith [mul_nonneg hk_pos.le hbox.2.2.2.2.1.le]⟩⟩
/-- Exponential speed comparison inequalities along any closed-loop NCC trajectory on `[0, t]`. -/
theorem ncc_speed_exp_bounds (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w : ℝ → TrafficState n} {t : ℝ} (hw : ∀ s ∈ Icc 0 t, w s ∈ roadDomain G ∧
      HasDerivWithinAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w s)) (Ici 0) s)
    (ht : 0 ≤ t) (i : Fin n) :
    let M_i := nccTheta G P A μ₂ r g₁ i (newtonianCLF G P A b (w 0))
    speed (w 0) i * Real.exp (-M_i * t) ≤ speed (w t) i ∧
      speed (w t) i ≤ speed (w 0) i * Real.exp (-M_i * t) + (1 - Real.exp (-M_i * t)) * G.vMax := by
  intro M_i
  have hw_cont :=
    (contDiff_speed i).continuous.comp_continuousOn (contOn_Icc fun s hs ↦ (hw s hs).2)
  have hvd : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun τ ↦ speed (w τ) i) (nccAccel G P μ₂ r g₁ (w s) i) (Ici s) s :=
    fun s hs ↦ by
      have hv := (hasDerivWithinAt_trafficState_iff.mp (hw s ⟨hs.1, hs.2.le⟩).2).2.2.2 i
      rw [speed_nccVectorField] at hv; exact hv.mono (Ici_subset_Ici.mpr hs.1)
  have hF_bd : ∀ s ∈ Ico 0 t, -M_i * speed (w s) i ≤ nccAccel G P μ₂ r g₁ (w s) i ∧
      nccAccel G P μ₂ r g₁ (w s) i ≤ -M_i * (speed (w s) i - G.vMax) := fun s hs ↦ by
    have hH_le := newtonianCLF_le_init hG hP hA hb hμ₁ hμ₂ hr_ge hg₁ hg₁_pos hg₂ hg₂_pos
      (fun u hu ↦ hw u ⟨hu.1, hu.2.trans hs.2.le⟩) hs.1
    have hk_le := (nccGainK_le_nccTheta (μ₂ := μ₂) hG hP hA hb hr hr_ge hg₁ hg₁_pos
      (hw s ⟨hs.1, hs.2.le⟩).1 i).trans (monotone_nccTheta (μ₂ := μ₂) hG hP hA hr hr_ge i hH_le)
    have hbox :=
      (mem_stateBox_iff G (w s)).mp ((mem_roadDomain_iff G (w s)).mp (hw s ⟨hs.1, hs.2.le⟩).1).1 i
    obtain ⟨hlo, hhi, -⟩ := nccAccel_bounds_of_roadDomain P g₁ hG hμ₂ hr_ge
      (hw s ⟨hs.1, hs.2.le⟩).1 i
    exact ⟨by nlinarith [hbox.2.2.2.2.1], by nlinarith [sub_pos.mpr hbox.2.2.2.2.2]⟩
  have hlo_neg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun τ ↦ -speed (w τ) i) (V' := fun τ ↦ -nccAccel G P μ₂ r g₁ (w τ) i) (lam := M_i)
    hw_cont.neg (fun s hs ↦ (hvd s hs).neg) (fun s hs ↦ by linarith [(hF_bd s hs).1]) ⟨ht, le_rfl⟩
  have hhi_sub := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun τ ↦ speed (w τ) i - G.vMax) (V' := fun τ ↦ nccAccel G P μ₂ r g₁ (w τ) i) (lam := M_i)
    (hw_cont.sub continuousOn_const) (fun s hs ↦ (hvd s hs).sub_const G.vMax)
    (fun s hs ↦ (hF_bd s hs).2) ⟨ht, le_rfl⟩
  simp only [sub_zero, ← neg_mul] at hlo_neg hhi_sub; exact ⟨by linarith, by linarith⟩
/-- Global forward existence and uniqueness on `[0, ∞)` for the closed-loop NCC from `w₀`. -/
theorem exists_unique_ncc_global_solution (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂ : ContDiff ℝ 1 g₂)
    (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w₀ : TrafficState n} (hw₀ : w₀ ∈ roadDomain G) :
    ∃ w : ℝ → TrafficState n, w 0 = w₀ ∧
      (∀ t ≥ 0, w t ∈ roadDomain G ∧
        HasDerivAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w t)) t) ∧
      (∀ w₁ : ℝ → TrafficState n, w₁ 0 = w₀ → (∀ t ≥ 0, w₁ t ∈ roadDomain G ∧
          HasDerivWithinAt w₁ (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w₁ t)) (Ici 0) t) →
        EqOn w₁ w (Ici 0)) := by
  have hv_cd := contDiffOn_nccVectorField hG hP hA hb μ₁ μ₂ hr hg₁ hg₂
  obtain ⟨J, w, hJ_open, hJ_ord, h0J, hw0, hw_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_roadDomain G) hv_cd hw₀
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball; let T := sSup J
      have hT : 0 < T := (half_pos hε).trans_le (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 T ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2; exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hw_Ico : ∀ s ∈ Ico 0 T, w s ∈ roadDomain G ∧
          HasDerivWithinAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w s)) (Ici 0) s :=
        fun s hs ↦ ⟨(hw_sol s (hIco_sub hs)).1, (hw_sol s (hIco_sub hs)).2.hasDerivWithinAt⟩
      let s₀ := newtonianCLF G P A b w₀
      let vLo := fun i ↦ speed w₀ i * Real.exp (-nccTheta G P A μ₂ r g₁ i s₀ * T)
      let vHi := fun i ↦
        G.vMax - (G.vMax - speed w₀ i) * Real.exp (-nccTheta G P A μ₂ r g₁ i s₀ * T)
      let pack := fun q : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        mkTrafficState q.1 q.2.1 q.2.2.1 q.2.2.2
      let K : Set (TrafficState n) := (pack '' ((Set.univ.pi fun i ↦
          Icc (posX w₀ i) (posX w₀ i + G.vMax * T)) ×ˢ
        (Set.univ.pi fun i ↦ Icc (-latSizeBound G P i s₀) (latSizeBound G P i s₀)) ×ˢ
        (Set.univ.pi fun i ↦ Icc (-angleSizeBound G A s₀) (angleSizeBound G A s₀)) ×ˢ
        (Set.univ.pi fun i ↦ Icc (vLo i) (vHi i)))) ∩ ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
          (fun z ↦ ellipticalDist G z p.1.1 p.1.2) ⁻¹' Ici (distSizeBound G P p.1.1 p.1.2 s₀)
      have hK_compact : IsCompact K :=
        (((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
              (isCompact_univ_pi fun _ ↦ isCompact_Icc)))).image (contDiff_mkTrafficState (m := ⊤)
          (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
          (fun _ ↦ by fun_prop)).continuous).inter_right
          (isClosed_iInter fun p ↦ isClosed_Ici.preimage (continuous_ellipticalDist G p.1.1 p.1.2))
      have hK_sub : K ⊆ roadDomain G := fun z ⟨⟨q, hq, hzq⟩, hdist⟩ ↦ by
        subst hzq; have hbox0 := (mem_stateBox_iff G w₀).mp ((mem_roadDomain_iff G w₀).mp hw₀).1
        refine (mem_roadDomain_iff G _).mpr ⟨(mem_stateBox_iff G _).mpr fun i ↦ ?_, fun i j hij ↦
          (distSizeBound_mem_Ioc hP hij s₀).1.trans_le (mem_iInter.mp hdist ⟨(i, j), hij⟩)⟩
        simp only [pack, posY_mkTrafficState, heading_mkTrafficState, speed_mkTrafficState]
        have hy := hq.2.1 i trivial; have hθ := hq.2.2.1 i trivial; have hv := hq.2.2.2 i trivial
        have hy_lt := (latSizeBound_mem_Ico hG hP i s₀).2
        have hθ_lt := (angleSizeBound_mem_Ico hG hA s₀).2
        have hvHi_lt : vHi i < G.vMax := by
          dsimp [vHi]; linarith [mul_pos (sub_pos.mpr (hbox0 i).2.2.2.2.2)
            (Real.exp_pos (-nccTheta G P A μ₂ r g₁ i s₀ * T))]
        exact ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hθ.1], by linarith [hθ.2],
          (mul_pos (hbox0 i).2.2.2.2.1 (Real.exp_pos _)).trans_le hv.1, hv.2.trans_lt hvHi_lt⟩
      have hw_in_K : ∀ t ∈ Ico 0 T, w t ∈ K := fun t ht ↦ by
        have hw_t := fun s (hs : s ∈ Icc 0 t) ↦ hw_Ico s ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hH_le : newtonianCLF G P A b (w t) ≤ s₀ := by
          simpa [s₀, hw0] using newtonianCLF_le_init hG hP hA hb hμ₁ hμ₂ hr_ge
            hg₁ hg₁_pos hg₂ hg₂_pos hw_t ht.1
        obtain ⟨hθ_bd, hy_bd, hd_bd⟩ := newtonianCLF_size_bounds_of_le hG hP hA hb
          (hw_Ico t ht).1 hH_le
        refine ⟨⟨(posX (w t), posY (w t), heading (w t), speed (w t)),
          ⟨fun i _ ↦ ?_, fun i _ ↦ abs_le.mp (hy_bd i), fun i _ ↦ abs_le.mp (hθ_bd i),
            fun i _ ↦ ?_⟩, mkTrafficState_eta (w t)⟩, mem_iInter.mpr fun p ↦ hd_bd p.1.1 p.1.2 p.2⟩
        · have hx_d : ∀ s ∈ Icc 0 t, HasDerivAt (fun τ ↦ posX (w τ) i)
              (speed (w s) i * Real.cos (heading (w s) i)) s := fun s hs ↦ by
            simpa using (hasDerivAt_trafficState_iff.mp
              (hw_sol s (hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩)).2).1 i
          have hx_bd : ∀ s ∈ Ico 0 t, 0 ≤ speed (w s) i * Real.cos (heading (w s) i) ∧
              speed (w s) i * Real.cos (heading (w s) i) ≤ G.vMax := fun s hs ↦ by
            have hws := (hw_t s ⟨hs.1, hs.2.le⟩).1
            have hbox := (mem_stateBox_iff G (w s)).mp ((mem_roadDomain_iff G (w s)).mp hws).1 i
            exact ⟨mul_nonneg hbox.2.2.2.2.1.le (roadDomain_cos_and_gap_pos hG hws i).1.le,
              (mul_le_of_le_one_right hbox.2.2.2.2.1.le (Real.cos_le_one _)).trans
                hbox.2.2.2.2.2.le⟩
          have hd_sub := fun s (hs : s ∈ Icc 0 t) ↦ (hx_d s hs).sub
            ((hasDerivAt_id s).const_mul G.vMax)
          have hlo := le_init_of_deriv_nonpos (V := fun τ ↦ -posX (w τ) i) ht.1
            (fun s hs ↦ (hx_d s hs).neg.continuousAt.continuousWithinAt) fun s hs ↦
              ⟨_, (hx_d s ⟨hs.1, hs.2.le⟩).neg.hasDerivWithinAt, neg_nonpos.mpr (hx_bd s hs).1⟩
          have hhi := le_init_of_deriv_nonpos (V := fun τ ↦ posX (w τ) i - G.vMax * τ) ht.1
            (fun s hs ↦ (hd_sub s hs).continuousAt.continuousWithinAt) fun s hs ↦
              ⟨_, (hd_sub s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt, by linarith [(hx_bd s hs).2]⟩
          rw [hw0] at hlo hhi
          exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left ht.2.le hG.vMax_pos.le]⟩
        · obtain ⟨hsp_lo, hsp_hi⟩ := ncc_speed_exp_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge
            hg₁ hg₁_pos hg₂ hg₂_pos hw_t ht.1 i
          rw [hw0] at hsp_lo hsp_hi
          have hM_pos : 0 < nccTheta G P A μ₂ r g₁ i s₀ :=
            hμ₂.trans_le (mu2_le_nccTheta hG hP hA hr hr_ge i s₀)
          have hexp_le : Real.exp (-nccTheta G P A μ₂ r g₁ i s₀ * T) ≤
              Real.exp (-nccTheta G P A μ₂ r g₁ i s₀ * t) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.2])
          have hbox0 := (mem_stateBox_iff G w₀).mp ((mem_roadDomain_iff G w₀).mp hw₀).1 i
          have hdiff := mul_le_mul_of_nonneg_left hexp_le (sub_pos.mpr hbox0.2.2.2.2.2).le
          exact ⟨(mul_le_mul_of_nonneg_left hexp_le hbox0.2.2.2.2.1.le).trans hsp_lo,
            by dsimp [vHi]; linarith⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hT) (hescape hbdd K hK_compact hK_sub)).exists
      exact ht_notK (hw_in_K t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht; obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  exact ⟨w, hw0, fun t ht ↦ hw_sol t (hIci_sub ht), fun w₁ hw₁0 hw₁ ↦
    ODE.eqOn_Ici_of_contDiffOn_open (isOpen_roadDomain G) hv_cd hw₁
      (fun t ht ↦ ⟨(hw_sol t (hIci_sub ht)).1, (hw_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
      (hw₁0.trans hw0.symm)⟩
/-- Explicit non-decreasing control-bound envelope `Q₃ : ℝ → ℝ` for `nccAccel`. -/
def nccBoundQ3 (G : RoadGeometry n) (P : CruisePotentials n) (A μ₂ : ℝ) (r g₁ : ℝ → ℝ) (s : ℝ) :
    ℝ := sSup (insert 0 (Set.range fun i : Fin n ↦ max 0 (nccTheta G P A μ₂ r g₁ i s * G.vMax)))
/-- Explicit non-decreasing control-bound envelope `Q₄ : ℝ → ℝ` for `nccSteer`. -/
def nccBoundQ4 (G : RoadGeometry n) (P : CruisePotentials n) (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ)
    (s : ℝ) : ℝ := sSup (insert 0 (Set.range fun i : Fin n ↦
      max 0 ((G.vMax * (1 - Real.cos G.phi) ^ 2 / A) *
        ((μ₁ + b * nccTheta G P A μ₂ r g₁ i s) * G.vMax +
          sSup ((fun y ↦ |deriv (P.U i) y|) '' Icc (-latSizeBound G P i s) (latSizeBound G P i s)) +
          ∑ j ∈ Finset.univ.erase i, Real.sqrt (G.p i j) *
            sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam) +
          max 0 (g₂ G.vMax - g₂ (-G.vMax)) * ∑ j ∈ Finset.univ.erase i,
            sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam)))))
lemma nccBoundQ3_def (G : RoadGeometry n) (P : CruisePotentials n) (A μ₂ : ℝ) (r g₁ : ℝ → ℝ)
    (s : ℝ) : nccBoundQ3 G P A μ₂ r g₁ s =
      sSup (insert 0 (Set.range fun i : Fin n ↦ max 0 (nccTheta G P A μ₂ r g₁ i s * G.vMax))) := by
  rfl
lemma nccBoundQ4_def (G : RoadGeometry n) (P : CruisePotentials n) (A b μ₁ μ₂ : ℝ)
    (r g₁ g₂ : ℝ → ℝ) (s : ℝ) : nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s =
      sSup (insert 0 (Set.range fun i : Fin n ↦ max 0 ((G.vMax * (1 - Real.cos G.phi) ^ 2 / A) *
        ((μ₁ + b * nccTheta G P A μ₂ r g₁ i s) * G.vMax +
          sSup ((fun y ↦ |deriv (P.U i) y|) '' Icc (-latSizeBound G P i s) (latSizeBound G P i s)) +
          ∑ j ∈ Finset.univ.erase i, Real.sqrt (G.p i j) *
            sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam) +
          max 0 (g₂ G.vMax - g₂ (-G.vMax)) * ∑ j ∈ Finset.univ.erase i,
            sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam))))) := by rfl
private lemma sSup_range0_nonneg (f : Fin n → ℝ) : 0 ≤ sSup (insert (0 : ℝ) (Set.range f)) :=
  le_csSup ((Set.finite_range f).insert 0).bddAbove (mem_insert 0 _)
private lemma le_sSup_range0 (f : Fin n → ℝ) (i : Fin n) : f i ≤ sSup (insert 0 (Set.range f)) :=
  le_csSup ((Set.finite_range f).insert 0).bddAbove (mem_insert_of_mem _ ⟨i, rfl⟩)
private lemma mono_sSup_range0 {B : Fin n → ℝ → ℝ} (hB : ∀ i, Monotone (B i)) :
    Monotone (fun s ↦ sSup (insert (0 : ℝ) (Set.range fun i ↦ B i s))) :=
  fun _ s₂ hs ↦ csSup_le ⟨0, mem_insert 0 _⟩ fun _ hx ↦
    (mem_insert_iff.mp hx).elim (fun h ↦ h ▸ sSup_range0_nonneg _)
      fun ⟨i, hi⟩ ↦ hi ▸ (hB i hs).trans (le_sSup_range0 (fun j ↦ B j s₂) i)
/-- Nonnegativity of `nccBoundQ3`. -/
theorem nccBoundQ3_nonneg (G : RoadGeometry n) (P : CruisePotentials n) (A μ₂ : ℝ) (r g₁ : ℝ → ℝ)
    (s : ℝ) : 0 ≤ nccBoundQ3 G P A μ₂ r g₁ s := sSup_range0_nonneg _
/-- Nonnegativity of `nccBoundQ4`. -/
theorem nccBoundQ4_nonneg (G : RoadGeometry n) (P : CruisePotentials n) (A b μ₁ μ₂ : ℝ)
    (r g₁ g₂ : ℝ → ℝ) (s : ℝ) : 0 ≤ nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s := sSup_range0_nonneg _
/-- Monotonicity of `nccBoundQ3`. -/
theorem monotone_nccBoundQ3 (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) : Monotone (nccBoundQ3 G P A μ₂ r g₁) :=
  mono_sSup_range0 fun i _ _ hs ↦ max_le_max_left 0
    (mul_le_mul_of_nonneg_right (monotone_nccTheta hG hP hA hr hr_ge i hs) hG.vMax_pos.le)
/-- Monotonicity of `nccBoundQ4`. -/
theorem monotone_nccBoundQ4 (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hb : 1 - G.vStar / G.vMax < b) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) :
    Monotone (nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂) := by
  have hb_pos : 0 < b := hG.one_sub_vStar_div_vMax_pos.trans hb
  refine mono_sSup_range0 fun i s₁ s₂ hs ↦ max_le_max_left 0 (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
    (div_nonneg (mul_nonneg hG.vMax_pos.le (sq_nonneg _)) hA.le))
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (monotone_nccTheta hG hP hA hr hr_ge i hs) hb_pos.le)) hG.vMax_pos.le
  · exact monotoneOn_sSup_abs_deriv_U hP i (latSizeBound_mem_Ico hG hP i s₁)
      (latSizeBound_mem_Ico hG hP i s₂) (monotone_latSizeBound hG hP i hs)
  · exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (antitoneOn_sSup_abs_deriv_V hP
      (Finset.mem_erase.mp hj).1.symm (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₂)
      (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₁)
      (antitone_distSizeBound hP (Finset.mem_erase.mp hj).1.symm hs)) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ antitoneOn_sSup_kappa hP
      (Finset.mem_erase.mp hj).1.symm (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₂)
      (distSizeBound_mem_Ioc hP (Finset.mem_erase.mp hj).1.symm s₁)
      (antitone_distSizeBound hP (Finset.mem_erase.mp hj).1.symm hs)) (le_max_left 0 _)
/-- Sublevel bound `|nccAccel G P μ₂ r g₁ w i| ≤ nccBoundQ3 G P A μ₂ r g₁ s`. -/
theorem abs_nccAccel_le_nccBoundQ3 {s : ℝ} (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) {w : TrafficState n} (hw : w ∈ roadDomain G)
    (hs : newtonianCLF G P A b w ≤ s) (i : Fin n) :
    |nccAccel G P μ₂ r g₁ w i| ≤ nccBoundQ3 G P A μ₂ r g₁ s :=
  (((nccAccel_bounds_of_roadDomain P g₁ hG hμ₂ hr_ge hw i).2.2.trans (mul_le_mul_of_nonneg_right
    ((nccGainK_le_nccTheta (μ₂ := μ₂) hG hP hA hb hr hr_ge hg₁ hg₁_pos hw i).trans
      (monotone_nccTheta (μ₂ := μ₂) hG hP hA hr hr_ge i hs)) hG.vMax_pos.le)).trans
    (le_max_right 0 _)).trans
    (le_sSup_range0 (fun j ↦ max 0 (nccTheta G P A μ₂ r g₁ j s * G.vMax)) i)
/-- Sublevel bound `|nccSteer G P A b μ₁ μ₂ r g₁ g₂ w i| ≤ nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s`. -/
theorem abs_nccSteer_le_nccBoundQ4 {s : ℝ} (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x) (hg₁ : ContDiff ℝ 1 g₁)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (hs : newtonianCLF G P A b w ≤ s) (i : Fin n) :
    |nccSteer G P A b μ₁ μ₂ r g₁ g₂ w i| ≤ nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s := by
  have hb_pos : 0 < b := hG.one_sub_vStar_div_vMax_pos.trans hb
  obtain ⟨-, hy_bd, hd_bd⟩ := newtonianCLF_size_bounds_of_le hG hP hA hb hw hs
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1
  have hz_mem : ∀ k, speed w k * Real.sin (heading w k) ∈ Icc (-G.vMax) G.vMax := fun k ↦ by
    refine abs_le.mp ?_; rw [abs_mul, abs_of_pos (hbox k).2.2.2.2.1]
    simpa using mul_le_mul (hbox k).2.2.2.2.2.le (Real.abs_sin_le_one _) (abs_nonneg _)
      hG.vMax_pos.le
  have hZ_bd : |nccLatTerm G P μ₁ g₂ w i| ≤ μ₁ * G.vMax + max 0 (g₂ G.vMax - g₂ (-G.vMax)) *
      ∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) := by
    rw [nccLatTerm_def]; refine (abs_add_le _ _).trans (add_le_add ?_
      (abs_viscCoupling_mono_le hP (monotone_of_deriv_pos hg₂ hg₂_pos) _ hw hz_mem hd_bd i))
    rw [neg_mul, neg_mul, abs_neg, mul_assoc, abs_mul, abs_of_pos hμ₁]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (hz_mem i)) hμ₁.le
  have hU_bd := abs_deriv_U_le hP (latSizeBound_mem_Ico hG hP i s).2 i (hy_bd i)
  have hlat_bd := abs_latForce_le hG hP hw (fun _ _ h ↦ distSizeBound_mem_Ioc hP h s) hd_bd i
  have hacc := (nccAccel_bounds_of_roadDomain P g₁ hG hμ₂ hr_ge hw i).2.2.trans
    (mul_le_mul_of_nonneg_right ((nccGainK_le_nccTheta (μ₂ := μ₂) hG hP hA hb hr hr_ge hg₁
      hg₁_pos hw i).trans (monotone_nccTheta (μ₂ := μ₂) hG hP hA hr hr_ge i hs)) hG.vMax_pos.le)
  have hbs : b * |Real.sin (heading w i)| ≤ b := by
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (heading w i)) hb_pos.le
  have hF_bd : |b * Real.sin (heading w i) * nccAccel G P μ₂ r g₁ w i| ≤
      b * nccTheta G P A μ₂ r g₁ i s * G.vMax := by
    rw [abs_mul, abs_mul, abs_of_pos hb_pos]
    simpa [mul_assoc] using mul_le_mul hbs hacc (abs_nonneg _) hb_pos.le
  have h1 : |nccLatTerm G P μ₁ g₂ w i - deriv (P.U i) (posY w i) - latForce G P w i -
      b * Real.sin (heading w i) * nccAccel G P μ₂ r g₁ w i| ≤ |nccLatTerm G P μ₁ g₂ w i| +
      |deriv (P.U i) (posY w i)| + |latForce G P w i| +
      |b * Real.sin (heading w i) * nccAccel G P μ₂ r g₁ w i| := by grind
  obtain ⟨hden_pos, hden_ge⟩ := steerBaseDenom_pos_and_bound hG hA hb hw i
  have hinv_le : |(steerBaseDenom G A b w i)⁻¹| ≤ G.vMax * (1 - Real.cos G.phi) ^ 2 / A := by
    rw [abs_of_pos (inv_pos.mpr hden_pos)]; simpa [one_div, inv_div] using one_div_le_one_div_of_le
      (div_pos hA (mul_pos hG.vMax_pos (sq_pos_of_pos hG.one_sub_cos_phi_pos))) hden_ge
  let num := nccLatTerm G P μ₁ g₂ w i - deriv (P.U i) (posY w i) - latForce G P w i -
    b * Real.sin (heading w i) * nccAccel G P μ₂ r g₁ w i
  have hnum_nn := abs_nonneg num
  rw [nccBoundQ4_def]; refine (le_sSup_range0 _ i).trans' (le_max_of_le_right ?_)
  rw [nccSteer_def, abs_mul, mul_comm (G.vMax * (1 - Real.cos G.phi) ^ 2 / A)]
  exact mul_le_mul (by dsimp [num] at hnum_nn ⊢; linarith) hinv_le (abs_nonneg _)
    (by dsimp [num] at hnum_nn; linarith)
end GainBoundsAndDissipation
end Papers.arxiv_2203_02788

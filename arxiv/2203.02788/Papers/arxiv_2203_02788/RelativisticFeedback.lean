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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Pseudo-Relativistic Cruise Controller Feedback and Global Flow (`arXiv:2203.02788`)

Formalizes the PRCC feedback laws, inviscid neighbor-speed independence, cutoff-$\lambda$ locality,
$C^1$ regularity on $\Omega$, CLF dissipation, global forward existence and uniqueness on
$[0, \infty)$, and monotone non-negative control envelopes $Q_1, Q_2$ under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter Set Topology
open scoped BigOperators

variable {n : ℕ}

/-! ### 1. PRCC Feedback Laws, Inviscid Independence, and Locality -/

/-- Acceleration denominator factor $q(v, \theta)$ in the PRCC longitudinal feedback law. -/
def prccQ (vMax vStar v θ : ℝ) : ℝ :=
  (vMax * v * Real.cos θ + vStar * vMax - 2 * vStar * v) / (2 * (vMax - v) ^ 2 * v ^ 2)
/-- Steering denominator factor $\beta(v, \theta)$ in the PRCC angular-rate feedback law. -/
def prccBeta (vMax vStar phi A b v θ : ℝ) : ℝ :=
  A / (Real.cos θ - Real.cos phi) ^ 2 + ((b - 1) * v * Real.cos θ + vStar) / (vMax - v)
/-- Cross-coupling coefficient $a(v, \theta)$ multiplying $F_i$ in the PRCC steering law. -/
def prccAlpha (vMax b v θ : ℝ) : ℝ := (b * vMax * Real.sin θ) / (2 * (vMax - v) ^ 2 * v)
/-- Lateral damping and viscous coupling term $G_i(w)$ in the PRCC steering law. -/
def prccLatTerm (G : RoadGeometry n) (P : CruisePotentials n) (f₂ g₂ : ℝ → ℝ)
    (w : TrafficState n) (i : Fin n) : ℝ :=
  -f₂ (speed w i * Real.sin (heading w i)) +
    viscCoupling G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w i
/-- Longitudinal damping and viscous coupling term $R_i(w)$ in the PRCC acceleration law. -/
def prccLongTerm (G : RoadGeometry n) (P : CruisePotentials n) (f₁ g₁ : ℝ → ℝ)
    (w : TrafficState n) (i : Fin n) : ℝ :=
  -f₁ (speed w i * Real.cos (heading w i) - G.vStar) +
    viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w i
/-- PRCC longitudinal acceleration feedback law $F_i(w)$. -/
def prccAccel (G : RoadGeometry n) (P : CruisePotentials n) (f₁ g₁ : ℝ → ℝ)
    (w : TrafficState n) (i : Fin n) : ℝ :=
  (1 / prccQ G.vMax G.vStar (speed w i) (heading w i)) *
    (prccLongTerm G P f₁ g₁ w i - longForce G P w i)
/-- PRCC angular-rate steering feedback law $u_i(w)$. -/
def prccSteer (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    (w : TrafficState n) (i : Fin n) : ℝ :=
  (speed w i / prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i)) *
    (prccLatTerm G P f₂ g₂ w i - deriv (P.U i) (posY w i) -
      prccAlpha G.vMax b (speed w i) (heading w i) * prccAccel G P f₁ g₁ w i - latForce G P w i)
/-- Autonomous closed-loop vector field on `TrafficState n` induced by the PRCC feedback laws. -/
def prccVectorField (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    (w : TrafficState n) : TrafficState n :=
  mkTrafficState (fun i ↦ speed w i * Real.cos (heading w i))
    (fun i ↦ speed w i * Real.sin (heading w i))
    (prccSteer G P A b f₁ f₂ g₁ g₂ w) (prccAccel G P f₁ g₁ w)
lemma prccQ_def (vMax vStar v θ : ℝ) : prccQ vMax vStar v θ =
    (vMax * v * Real.cos θ + vStar * vMax - 2 * vStar * v) /
      (2 * (vMax - v) ^ 2 * v ^ 2) := by rfl
lemma prccBeta_def (vMax vStar phi A b v θ : ℝ) : prccBeta vMax vStar phi A b v θ =
    A / (Real.cos θ - Real.cos phi) ^ 2 +
      ((b - 1) * v * Real.cos θ + vStar) / (vMax - v) := by rfl
lemma prccAlpha_def (vMax b v θ : ℝ) :
    prccAlpha vMax b v θ = (b * vMax * Real.sin θ) / (2 * (vMax - v) ^ 2 * v) := by rfl
section FeedbackDefLemmas
variable (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
  (w : TrafficState n) (i : Fin n)
lemma prccLatTerm_def : prccLatTerm G P f₂ g₂ w i = -f₂ (speed w i * Real.sin (heading w i)) +
    viscCoupling G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w i := by rfl
lemma prccLongTerm_def : prccLongTerm G P f₁ g₁ w i =
    -f₁ (speed w i * Real.cos (heading w i) - G.vStar) +
      viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w i := by rfl
lemma prccAccel_def : prccAccel G P f₁ g₁ w i =
    (1 / prccQ G.vMax G.vStar (speed w i) (heading w i)) *
      (prccLongTerm G P f₁ g₁ w i - longForce G P w i) := by rfl
lemma prccSteer_def : prccSteer G P A b f₁ f₂ g₁ g₂ w i =
    (speed w i / prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i)) *
      (prccLatTerm G P f₂ g₂ w i - deriv (P.U i) (posY w i) -
        prccAlpha G.vMax b (speed w i) (heading w i) * prccAccel G P f₁ g₁ w i -
        latForce G P w i) := by rfl
lemma prccVectorField_def : prccVectorField G P A b f₁ f₂ g₁ g₂ w =
    mkTrafficState (fun k ↦ speed w k * Real.cos (heading w k))
      (fun k ↦ speed w k * Real.sin (heading w k))
      (prccSteer G P A b f₁ f₂ g₁ g₂ w) (prccAccel G P f₁ g₁ w) := by rfl
@[simp, grind =] theorem posX_prccVectorField :
    posX (prccVectorField G P A b f₁ f₂ g₁ g₂ w) i = speed w i * Real.cos (heading w i) := by
  simp [prccVectorField_def]
@[simp, grind =] theorem posY_prccVectorField :
    posY (prccVectorField G P A b f₁ f₂ g₁ g₂ w) i = speed w i * Real.sin (heading w i) := by
  simp [prccVectorField_def]
@[simp, grind =] theorem heading_prccVectorField :
    heading (prccVectorField G P A b f₁ f₂ g₁ g₂ w) i = prccSteer G P A b f₁ f₂ g₁ g₂ w i := by
  simp [prccVectorField_def]
@[simp, grind =] theorem speed_prccVectorField :
    speed (prccVectorField G P A b f₁ f₂ g₁ g₂ w) i = prccAccel G P f₁ g₁ w i := by
  simp [prccVectorField_def]
end FeedbackDefLemmas
private lemma viscCoupling_eq_zero_of_isInviscid {G : RoadGeometry n} {P : CruisePotentials n}
    (hinv : IsInviscid G P) (h : ℝ → ℝ) (z : TrafficState n → Fin n → ℝ)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) : viscCoupling G P h z w i = 0 := by
  rw [viscCoupling_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [(isInviscid_iff G P).mp hinv i j hij _ (((mem_roadDomain_iff G w).mp hw).2 i j hij), zero_mul]
/-- In the inviscid regime, `prccAccel` does not depend on `g₁` or on neighbor speeds. -/
theorem prccAccel_eq_of_isInviscid {G : RoadGeometry n} {P : CruisePotentials n}
    (hinv : IsInviscid G P) (f₁ g₁ g₁' : ℝ → ℝ) {w₁ w₂ : TrafficState n}
    (hw₁ : w₁ ∈ roadDomain G) (hw₂ : w₂ ∈ roadDomain G) {i : Fin n} (hx : posX w₁ = posX w₂)
    (hy : posY w₁ = posY w₂) (hθ : heading w₁ i = heading w₂ i) (hv : speed w₁ i = speed w₂ i) :
    prccAccel G P f₁ g₁ w₁ i = prccAccel G P f₁ g₁' w₂ i := by
  have hlf : longForce G P w₁ i = longForce G P w₂ i := by
    simp only [longForce_def, ellipticalDist_def, ellipticalDistSq_def, hx, hy]
  simp only [prccAccel_def, prccLongTerm_def, viscCoupling_eq_zero_of_isInviscid hinv _ _ hw₁,
    viscCoupling_eq_zero_of_isInviscid hinv _ _ hw₂, add_zero, hθ, hv, hlf]
/-- In the inviscid regime, `prccSteer` does not depend on `g₁, g₂` or on neighbor speeds. -/
theorem prccSteer_eq_of_isInviscid {G : RoadGeometry n} {P : CruisePotentials n}
    (hinv : IsInviscid G P) (A b : ℝ) (f₁ f₂ g₁ g₂ g₁' g₂' : ℝ → ℝ) {w₁ w₂ : TrafficState n}
    (hw₁ : w₁ ∈ roadDomain G) (hw₂ : w₂ ∈ roadDomain G) {i : Fin n} (hx : posX w₁ = posX w₂)
    (hy : posY w₁ = posY w₂) (hθ : heading w₁ i = heading w₂ i) (hv : speed w₁ i = speed w₂ i) :
    prccSteer G P A b f₁ f₂ g₁ g₂ w₁ i = prccSteer G P A b f₁ f₂ g₁' g₂' w₂ i := by
  have hlatf : latForce G P w₁ i = latForce G P w₂ i := by
    simp only [latForce_def, ellipticalDist_def, ellipticalDistSq_def, hx, hy]
  have hacc := prccAccel_eq_of_isInviscid hinv f₁ g₁ g₁' hw₁ hw₂ hx hy hθ hv
  simp only [prccSteer_def, prccLatTerm_def, viscCoupling_eq_zero_of_isInviscid hinv _ _ hw₁,
    viscCoupling_eq_zero_of_isInviscid hinv _ _ hw₂, add_zero, hθ, hv, congrFun hy i, hacc, hlatf]
/-- Decentralized locality of the PRCC feedback laws within cutoff distance `P.lam`. -/
theorem prcc_decentralized_adjacent {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) (A b : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    {w₁ w₂ : TrafficState n} {i : Fin n}
    (hself : posX w₁ i = posX w₂ i ∧ posY w₁ i = posY w₂ i ∧
      heading w₁ i = heading w₂ i ∧ speed w₁ i = speed w₂ i)
    (hadj : ∀ j ≠ i, (ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam) →
      posX w₁ j = posX w₂ j ∧ posY w₁ j = posY w₂ j ∧
        heading w₁ j = heading w₂ j ∧ speed w₁ j = speed w₂ j) :
    prccAccel G P f₁ g₁ w₁ i = prccAccel G P f₁ g₁ w₂ i ∧
      prccSteer G P A b f₁ f₂ g₁ g₂ w₁ i = prccSteer G P A b f₁ f₂ g₁ g₂ w₂ i := by
  obtain ⟨hxi, hyi, hθi, hvi⟩ := hself
  have hed : ∀ j ≠ i, (ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam) →
      ellipticalDist G w₁ i j = ellipticalDist G w₂ i j := fun j hj hlt ↦ by
    simp only [ellipticalDist_def, ellipticalDistSq_def, hxi, hyi, (hadj j hj hlt).1,
      (hadj j hj hlt).2.1]
  have hsum : ∀ (K : Fin n → ℝ → ℝ) (Φ : TrafficState n → Fin n → ℝ),
      (∀ j ≠ i, ∀ d ≥ P.lam, K j d = 0) →
      (∀ j ≠ i, (ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam) →
        Φ w₁ j = Φ w₂ j) →
      ∑ j ∈ Finset.univ.erase i, K j (ellipticalDist G w₁ i j) * Φ w₁ j =
        ∑ j ∈ Finset.univ.erase i, K j (ellipticalDist G w₂ i j) * Φ w₂ j :=
    fun K Φ hK hΦ ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      by_cases hlt : ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam
      · rw [hed j hij hlt, hΦ j hij hlt]
      · push Not at hlt; rw [hK j hij _ hlt.1, hK j hij _ hlt.2, zero_mul, zero_mul]
  have hlf : longForce G P w₁ i = longForce G P w₂ i := by
    rw [longForce_def, longForce_def]; exact hsum (fun j d ↦ deriv (P.V i j) d)
      (fun w j ↦ (posX w i - posX w j) / ellipticalDist G w i j)
      (fun _ hj _ hd ↦ hP.deriv_V_eq_zero_of_lam_le hj.symm hd)
      fun j hj hlt ↦ by rw [hxi, (hadj j hj hlt).1, hed j hj hlt]
  have hlatf : latForce G P w₁ i = latForce G P w₂ i := by
    rw [latForce_def, latForce_def]; exact hsum (fun j d ↦ G.p i j * deriv (P.V i j) d)
      (fun w j ↦ (posY w i - posY w j) / ellipticalDist G w i j)
      (fun _ hj _ hd ↦ by rw [hP.deriv_V_eq_zero_of_lam_le hj.symm hd, mul_zero])
      fun j hj hlt ↦ by rw [hyi, (hadj j hj hlt).2.1, hed j hj hlt]
  have hvisc : ∀ (g trig : ℝ → ℝ),
      viscCoupling G P g (fun s k ↦ speed s k * trig (heading s k)) w₁ i =
        viscCoupling G P g (fun s k ↦ speed s k * trig (heading s k)) w₂ i := fun g trig ↦ by
    rw [viscCoupling_def, viscCoupling_def]; exact hsum (P.kappa i)
      (fun w j ↦ g (speed w j * trig (heading w j)) - g (speed w i * trig (heading w i)))
      (fun _ hj _ hd ↦ hP.kappa_eq_zero_of_lam_le hj.symm hd) fun j hj hlt ↦ by
        rw [(hadj j hj hlt).2.2.2, (hadj j hj hlt).2.2.1, hvi, hθi]
  have hacc : prccAccel G P f₁ g₁ w₁ i = prccAccel G P f₁ g₁ w₂ i := by
    simp only [prccAccel_def, prccLongTerm_def, hvi, hθi, hvisc g₁ Real.cos, hlf]
  exact ⟨hacc, by
    simp only [prccSteer_def, prccLatTerm_def, hvi, hθi, hyi, hvisc g₂ Real.sin, hacc, hlatf]⟩

/-! ### 2. Positivity, Inverse Bounds, Smoothness, and Trajectory Equivalence -/
private lemma box_at {G : RoadGeometry n} {w : TrafficState n} (hw : w ∈ roadDomain G)
    (i : Fin n) : -G.roadHalfWidth < posY w i ∧ posY w i < G.roadHalfWidth ∧
      -G.phi < heading w i ∧ heading w i < G.phi ∧ 0 < speed w i ∧ speed w i < G.vMax :=
  (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i

/-- Lower bound on the numerator of `prccQ` on `roadDomain G`. -/
theorem prccQ_num_ge {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    G.vStar * (G.vMax - speed w i) ≤ G.vMax * speed w i * Real.cos (heading w i) +
      G.vStar * G.vMax - 2 * G.vStar * speed w i := by
  have hb := box_at hw i
  have hcos := hG.vStar_div_vMax_lt_cos_phi.trans
    (hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hb.2.2.1, hb.2.2.2.1⟩))
  nlinarith [(div_lt_iff₀ hG.vMax_pos).mp hcos, hb.2.2.2.2.1]

/-- Positivity and uniform inverse upper bound for `prccQ` on `roadDomain G`. -/
theorem prccQ_pos_and_inv_le {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    0 < prccQ G.vMax G.vStar (speed w i) (heading w i) ∧
      1 / prccQ G.vMax G.vStar (speed w i) (heading w i) ≤ 2 * G.vMax ^ 3 / G.vStar := by
  have hb := box_at hw i; have hv_pos := hb.2.2.2.2.1; have hvm_pos := sub_pos.mpr hb.2.2.2.2.2
  have hnum_ge := prccQ_num_ge hG hw i
  have hden_pos : 0 < 2 * (G.vMax - speed w i) ^ 2 * speed w i ^ 2 := by positivity
  have hq_pos : 0 < prccQ G.vMax G.vStar (speed w i) (heading w i) := by
    rw [prccQ_def]; exact div_pos ((mul_pos hG.vStar_pos hvm_pos).trans_le hnum_ge) hden_pos
  refine ⟨hq_pos, ?_⟩; rw [prccQ_def, one_div_div]
  refine (div_le_div_of_nonneg_left hden_pos.le (mul_pos hG.vStar_pos hvm_pos) hnum_ge).trans ?_
  rw [show (2 * (G.vMax - speed w i) ^ 2 * speed w i ^ 2) / (G.vStar * (G.vMax - speed w i)) =
    (2 * (G.vMax - speed w i) * speed w i ^ 2) / G.vStar by
      field_simp [hG.vStar_pos.ne', hvm_pos.ne']]
  exact div_le_div_of_nonneg_right
    (by nlinarith [pow_le_pow_left₀ hv_pos.le hb.2.2.2.2.2.le 2, hvm_pos.le, sq_nonneg (speed w i)])
    hG.vStar_pos.le

/-- Positivity and uniform inverse upper bound for `prccBeta` on `roadDomain G`. -/
theorem prccBeta_pos_and_inv_le {G : RoadGeometry n} {A b : ℝ}
    (hG : IsAdmissibleRoad G) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    0 < prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i) ∧
      1 / prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i) ≤
        (1 - Real.cos G.phi) ^ 2 / A := by
  have hbx := box_at hw i; have hv_pos := hbx.2.2.2.2.1; have hv_lt := hbx.2.2.2.2.2
  have hcos_gt := hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hbx.2.2.1, hbx.2.2.2.1⟩)
  have hcos_pos := ((div_pos hG.vStar_pos hG.vMax_pos).trans hG.vStar_div_vMax_lt_cos_phi).trans
    hcos_gt
  have hnum2_pos : 0 < (b - 1) * speed w i * Real.cos (heading w i) + G.vStar := by
    have h1 := mul_lt_mul_of_pos_right (show -(G.vStar / G.vMax) < b - 1 by linarith)
      (mul_pos hv_pos hcos_pos)
    have h2 := mul_lt_mul_of_pos_left (show speed w i * Real.cos (heading w i) < G.vMax by
      nlinarith [Real.cos_le_one (heading w i)]) (div_pos hG.vStar_pos hG.vMax_pos)
    rw [div_mul_cancel₀ _ hG.vMax_pos.ne'] at h2; linarith
  have hterm2_pos := div_pos hnum2_pos (sub_pos.mpr hv_lt); have hdiff_pos := sub_pos.mpr hcos_gt
  have hterm1_ge := div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hdiff_pos)
    (pow_le_pow_left₀ hdiff_pos.le (sub_le_sub_right (Real.cos_le_one _) _) 2)
  have hlow_pos := div_pos hA (sq_pos_of_pos hG.one_sub_cos_phi_pos)
  have hbeta_ge : A / (1 - Real.cos G.phi) ^ 2 ≤
      prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i) := by rw [prccBeta_def]; linarith
  exact ⟨hlow_pos.trans_le hbeta_ge,
    (one_div_le_one_div_of_le hlow_pos hbeta_ge).trans_eq (one_div_div _ _)⟩
private lemma c1On_of_smooth {f : TrafficState n → ℝ} (hf : ContDiff ℝ ⊤ f)
    {s : Set (TrafficState n)} : ContDiffOn ℝ 1 f s := (hf.of_le le_top).contDiffOn
/-- `prccAccel G P f₁ g₁ · i` is `C¹` on `roadDomain G` for `C¹` functions `f₁, g₁`. -/
theorem contDiffOn_prccAccel {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {f₁ g₁ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hg₁ : ContDiff ℝ 1 g₁) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ prccAccel G P f₁ g₁ w i) (roadDomain G) := by
  simp_rw [prccAccel_def, prccLongTerm_def, prccQ_def]
  have hvc : ∀ k : Fin n, ContDiffOn ℝ 1
      (fun w : TrafficState n ↦ speed w k * Real.cos (heading w k)) (roadDomain G) :=
    fun _ ↦ c1On_of_smooth (by fun_prop)
  have hq : ContDiffOn ℝ 1 (fun w : TrafficState n ↦
      (G.vMax * speed w i * Real.cos (heading w i) + G.vStar * G.vMax - 2 * G.vStar * speed w i) /
        (2 * (G.vMax - speed w i) ^ 2 * speed w i ^ 2)) (roadDomain G) :=
    (c1On_of_smooth (by fun_prop)).div (c1On_of_smooth (by fun_prop)) fun w hw ↦
      (mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr (box_at hw i).2.2.2.2.2)))
        (sq_pos_of_pos (box_at hw i).2.2.2.2.1)).ne'
  have hR := (hf₁.comp_contDiffOn ((hvc i).sub (contDiffOn_const (c := G.vStar)))).neg.add
    (contDiffOn_viscCoupling hG hP hg₁ hvc i)
  exact ((contDiffOn_const (c := (1 : ℝ))).div hq fun w hw ↦ by
    rw [← prccQ_def]; exact (prccQ_pos_and_inv_le hG hw i).1.ne').mul
      (hR.sub (contDiffOn_longForce hG hP i))
/-- `prccSteer G P A b f₁ f₂ g₁ g₂ · i` is `C¹` on `roadDomain G` for `C¹` `f₁, f₂, g₁, g₂`. -/
theorem contDiffOn_prccSteer {G : RoadGeometry n} {P : CruisePotentials n} {A b : ℝ}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂) (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ prccSteer G P A b f₁ f₂ g₁ g₂ w i) (roadDomain G) := by
  simp_rw [prccSteer_def, prccLatTerm_def]
  have hvs : ∀ k : Fin n, ContDiffOn ℝ 1
      (fun w : TrafficState n ↦ speed w k * Real.sin (heading w k)) (roadDomain G) :=
    fun _ ↦ c1On_of_smooth (by fun_prop)
  have hbeta : ContDiffOn ℝ 1 (fun w : TrafficState n ↦
      prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i)) (roadDomain G) := by
    simp_rw [prccBeta_def]
    exact ((contDiffOn_const (c := A)).div (c1On_of_smooth (by fun_prop)) fun w hw ↦
      (sq_pos_of_pos (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt
        (abs_lt.mpr ⟨(box_at hw i).2.2.1, (box_at hw i).2.2.2.1⟩)))).ne').add
      ((c1On_of_smooth (by fun_prop)).div (c1On_of_smooth (by fun_prop)) fun w hw ↦
        (sub_pos.mpr (box_at hw i).2.2.2.2.2).ne')
  have halpha : ContDiffOn ℝ 1
      (fun w : TrafficState n ↦ prccAlpha G.vMax b (speed w i) (heading w i)) (roadDomain G) := by
    simp_rw [prccAlpha_def]
    exact (c1On_of_smooth (by fun_prop)).div (c1On_of_smooth (by fun_prop)) fun w hw ↦
      (mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr (box_at hw i).2.2.2.2.2)))
        (box_at hw i).2.2.2.2.1).ne'
  have hG_term := (hf₂.comp_contDiffOn (hvs i)).neg.add (contDiffOn_viscCoupling hG hP hg₂ hvs i)
  have hU_term := (contDiffOn_deriv_U hP i).comp
    (((contDiff_posY i).of_le le_top).contDiffOn (s := roadDomain G))
    fun w hw ↦ ⟨(box_at hw i).1, (box_at hw i).2.1⟩
  have hpref := (((contDiff_speed i).of_le le_top).contDiffOn).div hbeta
    fun w hw ↦ (prccBeta_pos_and_inv_le hG hA hb hw i).1.ne'
  exact hpref.mul (((hG_term.sub hU_term).sub
    (halpha.mul (contDiffOn_prccAccel hG hP hf₁ hg₁ i))).sub (contDiffOn_latForce hG hP i))
/-- The closed-loop PRCC vector field `prccVectorField` is `C¹` on `roadDomain G`. -/
theorem contDiffOn_prccVectorField {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂) (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) :
    ContDiffOn ℝ 1 (prccVectorField G P A b f₁ f₂ g₁ g₂) (roadDomain G) := by
  rw [show prccVectorField G P A b f₁ f₂ g₁ g₂ = fun w ↦ _ from
    funext (prccVectorField_def G P A b f₁ f₂ g₁ g₂)]
  exact contDiffOn_mkTrafficState (fun _ ↦ c1On_of_smooth (by fun_prop))
    (fun _ ↦ c1On_of_smooth (by fun_prop))
    (fun i ↦ contDiffOn_prccSteer hG hP hA hb hf₁ hf₂ hg₁ hg₂ i)
    (fun i ↦ contDiffOn_prccAccel hG hP hf₁ hg₁ i)
/-- Equivalence of `HasDerivWithinAt` of `prccVectorField` and `IsBicycleTrajectoryWithinOn`. -/
theorem hasDerivWithinAt_prccVectorField_iff (G : RoadGeometry n) (P : CruisePotentials n)
    (A b : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ) (w : ℝ → TrafficState n) (s : Set ℝ) :
    (∀ t ∈ s, w t ∈ roadDomain G ∧
      HasDerivWithinAt w (prccVectorField G P A b f₁ f₂ g₁ g₂ (w t)) s t) ↔
      IsBicycleTrajectoryWithinOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
        (fun t ↦ prccAccel G P f₁ g₁ (w t)) s := by
  simp only [isBicycleTrajectoryWithinOn_iff, hasDerivWithinAt_trafficState_iff,
    posX_prccVectorField, posY_prccVectorField, heading_prccVectorField, speed_prccVectorField,
    forall_and]
/-- Equivalence between `HasDerivAt` of `prccVectorField` and `IsBicycleTrajectoryOn`. -/
theorem hasDerivAt_prccVectorField_iff (G : RoadGeometry n) (P : CruisePotentials n)
    (A b : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ) (w : ℝ → TrafficState n) (s : Set ℝ) :
    (∀ t ∈ s, w t ∈ roadDomain G ∧
      HasDerivAt w (prccVectorField G P A b f₁ f₂ g₁ g₂ (w t)) t) ↔
      IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
        (fun t ↦ prccAccel G P f₁ g₁ (w t)) s := by
  simp only [isBicycleTrajectoryOn_iff, hasDerivAt_trafficState_iff, posX_prccVectorField,
    posY_prccVectorField, heading_prccVectorField, speed_prccVectorField, forall_and]
/-! ### 3. Dissipation Functional, Global Flow Existence, and Control Envelopes -/
/-- Nonnegative closed-loop dissipation rate of the Pseudo-Relativistic Cruise Controller. -/
def prccDissipation (G : RoadGeometry n) (P : CruisePotentials n)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) (w : TrafficState n) : ℝ :=
  ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) *
      f₁ (speed w i * Real.cos (heading w i) - G.vStar) +
    ∑ i, (speed w i * Real.sin (heading w i)) * f₂ (speed w i * Real.sin (heading w i)) +
    viscDissipation G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w +
    viscDissipation G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w
lemma prccDissipation_def (G : RoadGeometry n) (P : CruisePotentials n)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) (w : TrafficState n) : prccDissipation G P f₁ f₂ g₁ g₂ w =
      ∑ i, (speed w i * Real.cos (heading w i) - G.vStar) *
          f₁ (speed w i * Real.cos (heading w i) - G.vStar) +
        ∑ i, (speed w i * Real.sin (heading w i)) * f₂ (speed w i * Real.sin (heading w i)) +
        viscDissipation G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) w +
        viscDissipation G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) w := by rfl
private lemma mul_self_damping_nonneg {f : ℝ → ℝ} (hf : ∀ x ≠ 0, 0 < x * f x) (x : ℝ) :
    0 ≤ x * f x := by rcases eq_or_ne x 0 with rfl | hx <;> [simp; exact (hf x hx).le]
/-- Nonnegativity of `prccDissipation` on `roadDomain G`. -/
theorem prccDissipation_nonneg {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    0 ≤ prccDissipation G P f₁ f₂ g₁ g₂ w := by
  rw [prccDissipation_def]
  have hs1 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_self_damping_nonneg hf₁_pos (speed w i * Real.cos (heading w i) - G.vStar)
  have hs2 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_self_damping_nonneg hf₂_pos (speed w i * Real.sin (heading w i))
  have hv2 := viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₂_pos).monotone
    (fun s k ↦ speed s k * Real.sin (heading s k)) hw
  have hv1 := viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₁_pos).monotone
    (fun s k ↦ speed s k * Real.cos (heading s k)) hw
  linarith
private lemma hasDerivWithinAt_clf_prcc_at {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    {w : ℝ → TrafficState n} {s : Set ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hx : ∀ i, HasDerivWithinAt (fun τ ↦ posX (w τ) i)
      (speed (w t) i * Real.cos (heading (w t) i)) s t)
    (hy : ∀ i, HasDerivWithinAt (fun τ ↦ posY (w τ) i)
      (speed (w t) i * Real.sin (heading (w t) i)) s t)
    (hθ : ∀ i, HasDerivWithinAt (fun τ ↦ heading (w τ) i)
      (prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i) s t)
    (hv : ∀ i, HasDerivWithinAt (fun τ ↦ speed (w τ) i) (prccAccel G P f₁ g₁ (w t) i) s t) :
    HasDerivWithinAt (fun τ ↦ relativisticCLF G P A b (w τ))
      (-prccDissipation G P f₁ f₂ g₁ g₂ (w t)) s t := by
  refine (hasDerivWithinAt_relativisticCLF hG hP hw hx hy hθ hv).congr_deriv ?_
  trans (∑ i, speed (w t) i * Real.sin (heading (w t) i) * prccLatTerm G P f₂ g₂ (w t) i +
    ∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) * prccLongTerm G P f₁ g₁ (w t) i)
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prccSteer_def, ← prccBeta_def, ← prccAlpha_def]
      field_simp [(box_at hw i).2.2.2.2.1.ne', (prccBeta_pos_and_inv_le hG hA hb hw i).1.ne']; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prccAccel_def, ← prccQ_def]; field_simp [(prccQ_pos_and_inv_le hG hw i).1.ne']; ring
  · simp_rw [prccLatTerm_def, prccLongTerm_def, mul_add, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib]
    have hv2 := sum_sub_mul_viscCoupling hG hP g₂
      (fun s k ↦ speed s k * Real.sin (heading s k)) 0 hw
    simp only [sub_zero] at hv2
    rw [hv2, sum_sub_mul_viscCoupling hG hP g₁
      (fun s k ↦ speed s k * Real.cos (heading s k)) G.vStar hw, prccDissipation_def]; ring
/-- Exact `HasDerivWithinAt` dissipation identity along any closed-loop PRCC trajectory on `s`. -/
theorem hasDerivWithinAt_relativisticCLF_prcc {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    {w : ℝ → TrafficState n} {s : Set ℝ}
    (htraj : IsBicycleTrajectoryWithinOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ relativisticCLF G P A b (w τ))
      (-prccDissipation G P f₁ f₂ g₁ g₂ (w t)) s t := by
  obtain ⟨hw, hkin⟩ := (isBicycleTrajectoryWithinOn_iff _ _ _ _ _).mp htraj t ht
  exact hasDerivWithinAt_clf_prcc_at hG hP hA hb f₁ f₂ g₁ g₂ hw
    (fun i ↦ (hkin i).1) (fun i ↦ (hkin i).2.1) (fun i ↦ (hkin i).2.2.1) (fun i ↦ (hkin i).2.2.2)
/-- Exact two-sided `HasDerivAt` dissipation identity along any closed-loop PRCC trajectory. -/
theorem hasDerivAt_relativisticCLF_prcc {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    {w : ℝ → TrafficState n} {s : Set ℝ}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ relativisticCLF G P A b (w τ))
      (-prccDissipation G P f₁ f₂ g₁ g₂ (w t)) t := by
  obtain ⟨hw, hkin⟩ := htraj.at_mem ht
  simpa only [hasDerivWithinAt_univ] using
    hasDerivWithinAt_clf_prcc_at (s := univ) hG hP hA hb f₁ f₂ g₁ g₂ hw
      (fun i ↦ (hkin i).1.hasDerivWithinAt) (fun i ↦ (hkin i).2.1.hasDerivWithinAt)
      (fun i ↦ (hkin i).2.2.1.hasDerivWithinAt) (fun i ↦ (hkin i).2.2.2.hasDerivWithinAt)
/-- Monotonicity bound `H_R(w(t)) ≤ H_R(w(0))` along a PRCC trajectory (`Icc 0 t ⊆ s`). -/
theorem relativisticCLF_le_init {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w : ℝ → TrafficState n} {s : Set ℝ}
    (htraj : IsBicycleTrajectoryWithinOn G w (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ))
      (fun τ ↦ prccAccel G P f₁ g₁ (w τ)) s) {t : ℝ} (ht : 0 ≤ t) (hsub : Icc 0 t ⊆ s) :
    relativisticCLF G P A b (w t) ≤ relativisticCLF G P A b (w 0) := by
  have hd : ∀ τ ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ relativisticCLF G P A b (w r))
      (-prccDissipation G P f₁ f₂ g₁ g₂ (w τ)) (Icc 0 t) τ := fun τ hτ ↦
    (hasDerivWithinAt_relativisticCLF_prcc hG hP hA hb f₁ f₂ g₁ g₂ htraj (hsub hτ)).mono hsub
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun τ hτ ↦ (hd τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).mono interior_subset)
    (fun τ hτ ↦ neg_nonpos.mpr (prccDissipation_nonneg hP hf₁_pos hf₂_pos hg₁_pos hg₂_pos
      ((isBicycleTrajectoryWithinOn_iff _ _ _ _ _).mp htraj τ (hsub (interior_subset hτ))).1))
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
private lemma vel_bounds_of_mem_roadDomain {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (k : Fin n) :
    speed w k * Real.cos (heading w k) ∈ Icc 0 G.vMax ∧
      |speed w k * Real.sin (heading w k)| ≤ G.vMax := by
  have hb := box_at hw k
  refine ⟨⟨mul_nonneg hb.2.2.2.2.1.le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hG.phi_lt_pi_div_two, hb.2.2.1],
      by linarith [hG.phi_lt_pi_div_two, hb.2.2.2.1]⟩),
    by nlinarith [hb.2.2.2.2.1, hb.2.2.2.2.2, Real.cos_le_one (heading w k)]⟩, ?_⟩
  rw [abs_mul, abs_of_pos hb.2.2.2.2.1]
  simpa using mul_le_mul hb.2.2.2.2.2.le (Real.abs_sin_le_one _) (abs_nonneg _) hG.vMax_pos.le
/-- Global forward existence and uniqueness on `[0, ∞)` for the closed-loop PRCC system. -/
theorem exists_unique_prcc_trajectory {G : RoadGeometry n} {P : CruisePotentials n} {A b : ℝ}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (hA : 0 < A)
    (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w₀ : TrafficState n} (hw₀ : w₀ ∈ roadDomain G) :
    ∃ w : ℝ → TrafficState n, w 0 = w₀ ∧
      IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
        (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0) ∧
      ∀ w' : ℝ → TrafficState n, w' 0 = w₀ →
        IsBicycleTrajectoryWithinOn G w' (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w' t))
          (fun t ↦ prccAccel G P f₁ g₁ (w' t)) (Ici 0) → EqOn w' w (Ici 0) := by
  have hv_cd := contDiffOn_prccVectorField hG hP hA hb hf₁ hf₂ hg₁ hg₂
  obtain ⟨J, w, hJ_open, hJ_ord, h0J, hw0, hw_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_roadDomain G) hv_cd hw₀
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hT_pos : 0 < sSup J := (half_pos hε).trans_le (hlub.1 (hball ⟨by linarith, by linarith⟩))
      set T := sSup J; set s₀ := relativisticCLF G P A b w₀
      have hIco_sub : Ico 0 T ⊆ J := fun t ht ↦ by
        obtain ⟨r, hr, htr, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hr ⟨ht.1, htr.le⟩
      have htraj_Ico : IsBicycleTrajectoryWithinOn G w
          (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
          (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ico 0 T) :=
        (hasDerivWithinAt_prccVectorField_iff G P A b f₁ f₂ g₁ g₂ w (Ico 0 T)).mp fun t ht ↦
          ⟨(hw_sol t (hIco_sub ht)).1, (hw_sol t (hIco_sub ht)).2.hasDerivWithinAt⟩
      let B := (univ.pi fun i ↦ Icc (posX w₀ i - G.vMax * T) (posX w₀ i + G.vMax * T)) ×ˢ
        (univ.pi fun i ↦ Icc (-latSizeBound G P i s₀) (latSizeBound G P i s₀)) ×ˢ
        (univ.pi fun _ : Fin n ↦ Icc (-angleSizeBound G A s₀) (angleSizeBound G A s₀)) ×ˢ
        (univ.pi fun _ : Fin n ↦ Icc (relSpeedLower G s₀) (relSpeedUpper G s₀))
      have hB_compact : IsCompact B := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod ((isCompact_univ_pi fun _ ↦
          isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
      let mkFn := fun q : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        mkTrafficState q.1 q.2.1 q.2.2.1 q.2.2.2
      have hmk_cont : Continuous mkFn :=
        (contDiff_mkTrafficState (m := ⊤) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
          (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)).continuous
      let K_T : Set (TrafficState n) := (mkFn '' B) ∩ ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        (fun z ↦ ellipticalDist G z p.1.1 p.1.2) ⁻¹' Ici (distSizeBound G P p.1.1 p.1.2 s₀)
      have hK_compact : IsCompact K_T := (hB_compact.image hmk_cont).inter_right
        (isClosed_iInter fun p ↦ isClosed_Ici.preimage (continuous_ellipticalDist G p.1.1 p.1.2))
      have hK_sub : K_T ⊆ roadDomain G := fun z hz ↦ by
        obtain ⟨⟨x, y, θ, v⟩, ⟨_, hy, hθ, hv⟩, rfl⟩ := hz.1
        refine (mem_roadDomain_iff G _).mpr ⟨(mem_stateBox_iff G _).mpr fun i ↦ ?_,
          fun i j hij ↦ (distSizeBound_mem_Ioc hP hij s₀).1.trans_le
            (mem_iInter.mp hz.2 ⟨(i, j), hij⟩)⟩
        simp only [mkFn, posY_mkTrafficState, heading_mkTrafficState, speed_mkTrafficState]
        have hη := (latSizeBound_mem_Ico hG hP i s₀).2
        have hω := (angleSizeBound_mem_Ico hG hA s₀).2
        exact ⟨by linarith [(hy i trivial).1], by linarith [(hy i trivial).2],
          by linarith [(hθ i trivial).1], by linarith [(hθ i trivial).2],
          (relSpeedLower_mem_Ioc hG s₀).1.trans_le (hv i trivial).1,
          (hv i trivial).2.trans_lt (relSpeedUpper_mem_Ico hG s₀).2⟩
      have hw_in_K : ∀ t ∈ Ico 0 T, w t ∈ K_T := fun t ht ↦ by
        have hsub : Icc 0 t ⊆ Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
        have hclf_le : relativisticCLF G P A b (w t) ≤ s₀ := by
          simpa only [s₀, hw0] using relativisticCLF_le_init hG hP hA hb
            hf₁_pos hf₂_pos hg₁_pos hg₂_pos htraj_Ico ht.1 hsub
        obtain ⟨hv_b, hθ_b, hy_b, hd_b⟩ := relativisticCLF_size_bounds_of_le hG hP hA hb
          (hw_sol t (hIco_sub ht)).1 hclf_le
        refine ⟨⟨(posX (w t), posY (w t), heading (w t), speed (w t)),
          ⟨fun i _ ↦ ?_, fun i _ ↦ abs_le.mp (hy_b i), fun i _ ↦ abs_le.mp (hθ_b i),
            fun i _ ↦ hv_b i⟩, mkTrafficState_eta (w t)⟩,
          mem_iInter.mpr fun p ↦ hd_b p.1.1 p.1.2 p.2⟩
        have hx_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ (((isBicycleTrajectoryWithinOn_iff _ _ _ _ _).mp
            htraj_Ico τ (hsub hτ)).2 i).1.mono hsub)
          (fun τ hτ ↦ by
            have hvc := (vel_bounds_of_mem_roadDomain hG (hw_sol τ (hIco_sub (hsub hτ))).1 i).1
            rw [Real.norm_eq_abs, abs_of_nonneg hvc.1]; exact hvc.2)
          (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        rw [hw0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hx_mvt
        obtain ⟨hl, hu⟩ := abs_le.mp hx_mvt
        exact ⟨by nlinarith [hG.vMax_pos, ht.2], by nlinarith [hG.vMax_pos, ht.2]⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hescape hbdd K_T hK_compact hK_sub)).exists
      exact ht_notK (hw_in_K t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht; obtain ⟨r, hr, htr⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hr ⟨ht, htr.le⟩
  refine ⟨w, hw0, (hasDerivAt_prccVectorField_iff G P A b f₁ f₂ g₁ g₂ w (Ici 0)).mp
    (fun t ht ↦ hw_sol t (hIci_sub ht)), fun w' hw'0 hw'_traj ↦ ?_⟩
  exact ODE.eqOn_Ici_of_contDiffOn_open (isOpen_roadDomain G) hv_cd
    ((hasDerivWithinAt_prccVectorField_iff G P A b f₁ f₂ g₁ g₂ w' (Ici 0)).mpr hw'_traj)
    (fun t ht ↦ ⟨(hw_sol t (hIci_sub ht)).1, (hw_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
    (hw'0.trans hw0.symm)
/-- Monotone viscosity-kernel envelope on the `relativisticCLF` sublevel `s`. -/
def prccKappaEnv (G : RoadGeometry n) (P : CruisePotentials n) (s : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam)
/-- Monotone weighted repulsive-force envelope on the `relativisticCLF` sublevel `s`. -/
def prccPotEnv (G : RoadGeometry n) (P : CruisePotentials n) (wt : Fin n → Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    wt i j * sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam)
/-- Monotone non-negative control envelope bounding $|F_i(t)|$ along PRCC trajectories. -/
def prccBoundQ1 (G : RoadGeometry n) (P : CruisePotentials n) (f₁ g₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * G.vMax ^ 3 / G.vStar) *
    (sSup ((fun x ↦ |f₁ x|) '' Icc (-G.vStar) (G.vMax - G.vStar)) +
      max (g₁ G.vMax - g₁ 0) 0 * prccKappaEnv G P s + prccPotEnv G P (fun _ _ ↦ 1) s)
/-- Monotone non-negative control envelope bounding $|u_i(t)|$ along PRCC trajectories. -/
def prccBoundQ2 (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (G.vMax * (1 - Real.cos G.phi) ^ 2 / A) *
    (sSup ((fun x ↦ |f₂ x|) '' Icc (-G.vMax) G.vMax) +
      max (g₂ G.vMax - g₂ (-G.vMax)) 0 * prccKappaEnv G P s +
      (∑ i, sSup ((fun y ↦ |deriv (P.U i) y|) ''
        Icc (-latSizeBound G P i s) (latSizeBound G P i s))) +
      (|b| * G.vMax / (2 * (G.vMax - relSpeedUpper G s) ^ 2 * relSpeedLower G s)) *
        prccBoundQ1 G P f₁ g₁ s + prccPotEnv G P (fun i j ↦ Real.sqrt (G.p i j)) s)
lemma prccKappaEnv_def (G : RoadGeometry n) (P : CruisePotentials n) (s : ℝ) : prccKappaEnv G P s =
    ∑ i, ∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) := by
  rfl
lemma prccPotEnv_def (G : RoadGeometry n) (P : CruisePotentials n) (wt : Fin n → Fin n → ℝ)
    (s : ℝ) : prccPotEnv G P wt s = ∑ i, ∑ j ∈ Finset.univ.erase i,
      wt i j * sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam) := by rfl
lemma prccBoundQ1_def (G : RoadGeometry n) (P : CruisePotentials n) (f₁ g₁ : ℝ → ℝ) (s : ℝ) :
    prccBoundQ1 G P f₁ g₁ s = (2 * G.vMax ^ 3 / G.vStar) *
      (sSup ((fun x ↦ |f₁ x|) '' Icc (-G.vStar) (G.vMax - G.vStar)) +
        max (g₁ G.vMax - g₁ 0) 0 * prccKappaEnv G P s + prccPotEnv G P (fun _ _ ↦ 1) s) := by rfl
lemma prccBoundQ2_def (G : RoadGeometry n) (P : CruisePotentials n) (A b : ℝ)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) (s : ℝ) : prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s =
      (G.vMax * (1 - Real.cos G.phi) ^ 2 / A) *
        (sSup ((fun x ↦ |f₂ x|) '' Icc (-G.vMax) G.vMax) +
          max (g₂ G.vMax - g₂ (-G.vMax)) 0 * prccKappaEnv G P s +
          (∑ i, sSup ((fun y ↦ |deriv (P.U i) y|) ''
            Icc (-latSizeBound G P i s) (latSizeBound G P i s))) +
          (|b| * G.vMax / (2 * (G.vMax - relSpeedUpper G s) ^ 2 * relSpeedLower G s)) *
            prccBoundQ1 G P f₁ g₁ s + prccPotEnv G P (fun i j ↦ Real.sqrt (G.p i j)) s) := by rfl
private lemma sSup_abs_nonneg {α : Type*} (f : α → ℝ) (S : Set α) :
    0 ≤ sSup ((fun y ↦ |f y|) '' S) := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
private lemma sSup_kappa_nonneg {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    0 ≤ sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) :=
  Real.sSup_nonneg fun _ ⟨_, hd, h⟩ ↦
    h ▸ hP.kappa_nonneg hij ((distSizeBound_mem_Ioc hP hij s).1.trans_le hd.1)
private lemma prccKappaEnv_nonneg_and_mono {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) :
    (∀ s, 0 ≤ prccKappaEnv G P s) ∧ Monotone (prccKappaEnv G P) :=
  ⟨fun s ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ hj ↦
      sSup_kappa_nonneg hP (Finset.mem_erase.mp hj).1.symm s,
    fun _ _ hs ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact antitoneOn_sSup_kappa hP hij (distSizeBound_mem_Ioc hP hij _)
        (distSizeBound_mem_Ioc hP hij _) (antitone_distSizeBound hP hij hs)⟩
private lemma prccPotEnv_nonneg_and_mono {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {wt : Fin n → Fin n → ℝ} (hwt : ∀ i j, 0 ≤ wt i j) :
    (∀ s, 0 ≤ prccPotEnv G P wt s) ∧ Monotone (prccPotEnv G P wt) :=
  ⟨fun _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hwt i j) (sSup_abs_nonneg _ _),
    fun _ _ hs ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact mul_le_mul_of_nonneg_left
        (antitoneOn_sSup_abs_deriv_V hP hij (distSizeBound_mem_Ioc hP hij _)
          (distSizeBound_mem_Ioc hP hij _) (antitone_distSizeBound hP hij hs)) (hwt i j)⟩
/-- Nonnegativity of `prccBoundQ1 G P f₁ g₁ s`. -/
theorem prccBoundQ1_nonneg {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) (f₁ g₁ : ℝ → ℝ) (s : ℝ) :
    0 ≤ prccBoundQ1 G P f₁ g₁ s := by
  rw [prccBoundQ1_def]; have h1 := sSup_abs_nonneg f₁ (Icc (-G.vStar) (G.vMax - G.vStar))
  have h2 := (prccKappaEnv_nonneg_and_mono hP).1 s
  have h3 := (prccPotEnv_nonneg_and_mono hP fun _ _ ↦ zero_le_one).1 s
  have := hG.vMax_pos; have := hG.vStar_pos; positivity
/-- Monotonicity of `prccBoundQ1 G P f₁ g₁`. -/
theorem monotone_prccBoundQ1 {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) (f₁ g₁ : ℝ → ℝ) :
    Monotone (prccBoundQ1 G P f₁ g₁) := fun _ _ hs ↦ by
  rw [prccBoundQ1_def, prccBoundQ1_def]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((prccKappaEnv_nonneg_and_mono hP).2 hs) (le_max_right _ _)))
    ((prccPotEnv_nonneg_and_mono hP fun _ _ ↦ zero_le_one).2 hs))
    (by have := hG.vMax_pos; have := hG.vStar_pos; positivity)
/-- Nonnegativity of `prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s`. -/
theorem prccBoundQ2_nonneg {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) {A : ℝ} (hA : 0 < A) (b : ℝ)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) (s : ℝ) : 0 ≤ prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s := by
  rw [prccBoundQ2_def]; have h1 := sSup_abs_nonneg f₂ (Icc (-G.vMax) G.vMax)
  have h2 := (prccKappaEnv_nonneg_and_mono hP).1 s
  have h3 : 0 ≤ ∑ i, sSup ((fun y ↦ |deriv (P.U i) y|) ''
      Icc (-latSizeBound G P i s) (latSizeBound G P i s)) :=
    Finset.sum_nonneg fun _ _ ↦ sSup_abs_nonneg _ _
  have h4 := sub_pos.mpr (relSpeedUpper_mem_Ico hG s).2; have h5 := (relSpeedLower_mem_Ioc hG s).1
  have h6 := prccBoundQ1_nonneg hG hP f₁ g₁ s
  have h7 := (prccPotEnv_nonneg_and_mono hP fun i j ↦ Real.sqrt_nonneg (G.p i j)).1 s
  have := hG.vMax_pos; positivity
/-- Monotonicity of `prccBoundQ2 G P A b f₁ f₂ g₁ g₂`. -/
theorem monotone_prccBoundQ2 {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) {A : ℝ} (hA : 0 < A) (b : ℝ)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) : Monotone (prccBoundQ2 G P A b f₁ f₂ g₁ g₂) := fun s₁ s₂ hs ↦ by
  rw [prccBoundQ2_def, prccBoundQ2_def]
  have hu₂ := (relSpeedUpper_mem_Ico hG s₂).2; have hl₂ := (relSpeedLower_mem_Ioc hG s₂).1
  have hden2_pos : 0 < 2 * (G.vMax - relSpeedUpper G s₂) ^ 2 * relSpeedLower G s₂ :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hu₂))) hl₂
  have hden_le : 2 * (G.vMax - relSpeedUpper G s₂) ^ 2 * relSpeedLower G s₂ ≤
      2 * (G.vMax - relSpeedUpper G s₁) ^ 2 * relSpeedLower G s₁ :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hu₂).le
      (sub_le_sub_left (monotone_relSpeedUpper hG hs) _) 2) two_pos.le)
      (antitone_relSpeedLower hG hs) hl₂.le (mul_nonneg two_pos.le (sq_nonneg _))
  have hmid_le := mul_le_mul
    (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg b) hG.vMax_pos.le) hden2_pos hden_le)
    (monotone_prccBoundQ1 hG hP f₁ g₁ hs) (prccBoundQ1_nonneg hG hP f₁ g₁ s₁)
    (div_nonneg (mul_nonneg (abs_nonneg b) hG.vMax_pos.le) hden2_pos.le)
  have hwall_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ monotoneOn_sSup_abs_deriv_U hP i
    (latSizeBound_mem_Ico hG hP i s₁) (latSizeBound_mem_Ico hG hP i s₂)
    (monotone_latSizeBound hG hP i hs)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((prccKappaEnv_nonneg_and_mono hP).2 hs)
      (le_max_right _ _))) hwall_le) hmid_le)
    ((prccPotEnv_nonneg_and_mono hP fun i j ↦ Real.sqrt_nonneg (G.p i j)).2 hs))
    (div_nonneg (mul_nonneg hG.vMax_pos.le (sq_nonneg _)) hA.le)
private lemma abs_neg_add_sub_le (a b c : ℝ) : |-a + b - c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (-a) b; have h2 := abs_sub_le (-a + b) 0 c
  rw [abs_neg] at h1; rw [sub_zero, zero_sub, abs_neg] at h2; linarith
private lemma abs_neg_add_sub3_le (a b c d e : ℝ) :
    |-a + b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_neg_add_sub_le a b c; have h2 := abs_sub_le (-a + b - c) 0 d
  have h3 := abs_sub_le (-a + b - c - d) 0 e
  rw [sub_zero, zero_sub, abs_neg] at h2 h3; linarith
private lemma row_le_prccPotEnv (G : RoadGeometry n) (P : CruisePotentials n)
    {wt : Fin n → Fin n → ℝ} (hwt : ∀ a c, 0 ≤ wt a c) (s : ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i,
      wt i j * sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s) P.lam) ≤
      prccPotEnv G P wt s := by
  rw [prccPotEnv_def]; exact Finset.single_le_sum (f := fun k ↦ ∑ j ∈ Finset.univ.erase k,
    wt k j * sSup ((fun d ↦ |deriv (P.V k j) d|) '' Icc (distSizeBound G P k j s) P.lam))
    (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwt k j) (sSup_abs_nonneg _ _))
    (Finset.mem_univ i)
/-- Pointwise control bounds `|F_i| ≤ Q₁(s)` and `|u_i| ≤ Q₂(s)` on `{w ∈ Ω | H_R(w) ≤ s}`. -/
theorem prcc_control_bounds_of_sublevel {G : RoadGeometry n} {P : CruisePotentials n}
    {A b s : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (hs : relativisticCLF G P A b w ≤ s)
    (i : Fin n) : |prccAccel G P f₁ g₁ w i| ≤ prccBoundQ1 G P f₁ g₁ s ∧
      |prccSteer G P A b f₁ f₂ g₁ g₂ w i| ≤ prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s := by
  obtain ⟨hv_b, -, hy_b, hd_b⟩ := relativisticCLF_size_bounds_of_le hG hP hA hb hw hs
  have hρ_mem : ∀ a c, a ≠ c → distSizeBound G P a c s ∈ Ioc (G.L a c) P.lam :=
    fun a c hac ↦ distSizeBound_mem_Ioc hP hac s
  have hvc_mem : ∀ k, speed w k * Real.cos (heading w k) ∈ Icc 0 G.vMax :=
    fun k ↦ (vel_bounds_of_mem_roadDomain hG hw k).1
  have hvs_mem : ∀ k, speed w k * Real.sin (heading w k) ∈ Icc (-G.vMax) G.vMax :=
    fun k ↦ abs_le.mp (vel_bounds_of_mem_roadDomain hG hw k).2
  have hvisc_bd : ∀ (g : ℝ → ℝ) (z : TrafficState n → Fin n → ℝ) (lo hi : ℝ),
      Monotone g → (∀ k, z w k ∈ Icc lo hi) →
      |viscCoupling G P g z w i| ≤ max (g hi - g lo) 0 * prccKappaEnv G P s :=
    fun g z lo hi hg hz ↦ by
      have hkap : ∑ j ∈ Finset.univ.erase i,
          sSup (P.kappa i j '' Icc (distSizeBound G P i j s) P.lam) ≤ prccKappaEnv G P s := by
        rw [prccKappaEnv_def]; exact Finset.single_le_sum (f := fun k ↦ ∑ j ∈ Finset.univ.erase k,
          sSup (P.kappa k j '' Icc (distSizeBound G P k j s) P.lam))
          (fun _ _ ↦ Finset.sum_nonneg fun _ hj ↦
            sSup_kappa_nonneg hP (Finset.mem_erase.mp hj).1.symm s) (Finset.mem_univ i)
      refine ((abs_viscCoupling_le hP g z hw hρ_mem hd_b i).trans (Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left ((abs_le.mpr ⟨by linarith [hg (hz j).1, hg (hz i).2],
          by linarith [hg (hz j).2, hg (hz i).1]⟩).trans (le_max_left (g hi - g lo) 0))
          (sSup_kappa_nonneg hP (Finset.mem_erase.mp hj).1.symm s))).trans ?_
      rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hkap (le_max_right _ _)
  have hf₁_le : |f₁ (speed w i * Real.cos (heading w i) - G.vStar)| ≤
      sSup ((fun x ↦ |f₁ x|) '' Icc (-G.vStar) (G.vMax - G.vStar)) :=
    le_csSup (isCompact_Icc.image hf₁.continuous.abs).bddAbove
      ⟨_, ⟨by linarith [(hvc_mem i).1], by linarith [(hvc_mem i).2]⟩, rfl⟩
  have hvisc₁_le := hvisc_bd g₁ (fun r k ↦ speed r k * Real.cos (heading r k)) 0 G.vMax
    (strictMono_of_deriv_pos hg₁_pos).monotone hvc_mem
  have hlf_le := (abs_longForce_le hG hP hw hρ_mem hd_b i).trans
    (by simpa [one_mul] using row_le_prccPotEnv G P (fun _ _ ↦ zero_le_one) s i)
  obtain ⟨hq_pos, hq_inv_le⟩ := prccQ_pos_and_inv_le hG hw i
  have hF_le : |prccAccel G P f₁ g₁ w i| ≤ prccBoundQ1 G P f₁ g₁ s := by
    rw [prccAccel_def, prccLongTerm_def, prccBoundQ1_def, abs_mul,
      abs_of_pos (one_div_pos.mpr hq_pos)]
    exact mul_le_mul hq_inv_le ((abs_neg_add_sub_le _ _ _).trans (by linarith)) (abs_nonneg _)
      (div_nonneg (mul_nonneg two_pos.le (pow_nonneg hG.vMax_pos.le 3)) hG.vStar_pos.le)
  refine ⟨hF_le, ?_⟩
  have hf₂_le : |f₂ (speed w i * Real.sin (heading w i))| ≤
      sSup ((fun x ↦ |f₂ x|) '' Icc (-G.vMax) G.vMax) :=
    le_csSup (isCompact_Icc.image hf₂.continuous.abs).bddAbove ⟨_, hvs_mem i, rfl⟩
  have hvisc₂_le := hvisc_bd g₂ (fun r k ↦ speed r k * Real.sin (heading r k)) (-G.vMax) G.vMax
    (strictMono_of_deriv_pos hg₂_pos).monotone hvs_mem
  have hU_le := (abs_deriv_U_le hP (latSizeBound_mem_Ico hG hP i s).2 i (hy_b i)).trans
    (Finset.single_le_sum (f := fun k ↦ sSup ((fun y ↦ |deriv (P.U k) y|) ''
      Icc (-latSizeBound G P k s) (latSizeBound G P k s)))
      (fun _ _ ↦ sSup_abs_nonneg _ _) (Finset.mem_univ i))
  have hu_lt := (relSpeedUpper_mem_Ico hG s).2; have hl_pos := (relSpeedLower_mem_Ioc hG s).1
  have hden_alpha_pos : 0 < 2 * (G.vMax - relSpeedUpper G s) ^ 2 * relSpeedLower G s :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hu_lt))) hl_pos
  have hden_w_pos := mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr (box_at hw i).2.2.2.2.2)))
    (box_at hw i).2.2.2.2.1
  have halpha_le : |prccAlpha G.vMax b (speed w i) (heading w i)| ≤
      |b| * G.vMax / (2 * (G.vMax - relSpeedUpper G s) ^ 2 * relSpeedLower G s) := by
    rw [prccAlpha_def, abs_div, abs_mul, abs_mul, abs_of_pos hG.vMax_pos, abs_of_pos hden_w_pos]
    have hnum : |b| * G.vMax * |Real.sin (heading w i)| ≤ |b| * G.vMax := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (mul_nonneg (abs_nonneg b) hG.vMax_pos.le)
    have hden : 2 * (G.vMax - relSpeedUpper G s) ^ 2 * relSpeedLower G s ≤
        2 * (G.vMax - speed w i) ^ 2 * speed w i :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hu_lt).le
        (sub_le_sub_left (hv_b i).2 _) 2) two_pos.le)
        (hv_b i).1 hl_pos.le (mul_nonneg two_pos.le (sq_nonneg _))
    exact (div_le_div_of_nonneg_right hnum hden_w_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg b) hG.vMax_pos.le) hden_alpha_pos hden)
  have hlatf_le := (abs_latForce_le hG hP hw hρ_mem hd_b i).trans
    (row_le_prccPotEnv G P (fun a c ↦ Real.sqrt_nonneg (G.p a c)) s i)
  obtain ⟨hbeta_pos, hbeta_inv_le⟩ := prccBeta_pos_and_inv_le hG hA hb hw i
  have hpref_le : |speed w i / prccBeta G.vMax G.vStar G.phi A b (speed w i) (heading w i)| ≤
      G.vMax * (1 - Real.cos G.phi) ^ 2 / A := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos (box_at hw i).2.2.2.2.1,
      abs_of_pos (one_div_pos.mpr hbeta_pos), mul_div_assoc]
    exact mul_le_mul (box_at hw i).2.2.2.2.2.le hbeta_inv_le (one_div_nonneg.mpr hbeta_pos.le)
      hG.vMax_pos.le
  rw [prccSteer_def, prccLatTerm_def, prccBoundQ2_def, abs_mul]
  have haF_le : |prccAlpha G.vMax b (speed w i) (heading w i) * prccAccel G P f₁ g₁ w i| ≤
      (|b| * G.vMax / (2 * (G.vMax - relSpeedUpper G s) ^ 2 * relSpeedLower G s)) *
        prccBoundQ1 G P f₁ g₁ s := by
    rw [abs_mul]; exact mul_le_mul halpha_le hF_le (abs_nonneg _)
      (div_nonneg (mul_nonneg (abs_nonneg b) hG.vMax_pos.le) hden_alpha_pos.le)
  exact mul_le_mul hpref_le ((abs_neg_add_sub3_le _ _ _ _ _).trans (by linarith)) (abs_nonneg _)
    (div_nonneg (mul_nonneg hG.vMax_pos.le (sq_nonneg _)) hA.le)
/-- Uniform control bounds `|F_i(t)| ≤ Q₁(H_R(w(0)))` and `|u_i(t)| ≤ Q₂(H_R(w(0)))` on `[0, ∞)`. -/
theorem prcc_control_bounds {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryWithinOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    |prccAccel G P f₁ g₁ (w t) i| ≤ prccBoundQ1 G P f₁ g₁ (relativisticCLF G P A b (w 0)) ∧
      |prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i| ≤
        prccBoundQ2 G P A b f₁ f₂ g₁ g₂ (relativisticCLF G P A b (w 0)) :=
  prcc_control_bounds_of_sublevel hG hP hA hb hf₁ hf₂ hg₁_pos hg₂_pos
    ((isBicycleTrajectoryWithinOn_iff _ _ _ _ _).mp htraj t ht).1
    (relativisticCLF_le_init hG hP hA hb hf₁_pos hf₂_pos hg₁_pos hg₂_pos htraj ht
      fun _ hr ↦ hr.1) i
end Papers.arxiv_2203_02788

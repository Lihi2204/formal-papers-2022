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

public import Papers.arxiv_2203_02788.Coupling

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Uniform Pointwise and Time-Derivative Bounds Along Confined Trajectories (`arXiv:2203.02788`)

Formalizes compact-sublevel maximum monotonicity/antitonicity, pointwise bounds on potential
forces and viscous couplings, the weighted Cauchy–Schwarz rate bound on elliptical distance, and
uniform time-derivative bounds along confined bicycle trajectories on `[0, ∞)` used in the
Barbalat asymptotic analyses of both cruise controller families under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `antitoneOn_sSup_abs_deriv_V`, `antitoneOn_sSup_kappa`, `monotoneOn_sSup_abs_deriv_U`,
  `abs_deriv_U_le`, `abs_longForce_le`, `abs_latForce_le`, `sum_kappa_le`, `abs_viscCoupling_le`:
  monotone/antitone compact-interval envelopes and uniform force/viscosity bounds.
* `abs_ellipticalDist_rate_le`, `abs_deriv_ellipticalDist_le`, `hasDerivAt_longVel_bound`,
  `hasDerivAt_latVel_bound`: kinematic rate bounds on inter-vehicle distance and longitudinal
  and lateral velocities.
* `exists_hasDerivAt_longForce_bound`, `exists_hasDerivAt_latForce_bound`,
  `exists_hasDerivAt_deriv_U_bound`, `exists_hasDerivAt_viscCoupling_bound`,
  `exists_hasDerivAt_viscDissipation_bound`: uniform time-derivative bounds along confined
  trajectories on `[0, ∞)`.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* `\eqref{GrindEQ__5_17_}`–`\eqref{GrindEQ__5_22_}`: `antitoneOn_sSup_abs_deriv_V`,
  `antitoneOn_sSup_kappa`, `monotoneOn_sSup_abs_deriv_U`, `abs_deriv_U_le`, `abs_longForce_le`,
  `abs_latForce_le`, `sum_kappa_le`, `abs_viscCoupling_le`.
* `\eqref{GrindEQ__5_34_}`–`\eqref{GrindEQ__5_39_}`, `\eqref{GrindEQ__5_55_}`:
  `abs_ellipticalDist_rate_le`, `abs_deriv_ellipticalDist_le`,
  `exists_hasDerivAt_longForce_bound`, `exists_hasDerivAt_latForce_bound`,
  `exists_hasDerivAt_deriv_U_bound`, `exists_hasDerivAt_viscCoupling_bound`,
  `exists_hasDerivAt_viscDissipation_bound`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter Set Topology
open scoped BigOperators

/-! ### 1. Compact-Sublevel Envelopes and Pointwise Force Bounds -/

section PointwiseBounds

private lemma abs_le_sSup_of_zero_above {f : ℝ → ℝ} {L lam r d : ℝ}
    (hcont : ContinuousOn f (Ioi L)) (hr_mem : r ∈ Ioc L lam)
    (hzero : ∀ x ≥ lam, f x = 0) (hd : r ≤ d) :
    |f d| ≤ sSup ((fun x ↦ |f x|) '' Icc r lam) := by
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Icc r lam) :=
    (isCompact_Icc.image_of_continuousOn
      ((hcont.abs).mono fun x hx ↦ hr_mem.1.trans_le hx.1)).bddAbove
  rcases le_or_gt d lam with hdl | hld
  · exact le_csSup hbdd ⟨d, ⟨hd, hdl⟩, rfl⟩
  · rw [hzero d hld.le, abs_zero]
    have hlam : |f lam| = 0 := by rw [hzero lam le_rfl, abs_zero]
    rw [← hlam]
    exact le_csSup hbdd ⟨lam, ⟨hr_mem.2, le_rfl⟩, rfl⟩

/-- Antitonicity in the lower cutoff `r` of the compact maximum of `|V'_{i,j}|` on `[r, λ]`. -/
theorem antitoneOn_sSup_abs_deriv_V {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    AntitoneOn (fun r ↦ sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc r P.lam))
      (Ioc (G.L i j) P.lam) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hne : ((fun d ↦ |deriv (P.V i j) d|) '' Icc r₂ P.lam).Nonempty :=
    ⟨|deriv (P.V i j) P.lam|, P.lam, ⟨hr₂.2, le_rfl⟩, rfl⟩
  have hbdd : BddAbove ((fun d ↦ |deriv (P.V i j) d|) '' Icc r₁ P.lam) :=
    (isCompact_Icc.image_of_continuousOn (((contDiffOn_deriv_V hP hij).continuousOn.abs).mono
      fun x hx ↦ hr₁.1.trans_le hx.1)).bddAbove
  exact csSup_le_csSup hbdd hne (image_mono (Icc_subset_Icc_left hle))

/-- Antitonicity in `r` of the compact maximum of `κ_{i,j}` on `[r, λ]`. -/
theorem antitoneOn_sSup_kappa {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    AntitoneOn (fun r ↦ sSup (P.kappa i j '' Icc r P.lam)) (Ioc (G.L i j) P.lam) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hne : (P.kappa i j '' Icc r₂ P.lam).Nonempty :=
    ⟨P.kappa i j P.lam, P.lam, ⟨hr₂.2, le_rfl⟩, rfl⟩
  have hbdd : BddAbove (P.kappa i j '' Icc r₁ P.lam) := (isCompact_Icc.image_of_continuousOn
    ((hP.kappa_contDiffOn hij).continuousOn.mono fun x hx ↦ hr₁.1.trans_le hx.1)).bddAbove
  exact csSup_le_csSup hbdd hne (image_mono (Icc_subset_Icc_left hle))

/-- Monotonicity in `r` of the compact maximum of `|U'_i|` on `[-r, r]`. -/
theorem monotoneOn_sSup_abs_deriv_U {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) (i : Fin n) :
    MonotoneOn (fun r ↦ sSup ((fun y ↦ |deriv (P.U i) y|) '' Icc (-r) r))
      (Ico 0 G.roadHalfWidth) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hne : ((fun y ↦ |deriv (P.U i) y|) '' Icc (-r₁) r₁).Nonempty :=
    ⟨|deriv (P.U i) 0|, 0, ⟨neg_nonpos.mpr hr₁.1, hr₁.1⟩, rfl⟩
  have hbdd : BddAbove ((fun y ↦ |deriv (P.U i) y|) '' Icc (-r₂) r₂) :=
    (isCompact_Icc.image_of_continuousOn (((contDiffOn_deriv_U hP i).continuousOn.abs).mono
      fun y hy ↦ ⟨(neg_lt_neg hr₂.2).trans_le hy.1, hy.2.trans_lt hr₂.2⟩)).bddAbove
  exact csSup_le_csSup hbdd hne (image_mono (Icc_subset_Icc (neg_le_neg hle) hle))

/-- Compact bound for `|deriv (P.U i) (posY w i)|` when `|posY w i| ≤ r < G.roadHalfWidth`. -/
theorem abs_deriv_U_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {w : TrafficState n} {r : ℝ} (hr : r < G.roadHalfWidth)
    (i : Fin n) (hy : |posY w i| ≤ r) :
    |deriv (P.U i) (posY w i)| ≤ sSup ((fun y ↦ |deriv (P.U i) y|) '' Icc (-r) r) := by
  have hbdd : BddAbove ((fun y ↦ |deriv (P.U i) y|) '' Icc (-r) r) :=
    (isCompact_Icc.image_of_continuousOn (((contDiffOn_deriv_U hP i).continuousOn.abs).mono
      fun y hy' ↦ ⟨(neg_lt_neg hr).trans_le hy'.1, hy'.2.trans_lt hr⟩)).bddAbove
  exact le_csSup hbdd ⟨posY w i, abs_le.mp hy, rfl⟩

/-- Uniform bound on `|longForce G P w i|` via compact maxima on `[ρ_min i j, P.lam]`. -/
theorem abs_longForce_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : TrafficState n}
    (hw : w ∈ roadDomain G) {ρ_min : Fin n → Fin n → ℝ}
    (hρ : ∀ i j, i ≠ j → ρ_min i j ∈ Ioc (G.L i j) P.lam)
    (hd : ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G w i j) (i : Fin n) :
    |longForce G P w i| ≤
      ∑ j ∈ Finset.univ.erase i,
        sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (ρ_min i j) P.lam) := by
  rw [longForce_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hd_pos := ellipticalDist_pos_of_mem_roadDomain hG hw hij
  have hx_le : |(posX w i - posX w j) / ellipticalDist G w i j| ≤ 1 := by
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    exact abs_posX_sub_le_ellipticalDist hG w i j
  have hV_le := abs_le_sSup_of_zero_above (contDiffOn_deriv_V hP hij).continuousOn (hρ i j hij)
    (fun _ hx ↦ hP.deriv_V_eq_zero_of_lam_le hij hx) (hd i j hij)
  rw [abs_mul]
  simpa using mul_le_mul hV_le hx_le (abs_nonneg _) ((abs_nonneg _).trans hV_le)

/-- Uniform bound on `|latForce G P w i|` via compact maxima on `[ρ_min i j, P.lam]`. -/
theorem abs_latForce_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : TrafficState n}
    (hw : w ∈ roadDomain G) {ρ_min : Fin n → Fin n → ℝ}
    (hρ : ∀ i j, i ≠ j → ρ_min i j ∈ Ioc (G.L i j) P.lam)
    (hd : ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G w i j) (i : Fin n) :
    |latForce G P w i| ≤
      ∑ j ∈ Finset.univ.erase i,
        Real.sqrt (G.p i j) * sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (ρ_min i j) P.lam) := by
  rw [latForce_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hd_pos := ellipticalDist_pos_of_mem_roadDomain hG hw hij
  have hp_pos : 0 < G.p i j := zero_lt_one.trans_le (hG.one_le_p i j)
  have hy_le : G.p i j * |(posY w i - posY w j) / ellipticalDist G w i j| ≤
      Real.sqrt (G.p i j) := by
    rw [abs_div, abs_of_pos hd_pos, mul_div_assoc', div_le_iff₀ hd_pos]
    have h1 := sqrt_p_mul_abs_posY_sub_le_ellipticalDist hG w i j
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (G.p i j))
    have hsq : Real.sqrt (G.p i j) * Real.sqrt (G.p i j) = G.p i j := Real.mul_self_sqrt hp_pos.le
    linarith [show Real.sqrt (G.p i j) * (Real.sqrt (G.p i j) * |posY w i - posY w j|) =
        G.p i j * |posY w i - posY w j| by rw [← mul_assoc, hsq],
      show Real.sqrt (G.p i j) * ellipticalDist G w i j =
        ellipticalDist G w i j * Real.sqrt (G.p i j) by ring]
  have hV_le := abs_le_sSup_of_zero_above (contDiffOn_deriv_V hP hij).continuousOn (hρ i j hij)
    (fun _ hx ↦ hP.deriv_V_eq_zero_of_lam_le hij hx) (hd i j hij)
  rw [abs_mul, abs_mul, abs_of_pos hp_pos]
  calc G.p i j * |deriv (P.V i j) (ellipticalDist G w i j)| *
        |(posY w i - posY w j) / ellipticalDist G w i j|
      = (G.p i j * |(posY w i - posY w j) / ellipticalDist G w i j|) *
          |deriv (P.V i j) (ellipticalDist G w i j)| := by ring
    _ ≤ Real.sqrt (G.p i j) * sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (ρ_min i j) P.lam) :=
        mul_le_mul hy_le hV_le (abs_nonneg _) (Real.sqrt_nonneg _)

private lemma kappa_le_sSup {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) {r d : ℝ}
    (hr : r ∈ Ioc (G.L i j) P.lam) (hd : r ≤ d) :
    P.kappa i j d ≤ sSup (P.kappa i j '' Icc r P.lam) := by
  have hbdd : BddAbove (P.kappa i j '' Icc r P.lam) := (isCompact_Icc.image_of_continuousOn
    ((hP.kappa_contDiffOn hij).continuousOn.mono fun x hx ↦ hr.1.trans_le hx.1)).bddAbove
  rcases le_or_gt d P.lam with hdl | hld
  · exact le_csSup hbdd ⟨d, ⟨hd, hdl⟩, rfl⟩
  · rw [hP.kappa_eq_zero_of_lam_le hij hld.le, ← hP.kappa_eq_zero_of_lam_le hij le_rfl]
    exact le_csSup hbdd ⟨P.lam, ⟨hr.2, le_rfl⟩, rfl⟩

/-- Uniform bound on `∑ j ≠ i, P.kappa i j (ellipticalDist G w i j)` via compact maxima on
`[ρ_min i j, P.lam]`. -/
theorem sum_kappa_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {w : TrafficState n}
    {ρ_min : Fin n → Fin n → ℝ} (hρ : ∀ i j, i ≠ j → ρ_min i j ∈ Ioc (G.L i j) P.lam)
    (hd : ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G w i j) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, P.kappa i j (ellipticalDist G w i j) ≤
      ∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (ρ_min i j) P.lam) :=
  Finset.sum_le_sum fun j hj ↦ kappa_le_sSup hP (Finset.mem_erase.mp hj).1.symm
    (hρ i j (Finset.mem_erase.mp hj).1.symm) (hd i j (Finset.mem_erase.mp hj).1.symm)

/-- Uniform bound on `|viscCoupling G P h z w i|` via compact maxima of `κ_{i,j}` on
`[ρ_min i j, P.lam]`. -/
theorem abs_viscCoupling_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) (h : ℝ → ℝ) (z : TrafficState n → Fin n → ℝ)
    {w : TrafficState n} (hw : w ∈ roadDomain G) {ρ_min : Fin n → Fin n → ℝ}
    (hρ : ∀ i j, i ≠ j → ρ_min i j ∈ Ioc (G.L i j) P.lam)
    (hd : ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G w i j) (i : Fin n) :
    |viscCoupling G P h z w i| ≤
      ∑ j ∈ Finset.univ.erase i,
        sSup (P.kappa i j '' Icc (ρ_min i j) P.lam) * |h (z w j) - h (z w i)| := by
  rw [viscCoupling_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [abs_mul, abs_of_nonneg (hP.kappa_nonneg hij (((mem_roadDomain_iff G w).mp hw).2 i j hij))]
  exact mul_le_mul_of_nonneg_right (kappa_le_sSup hP hij (hρ i j hij) (hd i j hij)) (abs_nonneg _)

end PointwiseBounds

/-! ### 2. Kinematic Rate and Trajectory Time-Derivative Bounds -/

section TrajectoryTimeDerivBounds

/-- Algebraic Cauchy–Schwarz bound on the bicycle-kinematic time derivative of `ellipticalDist`
for any `w ∈ roadDomain G` and `i ≠ j`. -/
theorem abs_ellipticalDist_rate_le {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : TrafficState n} (hw : w ∈ roadDomain G) {i j : Fin n} (hij : i ≠ j) :
    |((posX w i - posX w j) *
          (speed w i * Real.cos (heading w i) - speed w j * Real.cos (heading w j)) +
        G.p i j * (posY w i - posY w j) *
          (speed w i * Real.sin (heading w i) - speed w j * Real.sin (heading w j))) /
        ellipticalDist G w i j| ≤
      Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2) := by
  have hd_pos := ellipticalDist_pos_of_mem_roadDomain hG hw hij
  have hp := hG.one_le_p i j
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1
  have hcos_nn : ∀ k : Fin n, 0 ≤ Real.cos (heading w k) := fun k ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hG.phi_lt_pi_div_two, (hbox k).2.2.1],
      by linarith [hG.phi_lt_pi_div_two, (hbox k).2.2.2.1]⟩
  have hsin_le : ∀ k : Fin n, |Real.sin (heading w k)| ≤ Real.sin G.phi := fun k ↦ by
    have hmono := Real.strictMonoOn_sin.monotoneOn
    rw [abs_le]
    refine ⟨?_, hmono ⟨by linarith [hG.phi_lt_pi_div_two, (hbox k).2.2.1],
        by linarith [hG.phi_lt_pi_div_two, (hbox k).2.2.2.1]⟩
      ⟨by linarith [hG.phi_lt_pi_div_two, hG.phi_pos], hG.phi_lt_pi_div_two.le⟩
      (hbox k).2.2.2.1.le⟩
    simpa only [Real.sin_neg] using hmono
      ⟨by linarith [hG.phi_lt_pi_div_two], by linarith [hG.phi_lt_pi_div_two, hG.phi_pos]⟩
      ⟨by linarith [hG.phi_lt_pi_div_two, (hbox k).2.2.1],
        by linarith [hG.phi_lt_pi_div_two, (hbox k).2.2.2.1]⟩ (hbox k).2.2.1.le
  let x₁ := speed w i * Real.cos (heading w i); let x₂ := speed w j * Real.cos (heading w j)
  let y₁ := speed w i * Real.sin (heading w i); let y₂ := speed w j * Real.sin (heading w j)
  have hxy : ∀ k : Fin n, (speed w k * Real.cos (heading w k)) ^ 2 +
      (speed w k * Real.sin (heading w k)) ^ 2 ≤ G.vMax ^ 2 := fun k ↦ by
    have h1 : (speed w k * Real.cos (heading w k)) ^ 2 +
        (speed w k * Real.sin (heading w k)) ^ 2 = speed w k ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq (heading w k)]
    rw [h1]; nlinarith [(hbox k).2.2.2.2.1, (hbox k).2.2.2.2.2]
  have hy_sq : ∀ k : Fin n, (speed w k * Real.sin (heading w k)) ^ 2 ≤
      G.vMax ^ 2 * Real.sin G.phi ^ 2 := fun k ↦ by
    have habs : |speed w k * Real.sin (heading w k)| ≤ G.vMax * Real.sin G.phi := by
      rw [abs_mul, abs_of_pos (hbox k).2.2.2.2.1]
      exact mul_le_mul (hbox k).2.2.2.2.2.le (hsin_le k) (abs_nonneg _) hG.vMax_pos.le
    rw [← sq_abs (speed w k * Real.sin (heading w k)), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hy₁₂_bd : -2 * G.p i j * (y₁ * y₂) ≤ 2 * G.p i j * (G.vMax ^ 2 * Real.sin G.phi ^ 2) := by
    have h1 : |y₁ * y₂| ≤ G.vMax ^ 2 * Real.sin G.phi ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg y₁, abs_nonneg y₂, hy_sq i, hy_sq j,
        show (|y₁| - |y₂|) ^ 2 ≥ 0 from sq_nonneg _, sq_abs y₁, sq_abs y₂]
    nlinarith [neg_le_abs (y₁ * y₂), show 0 ≤ G.p i j by linarith]
  have hx₁₂_nn := mul_nonneg (mul_nonneg (hbox i).2.2.2.2.1.le (hcos_nn i))
    (mul_nonneg (hbox j).2.2.2.2.1.le (hcos_nn j))
  have hvel_sq : (x₁ - x₂) ^ 2 + G.p i j * (y₁ - y₂) ^ 2 ≤
      2 * G.vMax ^ 2 * (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2) := by
    have hid : (x₁ - x₂) ^ 2 + G.p i j * (y₁ - y₂) ^ 2 =
        (x₁ ^ 2 + y₁ ^ 2) + (x₂ ^ 2 + y₂ ^ 2) - 2 * (x₁ * x₂) +
          (G.p i j - 1) * (y₁ ^ 2 + y₂ ^ 2) - 2 * G.p i j * (y₁ * y₂) := by ring
    have hp1 := mul_le_mul_of_nonneg_left (add_le_add (hy_sq i) (hy_sq j)) (sub_nonneg.mpr hp)
    linarith [hxy i, hxy j]
  have hcs : ((posX w i - posX w j) * (x₁ - x₂) +
        G.p i j * (posY w i - posY w j) * (y₁ - y₂)) ^ 2 ≤
      ellipticalDist G w i j ^ 2 * ((x₁ - x₂) ^ 2 + G.p i j * (y₁ - y₂) ^ 2) := by
    rw [ellipticalDist_sq hG w i j, ellipticalDistSq_def]
    have hp_nn : 0 ≤ G.p i j := by linarith
    nlinarith [sq_nonneg ((posX w i - posX w j) * (y₁ - y₂) - (posY w i - posY w j) * (x₁ - x₂))]
  have hrad_nn : 0 ≤ 1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2 :=
    add_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))
  have hR_nn : 0 ≤ Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG.vMax_pos.le) (Real.sqrt_nonneg _)
  have hR_sq : (Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2)) ^ 2 =
      2 * G.vMax ^ 2 * (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_nn]
  rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  refine le_of_sq_le_sq ?_ (mul_nonneg hR_nn hd_pos.le)
  rw [sq_abs, mul_pow, hR_sq]
  linarith [hcs, mul_le_mul_of_nonneg_left hvel_sq (sq_nonneg (ellipticalDist G w i j))]

/-- Uniform bound on `|d'|` where `d'` is the bicycle-kinematic time derivative of
`τ ↦ ellipticalDist G (w τ) i j`. -/
theorem abs_deriv_ellipticalDist_le {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : ℝ → TrafficState n} {t d' : ℝ} (hw : w t ∈ roadDomain G) {i j : Fin n} (hij : i ≠ j)
    (hxi : HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t)
    (hxj : HasDerivAt (fun τ ↦ posX (w τ) j) (speed (w t) j * Real.cos (heading (w t) j)) t)
    (hyi : HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t)
    (hyj : HasDerivAt (fun τ ↦ posY (w τ) j) (speed (w t) j * Real.sin (heading (w t) j)) t)
    (hd' : HasDerivAt (fun τ ↦ ellipticalDist G (w τ) i j) d' t) :
    |d'| ≤ Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2) := by
  rw [hd'.unique (hasDerivAt_ellipticalDist hG hw hij hxi hxj hyi hyj)]
  exact abs_ellipticalDist_rate_le hG hw hij

private lemma abs_sub_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub_le a 0 b).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith)

private lemma abs_sub_two_mul {a b A : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) : |a - b| ≤ 2 * A := by
  simpa only [two_mul] using abs_sub_bound ha hb

private lemma hasDerivAt_ellipticalDist_bicycle_bound {n : ℕ} {G : RoadGeometry n}
    (hG : IsAdmissibleRoad G) {w : ℝ → TrafficState n} {u F : ℝ → Fin n → ℝ}
    (htraj : IsBicycleTrajectoryOn G w u F (Ici 0)) {i j : Fin n} (hij : i ≠ j) {t : ℝ}
    (ht : t ≥ 0) :
    ∃ d' : ℝ, HasDerivAt (fun τ ↦ ellipticalDist G (w τ) i j) d' t ∧
      |d'| ≤ Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2) := by
  obtain ⟨hw_t, hkin⟩ := htraj.at_mem ht
  exact ⟨_, hasDerivAt_ellipticalDist hG hw_t hij (hkin i).1 (hkin j).1 (hkin i).2.1 (hkin j).2.1,
    abs_ellipticalDist_rate_le hG hw_t hij⟩

private lemma exists_hasDerivAt_erase_sum_bound {n : ℕ} (i : Fin n) (f : Fin n → ℝ → ℝ)
    (hB : ∀ j ∈ Finset.univ.erase i, ∃ Mj : ℝ, ∀ t ≥ 0,
      HasDerivAt (f j) (deriv (f j) t) t ∧ |deriv (f j) t| ≤ Mj) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ ∑ j ∈ Finset.univ.erase i, f j τ)
        (deriv (fun τ ↦ ∑ j ∈ Finset.univ.erase i, f j τ) t) t ∧
      |deriv (fun τ ↦ ∑ j ∈ Finset.univ.erase i, f j τ) t| ≤ M := by
  classical
  choose Mj hMj using hB
  refine ⟨∑ j ∈ Finset.univ.erase i, if hj : j ∈ Finset.univ.erase i then Mj j hj else 0,
    fun t ht ↦ ?_⟩
  have hsum : HasDerivAt (fun τ ↦ ∑ j ∈ Finset.univ.erase i, f j τ)
      (∑ j ∈ Finset.univ.erase i, deriv (f j) t) t :=
    HasDerivAt.fun_sum fun j hj ↦ (hMj j hj t ht).1
  rw [hsum.deriv]
  refine ⟨hsum.deriv ▸ hsum, (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj ↦ ?_)⟩
  simpa [hj] using (hMj j hj t ht).2

private lemma exists_potDeriv_bounds {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) {r : ℝ}
    (hr : r ∈ Ioc (G.L i j) P.lam) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ d ≥ r, |deriv (P.V i j) d| ≤ B₁ ∧ |deriv (deriv (P.V i j)) d| ≤ B₂ := by
  have hc1 := (contDiffOn_deriv_V hP hij).continuousOn
  have hc2 :=
    ((contDiffOn_deriv_V hP hij).deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn
  refine ⟨sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc r P.lam),
    sSup ((fun d ↦ |deriv (deriv (P.V i j)) d|) '' Icc r P.lam),
    (abs_nonneg _).trans (abs_le_sSup_of_zero_above hc1 hr
      (fun _ hx ↦ hP.deriv_V_eq_zero_of_lam_le hij hx) le_rfl),
    (abs_nonneg _).trans (abs_le_sSup_of_zero_above hc2 hr
      (fun _ hx ↦ hP.deriv_deriv_V_eq_zero_of_lam_le hij hx) le_rfl),
    fun d hd ↦ ⟨abs_le_sSup_of_zero_above hc1 hr
        (fun _ hx ↦ hP.deriv_V_eq_zero_of_lam_le hij hx) hd,
      abs_le_sSup_of_zero_above hc2 hr
        (fun _ hx ↦ hP.deriv_deriv_V_eq_zero_of_lam_le hij hx) hd⟩⟩

private lemma exists_hasDerivAt_potForce_term_bound {n : ℕ} {G : RoadGeometry n}
    {P : CruisePotentials n} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u F : ℝ → Fin n → ℝ}
    (htraj : IsBicycleTrajectoryOn G w u F (Ici 0)) {i j : Fin n} (hij : i ≠ j)
    {c r : ℝ} (hc : 0 ≤ c) (hr_mem : r ∈ Ioc (G.L i j) P.lam)
    (hd : ∀ t ≥ 0, r ≤ ellipticalDist G (w t) i j) (coord : TrafficState n → ℝ) (vdiff : ℝ → ℝ)
    (hcoord_d : ∀ t ≥ 0, HasDerivAt (fun τ ↦ coord (w τ)) (vdiff t) t)
    (hcoord_le : ∀ t ≥ 0, |coord (w t)| / ellipticalDist G (w t) i j ≤ 1)
    (hvdiff_le : ∀ t ≥ 0, |vdiff t| ≤ 2 * G.vMax) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ c * deriv (P.V i j) (ellipticalDist G (w τ) i j) *
          (coord (w τ) / ellipticalDist G (w τ) i j))
        (deriv (fun τ ↦ c * deriv (P.V i j) (ellipticalDist G (w τ) i j) *
          (coord (w τ) / ellipticalDist G (w τ) i j)) t) t ∧
      |deriv (fun τ ↦ c * deriv (P.V i j) (ellipticalDist G (w τ) i j) *
        (coord (w τ) / ellipticalDist G (w τ) i j)) t| ≤ M := by
  let δ := Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2)
  have hr_pos : 0 < r := (hG.L_pos hij).trans hr_mem.1
  obtain ⟨B₁, B₂, hB₁, hB₂, hB_bd⟩ := exists_potDeriv_bounds hP hij hr_mem
  refine ⟨c * (B₂ * δ + B₁ * ((2 * G.vMax + δ) / r)), fun t ht ↦ ?_⟩
  have hw_t := (htraj.at_mem ht).1
  have hd_t := ((mem_roadDomain_iff G (w t)).mp hw_t).2 i j hij
  have hd_pos := ellipticalDist_pos_of_mem_roadDomain hG hw_t hij
  obtain ⟨d', hd_deriv, hd'_le⟩ := hasDerivAt_ellipticalDist_bicycle_bound hG htraj hij ht
  have hδ_nn : 0 ≤ δ := (abs_nonneg d').trans hd'_le
  have hV0 := HasDerivAt.comp_of_eq t
    ((((contDiffOn_deriv_V hP hij).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hd_t)).hasDerivAt) hd_deriv rfl
  have hterm : HasDerivAt (fun τ ↦ c * deriv (P.V i j) (ellipticalDist G (w τ) i j) *
        (coord (w τ) / ellipticalDist G (w τ) i j))
      (c * (deriv (deriv (P.V i j)) (ellipticalDist G (w t) i j) * d' *
          (coord (w t) / ellipticalDist G (w t) i j) +
        deriv (P.V i j) (ellipticalDist G (w t) i j) *
          ((vdiff t * ellipticalDist G (w t) i j - coord (w t) * d') /
            ellipticalDist G (w t) i j ^ 2))) t :=
    ((hV0.const_mul c).mul ((hcoord_d t ht).div hd_deriv hd_pos.ne')).congr_deriv (by dsimp; ring)
  have hinv_le : 1 / ellipticalDist G (w t) i j ≤ 1 / r := one_div_le_one_div_of_le hr_pos (hd t ht)
  have hq_le : |coord (w t) / ellipticalDist G (w t) i j| ≤ 1 := by
    rw [abs_div, abs_of_pos hd_pos]; exact hcoord_le t ht
  have hquo_le : |(vdiff t * ellipticalDist G (w t) i j - coord (w t) * d') /
      ellipticalDist G (w t) i j ^ 2| ≤ (2 * G.vMax + δ) / r := by
    rw [show (vdiff t * ellipticalDist G (w t) i j - coord (w t) * d') /
        ellipticalDist G (w t) i j ^ 2 = vdiff t * (1 / ellipticalDist G (w t) i j) -
          (coord (w t) / ellipticalDist G (w t) i j) * (d' * (1 / ellipticalDist G (w t) i j)) by
        field_simp [hd_pos.ne'], show (2 * G.vMax + δ) / r = 2 * G.vMax / r + δ / r by ring]
    refine abs_sub_bound ?_ ?_
    · rw [abs_mul, abs_of_pos (one_div_pos.mpr hd_pos)]
      simpa only [mul_one_div] using mul_le_mul (hvdiff_le t ht) hinv_le
        (one_div_nonneg.mpr hd_pos.le) (by linarith [hG.vMax_pos])
    · rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hd_pos),
        show δ / r = 1 * (δ * (1 / r)) by ring]
      exact mul_le_mul hq_le (mul_le_mul hd'_le hinv_le (one_div_nonneg.mpr hd_pos.le) hδ_nn)
        (mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr hd_pos.le)) zero_le_one
  obtain ⟨hV't, hV''t⟩ := hB_bd (ellipticalDist G (w t) i j) (hd t ht)
  rw [hterm.deriv]; refine ⟨hterm.deriv ▸ hterm, ?_⟩
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hc
  · rw [abs_mul, abs_mul]
    simpa using mul_le_mul (mul_le_mul hV''t hd'_le (abs_nonneg _) hB₂) hq_le (abs_nonneg _)
      (mul_nonneg hB₂ hδ_nn)
  · rw [abs_mul]; exact mul_le_mul hV't hquo_le (abs_nonneg _) hB₁

/-- Uniform bound on the time derivative of `τ ↦ longForce G P (w τ) i` along a confined
bicycle trajectory on `[0, ∞)`. -/
theorem exists_hasDerivAt_longForce_bound {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} (htraj : IsBicycleTrajectoryOn G w u F (Ici 0))
    {ρ_min : Fin n → Fin n → ℝ} (hρ : ∀ i j, i ≠ j → G.L i j < ρ_min i j)
    (hd : ∀ t ≥ 0, ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G (w t) i j) (i : Fin n) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ longForce G P (w τ) i)
        (deriv (fun τ ↦ longForce G P (w τ) i) t) t ∧
      |deriv (fun τ ↦ longForce G P (w τ) i) t| ≤ M := by
  have heq : (fun τ ↦ longForce G P (w τ) i) = fun τ ↦ ∑ j ∈ Finset.univ.erase i,
      1 * deriv (P.V i j) (ellipticalDist G (w τ) i j) *
        ((posX (w τ) i - posX (w τ) j) / ellipticalDist G (w τ) i j) := by
    ext τ; simp [longForce_def]
  rw [heq]; refine exists_hasDerivAt_erase_sum_bound i _ fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  refine exists_hasDerivAt_potForce_term_bound hG hP htraj hij zero_le_one
    ⟨lt_min (hρ i j hij) (hP.L_lt_lam hij), min_le_right _ _⟩
    (fun t ht ↦ (min_le_left _ _).trans (hd t ht i j hij)) (fun s ↦ posX s i - posX s j)
    (fun t ↦ speed (w t) i * Real.cos (heading (w t) i) -
      speed (w t) j * Real.cos (heading (w t) j))
    (fun t ht ↦ ((htraj.at_mem ht).2 i).1.sub ((htraj.at_mem ht).2 j).1)
    (fun t ht ↦ (div_le_one (ellipticalDist_pos_of_mem_roadDomain hG (htraj.at_mem ht).1 hij)).mpr
      (abs_posX_sub_le_ellipticalDist hG (w t) i j)) fun t ht ↦ ?_
  have hbox :=
    (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp (htraj.at_mem ht).1).1
  have hbd : ∀ k, |speed (w t) k * Real.cos (heading (w t) k)| ≤ G.vMax := fun k ↦ by
    rw [abs_mul, abs_of_pos (hbox k).2.2.2.2.1]
    simpa using mul_le_mul (hbox k).2.2.2.2.2.le (Real.abs_cos_le_one _)
      (abs_nonneg _) hG.vMax_pos.le
  simpa only [two_mul] using abs_sub_bound (hbd i) (hbd j)

/-- Uniform bound on the time derivative of `τ ↦ latForce G P (w τ) i` along a confined
bicycle trajectory on `[0, ∞)`. -/
theorem exists_hasDerivAt_latForce_bound {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} (htraj : IsBicycleTrajectoryOn G w u F (Ici 0))
    {ρ_min : Fin n → Fin n → ℝ} (hρ : ∀ i j, i ≠ j → G.L i j < ρ_min i j)
    (hd : ∀ t ≥ 0, ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G (w t) i j) (i : Fin n) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ latForce G P (w τ) i)
        (deriv (fun τ ↦ latForce G P (w τ) i) t) t ∧
      |deriv (fun τ ↦ latForce G P (w τ) i) t| ≤ M := by
  have heq : (fun τ ↦ latForce G P (w τ) i) = fun τ ↦ ∑ j ∈ Finset.univ.erase i,
      G.p i j * deriv (P.V i j) (ellipticalDist G (w τ) i j) *
        ((posY (w τ) i - posY (w τ) j) / ellipticalDist G (w τ) i j) := by
    ext τ; simp [latForce_def]
  rw [heq]; refine exists_hasDerivAt_erase_sum_bound i _ fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  refine exists_hasDerivAt_potForce_term_bound hG hP htraj hij
    (zero_le_one.trans (hG.one_le_p i j))
    ⟨lt_min (hρ i j hij) (hP.L_lt_lam hij), min_le_right _ _⟩
    (fun t ht ↦ (min_le_left _ _).trans (hd t ht i j hij)) (fun s ↦ posY s i - posY s j)
    (fun t ↦ speed (w t) i * Real.sin (heading (w t) i) -
      speed (w t) j * Real.sin (heading (w t) j))
    (fun t ht ↦ ((htraj.at_mem ht).2 i).2.1.sub ((htraj.at_mem ht).2 j).2.1)
    (fun t ht ↦ by
      rw [div_le_one (ellipticalDist_pos_of_mem_roadDomain hG (htraj.at_mem ht).1 hij)]
      have h1 := sqrt_p_mul_abs_posY_sub_le_ellipticalDist hG (w t) i j
      have h2 : 1 ≤ Real.sqrt (G.p i j) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hG.one_le_p i j)
      nlinarith [abs_nonneg (posY (w t) i - posY (w t) j)]) fun t ht ↦ ?_
  have hbox :=
    (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp (htraj.at_mem ht).1).1
  have hbd : ∀ k, |speed (w t) k * Real.sin (heading (w t) k)| ≤ G.vMax := fun k ↦ by
    rw [abs_mul, abs_of_pos (hbox k).2.2.2.2.1]
    simpa using mul_le_mul (hbox k).2.2.2.2.2.le (Real.abs_sin_le_one _)
      (abs_nonneg _) hG.vMax_pos.le
  simpa only [two_mul] using abs_sub_bound (hbd i) (hbd j)

/-- Uniform bound on the time derivative of `τ ↦ deriv (P.U i) (posY (w τ) i)` along a
laterally confined bicycle trajectory on `[0, ∞)`. -/
theorem exists_hasDerivAt_deriv_U_bound {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {w : ℝ → TrafficState n} {u F : ℝ → Fin n → ℝ}
    (htraj : IsBicycleTrajectoryOn G w u F (Ici 0)) {η_max : ℝ} (hη : η_max < G.roadHalfWidth)
    (i : Fin n) (hy_bd : ∀ t ≥ 0, |posY (w t) i| ≤ η_max) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ deriv (P.U i) (posY (w τ) i))
        (deriv (fun τ ↦ deriv (P.U i) (posY (w τ) i)) t) t ∧
      |deriv (fun τ ↦ deriv (P.U i) (posY (w τ) i)) t| ≤ M := by
  have hU''_cd : ContDiffOn ℝ 0 (deriv (deriv (P.U i))) (Ioo (-G.roadHalfWidth) G.roadHalfWidth) :=
    (contDiffOn_deriv_U hP i).deriv_of_isOpen (m := 0) isOpen_Ioo (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hU''_cd.continuousOn.mono (fun y hy ↦ ⟨(neg_lt_neg hη).trans_le hy.1, hy.2.trans_lt hη⟩))
  refine ⟨max B 0 * G.vMax, fun t ht ↦ ?_⟩
  obtain ⟨hw_t, hkin⟩ := htraj.at_mem ht
  have hbox := (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp hw_t).1 i
  have hv_pos : 0 ≤ G.vMax := (hbox.2.2.2.2.1.trans hbox.2.2.2.2.2).le
  have hU'_at : HasDerivAt (deriv (P.U i)) (deriv (deriv (P.U i)) (posY (w t) i)) (posY (w t) i) :=
    (((contDiffOn_deriv_U hP i).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨hbox.1, hbox.2.1⟩)).hasDerivAt
  have hd : HasDerivAt (fun τ ↦ deriv (P.U i) (posY (w τ) i))
      (deriv (deriv (P.U i)) (posY (w t) i) * (speed (w t) i * Real.sin (heading (w t) i))) t :=
    HasDerivAt.comp_of_eq t hU'_at (hkin i).2.1 rfl
  have hB_t0 : |deriv (deriv (P.U i)) (posY (w t) i)| ≤ B := by
    simpa [Real.norm_eq_abs] using hB (posY (w t) i) (abs_le.mp (hy_bd t ht))
  have hv_le : |speed (w t) i * Real.sin (heading (w t) i)| ≤ G.vMax := by
    rw [abs_mul, abs_of_pos hbox.2.2.2.2.1]
    simpa using mul_le_mul hbox.2.2.2.2.2.le (Real.abs_sin_le_one _) (abs_nonneg _) hv_pos
  rw [hd.deriv]; refine ⟨hd.deriv ▸ hd, ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB_t0.trans (le_max_left _ _)) hv_le (abs_nonneg _) (le_max_right _ _)

/-- Derivative and uniform bound for the longitudinal velocity observable
`speed w i * Real.cos (heading w i)` along a trajectory with bounded controls. -/
theorem hasDerivAt_longVel_bound {n : ℕ} {G : RoadGeometry n} {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} (htraj : IsBicycleTrajectoryOn G w u F (Ici 0)) {M_u M_F : ℝ}
    (hu : ∀ t ≥ 0, ∀ k, |u t k| ≤ M_u) (hF : ∀ t ≥ 0, ∀ k, |F t k| ≤ M_F) :
    ∀ t ≥ 0, ∀ k,
      |speed (w t) k * Real.cos (heading (w t) k)| ≤ G.vMax ∧
      HasDerivAt (fun τ ↦ speed (w τ) k * Real.cos (heading (w τ) k))
        (F t k * Real.cos (heading (w t) k) -
          speed (w t) k * Real.sin (heading (w t) k) * u t k) t ∧
      |F t k * Real.cos (heading (w t) k) -
          speed (w t) k * Real.sin (heading (w t) k) * u t k| ≤ M_F + G.vMax * M_u := by
  intro t ht k
  obtain ⟨hw_t, hkin⟩ := htraj.at_mem ht
  have hbox := (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp hw_t).1 k
  have hv_pos : 0 ≤ G.vMax := (hbox.2.2.2.2.1.trans hbox.2.2.2.2.2).le
  have h1 : |F t k * Real.cos (heading (w t) k)| ≤ M_F := by
    rw [abs_mul]; simpa using mul_le_mul (hF t ht k) (Real.abs_cos_le_one _) (abs_nonneg _)
      ((abs_nonneg _).trans (hF t ht k))
  have hvs : speed (w t) k * |Real.sin (heading (w t) k)| ≤ G.vMax := by
    simpa using mul_le_mul hbox.2.2.2.2.2.le (Real.abs_sin_le_one _) (abs_nonneg _) hv_pos
  have h2 : |speed (w t) k * Real.sin (heading (w t) k) * u t k| ≤ G.vMax * M_u := by
    rw [abs_mul, abs_mul, abs_of_pos hbox.2.2.2.2.1]
    exact mul_le_mul hvs (hu t ht k) (abs_nonneg _) hv_pos
  refine ⟨?_, ((hkin k).2.2.2.mul (hkin k).2.2.1.cos).congr_deriv (by ring),
    abs_sub_bound h1 h2⟩
  rw [abs_mul, abs_of_pos hbox.2.2.2.2.1]
  simpa using mul_le_mul hbox.2.2.2.2.2.le (Real.abs_cos_le_one _) (abs_nonneg _) hv_pos

/-- Derivative and uniform bound for the lateral velocity observable
`speed w i * Real.sin (heading w i)` along a trajectory with bounded controls. -/
theorem hasDerivAt_latVel_bound {n : ℕ} {G : RoadGeometry n} {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} (htraj : IsBicycleTrajectoryOn G w u F (Ici 0)) {M_u M_F : ℝ}
    (hu : ∀ t ≥ 0, ∀ k, |u t k| ≤ M_u) (hF : ∀ t ≥ 0, ∀ k, |F t k| ≤ M_F) :
    ∀ t ≥ 0, ∀ k,
      |speed (w t) k * Real.sin (heading (w t) k)| ≤ G.vMax ∧
      HasDerivAt (fun τ ↦ speed (w τ) k * Real.sin (heading (w τ) k))
        (F t k * Real.sin (heading (w t) k) +
          speed (w t) k * Real.cos (heading (w t) k) * u t k) t ∧
      |F t k * Real.sin (heading (w t) k) +
          speed (w t) k * Real.cos (heading (w t) k) * u t k| ≤ M_F + G.vMax * M_u := by
  intro t ht k
  obtain ⟨hw_t, hkin⟩ := htraj.at_mem ht
  have hbox := (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp hw_t).1 k
  have hv_pos : 0 ≤ G.vMax := (hbox.2.2.2.2.1.trans hbox.2.2.2.2.2).le
  have h1 : |F t k * Real.sin (heading (w t) k)| ≤ M_F := by
    rw [abs_mul]; simpa using mul_le_mul (hF t ht k) (Real.abs_sin_le_one _) (abs_nonneg _)
      ((abs_nonneg _).trans (hF t ht k))
  have hvc : speed (w t) k * |Real.cos (heading (w t) k)| ≤ G.vMax := by
    simpa using mul_le_mul hbox.2.2.2.2.2.le (Real.abs_cos_le_one _) (abs_nonneg _) hv_pos
  have h2 : |speed (w t) k * Real.cos (heading (w t) k) * u t k| ≤ G.vMax * M_u := by
    rw [abs_mul, abs_mul, abs_of_pos hbox.2.2.2.2.1]
    exact mul_le_mul hvc (hu t ht k) (abs_nonneg _) hv_pos
  refine ⟨?_, ((hkin k).2.2.2.mul (hkin k).2.2.1.sin).congr_deriv (by ring),
    (abs_add_le _ _).trans (add_le_add h1 h2)⟩
  rw [abs_mul, abs_of_pos hbox.2.2.2.2.1]
  simpa using mul_le_mul hbox.2.2.2.2.2.le (Real.abs_sin_le_one _) (abs_nonneg _) hv_pos

private lemma exists_kappa_bounds {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) {r : ℝ}
    (hr : r ∈ Ioc (G.L i j) P.lam) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ d ≥ r, |P.kappa i j d| ≤ C₀ ∧ |deriv (P.kappa i j) d| ≤ C₁ := by
  have hc0 := (hP.kappa_contDiffOn hij).continuousOn
  have hc1 :=
    ((hP.kappa_contDiffOn hij).deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn
  refine ⟨sSup ((fun d ↦ |P.kappa i j d|) '' Icc r P.lam),
    sSup ((fun d ↦ |deriv (P.kappa i j) d|) '' Icc r P.lam),
    (abs_nonneg _).trans (abs_le_sSup_of_zero_above hc0 hr
      (fun _ hx ↦ hP.kappa_eq_zero_of_lam_le hij hx) le_rfl),
    (abs_nonneg _).trans (abs_le_sSup_of_zero_above hc1 hr
      (fun _ hx ↦ hP.deriv_kappa_eq_zero_of_lam_le hij hx) le_rfl),
    fun d hd ↦ ⟨abs_le_sSup_of_zero_above hc0 hr
        (fun _ hx ↦ hP.kappa_eq_zero_of_lam_le hij hx) hd,
      abs_le_sSup_of_zero_above hc1 hr
        (fun _ hx ↦ hP.deriv_kappa_eq_zero_of_lam_le hij hx) hd⟩⟩

private lemma exists_c1_bounds {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (M_z : ℝ) :
    ∃ H₀ H₁ : ℝ, 0 ≤ H₀ ∧ 0 ≤ H₁ ∧ ∀ x, |x| ≤ |M_z| → |h x| ≤ H₀ ∧ |deriv h x| ≤ H₁ := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuous.continuousOn (s := Icc (-|M_z|) |M_z|))
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hh.continuous_deriv_one).continuousOn (s := Icc (-|M_z|) |M_z|))
  refine ⟨max B₀ 0, max B₁ 0, le_max_right _ _, le_max_right _ _, fun x hx ↦ ?_⟩
  have h0 : |h x| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ x (abs_le.mp hx)
  have h1 : |deriv h x| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ x (abs_le.mp hx)
  exact ⟨h0.trans (le_max_left _ _), h1.trans (le_max_left _ _)⟩

private lemma hasDerivAt_kappa_dist_bound {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} (htraj : IsBicycleTrajectoryOn G w u F (Ici 0))
    {i j : Fin n} (hij : i ≠ j) {r C₀ C₁ : ℝ}
    (hC_bd : ∀ d ≥ r, |P.kappa i j d| ≤ C₀ ∧ |deriv (P.kappa i j) d| ≤ C₁)
    (hd : ∀ t ≥ 0, r ≤ ellipticalDist G (w t) i j) {t : ℝ} (ht : t ≥ 0) :
    ∃ dk' : ℝ, HasDerivAt (fun τ ↦ P.kappa i j (ellipticalDist G (w τ) i j)) dk' t ∧
      |P.kappa i j (ellipticalDist G (w t) i j)| ≤ C₀ ∧
      |dk'| ≤ C₁ * (Real.sqrt 2 * G.vMax *
        Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2)) := by
  have hd_t := ((mem_roadDomain_iff G (w t)).mp (htraj.at_mem ht).1).2 i j hij
  obtain ⟨d', hd_deriv, hd'_le⟩ := hasDerivAt_ellipticalDist_bicycle_bound hG htraj hij ht
  have hκ_at := (((hP.kappa_contDiffOn hij).differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioi.mem_nhds hd_t)).hasDerivAt
  obtain ⟨hκ₀, hκ₁⟩ := hC_bd (ellipticalDist G (w t) i j) (hd t ht)
  exact ⟨deriv (P.kappa i j) (ellipticalDist G (w t) i j) * d', hκ_at.comp t hd_deriv, hκ₀,
    by rw [abs_mul]; exact mul_le_mul hκ₁ hd'_le (abs_nonneg _) ((abs_nonneg _).trans hκ₁)⟩

/-- Uniform bound on the time derivative of `τ ↦ viscCoupling G P h z (w τ) i` along a confined
bicycle trajectory on `[0, ∞)` when `h` is `C¹` and `z (w ·) k` has bounded value and
derivative. -/
theorem exists_hasDerivAt_viscCoupling_bound {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} (htraj : IsBicycleTrajectoryOn G w u F (Ici 0))
    {ρ_min : Fin n → Fin n → ℝ} (hρ : ∀ i j, i ≠ j → G.L i j < ρ_min i j)
    (hd : ∀ t ≥ 0, ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G (w t) i j)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {z : TrafficState n → Fin n → ℝ} {M_z M_dz : ℝ}
    (hz_bd : ∀ t ≥ 0, ∀ k, |z (w t) k| ≤ M_z) {dz : ℝ → Fin n → ℝ}
    (hdz : ∀ t ≥ 0, ∀ k, HasDerivAt (fun τ ↦ z (w τ) k) (dz t k) t)
    (hdz_bd : ∀ t ≥ 0, ∀ k, |dz t k| ≤ M_dz) (i : Fin n) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ viscCoupling G P h z (w τ) i)
        (deriv (fun τ ↦ viscCoupling G P h z (w τ) i) t) t ∧
      |deriv (fun τ ↦ viscCoupling G P h z (w τ) i) t| ≤ M := by
  obtain ⟨H₀, H₁, hH₀, hH₁, hH_bd⟩ := exists_c1_bounds hh M_z
  let Mdz' := max M_dz 0
  have heq : (fun τ ↦ viscCoupling G P h z (w τ) i) = fun τ ↦ ∑ j ∈ Finset.univ.erase i,
      P.kappa i j (ellipticalDist G (w τ) i j) * (h (z (w τ) j) - h (z (w τ) i)) := by
    ext τ; simp [viscCoupling_def]
  rw [heq]; refine exists_hasDerivAt_erase_sum_bound i _ fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  let r := min (ρ_min i j) P.lam
  let δ := Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2)
  obtain ⟨C₀, C₁, hC₀, hC₁, hC_bd⟩ := exists_kappa_bounds hP hij
    ⟨lt_min (hρ i j hij) (hP.L_lt_lam hij), min_le_right _ _⟩
  refine ⟨C₁ * δ * (2 * H₀) + C₀ * (2 * (H₁ * Mdz')), fun t ht ↦ ?_⟩
  obtain ⟨dk', hκ_d, hκ₀, hdk'_bd⟩ := hasDerivAt_kappa_dist_bound hG hP htraj hij hC_bd
    (fun s hs ↦ (min_le_left _ _).trans (hd s hs i j hij)) ht
  have hh_d : ∀ k, HasDerivAt (fun τ ↦ h (z (w τ) k)) (deriv h (z (w t) k) * dz t k) t :=
    fun k ↦ (hh.differentiable one_ne_zero _).hasDerivAt.comp t (hdz t ht k)
  have hterm : HasDerivAt
      (fun τ ↦ P.kappa i j (ellipticalDist G (w τ) i j) * (h (z (w τ) j) - h (z (w τ) i)))
      (dk' * (h (z (w t) j) - h (z (w t) i)) + P.kappa i j (ellipticalDist G (w t) i j) *
        (deriv h (z (w t) j) * dz t j - deriv h (z (w t) i) * dz t i)) t :=
    hκ_d.mul ((hh_d j).sub (hh_d i))
  obtain ⟨hhj₀, hhj₁⟩ := hH_bd (z (w t) j) ((hz_bd t ht j).trans (le_abs_self M_z))
  obtain ⟨hhi₀, hhi₁⟩ := hH_bd (z (w t) i) ((hz_bd t ht i).trans (le_abs_self M_z))
  have hδ_nn : 0 ≤ δ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG.vMax_pos.le) (Real.sqrt_nonneg _)
  have hbd1 : |dk' * (h (z (w t) j) - h (z (w t) i))| ≤ C₁ * δ * (2 * H₀) := by
    rw [abs_mul]
    exact mul_le_mul hdk'_bd (abs_sub_two_mul hhj₀ hhi₀) (abs_nonneg _) (mul_nonneg hC₁ hδ_nn)
  have hbd2 : |P.kappa i j (ellipticalDist G (w t) i j) *
      (deriv h (z (w t) j) * dz t j - deriv h (z (w t) i) * dz t i)| ≤ C₀ * (2 * (H₁ * Mdz')) := by
    have h1 : |deriv h (z (w t) j) * dz t j| ≤ H₁ * Mdz' := by
      rw [abs_mul]; exact mul_le_mul hhj₁ ((hdz_bd t ht j).trans (le_max_left M_dz 0))
        (abs_nonneg _) hH₁
    have h2 : |deriv h (z (w t) i) * dz t i| ≤ H₁ * Mdz' := by
      rw [abs_mul]; exact mul_le_mul hhi₁ ((hdz_bd t ht i).trans (le_max_left M_dz 0))
        (abs_nonneg _) hH₁
    rw [abs_mul]; exact mul_le_mul hκ₀ (abs_sub_two_mul h1 h2) (abs_nonneg _) hC₀
  rw [hterm.deriv]
  exact ⟨hterm.deriv ▸ hterm, (abs_add_le _ _).trans (add_le_add hbd1 hbd2)⟩

/-- Uniform bound on the time derivative of `τ ↦ viscDissipation G P h z (w τ)` along a confined
bicycle trajectory on `[0, ∞)` when `h` is `C¹` and `z (w ·) k` has bounded value and
derivative. -/
theorem exists_hasDerivAt_viscDissipation_bound {n : ℕ} {G : RoadGeometry n}
    {P : CruisePotentials n} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u F : ℝ → Fin n → ℝ}
    (htraj : IsBicycleTrajectoryOn G w u F (Ici 0))
    {ρ_min : Fin n → Fin n → ℝ} (hρ : ∀ i j, i ≠ j → G.L i j < ρ_min i j)
    (hd : ∀ t ≥ 0, ∀ i j, i ≠ j → ρ_min i j ≤ ellipticalDist G (w t) i j)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {z : TrafficState n → Fin n → ℝ} {M_z M_dz : ℝ}
    (hz_bd : ∀ t ≥ 0, ∀ k, |z (w t) k| ≤ M_z) {dz : ℝ → Fin n → ℝ}
    (hdz : ∀ t ≥ 0, ∀ k, HasDerivAt (fun τ ↦ z (w τ) k) (dz t k) t)
    (hdz_bd : ∀ t ≥ 0, ∀ k, |dz t k| ≤ M_dz) :
    ∃ M : ℝ, ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ viscDissipation G P h z (w τ))
        (deriv (fun τ ↦ viscDissipation G P h z (w τ)) t) t ∧
      |deriv (fun τ ↦ viscDissipation G P h z (w τ)) t| ≤ M := by
  classical
  obtain ⟨H₀, H₁, hH₀, hH₁, hH_bd⟩ := exists_c1_bounds hh M_z
  let Mz' := max M_z 0; let Mdz' := max M_dz 0
  let row : Fin n → ℝ → ℝ := fun i τ ↦ ∑ j ∈ Finset.univ.erase i,
    P.kappa i j (ellipticalDist G (w τ) i j) * (z (w τ) j - z (w τ) i) *
      (h (z (w τ) j) - h (z (w τ) i))
  have hB : ∀ i : Fin n, ∃ Mi : ℝ, ∀ t ≥ 0,
      HasDerivAt (row i) (deriv (row i) t) t ∧ |deriv (row i) t| ≤ Mi := fun i ↦ by
    refine exists_hasDerivAt_erase_sum_bound i _ fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    let δ := Real.sqrt 2 * G.vMax * Real.sqrt (1 + (2 * G.p i j - 1) * Real.sin G.phi ^ 2)
    obtain ⟨C₀, C₁, hC₀, hC₁, hC_bd⟩ := exists_kappa_bounds hP hij
      ⟨lt_min (hρ i j hij) (hP.L_lt_lam hij), min_le_right _ _⟩
    refine ⟨C₁ * δ * (2 * Mz' * (2 * H₀)) +
        C₀ * (2 * Mdz' * (2 * H₀) + 2 * Mz' * (2 * (H₁ * Mdz'))), fun t ht ↦ ?_⟩
    obtain ⟨dk', hκ_d, hκ₀, hdk'_bd⟩ := hasDerivAt_kappa_dist_bound hG hP htraj hij hC_bd
      (fun s hs ↦ (min_le_left _ _).trans (hd s hs i j hij)) ht
    have hh_k : ∀ k, HasDerivAt (fun τ ↦ h (z (w τ) k)) (deriv h (z (w t) k) * dz t k) t :=
      fun k ↦ (hh.differentiable one_ne_zero _).hasDerivAt.comp t (hdz t ht k)
    have hterm : HasDerivAt (fun τ ↦ P.kappa i j (ellipticalDist G (w τ) i j) *
          (z (w τ) j - z (w τ) i) * (h (z (w τ) j) - h (z (w τ) i)))
        ((dk' * (z (w t) j - z (w t) i) +
            P.kappa i j (ellipticalDist G (w t) i j) * (dz t j - dz t i)) *
          (h (z (w t) j) - h (z (w t) i)) +
          P.kappa i j (ellipticalDist G (w t) i j) * (z (w t) j - z (w t) i) *
            (deriv h (z (w t) j) * dz t j - deriv h (z (w t) i) * dz t i)) t :=
      (hκ_d.mul ((hdz t ht j).sub (hdz t ht i))).mul ((hh_k j).sub (hh_k i))
    obtain ⟨hhj₀, hhj₁⟩ := hH_bd (z (w t) j) ((hz_bd t ht j).trans (le_abs_self M_z))
    obtain ⟨hhi₀, hhi₁⟩ := hH_bd (z (w t) i) ((hz_bd t ht i).trans (le_abs_self M_z))
    have hδ_nn : 0 ≤ δ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hG.vMax_pos.le) (Real.sqrt_nonneg _)
    have hz_bd' := abs_sub_two_mul ((hz_bd t ht j).trans (le_max_left M_z 0))
      ((hz_bd t ht i).trans (le_max_left M_z 0))
    have hdz_bd' := abs_sub_two_mul ((hdz_bd t ht j).trans (le_max_left M_dz 0))
      ((hdz_bd t ht i).trans (le_max_left M_dz 0))
    have hh_bd' := abs_sub_two_mul hhj₀ hhi₀
    have h1 : |deriv h (z (w t) j) * dz t j| ≤ H₁ * Mdz' := by
      rw [abs_mul]; exact mul_le_mul hhj₁ ((hdz_bd t ht j).trans (le_max_left M_dz 0))
        (abs_nonneg _) hH₁
    have h2 : |deriv h (z (w t) i) * dz t i| ≤ H₁ * Mdz' := by
      rw [abs_mul]; exact mul_le_mul hhi₁ ((hdz_bd t ht i).trans (le_max_left M_dz 0))
        (abs_nonneg _) hH₁
    have hdh_bd' := abs_sub_two_mul h1 h2
    have hbd1 : |dk' * (z (w t) j - z (w t) i) * (h (z (w t) j) - h (z (w t) i))| ≤
        C₁ * δ * (2 * Mz' * (2 * H₀)) := by
      rw [abs_mul, abs_mul, ← mul_assoc (C₁ * δ)]
      exact mul_le_mul (mul_le_mul hdk'_bd hz_bd' (abs_nonneg _) (mul_nonneg hC₁ hδ_nn))
        hh_bd' (abs_nonneg _) (mul_nonneg (mul_nonneg hC₁ hδ_nn)
          (mul_nonneg two_pos.le (le_max_right M_z 0)))
    have hbd2 : |P.kappa i j (ellipticalDist G (w t) i j) * (dz t j - dz t i) *
        (h (z (w t) j) - h (z (w t) i))| ≤ C₀ * (2 * Mdz' * (2 * H₀)) := by
      rw [abs_mul, abs_mul, ← mul_assoc C₀]
      exact mul_le_mul (mul_le_mul hκ₀ hdz_bd' (abs_nonneg _) hC₀)
        hh_bd' (abs_nonneg _) (mul_nonneg hC₀ (mul_nonneg two_pos.le (le_max_right M_dz 0)))
    have hbd3 : |P.kappa i j (ellipticalDist G (w t) i j) * (z (w t) j - z (w t) i) *
        (deriv h (z (w t) j) * dz t j - deriv h (z (w t) i) * dz t i)| ≤
        C₀ * (2 * Mz' * (2 * (H₁ * Mdz'))) := by
      rw [abs_mul, abs_mul, ← mul_assoc C₀]
      exact mul_le_mul (mul_le_mul hκ₀ hz_bd' (abs_nonneg _) hC₀)
        hdh_bd' (abs_nonneg _) (mul_nonneg hC₀ (mul_nonneg two_pos.le (le_max_right M_z 0)))
    rw [hterm.deriv]; refine ⟨hterm.deriv ▸ hterm, ?_⟩
    rw [add_mul, add_assoc]
    exact (abs_add_le _ _).trans ((add_le_add hbd1
      ((abs_add_le _ _).trans (add_le_add hbd2 hbd3))).trans_eq (by ring))
  choose Mi hMi using hB
  refine ⟨(1 / 2 : ℝ) * ∑ i, Mi i, fun t ht ↦ ?_⟩
  have hsum : HasDerivAt (fun τ ↦ viscDissipation G P h z (w τ))
      ((1 / 2 : ℝ) * ∑ i, deriv (row i) t) t := by
    simp_rw [viscDissipation_def]
    exact (HasDerivAt.fun_sum fun i _ ↦ (hMi i t ht).1).const_mul (1 / 2 : ℝ)
  rw [hsum.deriv]; refine ⟨hsum.deriv ▸ hsum, ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (hMi i t ht).2)) (by norm_num)

end TrajectoryTimeDerivBounds

end Papers.arxiv_2203_02788

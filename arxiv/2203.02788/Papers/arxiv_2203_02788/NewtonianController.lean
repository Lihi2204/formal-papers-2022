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

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2203_02788.NewtonianFeedback

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop NCC Convergence and Theorem 2 (`arXiv:2203.02788`)

Formalizes trajectory-equivalence bridges and cutoff-$\lambda$ decentralized locality for the
Newtonian Cruise Controller (NCC), integrability and uniform derivative boundedness of the NCC
dissipation rate, asymptotic convergence of vehicle speeds, headings, lateral velocities,
steering rates, and accelerations, headline Theorem 2 (`theorem_2_ncc_closed_loop`), and the
acceleration-constraint sublevel criterion (`ncc_accel_le_of_sublevel`) under standard Lean
axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `hasDerivWithinAt_nccVectorField_iff`, `hasDerivAt_nccVectorField_iff`,
  `ncc_decentralized_adjacent`, `exists_hasDerivAt_nccDissipation_bound`,
  `integrableOn_nccDissipation`, `tendsto_nccDissipation_zero`, `tendsto_ncc_velocities`,
  `exists_hasDerivAt_ncc_controls_bound`, `tendsto_ncc_controls_zero`,
  `theorem_2_ncc_closed_loop`, `ncc_accel_le_of_sublevel`.

## Source correspondence & errata

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022): line 209,
Theorem 2 (`\eqref{GrindEQ__3_32_}`–`\eqref{GrindEQ__3_33_}`), Remark 2 (line 289), and
`\eqref{GrindEQ__5_57_}`–`\eqref{GrindEQ__5_63_}`. Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter MeasureTheory Set Topology
open scoped BigOperators

variable {n : ℕ}

/-! ### 1. Bounded-Derivative Combinators, Vector-Field Bridges, and Locality -/

private abbrev dBdd (φ : ℝ → ℝ) : Prop :=
  ∃ M, ∀ t ≥ 0, HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M
private abbrev vdBdd (φ : ℝ → ℝ) : Prop :=
  ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M

private lemma dBound_of_hasDerivAt {φ d : ℝ → ℝ} {M : ℝ}
    (h : ∀ t ≥ 0, HasDerivAt φ (d t) t ∧ |d t| ≤ M) : dBdd φ := by
  refine ⟨M, fun t ht ↦ ?_⟩; rw [(h t ht).1.deriv]; exact h t ht
private lemma vdBound_of_hasDerivAt {φ d : ℝ → ℝ} {B M : ℝ}
    (h : ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (d t) t ∧ |d t| ≤ M) : vdBdd φ := by
  refine ⟨B, M, fun t ht ↦ ⟨(h t ht).1, ?_⟩⟩; rw [(h t ht).2.1.deriv]; exact (h t ht).2
private lemma vdBound_const (c : ℝ) : vdBdd (fun _ : ℝ ↦ c) :=
  vdBound_of_hasDerivAt (d := fun _ ↦ 0) (B := |c|) (M := 0) fun t _ ↦
    ⟨le_rfl, hasDerivAt_const t c, by simp⟩

private lemma dBound_add {φ ψ : ℝ → ℝ} (hφ : dBdd φ) (hψ : dBdd ψ) :
    dBdd (fun τ ↦ φ τ + ψ τ) := by
  obtain ⟨M₁, h₁⟩ := hφ; obtain ⟨M₂, h₂⟩ := hψ
  exact dBound_of_hasDerivAt (M := M₁ + M₂) fun t ht ↦
    ⟨(h₁ t ht).1.add (h₂ t ht).1, (abs_add_le _ _).trans (add_le_add (h₁ t ht).2 (h₂ t ht).2)⟩

private lemma dBound_finset_sum {ι : Type*} (S : Finset ι) {φ : ι → ℝ → ℝ}
    (hφ : ∀ k ∈ S, dBdd (φ k)) : dBdd (fun τ ↦ ∑ k ∈ S, φ k τ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using dBound_of_hasDerivAt (φ := fun _ ↦ 0) (d := fun _ ↦ 0) (M := 0)
      fun t _ ↦ ⟨hasDerivAt_const t 0, by simp⟩
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using dBound_add (hφ a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk))

private lemma vdBound_neg {φ : ℝ → ℝ} (hφ : vdBdd φ) : vdBdd (fun τ ↦ -φ τ) := by
  obtain ⟨B, M, h⟩ := hφ
  exact vdBound_of_hasDerivAt (B := B) (M := M) fun t ht ↦
    ⟨by simpa using (h t ht).1, (h t ht).2.1.neg, by simpa using (h t ht).2.2⟩
private lemma vdBound_add {φ ψ : ℝ → ℝ} (hφ : vdBdd φ) (hψ : vdBdd ψ) :
    vdBdd (fun τ ↦ φ τ + ψ τ) := by
  obtain ⟨B₁, M₁, h₁⟩ := hφ; obtain ⟨B₂, M₂, h₂⟩ := hψ
  exact vdBound_of_hasDerivAt (B := B₁ + B₂) (M := M₁ + M₂) fun t ht ↦
    ⟨(abs_add_le _ _).trans (add_le_add (h₁ t ht).1 (h₂ t ht).1),
      (h₁ t ht).2.1.add (h₂ t ht).2.1,
      (abs_add_le _ _).trans (add_le_add (h₁ t ht).2.2 (h₂ t ht).2.2)⟩
private lemma vdBound_sub {φ ψ : ℝ → ℝ} (hφ : vdBdd φ) (hψ : vdBdd ψ) :
    vdBdd (fun τ ↦ φ τ - ψ τ) := by
  simpa only [sub_eq_add_neg] using vdBound_add hφ (vdBound_neg hψ)

private lemma vdBound_mul {φ ψ : ℝ → ℝ} (hφ : vdBdd φ) (hψ : vdBdd ψ) :
    vdBdd (fun τ ↦ φ τ * ψ τ) := by
  obtain ⟨B₁, M₁, h₁⟩ := hφ; obtain ⟨B₂, M₂, h₂⟩ := hψ
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (h₁ 0 le_rfl).1
  refine vdBound_of_hasDerivAt (d := fun t ↦ deriv φ t * ψ t + φ t * deriv ψ t)
      (B := B₁ * B₂) (M := M₁ * B₂ + B₁ * M₂) fun t ht ↦ ?_
  refine ⟨by rw [abs_mul]; exact mul_le_mul (h₁ t ht).1 (h₂ t ht).1 (abs_nonneg _) hB₁,
    (h₁ t ht).2.1.mul (h₂ t ht).2.1, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (h₁ t ht).2.2 (h₂ t ht).1 (abs_nonneg _)
      ((abs_nonneg _).trans (h₁ 0 le_rfl).2.2))
    (mul_le_mul (h₁ t ht).1 (h₂ t ht).2.2 (abs_nonneg _) hB₁)

private lemma vdBound_div_pos {φ ψ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ t ≥ 0, δ ≤ |ψ t|)
    (hφ : vdBdd φ) (hψ : vdBdd ψ) : vdBdd (fun τ ↦ φ τ / ψ τ) := by
  obtain ⟨B₁, M₁, h₁⟩ := hφ; obtain ⟨B₂, M₂, h₂⟩ := hψ
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (h₁ 0 le_rfl).1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (h₁ 0 le_rfl).2.2
  refine vdBound_of_hasDerivAt
      (d := fun t ↦ (deriv φ t * ψ t - φ t * deriv ψ t) / ψ t ^ 2)
      (B := B₁ / δ) (M := (M₁ * B₂ + B₁ * M₂) / δ ^ 2) fun t ht ↦ ?_
  have hψ_ge := hlow t ht
  have hψ_ne : ψ t ≠ 0 := fun h0 ↦ by simp [h0, hδ.not_ge] at hψ_ge
  have hnum_le : |deriv φ t * ψ t - φ t * deriv ψ t| ≤ M₁ * B₂ + B₁ * M₂ := by
    have hsub := abs_sub_le (deriv φ t * ψ t) 0 (φ t * deriv ψ t)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul] at hsub
    exact hsub.trans (add_le_add (mul_le_mul (h₁ t ht).2.2 (h₂ t ht).1 (abs_nonneg _) hM₁)
      (mul_le_mul (h₁ t ht).1 (h₂ t ht).2.2 (abs_nonneg _) hB₁))
  refine ⟨by
    rw [abs_div]
    exact (div_le_div_of_nonneg_right (h₁ t ht).1 (hδ.le.trans hψ_ge)).trans
      (div_le_div_of_nonneg_left hB₁ hδ hψ_ge),
    (h₁ t ht).2.1.div (h₂ t ht).2.1 hψ_ne, ?_⟩
  rw [abs_div, abs_pow]
  exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum_le) (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le hψ_ge 2))

private lemma vdBound_comp_c1 {h φ : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hφ : vdBdd φ) :
    vdBdd (fun τ ↦ h (φ τ)) := by
  obtain ⟨B, M, h₁⟩ := hφ
  set Bh := sSup ((fun x ↦ |h x|) '' Icc (-B) B)
  set Mh := sSup ((fun x ↦ |deriv h x|) '' Icc (-B) B)
  have hBh_bdd := (isCompact_Icc (a := -B) (b := B)).image hh.continuous.abs |>.bddAbove
  have hMh_bdd := (isCompact_Icc (a := -B) (b := B)).image
    (hh.continuous_deriv le_rfl).abs |>.bddAbove
  have hMh_nn : 0 ≤ Mh := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _
  refine vdBound_of_hasDerivAt (d := fun t ↦ deriv h (φ t) * deriv φ t)
      (B := Bh) (M := Mh * M) fun t ht ↦ ?_
  have hmem : φ t ∈ Icc (-B) B := abs_le.mp (h₁ t ht).1
  refine ⟨le_csSup hBh_bdd ⟨φ t, hmem, rfl⟩,
    ((hh.differentiable one_ne_zero (φ t)).hasDerivAt).comp t (h₁ t ht).2.1, ?_⟩
  rw [abs_mul]
  exact mul_le_mul (le_csSup hMh_bdd ⟨φ t, hmem, rfl⟩) (h₁ t ht).2.2 (abs_nonneg _) hMh_nn

/-- Equivalence of `HasDerivWithinAt` of `nccVectorField` and `IsBicycleTrajectoryWithinOn`. -/
theorem hasDerivWithinAt_nccVectorField_iff (G : RoadGeometry n) (P : CruisePotentials n)
    (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : ℝ → TrafficState n) (s : Set ℝ) :
    (∀ t ∈ s, w t ∈ roadDomain G ∧
      HasDerivWithinAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w t)) s t) ↔
      IsBicycleTrajectoryWithinOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
        (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) s := by
  simp only [isBicycleTrajectoryWithinOn_iff, hasDerivWithinAt_trafficState_iff,
    posX_nccVectorField, posY_nccVectorField, heading_nccVectorField, speed_nccVectorField,
    forall_and]

/-- Equivalence between `HasDerivAt` of `nccVectorField` and `IsBicycleTrajectoryOn`. -/
theorem hasDerivAt_nccVectorField_iff (G : RoadGeometry n) (P : CruisePotentials n)
    (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ) (w : ℝ → TrafficState n) (s : Set ℝ) :
    (∀ t ∈ s, w t ∈ roadDomain G ∧
      HasDerivAt w (nccVectorField G P A b μ₁ μ₂ r g₁ g₂ (w t)) t) ↔
      IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
        (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) s := by
  simp only [isBicycleTrajectoryOn_iff, hasDerivAt_trafficState_iff, posX_nccVectorField,
    posY_nccVectorField, heading_nccVectorField, speed_nccVectorField, forall_and]

/-- Decentralized locality of the NCC feedback laws within cutoff distance `P.lam`: `nccAccel`
and `nccSteer` for vehicle `i` depend only on its own lateral position, heading, and speed and
on the relative displacements and velocity components of neighbors within distance `< P.lam`. -/
theorem ncc_decentralized_adjacent {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) (A b μ₁ μ₂ : ℝ) (r g₁ g₂ : ℝ → ℝ)
    {w₁ w₂ : TrafficState n} {i : Fin n}
    (hself : posY w₁ i = posY w₂ i ∧ heading w₁ i = heading w₂ i ∧ speed w₁ i = speed w₂ i)
    (hadj : ∀ j ≠ i, (ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam) →
      posX w₁ i - posX w₁ j = posX w₂ i - posX w₂ j ∧
        posY w₁ i - posY w₁ j = posY w₂ i - posY w₂ j ∧
        speed w₁ j * Real.cos (heading w₁ j) = speed w₂ j * Real.cos (heading w₂ j) ∧
        speed w₁ j * Real.sin (heading w₁ j) = speed w₂ j * Real.sin (heading w₂ j)) :
    nccAccel G P μ₂ r g₁ w₁ i = nccAccel G P μ₂ r g₁ w₂ i ∧
      nccSteer G P A b μ₁ μ₂ r g₁ g₂ w₁ i = nccSteer G P A b μ₁ μ₂ r g₁ g₂ w₂ i := by
  obtain ⟨hyi, hθi, hvi⟩ := hself
  have hed : ∀ j ≠ i, (ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam) →
      ellipticalDist G w₁ i j = ellipticalDist G w₂ i j := fun j hj hlt ↦ by
    simp only [ellipticalDist_def, ellipticalDistSq_def, (hadj j hj hlt).1, (hadj j hj hlt).2.1]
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
      fun j hj hlt ↦ by rw [(hadj j hj hlt).1, hed j hj hlt]
  have hlatf : latForce G P w₁ i = latForce G P w₂ i := by
    rw [latForce_def, latForce_def]; exact hsum (fun j d ↦ G.p i j * deriv (P.V i j) d)
      (fun w j ↦ (posY w i - posY w j) / ellipticalDist G w i j)
      (fun _ hj _ hd ↦ by rw [hP.deriv_V_eq_zero_of_lam_le hj.symm hd, mul_zero])
      fun j hj hlt ↦ by rw [(hadj j hj hlt).2.1, hed j hj hlt]
  have hvisc (g trig : ℝ → ℝ)
      (htrig : ∀ j ≠ i, (ellipticalDist G w₁ i j < P.lam ∨ ellipticalDist G w₂ i j < P.lam) →
        speed w₁ j * trig (heading w₁ j) = speed w₂ j * trig (heading w₂ j)) :
      viscCoupling G P g (fun s k ↦ speed s k * trig (heading s k)) w₁ i =
        viscCoupling G P g (fun s k ↦ speed s k * trig (heading s k)) w₂ i := by
    rw [viscCoupling_def, viscCoupling_def]; exact hsum (P.kappa i)
      (fun w j ↦ g (speed w j * trig (heading w j)) - g (speed w i * trig (heading w i)))
      (fun _ hj _ hd ↦ hP.kappa_eq_zero_of_lam_le hj.symm hd)
      fun j hj hlt ↦ by rw [htrig j hj hlt, hvi, hθi]
  have hΛ : nccLambda G P g₁ w₁ i = nccLambda G P g₁ w₂ i := by
    simp only [nccLambda_def, hlf, hvisc g₁ Real.cos fun j hj hlt ↦ (hadj j hj hlt).2.2.1]
  have hacc : nccAccel G P μ₂ r g₁ w₁ i = nccAccel G P μ₂ r g₁ w₂ i := by
    simp only [nccAccel_def, nccGainK_def, hvi, hθi, hΛ]
  exact ⟨hacc, by
    simp only [nccSteer_def, nccLatTerm_def, steerBaseDenom_def, hvi, hθi, hyi,
      hvisc g₂ Real.sin fun j hj hlt ↦ (hadj j hj hlt).2.2.2, hlatf, hacc]⟩

/-! ### 2. Dissipation Derivative Bound, Integrability, and State Velocity Convergence -/

section ClosedLoopConvergence
variable {G : RoadGeometry n} {P : CruisePotentials n} {A b μ₁ μ₂ : ℝ} {r g₁ g₂ : ℝ → ℝ}

private lemma ncc_control_bounds (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryWithinOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    let s₀ := newtonianCLF G P A b (w 0)
    w t ∈ roadDomain G ∧ newtonianCLF G P A b (w t) ≤ s₀ ∧
      (∀ i, |nccAccel G P μ₂ r g₁ (w t) i| ≤ nccBoundQ3 G P A μ₂ r g₁ s₀ ∧
        |nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) i| ≤ nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s₀) := by
  have hvf := (hasDerivWithinAt_nccVectorField_iff G P A b μ₁ μ₂ r g₁ g₂ w (Ici 0)).mpr htraj
  have hw := (hvf t ht).1
  have hclf := newtonianCLF_le_init hG hP hA hb hμ₁ hμ₂ hr_ge hg₁ hg₁_pos hg₂ hg₂_pos
    (fun s hs ↦ hvf s hs.1) ht
  exact ⟨hw, hclf, fun i ↦ ⟨abs_nccAccel_le_nccBoundQ3 hG hP hA hb hμ₂ hr hr_ge hg₁ hg₁_pos
      hw hclf i,
    abs_nccSteer_le_nccBoundQ4 hG hP hA hb hμ₁ hμ₂ hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos hw hclf i⟩⟩

private lemma ncc_traj_sublevel_bounds (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    let s₀ := newtonianCLF G P A b (w 0)
    w t ∈ roadDomain G ∧
      (∀ i, |heading (w t) i| ≤ angleSizeBound G A s₀) ∧
      (∀ i, |posY (w t) i| ≤ latSizeBound G P i s₀) ∧
      (∀ i j, i ≠ j → distSizeBound G P i j s₀ ≤ ellipticalDist G (w t) i j) ∧
      (∀ i, |nccAccel G P μ₂ r g₁ (w t) i| ≤ nccBoundQ3 G P A μ₂ r g₁ s₀ ∧
        |nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) i| ≤ nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s₀) := by
  obtain ⟨hw, hclf, hctrl⟩ := ncc_control_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge hg₁ hg₁_pos
    hg₂ hg₂_pos htraj.isBicycleTrajectoryWithinOn ht
  obtain ⟨hθ, hy, hd⟩ := newtonianCLF_size_bounds_of_le hG hP hA hb hw hclf
  exact ⟨hw, hθ, hy, hd, hctrl⟩

/-- Uniform derivative bound on `[0, ∞)` for the closed-loop NCC dissipation rate `Γ(w(t))`. -/
theorem exists_hasDerivAt_nccDissipation_bound (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) :
    ∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w τ))
        (deriv (fun τ ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w τ)) t) t ∧
      |deriv (fun τ ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w τ)) t| ≤ M := by
  set s₀ := newtonianCLF G P A b (w 0)
  have hbd := fun t (ht : 0 ≤ t) ↦ ncc_traj_sublevel_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge
    hg₁ hg₁_pos hg₂ hg₂_pos htraj ht
  have hu_bd : ∀ t ≥ 0, ∀ k, |nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) k| ≤
      nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s₀ := fun t ht k ↦ ((hbd t ht).2.2.2.2 k).2
  have hF_bd : ∀ t ≥ 0, ∀ k, |nccAccel G P μ₂ r g₁ (w t) k| ≤ nccBoundQ3 G P A μ₂ r g₁ s₀ :=
    fun t ht k ↦ ((hbd t ht).2.2.2.2 k).1
  have hlong := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_longVel_bound htraj hu_bd hF_bd t ht k
  have hlat := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_latVel_bound htraj hu_bd hF_bd t ht k
  have hvc_vd : ∀ k, vdBdd (fun τ ↦ speed (w τ) k * Real.cos (heading (w τ) k)) :=
    fun k ↦ vdBound_of_hasDerivAt fun t ht ↦ hlong t ht k
  have hvs_vd : ∀ k, vdBdd (fun τ ↦ speed (w τ) k * Real.sin (heading (w τ) k)) :=
    fun k ↦ vdBound_of_hasDerivAt fun t ht ↦ hlat t ht k
  have hs1 := dBound_finset_sum Finset.univ fun i _ ↦ by
    obtain ⟨_, M, hM⟩ := vdBound_comp_c1 (h := fun x ↦ μ₂ * x ^ 2)
      ((contDiff_const.mul (contDiff_id.pow 2)).of_le le_top)
      (vdBound_sub (hvc_vd i) (vdBound_const G.vStar))
    exact ⟨M, fun t ht ↦ (hM t ht).2⟩
  have hs2 := dBound_finset_sum Finset.univ fun i _ ↦ by
    obtain ⟨_, M, hM⟩ := vdBound_comp_c1 (h := fun x ↦ μ₁ * x ^ 2)
      ((contDiff_const.mul (contDiff_id.pow 2)).of_le le_top) (hvs_vd i)
    exact ⟨M, fun t ht ↦ (hM t ht).2⟩
  have hρ : ∀ i j, i ≠ j → G.L i j < distSizeBound G P i j s₀ :=
    fun i j hij ↦ (distSizeBound_mem_Ioc hP hij s₀).1
  have hd_ge : ∀ t ≥ 0, ∀ i j, i ≠ j → distSizeBound G P i j s₀ ≤ ellipticalDist G (w t) i j :=
    fun t ht i j hij ↦ (hbd t ht).2.2.2.1 i j hij
  have hv2 := exists_hasDerivAt_viscDissipation_bound
    (z := fun s k ↦ speed s k * Real.sin (heading s k)) hG hP htraj hρ hd_ge hg₂
    (fun t ht k ↦ (hlat t ht k).1) (fun t ht k ↦ (hlat t ht k).2.1)
    (fun t ht k ↦ (hlat t ht k).2.2)
  have hv1 := exists_hasDerivAt_viscDissipation_bound
    (z := fun s k ↦ speed s k * Real.cos (heading s k)) hG hP htraj hρ hd_ge hg₁
    (fun t ht k ↦ (hlong t ht k).1) (fun t ht k ↦ (hlong t ht k).2.1)
    (fun t ht k ↦ (hlong t ht k).2.2)
  simpa only [nccDissipation_def] using dBound_add (dBound_add (dBound_add hs1 hs2) hv2) hv1

/-- Lebesgue integrability of `nccDissipation` on `[0, ∞)` along any NCC trajectory. -/
theorem integrableOn_nccDissipation (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) :
    IntegrableOn (fun t ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w t)) (Ici 0) volume := by
  set Γ := fun t ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w t)
  set V := fun t ↦ newtonianCLF G P A b (w t)
  obtain ⟨_, hΓ⟩ := exists_hasDerivAt_nccDissipation_bound hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj
  have hcont : ContinuousOn Γ (Ici 0) := fun t ht ↦ (hΓ t ht).1.continuousAt.continuousWithinAt
  let Γ_ext : ℝ → ℝ := fun s ↦ Γ (max s 0)
  have hcont_ext : Continuous Γ_ext :=
    hcont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hvf := (hasDerivAt_nccVectorField_iff G P A b μ₁ μ₂ r g₁ g₂ w (Ici 0)).mpr htraj
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0) 0 (b := id) (l := atTop)
    (fun _ ↦ (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact fun _ hx ↦ hx.1
  have hnorm_eq : ∫ x in (0 : ℝ)..t, ‖Γ x‖ = ∫ x in (0 : ℝ)..t, Γ_ext x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hsub hx
    rw [Real.norm_eq_abs, abs_of_nonneg (nccDissipation_nonneg hP hμ₁ hμ₂
      hg₁ hg₁_pos hg₂ hg₂_pos (htraj.at_mem hx0).1)]
    simp [Γ, Γ_ext, max_eq_left hx0]
  let Φ : ℝ → ℝ := fun τ ↦ (∫ u in (0 : ℝ)..τ, Γ_ext u) + V τ
  have hdΦ : ∀ x ∈ Ici (0 : ℝ), ∃ d : ℝ, HasDerivAt Φ d x ∧ d ≤ 0 := fun x hx ↦ by
    have hdI : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, Γ_ext u) (Γ x) x := by
      simpa [Γ_ext, max_eq_left hx] using intervalIntegral.integral_hasDerivAt_right
        (hcont_ext.intervalIntegrable 0 x)
        (hcont_ext.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_ext.continuousAt
    obtain ⟨H', hdV, hH'_le, -⟩ := hasDerivAt_newtonianCLF_ncc hG hP hA hb hμ₁ hμ₂ hr_ge
      hg₁ hg₁_pos hg₂ hg₂_pos (hvf x hx).1 (hvf x hx).2
    exact ⟨Γ x + H', hdI.add hdV, by linarith⟩
  have hΦ_le : Φ t ≤ Φ 0 := antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv Φ) (convex_Icc 0 t)
    (fun x hx ↦ by obtain ⟨_, hd, -⟩ := hdΦ x hx.1; exact hd.continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      obtain ⟨_, hd, -⟩ := hdΦ x (interior_subset hx).1; rw [hd.deriv]; exact hd.hasDerivWithinAt)
    (fun x hx ↦ by obtain ⟨_, hd, hd_le⟩ := hdΦ x (interior_subset hx).1; rwa [hd.deriv])
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hVt_nn : 0 ≤ V t := newtonianCLF_nonneg hG hP hA hb (htraj.at_mem ht).1
  have hΦ0 : Φ 0 = V 0 := by simp [Φ]
  simp only [id_eq]; linarith [hnorm_eq, hΦ_le, hΦ0]

/-- Asymptotic vanishing `Γ(w(t)) → 0` as `t → ∞` along any closed-loop NCC trajectory. -/
theorem tendsto_nccDissipation_zero (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) :
    Tendsto (fun t ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w t)) atTop (𝓝 0) := by
  set Γ := fun t ↦ nccDissipation G P μ₁ μ₂ g₁ g₂ (w t)
  obtain ⟨M, hΓ⟩ := exists_hasDerivAt_nccDissipation_bound hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj
  exact (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound
    (integrableOn_nccDissipation hG hP hA hb hμ₁ hμ₂ hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj)
    (ξ := fun _ ↦ 0) (ν := deriv Γ) (M := max M 0)
    (fun t ht ↦ by rw [zero_add]; exact (hΓ t ht).1) integrableOn_zero
    (aestronglyMeasurable_deriv Γ _)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact (hΓ t ht).2.trans (le_max_left M 0))).2

private lemma tendsto_zero_of_const_mul_sq {μ : ℝ} {z : ℝ → ℝ} (hμ : 0 < μ)
    (hlim : Tendsto (fun t ↦ μ * z t ^ 2) atTop (𝓝 0)) : Tendsto z atTop (𝓝 0) := by
  have hsq : Tendsto (fun t ↦ z t ^ 2) atTop (𝓝 0) := by
    simpa [mul_div_cancel_left₀ _ hμ.ne'] using hlim.div_const μ
  have habs : Tendsto (fun t ↦ |z t|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- Asymptotic convergence of vehicle speeds `v_i(t) → v*`, headings `θ_i(t) → 0`, and lateral
velocities `v_i(t) sin θ_i(t) → 0` along any closed-loop NCC trajectory. -/
theorem tendsto_ncc_velocities (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) (i : Fin n) :
    Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 G.vStar) ∧
      Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) := by
  have hΓ0 := tendsto_nccDissipation_zero hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj
  have hbox : ∀ t ≥ 0, ∀ k, -G.phi < heading (w t) k ∧ heading (w t) k < G.phi ∧
      0 < speed (w t) k ∧ speed (w t) k < G.vMax := fun t ht k ↦ by
    have hb_k := (mem_stateBox_iff G _).mp ((mem_roadDomain_iff G _).mp (htraj.at_mem ht).1).1 k
    exact ⟨hb_k.2.2.1, hb_k.2.2.2.1, hb_k.2.2.2.2.1, hb_k.2.2.2.2.2⟩
  have hv_nn : ∀ t ≥ 0, 0 ≤ viscDissipation G P g₂
      (fun s k ↦ speed s k * Real.sin (heading s k)) (w t) +
      viscDissipation G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) (w t) := fun t ht ↦
    add_nonneg (viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₂_pos).monotone _
      (htraj.at_mem ht).1)
      (viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₁_pos).monotone _ (htraj.at_mem ht).1)
  have hdamp_lim (μ : ℝ) (hμ : 0 < μ) (φ : ℝ → Fin n → ℝ)
      (hle_Γ : ∀ t ≥ 0, ∑ k, μ * (φ t k) ^ 2 ≤ nccDissipation G P μ₁ μ₂ g₁ g₂ (w t)) :
      Tendsto (fun t ↦ φ t i) atTop (𝓝 0) :=
    tendsto_zero_of_const_mul_sq hμ (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hΓ0 (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
              exact mul_nonneg hμ.le (sq_nonneg _))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (Finset.single_le_sum (f := fun k ↦ μ * (φ t k) ^ 2)
            (fun _ _ ↦ mul_nonneg hμ.le (sq_nonneg _)) (Finset.mem_univ i)).trans (hle_Γ t ht)))
  have hvc_lim : Tendsto (fun t ↦ speed (w t) i * Real.cos (heading (w t) i))
      atTop (𝓝 G.vStar) := by
    have hsub := hdamp_lim μ₂ hμ₂
      (fun t k ↦ speed (w t) k * Real.cos (heading (w t) k) - G.vStar) fun t ht ↦ by
        rw [nccDissipation_def]
        have hs2 := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
          mul_nonneg hμ₁.le (sq_nonneg (speed (w t) k * Real.sin (heading (w t) k)))
        linarith [hv_nn t ht]
    simpa using hsub.add_const G.vStar
  have hvs_lim : Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) :=
    hdamp_lim μ₁ hμ₁ (fun t k ↦ speed (w t) k * Real.sin (heading (w t) k)) fun t ht ↦ by
      rw [nccDissipation_def]
      have hs1 := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
        mul_nonneg hμ₂.le (sq_nonneg (speed (w t) k * Real.cos (heading (w t) k) - G.vStar))
      linarith [hv_nn t ht]
  have hv_lim : Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 G.vStar) := by
    have hsq := ((hvc_lim.pow 2).add (hvs_lim.pow 2)).sqrt
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hG.vStar_pos.le] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hpyth : (speed (w t) i * Real.cos (heading (w t) i)) ^ 2 +
        (speed (w t) i * Real.sin (heading (w t) i)) ^ 2 = speed (w t) i ^ 2 := by
      calc (speed (w t) i * Real.cos (heading (w t) i)) ^ 2 +
            (speed (w t) i * Real.sin (heading (w t) i)) ^ 2
          = speed (w t) i ^ 2 * (Real.cos (heading (w t) i) ^ 2 +
              Real.sin (heading (w t) i) ^ 2) := by ring
        _ = speed (w t) i ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hpyth, Real.sqrt_sq (hbox t ht i).2.2.1.le]
  have hθ_lim : Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) := by
    have hsin_div := hvs_lim.div hv_lim hG.vStar_pos.ne'
    rw [zero_div] at hsin_div
    have hsin_lim : Tendsto (fun t ↦ Real.sin (heading (w t) i)) atTop (𝓝 0) := by
      refine hsin_div.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_div_cancel_left₀ _ (hbox t ht i).2.2.1.ne'
    have harcsin := (Real.continuous_arcsin.tendsto 0).comp hsin_lim
    rw [Real.arcsin_zero] at harcsin
    refine harcsin.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hb_i := hbox t ht i
    exact Real.arcsin_sin (by linarith [hG.phi_lt_pi_div_two, hb_i.1])
      (by linarith [hG.phi_lt_pi_div_two, hb_i.2.1])
  exact ⟨hv_lim, hθ_lim, hvs_lim⟩

private lemma exists_ncc_speed_lower_bound (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) (i : Fin n) :
    ∃ v_low > 0, ∀ t ≥ 0, v_low ≤ speed (w t) i := by
  have hv_lim := (tendsto_ncc_velocities hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj i).1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hv_lim.eventually (Ici_mem_nhds (half_lt_self
    hG.vStar_pos)))
  let T := max T₀ 0; let s₀ := newtonianCLF G P A b (w 0)
  let M_i := nccTheta G P A μ₂ r g₁ i s₀
  have hM_pos : 0 < M_i := hμ₂.trans_le (mu2_le_nccTheta hG hP hA hr hr_ge i s₀)
  have hvf := (hasDerivWithinAt_nccVectorField_iff G P A b μ₁ μ₂ r g₁ g₂ w (Ici 0)).mpr
    htraj.isBicycleTrajectoryWithinOn
  have hv0_pos : 0 < speed (w 0) i :=
    ((mem_stateBox_iff G _).mp
      ((mem_roadDomain_iff G _).mp (htraj.at_mem le_rfl).1).1 i).2.2.2.2.1
  refine ⟨min (G.vStar / 2) (speed (w 0) i * Real.exp (-M_i * T)),
    lt_min (half_pos hG.vStar_pos) (mul_pos hv0_pos (Real.exp_pos _)), fun t ht ↦ ?_⟩
  rcases le_or_gt T t with hTt | htT
  · exact (min_le_left _ _).trans (hT₀ t ((le_max_left T₀ 0).trans hTt))
  · have hexp_bd := (ncc_speed_exp_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos
      (fun s hs ↦ hvf s hs.1) ht i).1
    have hexp_le := Real.exp_le_exp.mpr (show -M_i * T ≤ -M_i * t by nlinarith [htT.le])
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hexp_le hv0_pos.le).trans hexp_bd)

/-! ### 3. Control Derivative Bounds, Control Convergence, Theorem 2, and Remark 2 -/

/-- Uniform derivative bounds on `[0, ∞)` for `nccAccel` and `nccSteer` along any closed-loop
NCC trajectory. -/
theorem exists_hasDerivAt_ncc_controls_bound (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) (i : Fin n) :
    (∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ nccAccel G P μ₂ r g₁ (w τ) i)
        (deriv (fun τ ↦ nccAccel G P μ₂ r g₁ (w τ) i) t) t ∧
      |deriv (fun τ ↦ nccAccel G P μ₂ r g₁ (w τ) i) t| ≤ M) ∧
    (∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w τ) i)
        (deriv (fun τ ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w τ) i) t) t ∧
      |deriv (fun τ ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w τ) i) t| ≤ M) := by
  set s₀ := newtonianCLF G P A b (w 0)
  have hbd := fun t (ht : 0 ≤ t) ↦ ncc_traj_sublevel_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge
    hg₁ hg₁_pos hg₂ hg₂_pos htraj ht
  have hu_bd : ∀ t ≥ 0, ∀ k, |nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) k| ≤
      nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s₀ := fun t ht k ↦ ((hbd t ht).2.2.2.2 k).2
  have hF_bd : ∀ t ≥ 0, ∀ k, |nccAccel G P μ₂ r g₁ (w t) k| ≤ nccBoundQ3 G P A μ₂ r g₁ s₀ :=
    fun t ht k ↦ ((hbd t ht).2.2.2.2 k).1
  have hlong := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_longVel_bound htraj hu_bd hF_bd t ht k
  have hlat := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_latVel_bound htraj hu_bd hF_bd t ht k
  have hv_vd : vdBdd (fun τ ↦ speed (w τ) i) :=
    vdBound_of_hasDerivAt (B := G.vMax) (M := nccBoundQ3 G P A μ₂ r g₁ s₀) fun t ht ↦ by
      have hb_i := (mem_stateBox_iff G _).mp ((mem_roadDomain_iff G _).mp (hbd t ht).1).1 i
      exact ⟨by rw [abs_of_pos hb_i.2.2.2.2.1]; exact hb_i.2.2.2.2.2.le,
        ((htraj.at_mem ht).2 i).2.2.2, hF_bd t ht i⟩
  have hθ_vd : vdBdd (fun τ ↦ heading (w τ) i) :=
    vdBound_of_hasDerivAt (B := angleSizeBound G A s₀)
      (M := nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s₀) fun t ht ↦
        ⟨(hbd t ht).2.1 i, ((htraj.at_mem ht).2 i).2.2.1, hu_bd t ht i⟩
  have hcos_vd := vdBound_comp_c1 (Real.contDiff_cos.of_le le_top) hθ_vd
  have hsin_vd := vdBound_comp_c1 (Real.contDiff_sin.of_le le_top) hθ_vd
  have hρ_mem : ∀ a c, a ≠ c → distSizeBound G P a c s₀ ∈ Ioc (G.L a c) P.lam :=
    fun a c hac ↦ distSizeBound_mem_Ioc hP hac s₀
  have hρ : ∀ a c, a ≠ c → G.L a c < distSizeBound G P a c s₀ := fun a c hac ↦ (hρ_mem a c hac).1
  have hd_ge : ∀ t ≥ 0, ∀ a c, a ≠ c → distSizeBound G P a c s₀ ≤ ellipticalDist G (w t) a c :=
    fun t ht a c hac ↦ (hbd t ht).2.2.2.1 a c hac
  have hvisc_vd : ∀ (g : ℝ → ℝ) (z : TrafficState n → Fin n → ℝ) (dz : ℝ → Fin n → ℝ),
      ContDiff ℝ 1 g → (∀ x, 0 < deriv g x) →
      (∀ t ≥ 0, ∀ k, |z (w t) k| ≤ G.vMax ∧ HasDerivAt (fun τ ↦ z (w τ) k) (dz t k) t ∧
        |dz t k| ≤ nccBoundQ3 G P A μ₂ r g₁ s₀ +
          G.vMax * nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂ s₀) →
      vdBdd (fun τ ↦ viscCoupling G P g z (w τ) i) := fun g z dz hg hg_pos hz ↦ by
    obtain ⟨M_vc, hvc_d⟩ := exists_hasDerivAt_viscCoupling_bound hG hP htraj hρ hd_ge hg
      (fun t ht k ↦ (hz t ht k).1) (fun t ht k ↦ (hz t ht k).2.1)
      (fun t ht k ↦ (hz t ht k).2.2) i
    have hmono := (strictMono_of_deriv_pos hg_pos).monotone
    refine ⟨∑ j ∈ Finset.univ.erase i,
        sSup (P.kappa i j '' Icc (distSizeBound G P i j s₀) P.lam) * (g G.vMax - g (-G.vMax)),
      M_vc, fun t ht ↦ ⟨?_, hvc_d t ht⟩⟩
    refine (abs_viscCoupling_le hP g z (hbd t ht).1 hρ_mem (hd_ge t ht) i).trans
      (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) ?_)
    · linarith [hmono (abs_le.mp (hz t ht j).1).1, hmono (abs_le.mp (hz t ht i).1).2]
    · linarith [hmono (abs_le.mp (hz t ht j).1).2, hmono (abs_le.mp (hz t ht i).1).1]
    · have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact Real.sSup_nonneg fun _ ⟨_, hd, hx⟩ ↦
        hx ▸ hP.kappa_nonneg hij ((hρ i j hij).trans_le hd.1)
  have hvc1_vd := hvisc_vd g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) _ hg₁ hg₁_pos hlong
  have hvc2_vd := hvisc_vd g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) _ hg₂ hg₂_pos hlat
  obtain ⟨M_lf, hlf_d⟩ := exists_hasDerivAt_longForce_bound hG hP htraj hρ hd_ge i
  have hlf_vd : vdBdd (fun τ ↦ longForce G P (w τ) i) :=
    ⟨∑ j ∈ Finset.univ.erase i,
      sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s₀) P.lam), M_lf,
      fun t ht ↦ ⟨abs_longForce_le hG hP (hbd t ht).1 hρ_mem (hd_ge t ht) i, hlf_d t ht⟩⟩
  have hΛ_vd : vdBdd (fun τ ↦ nccLambda G P g₁ (w τ) i) := by
    simpa only [nccLambda_def] using vdBound_sub hlf_vd hvc1_vd
  have hcos_phi_pos := (div_pos hG.vStar_pos hG.vMax_pos).trans hG.vStar_div_vMax_lt_cos_phi
  have hgap_phi_pos : 0 < G.vMax * Real.cos G.phi - G.vStar := by
    linarith [(div_lt_iff₀ hG.vMax_pos).mp hG.vStar_div_vMax_lt_cos_phi,
      show Real.cos G.phi * G.vMax = G.vMax * Real.cos G.phi by ring]
  have hcos_ge_phi : ∀ t ≥ 0, Real.cos G.phi ≤ Real.cos (heading (w t) i) := fun t ht ↦ by
    have hb_i := (mem_stateBox_iff G _).mp ((mem_roadDomain_iff G _).mp (hbd t ht).1).1 i
    exact (hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hb_i.2.2.1, hb_i.2.2.2.1⟩)).le
  have hk_vd : vdBdd (fun τ ↦ nccGainK G P μ₂ r g₁ (w τ) i) := by
    simp_rw [nccGainK_def]
    refine vdBound_add (vdBound_add (vdBound_const μ₂)
        (vdBound_div_pos hG.vStar_pos (fun _ _ ↦ le_abs_self G.vStar) hΛ_vd
          (vdBound_const G.vStar)))
      (vdBound_mul (vdBound_div_pos (mul_pos hG.vStar_pos hgap_phi_pos)
          (fun t ht ↦ (mul_le_mul_of_nonneg_left
            (sub_le_sub_right (mul_le_mul_of_nonneg_left (hcos_ge_phi t ht) hG.vMax_pos.le) _)
            hG.vStar_pos.le).trans (le_abs_self _))
          (vdBound_mul (vdBound_const G.vMax) hcos_vd)
          (vdBound_mul (vdBound_const G.vStar)
            (vdBound_sub (vdBound_mul (vdBound_const G.vMax) hcos_vd) (vdBound_const G.vStar))))
        (vdBound_comp_c1 hr (vdBound_neg hΛ_vd)))
  have hF_vd : vdBdd (fun τ ↦ nccAccel G P μ₂ r g₁ (w τ) i) := by
    simp_rw [nccAccel_def]
    exact vdBound_mul (vdBound_neg (vdBound_div_pos hcos_phi_pos
      (fun t ht ↦ (hcos_ge_phi t ht).trans (le_abs_self _)) (vdBound_const 1) hcos_vd))
      (vdBound_add (vdBound_mul hk_vd (vdBound_sub (vdBound_mul hv_vd hcos_vd)
        (vdBound_const G.vStar))) hΛ_vd)
  have hZ_vd : vdBdd (fun τ ↦ nccLatTerm G P μ₁ g₂ (w τ) i) := by
    simpa only [nccLatTerm_def] using
      vdBound_add (vdBound_mul (vdBound_mul (vdBound_const (-μ₁)) hv_vd) hsin_vd) hvc2_vd
  obtain ⟨v_low, hv_low_pos, hv_low_le⟩ := exists_ncc_speed_lower_bound hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  have hω := angleSizeBound_mem_Ico hG hA s₀
  have hcos_ω_gt : Real.cos G.phi < Real.cos (angleSizeBound G A s₀) :=
    hG.cos_phi_lt_cos_of_abs_lt (by rw [abs_of_nonneg hω.1]; exact hω.2)
  have hcos_sub_ge : ∀ t ≥ 0, Real.cos (angleSizeBound G A s₀) - Real.cos G.phi ≤
      Real.cos (heading (w t) i) - Real.cos G.phi := fun t ht ↦ by
    have hphi_le_pi : G.phi ≤ Real.pi := by linarith [hG.phi_lt_pi_div_two, Real.pi_pos]
    refine sub_le_sub_right ?_ _; rw [← Real.cos_abs (heading (w t) i)]
    exact Real.antitoneOn_cos
      ⟨abs_nonneg _, ((hbd t ht).2.1 i).trans (hω.2.le.trans hphi_le_pi)⟩
      ⟨hω.1, hω.2.le.trans hphi_le_pi⟩ ((hbd t ht).2.1 i)
  have hcos_diff_vd := vdBound_sub hcos_vd (vdBound_const (Real.cos G.phi))
  have hden_vd : vdBdd (fun τ ↦ steerBaseDenom G A b (w τ) i) := by
    simp_rw [steerBaseDenom_def, sq]
    refine vdBound_add (vdBound_add (vdBound_const G.vStar)
      (vdBound_div_pos (mul_pos hv_low_pos (sq_pos_of_pos (sub_pos.mpr hcos_ω_gt)))
        (fun t ht ↦ ?_) (vdBound_const A)
        (vdBound_mul hv_vd (vdBound_mul hcos_diff_vd hcos_diff_vd))))
      (vdBound_mul (vdBound_mul hv_vd hcos_vd) (vdBound_const (b - 1)))
    rw [← sq]
    exact (mul_le_mul (hv_low_le t ht)
      (pow_le_pow_left₀ (sub_pos.mpr hcos_ω_gt).le (hcos_sub_ge t ht) 2)
      (sq_nonneg _) (hv_low_pos.le.trans (hv_low_le t ht))).trans (le_abs_self _)
  have hinv_den_vd : vdBdd (fun τ ↦ (steerBaseDenom G A b (w τ) i)⁻¹) := by
    simp_rw [← one_div]
    exact vdBound_div_pos
      (div_pos hA (mul_pos hG.vMax_pos (sq_pos_of_pos hG.one_sub_cos_phi_pos)))
      (fun t ht ↦ (steerBaseDenom_pos_and_bound hG hA hb (hbd t ht).1 i).2.trans (le_abs_self _))
      (vdBound_const 1) hden_vd
  have hη_lt := (latSizeBound_mem_Ico hG hP i s₀).2
  obtain ⟨M_U, hU_d⟩ := exists_hasDerivAt_deriv_U_bound hP htraj hη_lt i
    fun t ht ↦ (hbd t ht).2.2.1 i
  have hU_vd : vdBdd (fun τ ↦ deriv (P.U i) (posY (w τ) i)) :=
    ⟨sSup ((fun y ↦ |deriv (P.U i) y|) '' Icc (-latSizeBound G P i s₀) (latSizeBound G P i s₀)),
      M_U, fun t ht ↦ ⟨abs_deriv_U_le hP hη_lt i ((hbd t ht).2.2.1 i), hU_d t ht⟩⟩
  obtain ⟨M_latf, hlatf_d⟩ := exists_hasDerivAt_latForce_bound hG hP htraj hρ hd_ge i
  have hlatf_vd : vdBdd (fun τ ↦ latForce G P (w τ) i) :=
    ⟨∑ j ∈ Finset.univ.erase i, Real.sqrt (G.p i j) *
      sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s₀) P.lam), M_latf,
      fun t ht ↦ ⟨abs_latForce_le hG hP (hbd t ht).1 hρ_mem (hd_ge t ht) i, hlatf_d t ht⟩⟩
  have hu_vd : vdBdd (fun τ ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w τ) i) := by
    simpa only [nccSteer_def] using
      vdBound_mul (vdBound_sub (vdBound_sub (vdBound_sub hZ_vd hU_vd) hlatf_vd)
        (vdBound_mul (vdBound_mul (vdBound_const b) hsin_vd) hF_vd)) hinv_den_vd
  obtain ⟨_, M₁, hM₁⟩ := hF_vd; obtain ⟨_, M₂, hM₂⟩ := hu_vd
  exact ⟨⟨M₁, fun t ht ↦ (hM₁ t ht).2⟩, ⟨M₂, fun t ht ↦ (hM₂ t ht).2⟩⟩

/-- Asymptotic convergence of the NCC steering rate `u_i(t) → 0` and acceleration `F_i(t) → 0`
along any closed-loop NCC trajectory. -/
theorem tendsto_ncc_controls_zero (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0)) (i : Fin n) :
    Tendsto (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ nccAccel G P μ₂ r g₁ (w t) i) atTop (𝓝 0) := by
  obtain ⟨hv_lim, hθ_lim, -⟩ := tendsto_ncc_velocities hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  obtain ⟨⟨_, hF_d⟩, ⟨_, hu_d⟩⟩ := exists_hasDerivAt_ncc_controls_bound hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  exact ⟨lemma_3_barbalat_second_deriv_hasDerivAt hθ_lim
      (fun t ht ↦ ((htraj.at_mem ht).2 i).2.2.1) (fun t ht ↦ (hu_d t ht).1)
      (fun t ht ↦ (hu_d t ht).2),
    lemma_3_barbalat_second_deriv_hasDerivAt hv_lim
      (fun t ht ↦ ((htraj.at_mem ht).2 i).2.2.2) (fun t ht ↦ (hF_d t ht).1)
      (fun t ht ↦ (hF_d t ht).2)⟩

/-- Closed-loop global existence, uniqueness, asymptotic velocity and control regulation, and
uniform monotone CLF-sublevel control bounds for the Newtonian Cruise Controller. -/
theorem theorem_2_ncc_closed_loop (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) :
    ∃ Q₃ Q₄ : ℝ → ℝ, Monotone Q₃ ∧ Monotone Q₄ ∧ (∀ s ≥ 0, 0 ≤ Q₃ s ∧ 0 ≤ Q₄ s) ∧
      (∀ w₀ ∈ roadDomain G, ∃ w : ℝ → TrafficState n, w 0 = w₀ ∧
        IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
          (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0) ∧
        (∀ w' : ℝ → TrafficState n, w' 0 = w₀ →
          IsBicycleTrajectoryWithinOn G w' (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w' t))
            (fun t ↦ nccAccel G P μ₂ r g₁ (w' t)) (Ici 0) → EqOn w' w (Ici 0)) ∧
        (∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 G.vStar) ∧
          Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) i) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ nccAccel G P μ₂ r g₁ (w t) i) atTop (𝓝 0))) ∧
      (∀ w : ℝ → TrafficState n,
        IsBicycleTrajectoryWithinOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
          (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0) →
        ∀ t ≥ 0, ∀ i,
          |nccAccel G P μ₂ r g₁ (w t) i| ≤ Q₃ (newtonianCLF G P A b (w 0)) ∧
          |nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t) i| ≤ Q₄ (newtonianCLF G P A b (w 0))) := by
  refine ⟨nccBoundQ3 G P A μ₂ r g₁, nccBoundQ4 G P A b μ₁ μ₂ r g₁ g₂,
    monotone_nccBoundQ3 hG hP hA hr hr_ge, monotone_nccBoundQ4 hG hP hA hb hr hr_ge,
    fun s _ ↦ ⟨nccBoundQ3_nonneg G P A μ₂ r g₁ s, nccBoundQ4_nonneg G P A b μ₁ μ₂ r g₁ g₂ s⟩,
    fun w₀ hw₀ ↦ ?_,
    fun w hw t ht i ↦ (ncc_control_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge
      hg₁ hg₁_pos hg₂ hg₂_pos hw ht).2.2 i⟩
  obtain ⟨w, hw0, hw_sol, huniq⟩ := exists_unique_ncc_global_solution hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos hw₀
  have htraj : IsBicycleTrajectoryOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0) :=
    (hasDerivAt_nccVectorField_iff G P A b μ₁ μ₂ r g₁ g₂ w (Ici 0)).mp hw_sol
  refine ⟨w, hw0, htraj, fun w' hw'0 htraj' ↦ huniq w' hw'0
    ((hasDerivWithinAt_nccVectorField_iff G P A b μ₁ μ₂ r g₁ g₂ w' (Ici 0)).mpr htraj'),
    fun i ↦ ?_⟩
  obtain ⟨hv, hθ, hvs⟩ := tendsto_ncc_velocities hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  obtain ⟨hu, hF⟩ := tendsto_ncc_controls_zero hG hP hA hb hμ₁ hμ₂
    hr hr_ge hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  exact ⟨hv, hθ, hvs, hu, hF⟩

/-- Sublevel initial-condition criterion guaranteeing uniform acceleration saturation
`|F_i(t)| ≤ K` for all `t ≥ 0` along any closed-loop NCC trajectory. -/
theorem ncc_accel_le_of_sublevel {K : ℝ} (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : ContDiff ℝ 1 r) (hr_ge : ∀ x, max 0 x ≤ r x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w₀ : TrafficState n} {w : ℝ → TrafficState n} (hw0 : w 0 = w₀)
    (htraj : IsBicycleTrajectoryWithinOn G w (fun t ↦ nccSteer G P A b μ₁ μ₂ r g₁ g₂ (w t))
      (fun t ↦ nccAccel G P μ₂ r g₁ (w t)) (Ici 0))
    (hK : nccBoundQ3 G P A μ₂ r g₁ (newtonianCLF G P A b w₀) ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : |nccAccel G P μ₂ r g₁ (w t) i| ≤ K :=
  ((ncc_control_bounds hG hP hA hb hμ₁ hμ₂ hr hr_ge
    hg₁ hg₁_pos hg₂ hg₂_pos htraj ht).2.2 i).1.trans (hw0.symm ▸ hK)

end ClosedLoopConvergence
end Papers.arxiv_2203_02788

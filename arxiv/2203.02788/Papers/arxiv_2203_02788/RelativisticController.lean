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
public import Papers.arxiv_2203_02788.RelativisticFeedback

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop PRCC Convergence and Theorem 1 (`arXiv:2203.02788`)

Formalizes integrability and uniform derivative boundedness of the PRCC dissipation rate,
asymptotic convergence of vehicle speeds, headings, lateral velocities, accelerations, and
steering rates, headline Theorem 1 (`theorem_1_prcc_closed_loop`), and the acceleration-constraint
sublevel criterion (`prcc_accel_le_of_sublevel`) under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `exists_hasDerivAt_prccDissipation_bound`, `integrableOn_prccDissipation`,
  `tendsto_prccDissipation_zero`: uniform derivative bound, integrability on $[0, \infty)$, and
  Barbalat decay $\Delta(t) \to 0$ of the PRCC dissipation rate.
* `tendsto_prcc_velocities`, `exists_hasDerivAt_prcc_controls_bound`,
  `tendsto_prcc_controls_zero`: asymptotic convergence $v_i(t) \to v^*$, $\theta_i(t) \to 0$,
  $v_i(t)\sin\theta_i(t) \to 0$, $u_i(t) \to 0$, and $F_i(t) \to 0$.
* `theorem_1_prcc_closed_loop`, `prcc_accel_le_of_sublevel`: closed-loop global well-posedness,
  asymptotic regulation, and sublevel acceleration saturation for PRCC.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* Section 3.4 Theorem 1 (`\eqref{GrindEQ__3_28_}`–`\eqref{GrindEQ__3_31_}`) and Remark 2 (line 289):
  `theorem_1_prcc_closed_loop`, `prcc_accel_le_of_sublevel`.
* Section 5 Proof of Theorem 1 (`\eqref{GrindEQ__5_14_}`–`\eqref{GrindEQ__5_39_}`):
  `exists_hasDerivAt_prccDissipation_bound`, `integrableOn_prccDissipation`,
  `tendsto_prccDissipation_zero`, `tendsto_prcc_velocities`,
  `exists_hasDerivAt_prcc_controls_bound`, `tendsto_prcc_controls_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter MeasureTheory Set Topology
open scoped BigOperators

variable {n : ℕ}

/-! ### 1. Bounded-Derivative Closure Helpers on `[0, ∞)` -/

private lemma dBound_of_hasDerivAt {φ d : ℝ → ℝ} {M : ℝ}
    (h : ∀ t ≥ 0, HasDerivAt φ (d t) t ∧ |d t| ≤ M) :
    ∃ M', ∀ t ≥ 0, HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M' := by
  refine ⟨M, fun t ht ↦ ?_⟩; rw [(h t ht).1.deriv]; exact h t ht

private lemma vdBound_of_hasDerivAt {φ d : ℝ → ℝ} {B M : ℝ}
    (h : ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (d t) t ∧ |d t| ≤ M) :
    ∃ B' M', ∀ t ≥ 0, |φ t| ≤ B' ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M' := by
  refine ⟨B, M, fun t ht ↦ ⟨(h t ht).1, ?_⟩⟩; rw [(h t ht).2.1.deriv]; exact (h t ht).2

private lemma vdBound_const (c : ℝ) :
    ∃ B M, ∀ t ≥ 0, |(fun _ : ℝ ↦ c) t| ≤ B ∧
      HasDerivAt (fun _ : ℝ ↦ c) (deriv (fun _ : ℝ ↦ c) t) t ∧
      |deriv (fun _ : ℝ ↦ c) t| ≤ M :=
  vdBound_of_hasDerivAt (d := fun _ ↦ 0) (B := |c|) (M := 0) fun t _ ↦
    ⟨le_rfl, hasDerivAt_const t c, by simp⟩

private lemma dBound_add {φ ψ : ℝ → ℝ}
    (hφ : ∃ M, ∀ t ≥ 0, HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M)
    (hψ : ∃ M, ∀ t ≥ 0, HasDerivAt ψ (deriv ψ t) t ∧ |deriv ψ t| ≤ M) :
    ∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ φ τ + ψ τ) (deriv (fun τ ↦ φ τ + ψ τ) t) t ∧
      |deriv (fun τ ↦ φ τ + ψ τ) t| ≤ M := by
  obtain ⟨M₁, h₁⟩ := hφ; obtain ⟨M₂, h₂⟩ := hψ
  exact dBound_of_hasDerivAt (M := M₁ + M₂) fun t ht ↦
    ⟨(h₁ t ht).1.add (h₂ t ht).1, (abs_add_le _ _).trans (add_le_add (h₁ t ht).2 (h₂ t ht).2)⟩

private lemma dBound_finset_sum {ι : Type*} (S : Finset ι) {φ : ι → ℝ → ℝ}
    (hφ : ∀ k ∈ S, ∃ M, ∀ t ≥ 0, HasDerivAt (φ k) (deriv (φ k) t) t ∧ |deriv (φ k) t| ≤ M) :
    ∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ ∑ k ∈ S, φ k τ)
      (deriv (fun τ ↦ ∑ k ∈ S, φ k τ) t) t ∧ |deriv (fun τ ↦ ∑ k ∈ S, φ k τ) t| ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using dBound_of_hasDerivAt (φ := fun _ ↦ 0) (d := fun _ ↦ 0) (M := 0)
      fun t _ ↦ ⟨hasDerivAt_const t 0, by simp⟩
  | @insert a s ha ih =>
    have hsum := dBound_add (hφ a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert ha] using hsum

private lemma vdBound_neg {φ : ℝ → ℝ}
    (hφ : ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M) :
    ∃ B M, ∀ t ≥ 0, |-φ t| ≤ B ∧ HasDerivAt (fun τ ↦ -φ τ) (deriv (fun τ ↦ -φ τ) t) t ∧
      |deriv (fun τ ↦ -φ τ) t| ≤ M := by
  obtain ⟨B, M, h⟩ := hφ
  exact vdBound_of_hasDerivAt (B := B) (M := M) fun t ht ↦
    ⟨by simpa using (h t ht).1, (h t ht).2.1.neg, by simpa using (h t ht).2.2⟩

private lemma vdBound_add {φ ψ : ℝ → ℝ}
    (hφ : ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M)
    (hψ : ∃ B M, ∀ t ≥ 0, |ψ t| ≤ B ∧ HasDerivAt ψ (deriv ψ t) t ∧ |deriv ψ t| ≤ M) :
    ∃ B M, ∀ t ≥ 0, |φ t + ψ t| ≤ B ∧
      HasDerivAt (fun τ ↦ φ τ + ψ τ) (deriv (fun τ ↦ φ τ + ψ τ) t) t ∧
      |deriv (fun τ ↦ φ τ + ψ τ) t| ≤ M := by
  obtain ⟨B₁, M₁, h₁⟩ := hφ; obtain ⟨B₂, M₂, h₂⟩ := hψ
  exact vdBound_of_hasDerivAt (B := B₁ + B₂) (M := M₁ + M₂) fun t ht ↦
    ⟨(abs_add_le _ _).trans (add_le_add (h₁ t ht).1 (h₂ t ht).1),
      (h₁ t ht).2.1.add (h₂ t ht).2.1,
      (abs_add_le _ _).trans (add_le_add (h₁ t ht).2.2 (h₂ t ht).2.2)⟩

private lemma vdBound_sub {φ ψ : ℝ → ℝ}
    (hφ : ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M)
    (hψ : ∃ B M, ∀ t ≥ 0, |ψ t| ≤ B ∧ HasDerivAt ψ (deriv ψ t) t ∧ |deriv ψ t| ≤ M) :
    ∃ B M, ∀ t ≥ 0, |φ t - ψ t| ≤ B ∧
      HasDerivAt (fun τ ↦ φ τ - ψ τ) (deriv (fun τ ↦ φ τ - ψ τ) t) t ∧
      |deriv (fun τ ↦ φ τ - ψ τ) t| ≤ M := by
  simpa only [sub_eq_add_neg] using vdBound_add hφ (vdBound_neg hψ)

private lemma vdBound_mul {φ ψ : ℝ → ℝ}
    (hφ : ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M)
    (hψ : ∃ B M, ∀ t ≥ 0, |ψ t| ≤ B ∧ HasDerivAt ψ (deriv ψ t) t ∧ |deriv ψ t| ≤ M) :
    ∃ B M, ∀ t ≥ 0, |φ t * ψ t| ≤ B ∧
      HasDerivAt (fun τ ↦ φ τ * ψ τ) (deriv (fun τ ↦ φ τ * ψ τ) t) t ∧
      |deriv (fun τ ↦ φ τ * ψ τ) t| ≤ M := by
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
    (hφ : ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M)
    (hψ : ∃ B M, ∀ t ≥ 0, |ψ t| ≤ B ∧ HasDerivAt ψ (deriv ψ t) t ∧ |deriv ψ t| ≤ M) :
    ∃ B M, ∀ t ≥ 0, |φ t / ψ t| ≤ B ∧
      HasDerivAt (fun τ ↦ φ τ / ψ τ) (deriv (fun τ ↦ φ τ / ψ τ) t) t ∧
      |deriv (fun τ ↦ φ τ / ψ τ) t| ≤ M := by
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

private lemma vdBound_comp_c1 {h φ : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hφ : ∃ B M, ∀ t ≥ 0, |φ t| ≤ B ∧ HasDerivAt φ (deriv φ t) t ∧ |deriv φ t| ≤ M) :
    ∃ B M, ∀ t ≥ 0, |h (φ t)| ≤ B ∧
      HasDerivAt (fun τ ↦ h (φ τ)) (deriv (fun τ ↦ h (φ τ)) t) t ∧
      |deriv (fun τ ↦ h (φ τ)) t| ≤ M := by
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

/-! ### 2. Dissipation Integrability and State Velocity Convergence -/

private lemma prcc_traj_sublevel_bounds {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    let s₀ := relativisticCLF G P A b (w 0)
    w t ∈ roadDomain G ∧
      (∀ i, relSpeedLower G s₀ ≤ speed (w t) i ∧ speed (w t) i ≤ relSpeedUpper G s₀) ∧
      (∀ i, |heading (w t) i| ≤ angleSizeBound G A s₀) ∧
      (∀ i, |posY (w t) i| ≤ latSizeBound G P i s₀) ∧
      (∀ i j, i ≠ j → distSizeBound G P i j s₀ ≤ ellipticalDist G (w t) i j) ∧
      (∀ i, |prccAccel G P f₁ g₁ (w t) i| ≤ prccBoundQ1 G P f₁ g₁ s₀ ∧
        |prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i| ≤ prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s₀) := by
  have hw := (htraj.at_mem ht).1
  have hclf := relativisticCLF_le_init hG hP hA hb hf₁_pos hf₂_pos hg₁_pos hg₂_pos
    htraj.isBicycleTrajectoryWithinOn ht fun _ hr ↦ hr.1
  obtain ⟨hv, hθ, hy, hd⟩ := relativisticCLF_size_bounds_of_le hG hP hA hb hw hclf
  exact ⟨hw, hv, hθ, hy, hd, fun i ↦ prcc_control_bounds_of_sublevel hG hP hA hb
    hf₁ hf₂ hg₁_pos hg₂_pos hw hclf i⟩

/-- Uniform derivative bound on `[0, ∞)` for the closed-loop PRCC dissipation rate `Δ(w(t))`. -/
theorem exists_hasDerivAt_prccDissipation_bound {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) :
    ∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w τ))
        (deriv (fun τ ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w τ)) t) t ∧
      |deriv (fun τ ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w τ)) t| ≤ M := by
  set s₀ := relativisticCLF G P A b (w 0)
  have hbd := fun t (ht : 0 ≤ t) ↦ prcc_traj_sublevel_bounds hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁_pos hg₂_pos htraj ht
  have hu_bd : ∀ t ≥ 0, ∀ k, |prccSteer G P A b f₁ f₂ g₁ g₂ (w t) k| ≤
      prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s₀ := fun t ht k ↦ ((hbd t ht).2.2.2.2.2 k).2
  have hF_bd : ∀ t ≥ 0, ∀ k, |prccAccel G P f₁ g₁ (w t) k| ≤ prccBoundQ1 G P f₁ g₁ s₀ :=
    fun t ht k ↦ ((hbd t ht).2.2.2.2.2 k).1
  have hlong := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_longVel_bound htraj hu_bd hF_bd t ht k
  have hlat := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_latVel_bound htraj hu_bd hF_bd t ht k
  have hvc_vd : ∀ k, ∃ B M, ∀ t ≥ 0, |speed (w t) k * Real.cos (heading (w t) k)| ≤ B ∧
      HasDerivAt (fun τ ↦ speed (w τ) k * Real.cos (heading (w τ) k))
        (deriv (fun τ ↦ speed (w τ) k * Real.cos (heading (w τ) k)) t) t ∧
      |deriv (fun τ ↦ speed (w τ) k * Real.cos (heading (w τ) k)) t| ≤ M :=
    fun k ↦ vdBound_of_hasDerivAt fun t ht ↦ hlong t ht k
  have hvs_vd : ∀ k, ∃ B M, ∀ t ≥ 0, |speed (w t) k * Real.sin (heading (w t) k)| ≤ B ∧
      HasDerivAt (fun τ ↦ speed (w τ) k * Real.sin (heading (w τ) k))
        (deriv (fun τ ↦ speed (w τ) k * Real.sin (heading (w τ) k)) t) t ∧
      |deriv (fun τ ↦ speed (w τ) k * Real.sin (heading (w τ) k)) t| ≤ M :=
    fun k ↦ vdBound_of_hasDerivAt fun t ht ↦ hlat t ht k
  have hs1 := dBound_finset_sum Finset.univ fun i _ ↦ by
    obtain ⟨_, M, hM⟩ := vdBound_comp_c1 (h := fun x ↦ x * f₁ x) (contDiff_id.mul hf₁)
      (vdBound_sub (hvc_vd i) (vdBound_const G.vStar))
    exact ⟨M, fun t ht ↦ (hM t ht).2⟩
  have hs2 := dBound_finset_sum Finset.univ fun i _ ↦ by
    obtain ⟨_, M, hM⟩ := vdBound_comp_c1 (h := fun x ↦ x * f₂ x) (contDiff_id.mul hf₂) (hvs_vd i)
    exact ⟨M, fun t ht ↦ (hM t ht).2⟩
  have hρ : ∀ i j, i ≠ j → G.L i j < distSizeBound G P i j s₀ :=
    fun i j hij ↦ (distSizeBound_mem_Ioc hP hij s₀).1
  have hd_ge : ∀ t ≥ 0, ∀ i j, i ≠ j → distSizeBound G P i j s₀ ≤ ellipticalDist G (w t) i j :=
    fun t ht i j hij ↦ (hbd t ht).2.2.2.2.1 i j hij
  have hv2 := exists_hasDerivAt_viscDissipation_bound
    (z := fun s k ↦ speed s k * Real.sin (heading s k)) hG hP htraj hρ hd_ge hg₂
    (fun t ht k ↦ (hlat t ht k).1) (fun t ht k ↦ (hlat t ht k).2.1)
    (fun t ht k ↦ (hlat t ht k).2.2)
  have hv1 := exists_hasDerivAt_viscDissipation_bound
    (z := fun s k ↦ speed s k * Real.cos (heading s k)) hG hP htraj hρ hd_ge hg₁
    (fun t ht k ↦ (hlong t ht k).1) (fun t ht k ↦ (hlong t ht k).2.1)
    (fun t ht k ↦ (hlong t ht k).2.2)
  simpa only [prccDissipation_def] using dBound_add (dBound_add (dBound_add hs1 hs2) hv2) hv1

/-- Lebesgue integrability of `prccDissipation` on `[0, ∞)` along any PRCC trajectory. -/
theorem integrableOn_prccDissipation {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) :
    IntegrableOn (fun t ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w t)) (Ici 0) volume := by
  set Δ := fun t ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w t)
  set V := fun t ↦ relativisticCLF G P A b (w t)
  obtain ⟨_, hΔ⟩ := exists_hasDerivAt_prccDissipation_bound hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj
  have hcont : ContinuousOn Δ (Ici 0) := fun t ht ↦ (hΔ t ht).1.continuousAt.continuousWithinAt
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0) 0 (b := id) (l := atTop)
    (fun _ ↦ (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact fun _ hx ↦ hx.1
  have hnorm_eq : ∫ x in (0 : ℝ)..t, ‖Δ x‖ = ∫ x in (0 : ℝ)..t, Δ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (prccDissipation_nonneg hP
      hf₁_pos hf₂_pos hg₁_pos hg₂_pos (htraj.at_mem (hsub hx)).1)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ -V τ)
    (fun x hx ↦ by
      simpa [Pi.neg_def, V, Δ] using
        (hasDerivAt_relativisticCLF_prcc hG hP hA hb f₁ f₂ g₁ g₂ htraj (hsub hx)).neg)
    (hcont.mono hsub).intervalIntegrable
  have hVt_nn : 0 ≤ V t := relativisticCLF_nonneg hG hP hA hb (htraj.at_mem ht).1
  simp only [id_eq]; linarith [hnorm_eq, hftc]

/-- Asymptotic vanishing `Δ(w(t)) → 0` as `t → ∞` along any closed-loop PRCC trajectory. -/
theorem tendsto_prccDissipation_zero {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) :
    Tendsto (fun t ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w t)) atTop (𝓝 0) := by
  set Δ := fun t ↦ prccDissipation G P f₁ f₂ g₁ g₂ (w t)
  obtain ⟨M, hΔ⟩ := exists_hasDerivAt_prccDissipation_bound hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj
  exact (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound
    (integrableOn_prccDissipation hG hP hA hb hf₁ hf₁_pos hf₂ hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj)
    (ξ := fun _ ↦ 0) (ν := deriv Δ) (M := max M 0)
    (fun t ht ↦ by rw [zero_add]; exact (hΔ t ht).1) integrableOn_zero
    (aestronglyMeasurable_deriv Δ _)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact (hΔ t ht).2.trans (le_max_left M 0))).2

private lemma mul_damping_nonneg_of_zero {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_pos : ∀ x ≠ 0, 0 < x * f x) (x : ℝ) : 0 ≤ x * f x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hf0, mul_zero]
  · exact (hf_pos x hx).le

private lemma tendsto_zero_of_mul_damping {f z : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) (hf_pos : ∀ x ≠ 0, 0 < x * f x) (hz_bd : ∀ t ≥ 0, |z t| ≤ B)
    (hlim : Tendsto (fun t ↦ z t * f (z t)) atTop (𝓝 0)) : Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hεB : B < ε
  · exact ⟨0, fun t ht ↦ by rw [Real.dist_eq, sub_zero]; exact (hz_bd t ht).trans_lt hεB⟩
  · push Not at hεB
    let K := Icc (-B) (-ε) ∪ Icc ε B
    have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
    have hK_ne : K.Nonempty := ⟨ε, Or.inr ⟨le_rfl, hεB⟩⟩
    obtain ⟨x₀, hx₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne (continuous_id.mul hf).continuousOn
    have hx₀_ne : x₀ ≠ 0 := by rcases hx₀K with h | h <;> linarith [h.1, h.2]
    have hm_pos : 0 < x₀ * f x₀ := hf_pos x₀ hx₀_ne
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) (x₀ * f x₀) hm_pos
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hlt := hT t ((le_max_left T 0).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_damping_nonneg_of_zero hf0 hf_pos (z t))] at hlt
    rw [Real.dist_eq, sub_zero]
    by_contra hge; push Not at hge
    have hzK : z t ∈ K := by
      rcases abs_le.mp (hz_bd t ht0) with ⟨hlo, hhi⟩
      rcases le_abs.mp hge with h1 | h2
      · exact Or.inr ⟨h1, hhi⟩
      · exact Or.inl ⟨hlo, by linarith⟩
    exact hlt.not_ge (hmin hzK)

/-- Asymptotic convergence of vehicle speeds `v_i(t) → v*`, headings `θ_i(t) → 0`, and lateral
velocities `v_i(t) sin θ_i(t) → 0` along any closed-loop PRCC trajectory. -/
theorem tendsto_prcc_velocities {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁0 : f₁ 0 = 0) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂0 : f₂ 0 = 0) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) (i : Fin n) :
    Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 G.vStar) ∧
      Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) := by
  have hΔ0 := tendsto_prccDissipation_zero hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj
  have hbox : ∀ t ≥ 0, ∀ k, -G.phi < heading (w t) k ∧ heading (w t) k < G.phi ∧
      0 < speed (w t) k ∧ speed (w t) k < G.vMax := fun t ht k ↦ by
    have hb_k := (mem_stateBox_iff G _).mp ((mem_roadDomain_iff G _).mp (htraj.at_mem ht).1).1 k
    exact ⟨hb_k.2.2.1, hb_k.2.2.2.1, hb_k.2.2.2.2.1, hb_k.2.2.2.2.2⟩
  have hdamp1_lim : Tendsto (fun t ↦ (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
      f₁ (speed (w t) i * Real.cos (heading (w t) i) - G.vStar)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΔ0
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
          exact mul_damping_nonneg_of_zero hf₁0 hf₁_pos _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hw := (htraj.at_mem ht).1; rw [prccDissipation_def]
          have hle1 := Finset.single_le_sum (f := fun k ↦
            (speed (w t) k * Real.cos (heading (w t) k) - G.vStar) *
              f₁ (speed (w t) k * Real.cos (heading (w t) k) - G.vStar))
            (fun _ _ ↦ mul_damping_nonneg_of_zero hf₁0 hf₁_pos _) (Finset.mem_univ i)
          have hs2 := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
            mul_damping_nonneg_of_zero hf₂0 hf₂_pos (speed (w t) k * Real.sin (heading (w t) k))
          have hv2 := viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₂_pos).monotone
            (fun s k ↦ speed s k * Real.sin (heading s k)) hw
          have hv1 := viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₁_pos).monotone
            (fun s k ↦ speed s k * Real.cos (heading s k)) hw
          linarith)
  have hdamp2_lim : Tendsto (fun t ↦ (speed (w t) i * Real.sin (heading (w t) i)) *
      f₂ (speed (w t) i * Real.sin (heading (w t) i))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΔ0
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
          exact mul_damping_nonneg_of_zero hf₂0 hf₂_pos _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hw := (htraj.at_mem ht).1; rw [prccDissipation_def]
          have hle2 := Finset.single_le_sum (f := fun k ↦
            (speed (w t) k * Real.sin (heading (w t) k)) *
              f₂ (speed (w t) k * Real.sin (heading (w t) k)))
            (fun _ _ ↦ mul_damping_nonneg_of_zero hf₂0 hf₂_pos _) (Finset.mem_univ i)
          have hs1 := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
            mul_damping_nonneg_of_zero hf₁0 hf₁_pos
              (speed (w t) k * Real.cos (heading (w t) k) - G.vStar)
          have hv2 := viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₂_pos).monotone
            (fun s k ↦ speed s k * Real.sin (heading s k)) hw
          have hv1 := viscDissipation_nonneg hP (strictMono_of_deriv_pos hg₁_pos).monotone
            (fun s k ↦ speed s k * Real.cos (heading s k)) hw
          linarith)
  have hvc_sub := tendsto_zero_of_mul_damping hf₁.continuous hf₁0 hf₁_pos (B := G.vMax + G.vStar)
    (fun t ht ↦ by
      have hb_i := hbox t ht i
      have hvc_abs : |speed (w t) i * Real.cos (heading (w t) i)| ≤ G.vMax := by
        rw [abs_mul, abs_of_pos hb_i.2.2.1]
        simpa using mul_le_mul hb_i.2.2.2.le (Real.abs_cos_le_one _) (abs_nonneg _) hG.vMax_pos.le
      exact (abs_sub _ _).trans (by rw [abs_of_pos hG.vStar_pos]; linarith))
    hdamp1_lim
  have hvc_lim : Tendsto (fun t ↦ speed (w t) i * Real.cos (heading (w t) i))
      atTop (𝓝 G.vStar) := by simpa using hvc_sub.add_const G.vStar
  have hvs_lim : Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) :=
    tendsto_zero_of_mul_damping hf₂.continuous hf₂0 hf₂_pos (B := G.vMax)
      (fun t ht ↦ by
        have hb_i := hbox t ht i; rw [abs_mul, abs_of_pos hb_i.2.2.1]
        simpa using mul_le_mul hb_i.2.2.2.le (Real.abs_sin_le_one _) (abs_nonneg _) hG.vMax_pos.le)
      hdamp2_lim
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

/-! ### 3. Control Derivative Bounds, Control Convergence, Theorem 1, and Remark 2 -/

/-- Uniform derivative bounds on `[0, ∞)` for `prccAccel` and `prccSteer` along any closed-loop
PRCC trajectory. -/
theorem exists_hasDerivAt_prcc_controls_bound {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) (i : Fin n) :
    (∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ prccAccel G P f₁ g₁ (w τ) i)
        (deriv (fun τ ↦ prccAccel G P f₁ g₁ (w τ) i) t) t ∧
      |deriv (fun τ ↦ prccAccel G P f₁ g₁ (w τ) i) t| ≤ M) ∧
    (∃ M, ∀ t ≥ 0, HasDerivAt (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ) i)
        (deriv (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ) i) t) t ∧
      |deriv (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ) i) t| ≤ M) := by
  set s₀ := relativisticCLF G P A b (w 0)
  have hbd := fun t (ht : 0 ≤ t) ↦ prcc_traj_sublevel_bounds hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁_pos hg₂_pos htraj ht
  have hu_bd : ∀ t ≥ 0, ∀ k, |prccSteer G P A b f₁ f₂ g₁ g₂ (w t) k| ≤
      prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s₀ := fun t ht k ↦ ((hbd t ht).2.2.2.2.2 k).2
  have hF_bd : ∀ t ≥ 0, ∀ k, |prccAccel G P f₁ g₁ (w t) k| ≤ prccBoundQ1 G P f₁ g₁ s₀ :=
    fun t ht k ↦ ((hbd t ht).2.2.2.2.2 k).1
  have hlong := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_longVel_bound htraj hu_bd hF_bd t ht k
  have hlat := fun t (ht : 0 ≤ t) k ↦ hasDerivAt_latVel_bound htraj hu_bd hF_bd t ht k
  have hv_vd : ∃ B M, ∀ t ≥ 0, |speed (w t) i| ≤ B ∧
      HasDerivAt (fun τ ↦ speed (w τ) i) (deriv (fun τ ↦ speed (w τ) i) t) t ∧
      |deriv (fun τ ↦ speed (w τ) i) t| ≤ M :=
    vdBound_of_hasDerivAt (B := G.vMax) (M := prccBoundQ1 G P f₁ g₁ s₀) fun t ht ↦ by
      have hb_i := (mem_stateBox_iff G _).mp ((mem_roadDomain_iff G _).mp (hbd t ht).1).1 i
      exact ⟨by rw [abs_of_pos hb_i.2.2.2.2.1]; exact hb_i.2.2.2.2.2.le,
        ((htraj.at_mem ht).2 i).2.2.2, hF_bd t ht i⟩
  have hθ_vd : ∃ B M, ∀ t ≥ 0, |heading (w t) i| ≤ B ∧
      HasDerivAt (fun τ ↦ heading (w τ) i) (deriv (fun τ ↦ heading (w τ) i) t) t ∧
      |deriv (fun τ ↦ heading (w τ) i) t| ≤ M :=
    vdBound_of_hasDerivAt (B := angleSizeBound G A s₀)
      (M := prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s₀) fun t ht ↦
        ⟨(hbd t ht).2.2.1 i, ((htraj.at_mem ht).2 i).2.2.1, hu_bd t ht i⟩
  have hcos_vd := vdBound_comp_c1 (Real.contDiff_cos.of_le le_top) hθ_vd
  have hsin_vd := vdBound_comp_c1 (Real.contDiff_sin.of_le le_top) hθ_vd
  have hvm_sub_v := vdBound_sub (vdBound_const G.vMax) hv_vd
  have hu_lt := (relSpeedUpper_mem_Ico hG s₀).2; have hl_pos := (relSpeedLower_mem_Ioc hG s₀).1
  have hq_inv_vd : ∃ B M, ∀ t ≥ 0,
      |1 / prccQ G.vMax G.vStar (speed (w t) i) (heading (w t) i)| ≤ B ∧
      HasDerivAt (fun τ ↦ 1 / prccQ G.vMax G.vStar (speed (w τ) i) (heading (w τ) i))
        (deriv (fun τ ↦ 1 / prccQ G.vMax G.vStar (speed (w τ) i) (heading (w τ) i)) t) t ∧
      |deriv (fun τ ↦ 1 / prccQ G.vMax G.vStar (speed (w τ) i) (heading (w τ) i)) t| ≤ M := by
    simp_rw [prccQ_def, one_div_div, sq]
    refine vdBound_div_pos (mul_pos hG.vStar_pos (sub_pos.mpr hu_lt)) (fun t ht ↦ ?_)
      (vdBound_mul (vdBound_mul (vdBound_const 2) (vdBound_mul hvm_sub_v hvm_sub_v))
        (vdBound_mul hv_vd hv_vd))
      (vdBound_sub (vdBound_add (vdBound_mul (vdBound_mul (vdBound_const G.vMax) hv_vd) hcos_vd)
        (vdBound_const (G.vStar * G.vMax))) (vdBound_mul (vdBound_const (2 * G.vStar)) hv_vd))
    exact ((mul_le_mul_of_nonneg_left (sub_le_sub_left ((hbd t ht).2.1 i).2 _)
      hG.vStar_pos.le).trans (prccQ_num_ge hG (hbd t ht).1 i)).trans (le_abs_self _)
  have hρ : ∀ a c, a ≠ c → G.L a c < distSizeBound G P a c s₀ :=
    fun a c hac ↦ (distSizeBound_mem_Ioc hP hac s₀).1
  have hρ_mem : ∀ a c, a ≠ c → distSizeBound G P a c s₀ ∈ Ioc (G.L a c) P.lam :=
    fun a c hac ↦ distSizeBound_mem_Ioc hP hac s₀
  have hd_ge : ∀ t ≥ 0, ∀ a c, a ≠ c → distSizeBound G P a c s₀ ≤ ellipticalDist G (w t) a c :=
    fun t ht a c hac ↦ (hbd t ht).2.2.2.2.1 a c hac
  have hvisc_vd : ∀ (g : ℝ → ℝ) (z : TrafficState n → Fin n → ℝ) (dz : ℝ → Fin n → ℝ),
      ContDiff ℝ 1 g → (∀ x, 0 < deriv g x) →
      (∀ t ≥ 0, ∀ k, |z (w t) k| ≤ G.vMax ∧ HasDerivAt (fun τ ↦ z (w τ) k) (dz t k) t ∧
        |dz t k| ≤ prccBoundQ1 G P f₁ g₁ s₀ + G.vMax * prccBoundQ2 G P A b f₁ f₂ g₁ g₂ s₀) →
      ∃ B M, ∀ t ≥ 0, |viscCoupling G P g z (w t) i| ≤ B ∧
        HasDerivAt (fun τ ↦ viscCoupling G P g z (w τ) i)
          (deriv (fun τ ↦ viscCoupling G P g z (w τ) i) t) t ∧
        |deriv (fun τ ↦ viscCoupling G P g z (w τ) i) t| ≤ M := fun g z dz hg hg_pos hz ↦ by
    obtain ⟨M_vc, hvc_d⟩ := exists_hasDerivAt_viscCoupling_bound hG hP htraj hρ hd_ge hg
      (fun t ht k ↦ (hz t ht k).1) (fun t ht k ↦ (hz t ht k).2.1)
      (fun t ht k ↦ (hz t ht k).2.2) i
    have hmono := (strictMono_of_deriv_pos hg_pos).monotone
    refine ⟨∑ j ∈ Finset.univ.erase i, sSup (P.kappa i j '' Icc (distSizeBound G P i j s₀) P.lam) *
        (g G.vMax - g (-G.vMax)), M_vc, fun t ht ↦ ⟨?_, hvc_d t ht⟩⟩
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
  have hlf_vd : ∃ B M, ∀ t ≥ 0, |longForce G P (w t) i| ≤ B ∧
      HasDerivAt (fun τ ↦ longForce G P (w τ) i) (deriv (fun τ ↦ longForce G P (w τ) i) t) t ∧
      |deriv (fun τ ↦ longForce G P (w τ) i) t| ≤ M :=
    ⟨∑ j ∈ Finset.univ.erase i,
      sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s₀) P.lam), M_lf,
      fun t ht ↦ ⟨abs_longForce_le hG hP (hbd t ht).1 hρ_mem (hd_ge t ht) i, hlf_d t ht⟩⟩
  have hR_vd := vdBound_add (vdBound_neg (vdBound_comp_c1 hf₁
    (vdBound_sub (vdBound_mul hv_vd hcos_vd) (vdBound_const G.vStar)))) hvc1_vd
  have hF_vd : ∃ B M, ∀ t ≥ 0, |prccAccel G P f₁ g₁ (w t) i| ≤ B ∧
      HasDerivAt (fun τ ↦ prccAccel G P f₁ g₁ (w τ) i)
        (deriv (fun τ ↦ prccAccel G P f₁ g₁ (w τ) i) t) t ∧
      |deriv (fun τ ↦ prccAccel G P f₁ g₁ (w τ) i) t| ≤ M := by
    simpa only [prccAccel_def, prccLongTerm_def] using
      vdBound_mul hq_inv_vd (vdBound_sub hR_vd hlf_vd)
  have hω := angleSizeBound_mem_Ico hG hA s₀
  have hcos_ω_gt : Real.cos G.phi < Real.cos (angleSizeBound G A s₀) :=
    hG.cos_phi_lt_cos_of_abs_lt (by rw [abs_of_nonneg hω.1]; exact hω.2)
  have hcos_sub_ge : ∀ t ≥ 0, Real.cos (angleSizeBound G A s₀) - Real.cos G.phi ≤
      |Real.cos (heading (w t) i) - Real.cos G.phi| := fun t ht ↦ by
    have hcos_ge : Real.cos (angleSizeBound G A s₀) ≤ Real.cos (heading (w t) i) := by
      have hphi_le_pi : G.phi ≤ Real.pi := by linarith [hG.phi_lt_pi_div_two, Real.pi_pos]
      rw [← Real.cos_abs (heading (w t) i)]
      exact Real.antitoneOn_cos
        ⟨abs_nonneg _, ((hbd t ht).2.2.1 i).trans (hω.2.le.trans hphi_le_pi)⟩
        ⟨hω.1, hω.2.le.trans hphi_le_pi⟩ ((hbd t ht).2.2.1 i)
    exact (sub_le_sub_right hcos_ge _).trans (le_abs_self _)
  have hcos_diff_vd := vdBound_sub hcos_vd (vdBound_const (Real.cos G.phi))
  have hbeta_vd : ∃ B M, ∀ t ≥ 0,
      |prccBeta G.vMax G.vStar G.phi A b (speed (w t) i) (heading (w t) i)| ≤ B ∧
      HasDerivAt
        (fun τ ↦ prccBeta G.vMax G.vStar G.phi A b (speed (w τ) i) (heading (w τ) i))
        (deriv (fun τ ↦
          prccBeta G.vMax G.vStar G.phi A b (speed (w τ) i) (heading (w τ) i)) t) t ∧
      |deriv (fun τ ↦
        prccBeta G.vMax G.vStar G.phi A b (speed (w τ) i) (heading (w τ) i)) t| ≤ M := by
    simp_rw [prccBeta_def, sq]
    refine vdBound_add
      (vdBound_div_pos (sq_pos_of_pos (sub_pos.mpr hcos_ω_gt))
        (fun t ht ↦ by
          rw [abs_mul, ← sq]
          exact pow_le_pow_left₀ (sub_pos.mpr hcos_ω_gt).le (hcos_sub_ge t ht) 2)
        (vdBound_const A) (vdBound_mul hcos_diff_vd hcos_diff_vd))
      (vdBound_div_pos (sub_pos.mpr hu_lt)
        (fun t ht ↦ (sub_le_sub_left ((hbd t ht).2.1 i).2 _).trans (le_abs_self _))
        (vdBound_add (vdBound_mul (vdBound_mul (vdBound_const (b - 1)) hv_vd) hcos_vd)
          (vdBound_const G.vStar)) hvm_sub_v)
  have hpref_vd := vdBound_div_pos (div_pos hA (sq_pos_of_pos hG.one_sub_cos_phi_pos))
    (fun t ht ↦ by
      obtain ⟨hb_pos, hb_inv⟩ := prccBeta_pos_and_inv_le hG hA hb (hbd t ht).1 i
      have hge := one_div_le_one_div_of_le (one_div_pos.mpr hb_pos) hb_inv
      rw [one_div_div, one_div_one_div] at hge
      exact hge.trans (le_abs_self _)) hv_vd hbeta_vd
  have hG_vd := vdBound_add (vdBound_neg (vdBound_comp_c1 hf₂ (vdBound_mul hv_vd hsin_vd))) hvc2_vd
  have hη_lt := (latSizeBound_mem_Ico hG hP i s₀).2
  obtain ⟨M_U, hU_d⟩ := exists_hasDerivAt_deriv_U_bound hP htraj hη_lt i
    fun t ht ↦ (hbd t ht).2.2.2.1 i
  have hU_vd : ∃ B M, ∀ t ≥ 0, |deriv (P.U i) (posY (w t) i)| ≤ B ∧
      HasDerivAt (fun τ ↦ deriv (P.U i) (posY (w τ) i))
        (deriv (fun τ ↦ deriv (P.U i) (posY (w τ) i)) t) t ∧
      |deriv (fun τ ↦ deriv (P.U i) (posY (w τ) i)) t| ≤ M :=
    ⟨sSup ((fun y ↦ |deriv (P.U i) y|) '' Icc (-latSizeBound G P i s₀) (latSizeBound G P i s₀)),
      M_U, fun t ht ↦ ⟨abs_deriv_U_le hP hη_lt i ((hbd t ht).2.2.2.1 i), hU_d t ht⟩⟩
  have halpha_vd : ∃ B M, ∀ t ≥ 0,
      |prccAlpha G.vMax b (speed (w t) i) (heading (w t) i)| ≤ B ∧
      HasDerivAt (fun τ ↦ prccAlpha G.vMax b (speed (w τ) i) (heading (w τ) i))
        (deriv (fun τ ↦ prccAlpha G.vMax b (speed (w τ) i) (heading (w τ) i)) t) t ∧
      |deriv (fun τ ↦ prccAlpha G.vMax b (speed (w τ) i) (heading (w τ) i)) t| ≤ M := by
    simp_rw [prccAlpha_def, sq]
    refine vdBound_div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hu_lt))) hl_pos)
      (fun t ht ↦ ?_)
      (vdBound_mul (vdBound_const (b * G.vMax)) hsin_vd)
      (vdBound_mul (vdBound_mul (vdBound_const 2) (vdBound_mul hvm_sub_v hvm_sub_v)) hv_vd)
    have hden_ge : 2 * (G.vMax - relSpeedUpper G s₀) ^ 2 * relSpeedLower G s₀ ≤
        2 * ((G.vMax - speed (w t) i) * (G.vMax - speed (w t) i)) * speed (w t) i := by
      rw [← sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hu_lt).le
        (sub_le_sub_left ((hbd t ht).2.1 i).2 _) 2) two_pos.le)
        ((hbd t ht).2.1 i).1 hl_pos.le (mul_nonneg two_pos.le (sq_nonneg _))
    exact hden_ge.trans (le_abs_self _)
  obtain ⟨M_latf, hlatf_d⟩ := exists_hasDerivAt_latForce_bound hG hP htraj hρ hd_ge i
  have hlatf_vd : ∃ B M, ∀ t ≥ 0, |latForce G P (w t) i| ≤ B ∧
      HasDerivAt (fun τ ↦ latForce G P (w τ) i) (deriv (fun τ ↦ latForce G P (w τ) i) t) t ∧
      |deriv (fun τ ↦ latForce G P (w τ) i) t| ≤ M :=
    ⟨∑ j ∈ Finset.univ.erase i, Real.sqrt (G.p i j) *
      sSup ((fun d ↦ |deriv (P.V i j) d|) '' Icc (distSizeBound G P i j s₀) P.lam), M_latf,
      fun t ht ↦ ⟨abs_latForce_le hG hP (hbd t ht).1 hρ_mem (hd_ge t ht) i, hlatf_d t ht⟩⟩
  have hu_vd : ∃ B M, ∀ t ≥ 0, |prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i| ≤ B ∧
      HasDerivAt (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ) i)
        (deriv (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ) i) t) t ∧
      |deriv (fun τ ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w τ) i) t| ≤ M := by
    simpa only [prccSteer_def, prccLatTerm_def] using
      vdBound_mul hpref_vd
        (vdBound_sub (vdBound_sub (vdBound_sub hG_vd hU_vd) (vdBound_mul halpha_vd hF_vd)) hlatf_vd)
  obtain ⟨_, M₁, hM₁⟩ := hF_vd; obtain ⟨_, M₂, hM₂⟩ := hu_vd
  exact ⟨⟨M₁, fun t ht ↦ (hM₁ t ht).2⟩, ⟨M₂, fun t ht ↦ (hM₂ t ht).2⟩⟩

/-- Asymptotic convergence of the PRCC steering rate `u_i(t) → 0` and acceleration `F_i(t) → 0`
along any closed-loop PRCC trajectory. -/
theorem tendsto_prcc_controls_zero {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁0 : f₁ 0 = 0) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂0 : f₂ 0 = 0) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) {w : ℝ → TrafficState n}
    (htraj : IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0)) (i : Fin n) :
    Tendsto (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ prccAccel G P f₁ g₁ (w t) i) atTop (𝓝 0) := by
  obtain ⟨hv_lim, hθ_lim, -⟩ := tendsto_prcc_velocities hG hP hA hb
    hf₁ hf₁0 hf₁_pos hf₂ hf₂0 hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  obtain ⟨⟨M_F, hF_d⟩, ⟨M_u, hu_d⟩⟩ := exists_hasDerivAt_prcc_controls_bound hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  exact ⟨lemma_3_barbalat_second_deriv_hasDerivAt hθ_lim
      (fun t ht ↦ ((htraj.at_mem ht).2 i).2.2.1) (fun t ht ↦ (hu_d t ht).1)
      (fun t ht ↦ (hu_d t ht).2),
    lemma_3_barbalat_second_deriv_hasDerivAt hv_lim
      (fun t ht ↦ ((htraj.at_mem ht).2 i).2.2.2) (fun t ht ↦ (hF_d t ht).1)
      (fun t ht ↦ (hF_d t ht).2)⟩

/-- Closed-loop global existence, uniqueness, asymptotic velocity and control regulation, and
uniform monotone CLF-sublevel control bounds for the Pseudo-Relativistic Cruise Controller. -/
theorem theorem_1_prcc_closed_loop {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁0 : f₁ 0 = 0) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂0 : f₂ 0 = 0) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁ : ContDiff ℝ 1 g₁) (hg₁_pos : ∀ x, 0 < deriv g₁ x)
    (hg₂ : ContDiff ℝ 1 g₂) (hg₂_pos : ∀ x, 0 < deriv g₂ x) :
    ∃ Q₁ Q₂ : ℝ → ℝ, Monotone Q₁ ∧ Monotone Q₂ ∧ (∀ s ≥ 0, 0 ≤ Q₁ s ∧ 0 ≤ Q₂ s) ∧
      (∀ w₀ ∈ roadDomain G, ∃ w : ℝ → TrafficState n, w 0 = w₀ ∧
        IsBicycleTrajectoryOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
          (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0) ∧
        (∀ w' : ℝ → TrafficState n, w' 0 = w₀ →
          IsBicycleTrajectoryWithinOn G w' (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w' t))
            (fun t ↦ prccAccel G P f₁ g₁ (w' t)) (Ici 0) → EqOn w' w (Ici 0)) ∧
        (∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 G.vStar) ∧
          Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ prccAccel G P f₁ g₁ (w t) i) atTop (𝓝 0))) ∧
      (∀ w : ℝ → TrafficState n,
        IsBicycleTrajectoryWithinOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
          (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0) →
        ∀ t ≥ 0, ∀ i,
          |prccAccel G P f₁ g₁ (w t) i| ≤ Q₁ (relativisticCLF G P A b (w 0)) ∧
          |prccSteer G P A b f₁ f₂ g₁ g₂ (w t) i| ≤ Q₂ (relativisticCLF G P A b (w 0))) := by
  refine ⟨prccBoundQ1 G P f₁ g₁, prccBoundQ2 G P A b f₁ f₂ g₁ g₂,
    monotone_prccBoundQ1 hG hP f₁ g₁, monotone_prccBoundQ2 hG hP hA b f₁ f₂ g₁ g₂,
    fun s _ ↦ ⟨prccBoundQ1_nonneg hG hP f₁ g₁ s, prccBoundQ2_nonneg hG hP hA b f₁ f₂ g₁ g₂ s⟩,
    fun w₀ hw₀ ↦ ?_,
    fun w hw t ht i ↦ prcc_control_bounds hG hP hA hb
      hf₁ hf₁_pos hf₂ hf₂_pos hg₁_pos hg₂_pos hw ht i⟩
  obtain ⟨w, hw0, htraj, huniq⟩ := exists_unique_prcc_trajectory hG hP hA hb
    hf₁ hf₁_pos hf₂ hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos hw₀
  refine ⟨w, hw0, htraj, huniq, fun i ↦ ?_⟩
  obtain ⟨hv, hθ, hvs⟩ := tendsto_prcc_velocities hG hP hA hb
    hf₁ hf₁0 hf₁_pos hf₂ hf₂0 hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  obtain ⟨hu, hF⟩ := tendsto_prcc_controls_zero hG hP hA hb
    hf₁ hf₁0 hf₁_pos hf₂ hf₂0 hf₂_pos hg₁ hg₁_pos hg₂ hg₂_pos htraj i
  exact ⟨hv, hθ, hvs, hu, hF⟩

/-- Sublevel initial-condition criterion guaranteeing uniform acceleration saturation `|F_i(t)| ≤ K`
for all `t ≥ 0` along any closed-loop PRCC trajectory. -/
theorem prcc_accel_le_of_sublevel {G : RoadGeometry n} {P : CruisePotentials n}
    {A b K : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₁_pos : ∀ x ≠ 0, 0 < x * f₁ x)
    (hf₂ : ContDiff ℝ 1 f₂) (hf₂_pos : ∀ x ≠ 0, 0 < x * f₂ x)
    (hg₁_pos : ∀ x, 0 < deriv g₁ x) (hg₂_pos : ∀ x, 0 < deriv g₂ x)
    {w₀ : TrafficState n} {w : ℝ → TrafficState n} (hw0 : w 0 = w₀)
    (htraj : IsBicycleTrajectoryWithinOn G w (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (w t))
      (fun t ↦ prccAccel G P f₁ g₁ (w t)) (Ici 0))
    (hK : prccBoundQ1 G P f₁ g₁ (relativisticCLF G P A b w₀) ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : |prccAccel G P f₁ g₁ (w t) i| ≤ K :=
  (prcc_control_bounds hG hP hA hb hf₁ hf₁_pos hf₂ hf₂_pos hg₁_pos hg₂_pos htraj ht i).1.trans
    (hw0.symm ▸ hK)

end Papers.arxiv_2203_02788

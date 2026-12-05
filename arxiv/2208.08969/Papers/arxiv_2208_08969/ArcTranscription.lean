module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Wang and Mehran Mesbahi,
   "To charge in-flight or not: an inquiry into parallel-hybrid electric aircraft configurations
   via optimal control", arXiv:2208.08969 (v1), https://arxiv.org/abs/2208.08969.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2208_08969.ArcHamiltonian
public import Papers.arxiv_2208_08969.PropulsionDynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Finite-Dimensional NLP Transcription of the Three-Arc Optimal Control Problem

Formalizes the finite-dimensional nonlinear programming (NLP) transcription of the scaled
hybrid-electric aircraft cruise power-allocation problem from Section IV-A and Appendix A of Wang
and Mesbahi (`arXiv:2208.08969v1`), building on `Papers.arxiv_2208_08969.ArcHamiltonian`:

1. **NLP objective and equality constraints**: $G(x)$ and $\Phi(x) = (\Phi_1, \Phi_2, \Phi_3,
\Phi_4)$
   on `EuclideanSpace ℝ (Fin 4)` for arc-duration and junction-mass variables
   $x = (\xi_1, \xi_2, \xi_3, z)$.
2. **Terminal objective and ODE-to-NLP equivalences**: `threeArc_terminal_obj_eq`, the fixed-path
   equivalence `threeArc_trajectory_iff_transcribedPhi_eq_zero`, and the pure existential
   trajectory-existence equivalence `exists_threeArc_trajectory_iff_transcribedPhi_eq_zero`
   exercising all four constraints $\Phi_1 = 0, \dots, \Phi_4 = 0$ in both directions.
3. **Conceptual-HEA physical witness**: `exists_phys_threeArc_transcription_witness` and
   `exists_phys_threeArc_transcription_iff`.

## Main declarations

* `Dynamics.transcribedObj`, `Dynamics.transcribedPhi1`, `Dynamics.transcribedPhi2`,
  `Dynamics.transcribedPhi3`, `Dynamics.transcribedPhi4`, `Dynamics.transcribedPhi`.
* `Dynamics.threeArc_terminal_obj_eq`, `Dynamics.threeArc_trajectory_iff_transcribedPhi_eq_zero`,
  `Dynamics.exists_threeArc_trajectory_iff_transcribedPhi_eq_zero`.
* `Dynamics.exists_phys_threeArc_transcription_witness`,
  `Dynamics.exists_phys_threeArc_transcription_iff`.

## Source correspondence

Anchored to `arXiv:2208.08969v1`: Section IV-A and Appendix A.

## Formalization Notes

None in this module (the Appendix A boundary-state and phase-constant errata are formalized in
`Papers.arxiv_2208_08969.ArcHamiltonian`).
-/

@[expose] public section

namespace Papers.arxiv_2208_08969

namespace Dynamics

private lemma forall_fin_four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  Fin.forall_fin_succ.trans (and_congr_right fun _ ↦
    Fin.forall_fin_succ.trans (and_congr_right fun _ ↦
      Fin.forall_fin_succ.trans (and_congr_right fun _ ↦ Fin.forall_fin_one)))

private lemma continuousOn_Icc_threeArc {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1)
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ : ℝ} {mHat qHat τ₁ τ₂ τ₃ : ℝ → ℝ}
    (h1 : IsScaledPowerAllocationOn (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ₁)
    (h2 : IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ₂)
    (h3 : IsScaledPowerAllocationOn (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ₃) :
    ContinuousOn mHat (Set.Icc 0 1) ∧ ContinuousOn qHat (Set.Icc 0 1) := by
  have hm12 := (Set.Icc_union_Icc_eq_Icc ht₁ ht₁₂) ▸ ContinuousOn.union_of_isClosed
    (fun t ht ↦ (h1 t ht).1.continuousWithinAt) (fun t ht ↦ (h2 t ht).1.continuousWithinAt)
    isClosed_Icc isClosed_Icc
  have hq12 := (Set.Icc_union_Icc_eq_Icc ht₁ ht₁₂) ▸ ContinuousOn.union_of_isClosed
    (fun t ht ↦ (h1 t ht).2.continuousWithinAt) (fun t ht ↦ (h2 t ht).2.continuousWithinAt)
    isClosed_Icc isClosed_Icc
  exact ⟨(Set.Icc_union_Icc_eq_Icc (ht₁.trans ht₁₂) ht₂) ▸ hm12.union_of_isClosed
      (fun t ht ↦ (h3 t ht).1.continuousWithinAt) isClosed_Icc isClosed_Icc,
    (Set.Icc_union_Icc_eq_Icc (ht₁.trans ht₁₂) ht₂) ▸ hq12.union_of_isClosed
      (fun t ht ↦ (h3 t ht).2.continuousWithinAt) isClosed_Icc isClosed_Icc⟩

private noncomputable def threeArcPiece (t₁ t₂ : ℝ) (f₁ f₂ f₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ t₁ then f₁ t else if t ≤ t₂ then f₂ t else f₃ t

private lemma threeArcPiece_left {t₁ t₂ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ} {t : ℝ} (ht : t ≤ t₁) :
    threeArcPiece t₁ t₂ f₁ f₂ f₃ t = f₁ t := by
  dsimp only [threeArcPiece]; exact ite_eq_left_of_eq_true _ _ (eq_true ht)

private lemma threeArcPiece_mid {t₁ t₂ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ} {t : ℝ}
    (ht₁ : t₁ < t) (ht₂ : t ≤ t₂) : threeArcPiece t₁ t₂ f₁ f₂ f₃ t = f₂ t := by
  dsimp only [threeArcPiece]
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht₁.not_ge),
    ite_eq_left_of_eq_true _ _ (eq_true ht₂)]

private lemma threeArcPiece_right {t₁ t₂ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ} {t : ℝ}
    (ht₁ : t₁ < t) (ht₂ : t₂ < t) : threeArcPiece t₁ t₂ f₁ f₂ f₃ t = f₃ t := by
  dsimp only [threeArcPiece]
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht₁.not_ge),
    ite_eq_right_of_eq_false _ _ (eq_false ht₂.not_ge)]

/-! ### Finite-Dimensional NLP Transcription and Three-Arc Equivalence -/

/-- Transcribed finite-dimensional objective `G(x) = -z - k₁₀ * ξ₃` where `x = (ξ₁, ξ₂, ξ₃, z)`. -/
def transcribedObj (k₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ := -x 3 - k₁₀ * x 2
/-- Definitional unfolding of `transcribedObj`. -/
theorem transcribedObj_def (k₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedObj k₁₀ x = -x 3 - k₁₀ * x 2 := rfl
@[simp, grind =] theorem transcribedObj_apply (k₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedObj k₁₀ x = -x 3 - k₁₀ * x 2 := rfl

/-- First NLP equality constraint `Φ₁(x)`, enforcing boundary entry `qHat t₁ = 1`. -/
def transcribedPhi1 (h₁₃ h₁₂ h₁₁ h₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  h₁₃ * (x 0) ^ 3 + h₁₂ * (x 0) ^ 2 + h₁₁ * (x 0) + h₁₀ - 1
/-- Definitional unfolding of `transcribedPhi1`. -/
theorem transcribedPhi1_def (h₁₃ h₁₂ h₁₁ h₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ x =
      h₁₃ * (x 0) ^ 3 + h₁₂ * (x 0) ^ 2 + h₁₁ * (x 0) + h₁₀ - 1 := rfl
@[simp, grind =] theorem transcribedPhi1_apply (h₁₃ h₁₂ h₁₁ h₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ x =
      h₁₃ * (x 0) ^ 3 + h₁₂ * (x 0) ^ 2 + h₁₁ * (x 0) + h₁₀ - 1 := rfl

/-- Second NLP equality constraint `Φ₂(x)`, enforcing terminal battery charge `qHat 1 = qf`. -/
def transcribedPhi2 (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  g₁₃ * (x 2) ^ 3 + g₁₂ * (x 3) * (x 2) ^ 2 + g₁₁ * (x 2) ^ 2 +
    k₂₀ * (x 2) + k₂₂ * (x 3) ^ 2 * (x 2) + k₂₃ * (x 3) * (x 2) + 1 - qf
/-- Definitional unfolding of `transcribedPhi2`. -/
theorem transcribedPhi2_def (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf x =
      g₁₃ * (x 2) ^ 3 + g₁₂ * (x 3) * (x 2) ^ 2 + g₁₁ * (x 2) ^ 2 +
        k₂₀ * (x 2) + k₂₂ * (x 3) ^ 2 * (x 2) + k₂₃ * (x 3) * (x 2) + 1 - qf := rfl
@[simp, grind =] theorem transcribedPhi2_apply (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf x =
      g₁₃ * (x 2) ^ 3 + g₁₂ * (x 3) * (x 2) ^ 2 + g₁₁ * (x 2) ^ 2 +
        k₂₀ * (x 2) + k₂₂ * (x 3) ^ 2 * (x 2) + k₂₃ * (x 3) * (x 2) + 1 - qf := rfl

/-- Third NLP equality constraint `Φ₃(x)`, enforcing boundary-arc mass matching `z = mHat t₂`. -/
noncomputable def transcribedPhi3 (r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 3 - (-Real.tan (r₀ * (x 1) / 2) + f₁ * x₁₀ + f₂ * (x 0) + f₃) /
    (f₁ * (1 + Real.tan (r₀ * (x 1) / 2) * (f₁ * x₁₀ + f₂ * (x 0) + f₃))) + k₃₁ / (2 * k₃₂)
/-- Definitional unfolding of `transcribedPhi3`. -/
theorem transcribedPhi3_def (r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ x =
      x 3 - (-Real.tan (r₀ * (x 1) / 2) + f₁ * x₁₀ + f₂ * (x 0) + f₃) /
        (f₁ * (1 + Real.tan (r₀ * (x 1) / 2) * (f₁ * x₁₀ + f₂ * (x 0) + f₃))) +
        k₃₁ / (2 * k₃₂) := rfl
@[simp, grind =] theorem transcribedPhi3_apply (r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ x =
      x 3 - (-Real.tan (r₀ * (x 1) / 2) + f₁ * x₁₀ + f₂ * (x 0) + f₃) /
        (f₁ * (1 + Real.tan (r₀ * (x 1) / 2) * (f₁ * x₁₀ + f₂ * (x 0) + f₃))) +
        k₃₁ / (2 * k₃₂) := rfl

/-- Fourth NLP equality constraint `Φ₄(x) = ξ₁ + ξ₂ + ξ₃ - 1`. -/
def transcribedPhi4 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 + x 1 + x 2 - 1
/-- Definitional unfolding of `transcribedPhi4`. -/
theorem transcribedPhi4_def (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi4 x = x 0 + x 1 + x 2 - 1 := rfl
@[simp, grind =] theorem transcribedPhi4_apply (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedPhi4 x = x 0 + x 1 + x 2 - 1 := rfl

/-- Combined four-component equality constraint map `Φ = (Φ₁, Φ₂, Φ₃, Φ₄)` on
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def transcribedPhi
    (h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ :=
  ![transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀, transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf,
    transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀, transcribedPhi4]
/-- Definitional unfolding of `transcribedPhi`. -/
theorem transcribedPhi_def
    (h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ =
      ![transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀, transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf,
        transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀, transcribedPhi4] := rfl
@[simp, grind =] theorem transcribedPhi_zero
    (h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ 0 =
      transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ := rfl
@[simp, grind =] theorem transcribedPhi_one
    (h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ 1 =
      transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf := rfl
@[simp, grind =] theorem transcribedPhi_two
    (h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ 2 =
      transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ := rfl
@[simp, grind =] theorem transcribedPhi_three
    (h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ 3 =
      transcribedPhi4 := rfl

/-- Along any min-arc trajectory on `[t₂, 1]` (`t₂ < 1`) with `mHat t₂ = z`, the negative
terminal scaled mass equals `transcribedObj k₁₀ (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z])`. -/
theorem threeArc_terminal_obj_eq
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ t₁ t₂ z : ℝ} {mHat qHat : ℝ → ℝ}
    (ht₂ : t₂ < 1) (hm₂ : mHat t₂ = z) (hq₂ : qHat t₂ = 1)
    (hdyn : IsScaledPowerAllocationOn (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
      (fun _ ↦ 0)) :
    -mHat 1 = transcribedObj k₁₀ (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z]) := by
  have hm1 := ((minArc_trajectory_iff ht₂).mp ⟨hm₂, hq₂, hdyn⟩ 1 (Set.right_mem_Icc.mpr ht₂.le)).1
  rw [hm1]
  simp only [minArcMass_apply, transcribedObj_apply, Fin.isValue, Matrix.cons_val]; ring

private lemma one_add_tan_mul_ne_zero_of_phase
    {a b : ℝ} (hcos_a : Real.cos a ≠ 0) (hb : b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hba : b - a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 1 + Real.tan a * Real.tan b ≠ 0 := by
  have hcos_b : Real.cos b ≠ 0 := (Real.cos_pos_of_mem_Ioo hb).ne'
  have hcos_ba : Real.cos (b - a) ≠ 0 := (Real.cos_pos_of_mem_Ioo hba).ne'
  have hident : Real.cos (b - a) = Real.cos b * Real.cos a * (1 + Real.tan a * Real.tan b) := by
    rw [Real.cos_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp [hcos_a, hcos_b]
  intro hzero; rw [hzero, mul_zero] at hident; exact hcos_ba hident

private lemma abs_sub_add_arctan_lt_pi_div_two
    {r₀ ξ₁ ξ₂ u : ℝ}
    (hcos : ∀ t ∈ Set.Icc ξ₁ (ξ₁ + ξ₂),
      Real.cos (-(r₀ * (t - ξ₁)) / 2 + Real.arctan u) ≠ 0) :
    ∀ t ∈ Set.Icc ξ₁ (ξ₁ + ξ₂),
      |-(r₀ * (t - ξ₁)) / 2 + Real.arctan u| < Real.pi / 2 := by
  set C₀ := Real.arctan u
  have hc0 : C₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo u
  let φ : ℝ → ℝ := fun t ↦ -(r₀ * (t - ξ₁)) / 2 + C₀
  have hcont : Continuous φ := by fun_prop
  intro t ht
  have hφ_start : φ ξ₁ = C₀ := by simp [φ]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · by_contra! hle
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' ht.1 hcont.continuousOn
      ⟨hle, hφ_start ▸ hc0.1.le⟩
    have hs_Icc : s ∈ Set.Icc ξ₁ (ξ₁ + ξ₂) := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
    have hzero : Real.cos (φ s) = 0 := by rw [hs_eq, Real.cos_neg, Real.cos_pi_div_two]
    exact hcos s hs_Icc hzero
  · by_contra! hle
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1 hcont.continuousOn
      ⟨hφ_start ▸ hc0.2.le, hle⟩
    have hs_Icc : s ∈ Set.Icc ξ₁ (ξ₁ + ξ₂) := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
    have hzero : Real.cos (φ s) = 0 := by rw [hs_eq, Real.cos_pi_div_two]
    exact hcos s hs_Icc hzero

/-- Full three-arc transcription equivalence between the max-boundary-min ODE problem on `[0, 1]`
and NLP feasibility `transcribedPhi = 0` at `x = (t₁, t₂ - t₁, 1 - t₂, z)`. -/
theorem threeArc_trajectory_iff_transcribedPhi_eq_zero
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀ qf t₁ t₂ z : ℝ} {mHat qHat : ℝ → ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < 1)
    (hk₂₁ : k₂₁ ≠ 0) (hk₃₂ : bndK32 k₁₁ k₂₁ k₂₂ ≠ 0)
    (hdisc : 0 < 4 * bndK32 k₁₁ k₂₁ k₂₂ * bndK30 k₁₁ k₁₀ k₂₁ k₂₀ - bndK31 k₁₁ k₂₁ k₂₃ ^ 2)
    (hcos :
      Real.cos (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃)
        (bndK32 k₁₁ k₂₁ k₂₂) * (t₂ - t₁) / 2) ≠ 0) :
    (mHat 0 = m₀ ∧ qHat 0 = q₀ ∧ mHat t₂ = z ∧ qHat 1 = qf ∧
      IsScaledPowerAllocationOn (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 1) ∧
      IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) ∧
      (∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0) ∧
      IsScaledPowerAllocationOn (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun _ ↦ 0)) ↔
    (∀ i,
      transcribedPhi
        (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
        (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀
        (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃) k₂₀ k₂₂ k₂₃ qf
        (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂))
        (bndF1 (bndK32 k₁₁ k₂₁ k₂₂)
          (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂)))
        (bndF2 k₁₁ k₁₀ (bndK32 k₁₁ k₂₁ k₂₂)
          (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂)))
        (bndF3 (bndK31 k₁₁ k₂₁ k₂₃)
          (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂)))
        (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂) m₀
        i (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z]) = 0) ∧
      |-(bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃)
            (bndK32 k₁₁ k₂₁ k₂₂) * (t₂ - t₁)) / 2 +
        bndPhaseC0 (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂)
          (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂))
          (maxArcMass m₀ k₁₁ k₁₀ t₁)| < Real.pi / 2 ∧
      (∀ t ∈ Set.Icc 0 t₁,
        mHat t = maxArcMass m₀ k₁₁ k₁₀ t ∧
          qHat t = maxArcCharge (maxArcH13 k₁₁ k₁₀ k₂₂)
            (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀) (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀ t) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        mHat t = bndArcMass (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂)
          (bndR0 (bndK30 k₁₁ k₁₀ k₂₁ k₂₀) (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂))
          t₁ (maxArcMass m₀ k₁₁ k₁₀ t₁) t ∧ qHat t = 1) ∧
      (∀ t ∈ Set.Icc t₂ 1,
        mHat t = minArcMass z k₁₀ t₂ t ∧
          qHat t = minArcCharge (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂)
            (minArcG11 k₁₀ k₂₃) k₂₀ k₂₂ k₂₃ z t₂ t) := by
  set k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀; set k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
  set k₃₂ := bndK32 k₁₁ k₂₁ k₂₂; set r₀ := bndR0 k₃₀ k₃₁ k₃₂
  set m₁ := maxArcMass m₀ k₁₁ k₁₀ t₁; set C₀ := bndPhaseC0 k₃₁ k₃₂ r₀ m₁
  set f₁ := bndF1 k₃₂ r₀; set f₂ := bndF2 k₁₁ k₁₀ k₃₂ r₀; set f₃ := bndF3 k₃₁ r₀
  set h₁₃ := maxArcH13 k₁₁ k₁₀ k₂₂; set h₁₂ := maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀
  set h₁₁ := maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀; set g₁₃ := minArcG13 k₁₀ k₂₂
  set g₁₂ := minArcG12 k₁₀ k₂₂; set g₁₁ := minArcG11 k₁₀ k₂₃
  have hr₀_pos : 0 < r₀ := by
    rw [show r₀ = Real.sqrt (4 * k₃₂ * k₃₀ - k₃₁ ^ 2) by simp [r₀]]; exact Real.sqrt_pos.mpr hdisc
  have hc0_mem : C₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa only [C₀, bndPhaseC0_apply] using Real.arctan_mem_Ioo _
  constructor
  · rintro ⟨hm0, hq0, hm2, hq1, hmax_dyn, hbnd_dyn, hs, hmin_dyn⟩
    have hmax := (maxArc_trajectory_iff ht₁).mp ⟨hm0, hq0, hmax_dyn⟩
    have ht₁_mem1 := Set.right_mem_Icc.mpr ht₁.le
    have ht₁_mem2 := Set.left_mem_Icc.mpr ht₁₂.le
    have ht₂_mem2 := Set.right_mem_Icc.mpr ht₁₂.le
    have hbnd := eq_bndArcMass_of_isScaledPowerAllocationOn ht₁₂ hk₂₁ hk₃₂ hdisc hbnd_dyn
      (hmax t₁ ht₁_mem1).1 hs
    have hq_t₁ : qHat t₁ = 1 := (hbnd t₁ ht₁_mem2).2.2.2
    have hq_t₂ : qHat t₂ = 1 := (hbnd t₂ ht₂_mem2).2.2.2
    have hmin := (minArc_trajectory_iff ht₂).mp ⟨hm2, hq_t₂, hmin_dyn⟩
    have hph : |-(r₀ * (t₂ - t₁)) / 2 + C₀| < Real.pi / 2 := (hbnd t₂ ht₂_mem2).2.1
    refine ⟨?_, hph, hmax, fun t ht ↦ (hbnd t ht).2.2, hmin⟩
    rw [forall_fin_four]; refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [transcribedPhi_zero, transcribedPhi1_apply, Fin.isValue, Matrix.cons_val_zero]
      have hq1_max := (hmax t₁ ht₁_mem1).2; rw [hq_t₁] at hq1_max
      simp only [maxArcCharge_apply] at hq1_max; linarith
    · simp only [transcribedPhi_one, transcribedPhi2_apply, Fin.isValue, Matrix.cons_val]
      have hqf_min := (hmin 1 (Set.right_mem_Icc.mpr ht₂.le)).2; rw [hq1] at hqf_min
      simp only [minArcCharge_apply] at hqf_min; linarith
    · simp only [transcribedPhi_two, transcribedPhi3_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have htan_c0 : Real.tan C₀ = f₁ * m₀ + f₂ * t₁ + f₃ := by
        simp only [C₀, bndPhaseC0_apply, Real.tan_arctan, m₁, maxArcMass_apply, f₁, f₂, f₃,
          bndF1_apply, bndF2_apply, bndF3_apply]; field_simp [hr₀_pos.ne']
      have hden : 1 + Real.tan (r₀ * (t₂ - t₁) / 2) * (f₁ * m₀ + f₂ * t₁ + f₃) ≠ 0 := by
        rw [← htan_c0]
        refine one_add_tan_mul_ne_zero_of_phase hcos hc0_mem ?_
        rw [show C₀ - r₀ * (t₂ - t₁) / 2 = -(r₀ * (t₂ - t₁)) / 2 + C₀ by ring]
        exact abs_lt.mp hph
      have hz_bnd := (hbnd t₂ ht₂_mem2).2.2.1; rw [hm2] at hz_bnd
      have hrat := bndArcMass_eq_rational_tan (t₁ := t₁) (ξ₁ := t₁) (ξ₂ := t₂ - t₁)
        hk₃₂ hr₀_pos.ne' hcos hden
      rw [show t₁ + (t₂ - t₁) = t₂ by ring] at hrat; rw [hz_bnd, hrat]; ring
    · simp only [transcribedPhi_three, transcribedPhi4_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
  · rintro ⟨hphi, hph, hmax, hbnd, hmin⟩
    have hphase_all : ∀ t ∈ Set.Icc t₁ t₂, |-(r₀ * (t - t₁)) / 2 + C₀| < Real.pi / 2 := by
      intro t ht
      have hlo : -(r₀ * (t₂ - t₁)) / 2 + C₀ ≤ -(r₀ * (t - t₁)) / 2 + C₀ := by
        linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₁) hr₀_pos.le]
      have hhi : -(r₀ * (t - t₁)) / 2 + C₀ ≤ C₀ := by
        linarith [div_nonneg (mul_nonneg hr₀_pos.le (sub_nonneg.mpr ht.1))
          (by norm_num : (0 : ℝ) ≤ 2)]
      exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hph).1 hlo, lt_of_le_of_lt hhi hc0_mem.2⟩
    have hmax_iff := (maxArc_trajectory_iff ht₁).mpr hmax
    have hmin_iff := (minArc_trajectory_iff (k₁₁ := k₁₁) (k₂₁ := k₂₁) ht₂).mpr hmin
    rw [forall_fin_four] at hphi
    have hqf_val : qHat 1 = qf := by
      have h1 := hphi.2.1
      simp only [transcribedPhi_one, transcribedPhi2_apply, Fin.isValue, Matrix.cons_val] at h1
      have hq1_min := (hmin 1 (Set.right_mem_Icc.mpr ht₂.le)).2
      simp only [minArcCharge_apply] at hq1_min; linarith
    have hbnd_dyn : IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) := by
      have hbnd_sol := (isScaledPowerAllocationOn_def (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
        _ _ _).mp (isScaledPowerAllocationOn_bndArc (t₁ := t₁) (t₂ := t₂) (m₁ := m₁)
          hk₂₁ hk₃₂ hdisc hphase_all)
      rw [isScaledPowerAllocationOn_def]; intro t ht; refine ⟨?_, ?_⟩
      · have h1 := (hbnd_sol t ht).1; rw [← (hbnd t ht).1] at h1
        exact h1.congr (fun u hu ↦ (hbnd u hu).1) (hbnd t ht).1
      · have h2 := (hbnd_sol t ht).2; rw [← (hbnd t ht).1] at h2
        exact h2.congr (fun u hu ↦ (hbnd u hu).2) (hbnd t ht).2
    refine ⟨hmax_iff.1, hmax_iff.2.1, hmin_iff.1, hqf_val, hmax_iff.2.2, hbnd_dyn,
      fun t ht ↦ (scaledStateConstraint_eq_zero_iff (qHat t)).mpr (hbnd t ht).2, hmin_iff.2.2⟩

/-- Pure existential equivalence between three-arc ODE trajectory existence on `[0, 1]` and
NLP constraint feasibility `∀ i, transcribedPhi ... i (WithLp.toLp 2 ![ξ₁, ξ₂, ξ₃, z]) = 0`
for positive arc durations `ξ₁, ξ₂, ξ₃ > 0` (`t₁ = ξ₁`, `t₂ = ξ₁ + ξ₂`), exercising all four
constraints `Φ₁ = 0`, `Φ₂ = 0`, `Φ₃ = 0`, and `Φ₄ = 0` in both directions. -/
theorem exists_threeArc_trajectory_iff_transcribedPhi_eq_zero
    {k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ m₀ q₀ qf ξ₁ ξ₂ ξ₃ z r₀ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hξ₃ : 0 < ξ₃)
    (hk₂₁ : k₂₁ ≠ 0) (hk₃₂ : bndK32 k₁₁ k₂₁ k₂₂ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hr₀_sq :
      r₀ ^ 2 =
        4 * bndK32 k₁₁ k₂₁ k₂₂ * bndK30 k₁₁ k₁₀ k₂₁ k₂₀ - bndK31 k₁₁ k₂₁ k₂₃ ^ 2)
    (hcos_half : Real.cos (r₀ * ξ₂ / 2) ≠ 0)
    (hcos_bnd :
      ∀ t ∈ Set.Icc ξ₁ (ξ₁ + ξ₂),
        Real.cos
          (-(r₀ * (t - ξ₁)) / 2 +
            bndPhaseC0 (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂) r₀
              (maxArcMass m₀ k₁₁ k₁₀ ξ₁)) ≠ 0) :
    (∃ mHat qHat : ℝ → ℝ,
      mHat 0 = m₀ ∧ qHat 0 = q₀ ∧ qHat 1 = qf ∧ mHat (ξ₁ + ξ₂) = z ∧
      ξ₁ + ξ₂ + ξ₃ = 1 ∧
      (∀ t ∈ Set.Icc ξ₁ (ξ₁ + ξ₂), qHat t = 1) ∧
      IsScaledPowerAllocationOn (Set.Icc 0 ξ₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun _ ↦ 1) ∧
      IsScaledPowerAllocationOn (Set.Icc ξ₁ (ξ₁ + ξ₂)) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) ∧
      IsScaledPowerAllocationOn (Set.Icc (ξ₁ + ξ₂) 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun _ ↦ 0)) ↔
    (∀ i,
      transcribedPhi
        (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
        (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀
        (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃) k₂₀ k₂₂ k₂₃ qf r₀
        (bndF1 (bndK32 k₁₁ k₂₁ k₂₂) r₀)
        (bndF2 k₁₁ k₁₀ (bndK32 k₁₁ k₂₁ k₂₂) r₀)
        (bndF3 (bndK31 k₁₁ k₂₁ k₂₃) r₀)
        (bndK31 k₁₁ k₂₁ k₂₃) (bndK32 k₁₁ k₂₁ k₂₂) m₀
        i (WithLp.toLp 2 ![ξ₁, ξ₂, ξ₃, z]) = 0) := by
  set k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀; set k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
  set k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
  set m₁ := maxArcMass m₀ k₁₁ k₁₀ ξ₁; set C₀ := bndPhaseC0 k₃₁ k₃₂ r₀ m₁
  set f₁ := bndF1 k₃₂ r₀; set f₂ := bndF2 k₁₁ k₁₀ k₃₂ r₀; set f₃ := bndF3 k₃₁ r₀
  set h₁₃ := maxArcH13 k₁₁ k₁₀ k₂₂; set h₁₂ := maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀
  set h₁₁ := maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀; set g₁₃ := minArcG13 k₁₀ k₂₂
  set g₁₂ := minArcG12 k₁₀ k₂₂; set g₁₁ := minArcG11 k₁₀ k₂₃
  set t₁ := ξ₁; set t₂ := ξ₁ + ξ₂
  have hc0_mem : C₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa only [C₀, bndPhaseC0_apply] using Real.arctan_mem_Ioo _
  have htan_c0 : Real.tan C₀ = f₁ * m₀ + f₂ * ξ₁ + f₃ := by
    simp only [C₀, bndPhaseC0_apply, Real.tan_arctan, m₁, maxArcMass_apply, f₁, f₂, f₃,
      bndF1_apply, bndF2_apply, bndF3_apply]; field_simp [hr₀]
  constructor
  · rintro ⟨mHat, qHat, hm0, hq0, hq1, hm2, hsum, hq_bnd, hmax_dyn, hbnd_dyn, hmin_dyn⟩
    have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
    have ht₂ : t₂ < 1 := by dsimp [t₂]; linarith
    have hmax := (maxArc_trajectory_iff hξ₁).mp ⟨hm0, hq0, hmax_dyn⟩
    have ht₁_mem1 := Set.right_mem_Icc.mpr hξ₁.le
    have ht₁_mem2 := Set.left_mem_Icc.mpr ht₁₂.le
    have ht₂_mem2 := Set.right_mem_Icc.mpr ht₁₂.le
    have hs : ∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0 :=
      fun t ht ↦ (scaledStateConstraint_eq_zero_iff (qHat t)).mpr (hq_bnd t ht)
    have hbnd := eq_bndArcMass_of_isScaledPowerAllocationOn_of_sq ht₁₂ hk₂₁ hk₃₂ hr₀ hr₀_sq
      hbnd_dyn (hmax t₁ ht₁_mem1).1 hs
    have hq_t₁ : qHat t₁ = 1 := hq_bnd t₁ ht₁_mem2
    have hq_t₂ : qHat t₂ = 1 := hq_bnd t₂ ht₂_mem2
    have hmin := (minArc_trajectory_iff ht₂).mp ⟨hm2, hq_t₂, hmin_dyn⟩
    have hph : |-(r₀ * ξ₂) / 2 + C₀| < Real.pi / 2 := by
      simpa only [t₁, t₂, add_sub_cancel_left] using (hbnd t₂ ht₂_mem2).2.1
    rw [forall_fin_four]; refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [transcribedPhi_zero, transcribedPhi1_apply, Fin.isValue, Matrix.cons_val_zero]
      have hq1_max := (hmax t₁ ht₁_mem1).2; rw [hq_t₁] at hq1_max
      simp only [maxArcCharge_apply, t₁] at hq1_max; linarith
    · simp only [transcribedPhi_one, transcribedPhi2_apply, Fin.isValue, Matrix.cons_val]
      have hqf_min := (hmin 1 (Set.right_mem_Icc.mpr ht₂.le)).2; rw [hq1] at hqf_min
      simp only [minArcCharge_apply] at hqf_min
      rw [show (1 : ℝ) - t₂ = ξ₃ by dsimp [t₂]; linarith] at hqf_min; linarith
    · simp only [transcribedPhi_two, transcribedPhi3_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hden : 1 + Real.tan (r₀ * ξ₂ / 2) * (f₁ * m₀ + f₂ * ξ₁ + f₃) ≠ 0 := by
        rw [← htan_c0]
        refine one_add_tan_mul_ne_zero_of_phase hcos_half hc0_mem ?_
        rw [show C₀ - r₀ * ξ₂ / 2 = -(r₀ * ξ₂) / 2 + C₀ by ring]
        exact abs_lt.mp hph
      have hz_bnd := (hbnd t₂ ht₂_mem2).2.2.1; rw [hm2] at hz_bnd
      have hrat := bndArcMass_eq_rational_tan (t₁ := ξ₁) (ξ₁ := ξ₁) (ξ₂ := ξ₂)
        hk₃₂ hr₀ hcos_half hden
      rw [hz_bnd, hrat]; ring
    · simp only [transcribedPhi_three, transcribedPhi4_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; linarith
  · intro hphi
    rw [forall_fin_four] at hphi
    rcases hphi with ⟨hphi1, hphi2, hphi3, hphi4⟩
    simp only [transcribedPhi_three, transcribedPhi4_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hphi4
    have hsum : ξ₁ + ξ₂ + ξ₃ = 1 := by linarith
    have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
    have ht₂ : t₂ < 1 := by dsimp [t₂]; linarith
    have hphase_all : ∀ t ∈ Set.Icc t₁ t₂, |-(r₀ * (t - t₁)) / 2 + C₀| < Real.pi / 2 :=
      abs_sub_add_arctan_lt_pi_div_two hcos_bnd
    have hph : |-(r₀ * ξ₂) / 2 + C₀| < Real.pi / 2 := by
      simpa only [t₁, t₂, add_sub_cancel_left] using
        hphase_all t₂ (Set.right_mem_Icc.mpr ht₁₂.le)
    simp only [transcribedPhi_zero, transcribedPhi1_apply, Fin.isValue,
      Matrix.cons_val_zero] at hphi1
    have hq_t₁_eq : maxArcCharge h₁₃ h₁₂ h₁₁ q₀ t₁ = 1 := by
      simp only [maxArcCharge_apply, t₁]; linarith
    simp only [transcribedPhi_one, transcribedPhi2_apply, Fin.isValue, Matrix.cons_val] at hphi2
    have hqf_eq : minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ 1 = qf := by
      simp only [minArcCharge_apply]
      rw [show (1 : ℝ) - t₂ = ξ₃ by dsimp [t₂]; linarith]; linarith
    simp only [transcribedPhi_two, transcribedPhi3_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hphi3
    have hden : 1 + Real.tan (r₀ * ξ₂ / 2) * (f₁ * m₀ + f₂ * ξ₁ + f₃) ≠ 0 := by
      rw [← htan_c0]
      refine one_add_tan_mul_ne_zero_of_phase hcos_half hc0_mem ?_
      rw [show C₀ - r₀ * ξ₂ / 2 = -(r₀ * ξ₂) / 2 + C₀ by ring]
      exact abs_lt.mp hph
    have hrat := bndArcMass_eq_rational_tan (t₁ := ξ₁) (ξ₁ := ξ₁) (ξ₂ := ξ₂)
      hk₃₂ hr₀ hcos_half hden
    have hz_eq : z = bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t₂ := by
      dsimp only [t₁, t₂]; rw [hrat]; linarith
    let mHat := threeArcPiece t₁ t₂
      (maxArcMass m₀ k₁₁ k₁₀) (bndArcMass k₃₁ k₃₂ r₀ t₁ m₁) (minArcMass z k₁₀ t₂)
    let qHat := threeArcPiece t₁ t₂
      (maxArcCharge h₁₃ h₁₂ h₁₁ q₀) (fun _ ↦ 1) (minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂)
    have hm_eq_max : ∀ t ∈ Set.Icc 0 t₁,
        mHat t = maxArcMass m₀ k₁₁ k₁₀ t ∧ qHat t = maxArcCharge h₁₃ h₁₂ h₁₁ q₀ t :=
      fun t ht ↦ ⟨threeArcPiece_left ht.2, threeArcPiece_left ht.2⟩
    have hm_eq_bnd : ∀ t ∈ Set.Icc t₁ t₂,
        mHat t = bndArcMass k₃₁ k₃₂ r₀ t₁ m₁ t ∧ qHat t = 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ⟨by dsimp only [mHat]; rw [threeArcPiece_left le_rfl, bndArcMass_self hk₃₂ hr₀],
          by dsimp only [qHat]; rw [threeArcPiece_left le_rfl, hq_t₁_eq]⟩
      · exact ⟨threeArcPiece_mid hgt ht.2, threeArcPiece_mid hgt ht.2⟩
    have hm_eq_min : ∀ t ∈ Set.Icc t₂ 1,
        mHat t = minArcMass z k₁₀ t₂ t ∧
          qHat t = minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z t₂ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ⟨by dsimp only [mHat]; rw [threeArcPiece_mid ht₁₂ le_rfl, ← hz_eq,
            minArcMass_apply]; ring,
          by dsimp only [qHat]; rw [threeArcPiece_mid ht₁₂ le_rfl, minArcCharge_apply]; ring⟩
      · exact ⟨threeArcPiece_right (ht₁₂.trans hgt) hgt,
          threeArcPiece_right (ht₁₂.trans hgt) hgt⟩
    have hmax_iff := (maxArc_trajectory_iff hξ₁).mpr hm_eq_max
    have hmin_iff := (minArc_trajectory_iff (k₁₁ := k₁₁) (k₂₁ := k₂₁) ht₂).mpr hm_eq_min
    have hq1_val : qHat 1 = qf := by
      rw [(hm_eq_min 1 (Set.right_mem_Icc.mpr ht₂.le)).2, hqf_eq]
    have hbnd_dyn : IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) := by
      have hbnd_sol := (isScaledPowerAllocationOn_def (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃
        _ _ _).mp (isScaledPowerAllocationOn_bndArc_of_sq (t₁ := t₁) (t₂ := t₂) (m₁ := m₁)
          hk₂₁ hk₃₂ hr₀_sq hphase_all)
      rw [isScaledPowerAllocationOn_def]; intro t ht; refine ⟨?_, ?_⟩
      · have h1 := (hbnd_sol t ht).1; rw [← (hm_eq_bnd t ht).1] at h1
        exact h1.congr (fun u hu ↦ (hm_eq_bnd u hu).1) (hm_eq_bnd t ht).1
      · have h2 := (hbnd_sol t ht).2; rw [← (hm_eq_bnd t ht).1] at h2
        exact h2.congr (fun u hu ↦ (hm_eq_bnd u hu).2) (hm_eq_bnd t ht).2
    exact ⟨mHat, qHat, hmax_iff.1, hmax_iff.2.1, hq1_val, hmin_iff.1, hsum,
      fun t ht ↦ (hm_eq_bnd t ht).2, hmax_iff.2.2, hbnd_dyn, hmin_iff.2.2⟩

private lemma arctan_sub_ge_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / (1 + b ^ 2) ≤ Real.arctan b - Real.arctan a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan _ hlt
    (fun x _ ↦ (Real.hasDerivAt_arctan x).continuousAt.continuousWithinAt)
    (fun x _ ↦ Real.hasDerivAt_arctan x)
  have hbound : 1 / (1 + b ^ 2) ≤ 1 / (1 + c ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [ha, hc.1, hc.2])
  rwa [hslope, le_div_iff₀ (sub_pos.mpr hlt), one_div_mul_eq_div] at hbound

private lemma threeArc_witness_of_coeffs
    (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ k₃₀ k₃₁ k₃₂ r₀ : ℝ)
    (hk₁₁ : k₁₁ = -28 / 75) (hk₁₀ : k₁₀ = -2 / 15) (hk₂₁ : k₂₁ = 14000 / 4617)
    (hk₂₀ : k₂₀ = -3136140037 / 1221696000) (hk₂₂ : k₂₂ = -11881 / 921120)
    (hk₂₃ : k₂₃ = -273263 / 1105344) (hk₃₀_eq : k₃₀ = bndK30 k₁₁ k₁₀ k₂₁ k₂₀)
    (hk₃₁_eq : k₃₁ = bndK31 k₁₁ k₂₁ k₂₃) (hk₃₂_eq : k₃₂ = bndK32 k₁₁ k₂₁ k₂₂)
    (hr₀_eq : r₀ = bndR0 k₃₀ k₃₁ k₃₂) :
    ∃ (m₀ q₀ qf t₁ t₂ z : ℝ) (mHat qHat : ℝ → ℝ),
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧ k₂₁ ≠ 0 ∧ k₃₂ ≠ 0 ∧ 0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 ∧
      Real.cos (r₀ * (t₂ - t₁) / 2) ≠ 0 ∧
      ContinuousOn mHat (Set.Icc 0 1) ∧ ContinuousOn qHat (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, 0 ≤ mHat t ∧ mHat t ≤ 1 ∧ 0 ≤ qHat t ∧ qHat t ≤ 1) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        0 ≤ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) ∧
          boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) ≤ 1) ∧
      mHat 0 = m₀ ∧ qHat 0 = q₀ ∧ mHat t₂ = z ∧ qHat 1 = qf ∧
      IsScaledPowerAllocationOn (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 1) ∧
      IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) ∧
      (∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0) ∧
      IsScaledPowerAllocationOn (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 0) ∧
      (∀ i,
        transcribedPhi
          (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
          (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀
          (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃) k₂₀ k₂₂ k₂₃ qf r₀
          (bndF1 k₃₂ r₀) (bndF2 k₁₁ k₁₀ k₃₂ r₀) (bndF3 k₃₁ r₀) k₃₁ k₃₂ m₀
          i (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z]) = 0) ∧
      -mHat 1 = transcribedObj k₁₀ (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z]) := by
  classical
  let h₁₃ := maxArcH13 k₁₁ k₁₀ k₂₂
  let h₁₂ := maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ 1
  let h₁₁ := maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ 1
  let g₁₃ := minArcG13 k₁₀ k₂₂
  let g₁₂ := minArcG12 k₁₀ k₂₂
  let g₁₁ := minArcG11 k₁₀ k₂₃
  obtain ⟨q₀, hq₀_def⟩ : ∃ x : ℝ, x = 1 - (h₁₃ * (1 / 5) ^ 3 + h₁₂ * (1 / 5) ^ 2 + h₁₁ * (1 / 5)) :=
    ⟨_, rfl⟩
  obtain ⟨m₁, hm₁_def⟩ : ∃ x, x = maxArcMass 1 k₁₁ k₁₀ (1 / 5) := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ x, x = bndArcMass k₃₁ k₃₂ r₀ (1 / 5) m₁ (4 / 5) := ⟨_, rfl⟩
  obtain ⟨qf, hqf_def⟩ : ∃ x, x = minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z (4 / 5) 1 := ⟨_, rfl⟩
  have hk₃₀ : k₃₀ = 762519946327 / 1696800000000 := by
    rw [hk₃₀_eq, bndK30_apply, hk₁₁, hk₁₀, hk₂₁, hk₂₀]; norm_num
  have hk₃₁ : k₃₁ = 2459367 / 80800000 := by rw [hk₃₁_eq, bndK31_apply, hk₁₁, hk₂₁, hk₂₃]; norm_num
  have hk₃₂ : k₃₂ = 320787 / 202000000 := by rw [hk₃₂_eq, bndK32_apply, hk₁₁, hk₂₁, hk₂₂]; norm_num
  have hk₂₁_ne : k₂₁ ≠ 0 := by rw [hk₂₁]; norm_num
  have hk₃₂_pos : 0 < k₃₂ := by rw [hk₃₂]; norm_num
  have hdisc_val : 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 = 133125214923 / 69042968750000 := by
    rw [hk₃₀, hk₃₁, hk₃₂]; norm_num
  have hdisc : 0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 := by rw [hdisc_val]; norm_num
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq, bndR0_apply]; exact Real.sqrt_pos.mpr hdisc
  have hr₀_sq : r₀ ^ 2 = 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 := by
    rw [hr₀_eq, bndR0_apply]; exact Real.sq_sqrt hdisc.le
  have hr₀_lo : (438 / 10000 : ℝ) < r₀ := by
    rw [hr₀_eq, bndR0_apply, hdisc_val]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr₀_hi : r₀ < 440 / 10000 := by
    rw [hr₀_eq, bndR0_apply, hdisc_val]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hm₁_val : m₁ = 674 / 750 := by rw [hm₁_def, maxArcMass_apply, hk₁₁, hk₁₀]; norm_num
  have hh₁₃ : h₁₃ = -11881 * 38 ^ 2 / (3 * 921120 * 75 ^ 2) := by
    simp only [h₁₃, maxArcH13_apply, hk₁₁, hk₁₀, hk₂₂]; norm_num
  have hh₁₂ : h₁₂ = (-11881 / 921120 - 273263 / (2 * 1105344)) * (-38 / 75) := by
    simp only [h₁₂, maxArcH12_apply, hk₁₁, hk₁₀, hk₂₂, hk₂₃]; norm_num
  have hh₁₁ :
      h₁₁ = 14000 / 4617 - 3136140037 / 1221696000 - 11881 / 921120 - 273263 / 1105344 := by
    simp only [h₁₁, maxArcH11_apply, hk₂₁, hk₂₀, hk₂₂, hk₂₃]; norm_num
  have hq₀_bounds : 9 / 10 < q₀ ∧ q₀ < 1 := by
    rw [hq₀_def, hh₁₃, hh₁₂, hh₁₁]; constructor <;> norm_num
  obtain ⟨u₀, hu₀_def⟩ : ∃ x, x = (2 * k₃₂ * (4 / 10) + k₃₁) / r₀ := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁_def⟩ : ∃ x, x = (2 * k₃₂ * m₁ + k₃₁) / r₀ := ⟨_, rfl⟩
  have hu₀_pos : 0 < u₀ := by rw [hu₀_def, lt_div_iff₀ hr₀_pos, hk₃₂, hk₃₁]; norm_num
  have hu₁_hi : u₁ < 77 / 100 := by
    rw [hu₁_def, div_lt_iff₀ hr₀_pos, hk₃₂, hk₃₁, hm₁_val]; nlinarith only [hr₀_lo]
  have hu₁_sub : 24 / 1000 < u₁ - u₀ := by
    have hnum : u₁ - u₀ = 2 * k₃₂ * (m₁ - 4 / 10) / r₀ := by rw [hu₁_def, hu₀_def]; ring
    rw [hnum, lt_div_iff₀ hr₀_pos, hk₃₂, hm₁_val]; nlinarith only [hr₀_hi]
  have hmvt := arctan_sub_ge_of_nonneg hu₀_pos.le (by linarith only [hu₁_sub] : u₀ ≤ u₁)
  have hu₁_pos : 0 < u₁ := by linarith only [hu₀_pos, hu₁_sub]
  have hmvt_num : r₀ * (4 / 5 - 1 / 5) / 2 < Real.arctan u₁ - Real.arctan u₀ := by
    have hstep1 : r₀ * (4 / 5 - 1 / 5) / 2 < 14 / 1000 := by linarith only [hr₀_hi]
    have hstep2 : (14 / 1000 : ℝ) < (u₁ - u₀) / (1 + u₁ ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hsq : u₁ ^ 2 < (77 / 100 : ℝ) ^ 2 := by nlinarith only [hu₁_pos, hu₁_hi]
      nlinarith only [hu₁_sub, hsq]
    linarith only [hstep1, hstep2, hmvt]
  have hC₀_lt : bndPhaseC0 k₃₁ k₃₂ r₀ m₁ < Real.pi / 2 := by
    rw [bndPhaseC0_apply]; exact Real.arctan_lt_pi_div_two _
  have hphase_pos : Real.arctan u₀ < -(r₀ * (4 / 5 - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by
    rw [show bndPhaseC0 k₃₁ k₃₂ r₀ m₁ = Real.arctan u₁ by rw [bndPhaseC0_apply, hu₁_def]]
    linarith only [hmvt_num]
  have harctan_u₀_pos : 0 < Real.arctan u₀ := Real.arctan_pos.mpr hu₀_pos
  have hphase_t₂_mem : -(r₀ * (4 / 5 - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith only [Real.pi_pos, harctan_u₀_pos, hphase_pos],
      lt_trans (by linarith only [hr₀_pos]) hC₀_lt⟩
  have hcos_half : Real.cos (r₀ * (4 / 5 - 1 / 5) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hr₀_pos],
      by linarith only [hr₀_hi, Real.pi_gt_three]⟩).ne'
  have hphase_all : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (4 / 5),
      -(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    have hphase_lo : Real.arctan u₀ < -(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by
      linarith only [hphase_pos,
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 (1 / 5)) hr₀_pos.le]
    have hphase_hi : -(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ ≤
        bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by
      linarith only [div_nonneg (mul_nonneg hr₀_pos.le (sub_nonneg.mpr ht.1))
        (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨by linarith only [Real.pi_pos, harctan_u₀_pos, hphase_lo],
      lt_of_le_of_lt hphase_hi hC₀_lt⟩
  have hcos_bnd : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (4 / 5),
      Real.cos (-(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ≠ 0 :=
    fun t ht ↦ (Real.cos_pos_of_mem_Ioo (hphase_all t ht)).ne'
  have hbnd_tan_bounds : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (4 / 5),
      4 / 10 ≤ bndArcMass k₃₁ k₃₂ r₀ (1 / 5) m₁ t ∧ bndArcMass k₃₁ k₃₂ r₀ (1 / 5) m₁ t ≤ m₁ := by
    intro t ht
    have hmem_t := hphase_all t ht
    have hphase_lo : Real.arctan u₀ < -(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by
      linarith only [hphase_pos,
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 (1 / 5)) hr₀_pos.le]
    have hphase_hi : -(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ ≤
        bndPhaseC0 k₃₁ k₃₂ r₀ m₁ := by
      linarith only [div_nonneg (mul_nonneg hr₀_pos.le (sub_nonneg.mpr ht.1))
        (by norm_num : (0 : ℝ) ≤ 2)]
    have htan_lo : u₀ < Real.tan (-(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) := by
      have h := Real.strictMonoOn_tan ⟨by linarith only [Real.pi_pos, harctan_u₀_pos],
        by linarith only [hphase_lo, hmem_t.2]⟩ hmem_t hphase_lo
      rwa [Real.tan_arctan] at h
    have htan_hi : Real.tan (-(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁) ≤ u₁ := by
      calc Real.tan (-(r₀ * (t - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁)
          ≤ Real.tan (bndPhaseC0 k₃₁ k₃₂ r₀ m₁) := Real.strictMonoOn_tan.monotoneOn hmem_t
            ⟨by linarith only [Real.pi_pos, hmem_t.1, hphase_hi], hC₀_lt⟩ hphase_hi
        _ = u₁ := by rw [bndPhaseC0_apply, Real.tan_arctan, ← hu₁_def]
    constructor
    · rw [bndArcMass_def, le_div_iff₀ (by positivity)]
      rw [hu₀_def, div_lt_iff₀ hr₀_pos] at htan_lo; linarith only [htan_lo]
    · rw [bndArcMass_def, div_le_iff₀ (by positivity)]
      rw [hu₁_def, le_div_iff₀ hr₀_pos] at htan_hi; linarith only [htan_hi]
  have hz_bounds : 4 / 10 ≤ z ∧ z ≤ m₁ := by
    rw [hz_def]; exact hbnd_tan_bounds (4 / 5) ⟨by norm_num, le_rfl⟩
  have hphi : ∀ i,
      transcribedPhi h₁₃ h₁₂ h₁₁ q₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀
          (bndF1 k₃₂ r₀) (bndF2 k₁₁ k₁₀ k₃₂ r₀) (bndF3 k₃₁ r₀) k₃₁ k₃₂ 1
          i (WithLp.toLp 2 ![1 / 5, 4 / 5 - 1 / 5, 1 - 4 / 5, z]) = 0 := by
    rw [forall_fin_four]; refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [transcribedPhi_zero, transcribedPhi1_apply, Fin.isValue, Matrix.cons_val_zero]
      rw [hq₀_def]; ring
    · simp only [transcribedPhi_one, transcribedPhi2_apply, Fin.isValue, Matrix.cons_val]
      rw [hqf_def, minArcCharge_apply]; ring
    · simp only [transcribedPhi_two, transcribedPhi3_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hden : 1 + Real.tan (r₀ * (4 / 5 - 1 / 5) / 2) *
          (bndF1 k₃₂ r₀ * 1 + bndF2 k₁₁ k₁₀ k₃₂ r₀ * (1 / 5) + bndF3 k₃₁ r₀) ≠ 0 := by
        have htan_c0 : Real.tan (bndPhaseC0 k₃₁ k₃₂ r₀ m₁) =
            bndF1 k₃₂ r₀ * 1 + bndF2 k₁₁ k₁₀ k₃₂ r₀ * (1 / 5) + bndF3 k₃₁ r₀ := by
          simp only [bndPhaseC0_apply, Real.tan_arctan, hm₁_def, maxArcMass_apply,
            bndF1_apply, bndF2_apply, bndF3_apply]; field_simp [hr₀_pos.ne']
        rw [← htan_c0]
        refine one_add_tan_mul_ne_zero_of_phase hcos_half
          (by rw [bndPhaseC0_apply]; exact Real.arctan_mem_Ioo _) ?_
        rw [show bndPhaseC0 k₃₁ k₃₂ r₀ m₁ - r₀ * (4 / 5 - 1 / 5) / 2 =
          -(r₀ * (4 / 5 - 1 / 5)) / 2 + bndPhaseC0 k₃₁ k₃₂ r₀ m₁ by ring]
        exact hphase_t₂_mem
      have hrat := bndArcMass_eq_rational_tan (t₁ := 1 / 5) (ξ₁ := 1 / 5) (ξ₂ := 4 / 5 - 1 / 5)
        hk₃₂_pos.ne' hr₀_pos.ne' hcos_half hden
      rw [show (1 / 5 : ℝ) + (4 / 5 - 1 / 5) = 4 / 5 by norm_num, ← hm₁_def, ← hz_def] at hrat
      rw [hrat]; ring
    · simp only [transcribedPhi_three, transcribedPhi4_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
  obtain ⟨mHat, qHat, hm0, hq0, hq1, hm2, _, hq_bnd, hmax_dyn, hbnd_dyn, hmin_dyn⟩ :=
    (exists_threeArc_trajectory_iff_transcribedPhi_eq_zero
      (k₁₁ := k₁₁) (k₁₀ := k₁₀) (k₂₁ := k₂₁) (k₂₀ := k₂₀) (k₂₂ := k₂₂) (k₂₃ := k₂₃)
      (m₀ := 1) (q₀ := q₀) (qf := qf)
      (ξ₁ := 1 / 5) (ξ₂ := 4 / 5 - 1 / 5) (ξ₃ := 1 - 4 / 5) (z := z) (r₀ := r₀)
      (by norm_num) (by norm_num) (by norm_num) hk₂₁_ne
      (by rw [← hk₃₂_eq]; exact hk₃₂_pos.ne') hr₀_pos.ne'
      (by rw [← hk₃₀_eq, ← hk₃₁_eq, ← hk₃₂_eq]; exact hr₀_sq) hcos_half
      (by simpa only [← hk₃₁_eq, ← hk₃₂_eq, ← hm₁_def, show (1 / 5 : ℝ) + (4 / 5 - 1 / 5) = 4 / 5
        by norm_num] using hcos_bnd)).mpr
      (by simpa only [← hk₃₀_eq, ← hk₃₁_eq, ← hk₃₂_eq] using hphi)
  rw [show (1 / 5 : ℝ) + (4 / 5 - 1 / 5) = 4 / 5 by norm_num] at hm2 hq_bnd hbnd_dyn hmin_dyn
  have hm_eq_max := (maxArc_trajectory_iff (by norm_num : (0 : ℝ) < 1 / 5)).mp
    ⟨hm0, hq0, hmax_dyn⟩
  have hs : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (4 / 5), scaledStateConstraint (qHat t) = 0 :=
    fun t ht ↦ (scaledStateConstraint_eq_zero_iff (qHat t)).mpr (hq_bnd t ht)
  have hm_eq_bnd_full := eq_bndArcMass_of_isScaledPowerAllocationOn_of_sq
    (by norm_num : (1 / 5 : ℝ) < 4 / 5) hk₂₁_ne (by rw [← hk₃₂_eq]; exact hk₃₂_pos.ne')
    hr₀_pos.ne' (by rw [← hk₃₀_eq, ← hk₃₁_eq, ← hk₃₂_eq]; exact hr₀_sq) hbnd_dyn
    (by simpa only [hm₁_def] using (hm_eq_max (1 / 5) ⟨by norm_num, le_rfl⟩).1) hs
  have hm_eq_bnd : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (4 / 5),
      mHat t = bndArcMass k₃₁ k₃₂ r₀ (1 / 5) m₁ t ∧ qHat t = 1 := fun t ht ↦ by
    have h := hm_eq_bnd_full t ht
    simpa only [← hk₃₁_eq, ← hk₃₂_eq, ← hm₁_def] using h.2.2
  have hm_eq_min := (minArc_trajectory_iff (by norm_num : (4 / 5 : ℝ) < 1)).mp
    ⟨hm2, hq_bnd (4 / 5) ⟨by norm_num, le_rfl⟩, hmin_dyn⟩
  have hcont := continuousOn_Icc_threeArc (by norm_num) (by norm_num) (by norm_num)
    ((isScaledPowerAllocationOn_def (Set.Icc 0 (1 / 5)) _ _ _ _ _ _ _ _ _).mp hmax_dyn)
    ((isScaledPowerAllocationOn_def (Set.Icc (1 / 5) (4 / 5)) _ _ _ _ _ _ _ _ _).mp hbnd_dyn)
    ((isScaledPowerAllocationOn_def (Set.Icc (4 / 5) 1) _ _ _ _ _ _ _ _ _).mp hmin_dyn)
  have hstate_bounds :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mHat t ∧ mHat t ≤ 1 ∧ 0 ≤ qHat t ∧ qHat t ≤ 1 := by
    intro t ht
    rcases le_or_gt t (1 / 5) with ht_1 | h1_t
    · have hq_lo : q₀ ≤ maxArcCharge h₁₃ h₁₂ h₁₁ q₀ t := by
        rw [maxArcCharge_apply, show h₁₃ * t ^ 3 + h₁₂ * t ^ 2 + h₁₁ * t + q₀ =
          q₀ + t * (h₁₁ + t * (h₁₂ + t * h₁₃)) by ring, hh₁₃, hh₁₂, hh₁₁]
        have hq1_bound : 0 ≤ (-11881 / 921120 - 273263 / (2 * 1105344)) * (-38 / 75) +
            t * (-11881 * 38 ^ 2 / (3 * 921120 * 75 ^ 2)) := by nlinarith only [ht.1, ht_1]
        have hq2_bound : 0 ≤ 14000 / 4617 - 3136140037 / 1221696000 - 11881 / 921120 -
            273263 / 1105344 + t * ((-11881 / 921120 - 273263 / (2 * 1105344)) * (-38 / 75) +
              t * (-11881 * 38 ^ 2 / (3 * 921120 * 75 ^ 2))) := by
          nlinarith only [ht.1, hq1_bound]
        linarith only [mul_nonneg ht.1 hq2_bound]
      have hq_hi : maxArcCharge h₁₃ h₁₂ h₁₁ q₀ t ≤ 1 := by
        have hdiff : 1 - maxArcCharge h₁₃ h₁₂ h₁₁ q₀ t = (1 / 5 - t) *
            (h₁₃ * ((1 / 5) ^ 2 + 1 / 5 * t + t ^ 2) + h₁₂ * (1 / 5 + t) + h₁₁) := by
          simp only [maxArcCharge_apply, hq₀_def]; ring
        have hpos : 0 ≤ h₁₃ * ((1 / 5) ^ 2 + 1 / 5 * t + t ^ 2) + h₁₂ * (1 / 5 + t) + h₁₁ := by
          rw [hh₁₃, hh₁₂, hh₁₁]; nlinarith only [ht.1, ht_1]
        linarith only [hdiff, mul_nonneg (sub_nonneg.mpr ht_1) hpos]
      rw [(hm_eq_max t ⟨ht.1, ht_1⟩).1, (hm_eq_max t ⟨ht.1, ht_1⟩).2]
      refine ⟨?_, ?_, by linarith only [hq₀_bounds.1, hq_lo], hq_hi⟩
      · rw [maxArcMass_apply, hk₁₁, hk₁₀]; nlinarith only [ht.1, ht_1]
      · rw [maxArcMass_apply, hk₁₁, hk₁₀]; nlinarith only [ht.1, ht_1]
    · rcases le_or_gt t (4 / 5) with ht_2 | h2_t
      · have hm_b := hbnd_tan_bounds t ⟨h1_t.le, ht_2⟩
        rw [← (hm_eq_bnd t ⟨h1_t.le, ht_2⟩).1, hm₁_val] at hm_b
        rw [(hm_eq_bnd t ⟨h1_t.le, ht_2⟩).2]
        exact ⟨by linarith only [hm_b.1], by linarith only [hm_b.2], by norm_num, by norm_num⟩
      · have hq_b : 0 ≤ minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z (4 / 5) t ∧
            minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z (4 / 5) t ≤ 1 := by
          simp only [minArcCharge_apply, g₁₃, g₁₂, g₁₁, minArcG13_apply, minArcG12_apply,
            minArcG11_apply, hk₁₀, hk₂₀, hk₂₂, hk₂₃]
          have hδ0 : 0 ≤ t - 4 / 5 := by linarith only [h2_t]
          have hδ1 : 0 ≤ 1 / 5 - (t - 4 / 5) := by linarith only [ht.2]
          have hz_lo : 0 ≤ z - 4 / 10 := by linarith only [hz_bounds.1]
          have hz_hi : 0 ≤ 1 - z := by linarith only [hz_bounds.2, hm₁_val]
          constructor <;> nlinarith only [mul_nonneg hδ0 hδ1, mul_nonneg hz_lo hz_hi,
            hδ0, hδ1, hz_lo, hz_hi]
        rw [(hm_eq_min t ⟨h2_t.le, ht.2⟩).1, (hm_eq_min t ⟨h2_t.le, ht.2⟩).2]
        refine ⟨?_, ?_, hq_b.1, hq_b.2⟩
        · rw [minArcMass_apply, hk₁₀]; nlinarith only [hz_bounds.1, h2_t, ht.2]
        · rw [minArcMass_apply, hk₁₀]; nlinarith only [hz_bounds.2, hm₁_val, h2_t, ht.2]
  have hctrl_bounds : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (4 / 5),
      0 ≤ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) ∧
        boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) ≤ 1 := by
    intro t ht; have hm_b := hbnd_tan_bounds t ht
    rw [← (hm_eq_bnd t ht).1, hm₁_val] at hm_b
    simp only [boundaryArcControl_apply, hk₂₁, hk₂₀, hk₂₂, hk₂₃]
    constructor <;> nlinarith only [hm_b.1, hm_b.2]
  exact ⟨1, q₀, qf, 1 / 5, 4 / 5, z, mHat, qHat, by norm_num, by norm_num, by norm_num,
    hk₂₁_ne, hk₃₂_pos.ne', hdisc, hcos_half, hcont.1, hcont.2, hstate_bounds, hctrl_bounds,
    hm0, hq0, hm2, hq1, hmax_dyn, hbnd_dyn, hs, hmin_dyn, hphi,
    threeArc_terminal_obj_eq (by norm_num) hm2 (hq_bnd (4 / 5) ⟨by norm_num, le_rfl⟩)
      hmin_dyn⟩

/-- Non-degenerate physical conceptual-HEA cruise witness for the full three-arc transcription. -/
theorem exists_phys_threeArc_transcription_witness :
    ∃ (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax t₀ tf a₁ b₁ a₂ : ℝ)
      (m₀ q₀ qf t₁ t₂ z : ℝ) (mHat qHat : ℝ → ℝ),
      0 < ρ ∧ 0 < S ∧ 0 ≤ cD0 ∧ 0 < K ∧ 0 < g ∧ 0 < v ∧
      0 < ηp ∧ 0 < ηm ∧ 0 < U ∧ 0 < pEmax ∧ 0 < c₀ ∧ 0 < c₁ ∧
      τMin < τMax ∧ t₀ < tf ∧ 0 < a₁ ∧ 0 < a₂ ∧
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
      let k₁₁ := physK11 a₁ t₀ tf c₁ pEmax τMin τMax
      let k₁₀ := physK10 a₁ t₀ tf c₀ c₁ pEmax τMin
      let k₂₁ := physK21 a₂ t₀ tf ηm U pEmax τMin τMax
      let k₂₀ := physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin
      let k₂₂ := physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U
      let k₂₃ := physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U
      let k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
      let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
      let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
      let r₀ := bndR0 k₃₀ k₃₁ k₃₂
      k₂₁ ≠ 0 ∧ k₃₂ ≠ 0 ∧ 0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 ∧
      Real.cos (r₀ * (t₂ - t₁) / 2) ≠ 0 ∧
      ContinuousOn mHat (Set.Icc 0 1) ∧ ContinuousOn qHat (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, 0 ≤ mHat t ∧ mHat t ≤ 1 ∧ 0 ≤ qHat t ∧ qHat t ≤ 1) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        0 ≤ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) ∧
          boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) ≤ 1) ∧
      mHat 0 = m₀ ∧ qHat 0 = q₀ ∧ mHat t₂ = z ∧ qHat 1 = qf ∧
      IsScaledPowerAllocationOn (Set.Icc 0 t₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 1) ∧
      IsScaledPowerAllocationOn (Set.Icc t₁ t₂) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
        (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) ∧
      (∀ t ∈ Set.Icc t₁ t₂, scaledStateConstraint (qHat t) = 0) ∧
      IsScaledPowerAllocationOn (Set.Icc t₂ 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat (fun _ ↦ 0) ∧
      (∀ i,
        transcribedPhi
          (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
          (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀
          (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃)
          k₂₀ k₂₂ k₂₃ qf r₀
          (bndF1 k₃₂ r₀) (bndF2 k₁₁ k₁₀ k₃₂ r₀) (bndF3 k₃₁ r₀) k₃₁ k₃₂ m₀
          i (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z]) = 0) ∧
      -mHat 1 = transcribedObj k₁₀ (WithLp.toLp 2 ![t₁, t₂ - t₁, 1 - t₂, z]) := by
  obtain ⟨m₀, q₀, qf, t₁, t₂, z, mHat, qHat, hw⟩ := threeArc_witness_of_coeffs
    (physK11 (1 / 600) 0 4000 (1 / 10000000) 560000 0 1)
    (physK10 (1 / 600) 0 4000 (2 / 100) (1 / 10000000) 560000 0)
    (physK21 (1 / 1440000) 0 4000 (95 / 100) 540 560000 0 1)
    (physK20 (1 / 600) (-575 / 60) (1 / 1440000) 0 4000 (909 / 1000) 32 (24 / 1000)
      (56 / 1000) (981 / 100) 80 (7 / 10) (95 / 100) 540 560000 0)
    (physK22 (1 / 600) (1 / 1440000) 0 4000 (909 / 1000) 32 (56 / 1000) (981 / 100) 80
      (7 / 10) (95 / 100) 540)
    (physK23 (1 / 600) (-575 / 60) (1 / 1440000) 0 4000 (909 / 1000) 32 (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540)
    (bndK30 _ _ _ _) (bndK31 _ _ _) (bndK32 _ _ _) (bndR0 _ _ _)
    (by simp only [physK11_apply]; norm_num) (by simp only [physK10_apply]; norm_num)
    (by simp only [physK21_apply]; norm_num) (by simp only [physK20_apply]; norm_num)
    (by simp only [physK22_apply]; norm_num) (by simp only [physK23_apply]; norm_num)
    rfl rfl rfl rfl
  exact ⟨909 / 1000, 32, 24 / 1000, 56 / 1000, 981 / 100, 80, 7 / 10, 95 / 100, 540, 560000,
    2 / 100, 1 / 10000000, 0, 1, 0, 4000, 1 / 600, -575 / 60, 1 / 1440000, m₀, q₀, qf, t₁, t₂,
    z, mHat, qHat, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hw⟩

/-- Physical conceptual-HEA cruise instantiation of the pure existential ODE-to-NLP
transcription equivalence `exists_threeArc_trajectory_iff_transcribedPhi_eq_zero`. -/
theorem exists_phys_threeArc_transcription_iff :
    ∃ (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax t₀ tf a₁ b₁ a₂ : ℝ)
      (m₀ q₀ qf ξ₁ ξ₂ ξ₃ z : ℝ),
      0 < ρ ∧ 0 < S ∧ 0 ≤ cD0 ∧ 0 < K ∧ 0 < g ∧ 0 < v ∧
      0 < ηp ∧ 0 < ηm ∧ 0 < U ∧ 0 < pEmax ∧ 0 < c₀ ∧ 0 < c₁ ∧
      τMin < τMax ∧ t₀ < tf ∧ 0 < a₁ ∧ 0 < a₂ ∧
      0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 < ξ₃ ∧
      let k₁₁ := physK11 a₁ t₀ tf c₁ pEmax τMin τMax
      let k₁₀ := physK10 a₁ t₀ tf c₀ c₁ pEmax τMin
      let k₂₁ := physK21 a₂ t₀ tf ηm U pEmax τMin τMax
      let k₂₀ := physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin
      let k₂₂ := physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U
      let k₂₃ := physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U
      let k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
      let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
      let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
      let r₀ := bndR0 k₃₀ k₃₁ k₃₂
      k₂₁ ≠ 0 ∧ k₃₂ ≠ 0 ∧ r₀ ≠ 0 ∧ r₀ ^ 2 = 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 ∧
      Real.cos (r₀ * ξ₂ / 2) ≠ 0 ∧
      (∀ t ∈ Set.Icc ξ₁ (ξ₁ + ξ₂),
        Real.cos
          (-(r₀ * (t - ξ₁)) / 2 +
            bndPhaseC0 k₃₁ k₃₂ r₀ (maxArcMass m₀ k₁₁ k₁₀ ξ₁)) ≠ 0) ∧
      ((∃ mHat qHat : ℝ → ℝ,
          mHat 0 = m₀ ∧ qHat 0 = q₀ ∧ qHat 1 = qf ∧ mHat (ξ₁ + ξ₂) = z ∧
          ξ₁ + ξ₂ + ξ₃ = 1 ∧
          (∀ t ∈ Set.Icc ξ₁ (ξ₁ + ξ₂), qHat t = 1) ∧
          IsScaledPowerAllocationOn (Set.Icc 0 ξ₁) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
            (fun _ ↦ 1) ∧
          IsScaledPowerAllocationOn (Set.Icc ξ₁ (ξ₁ + ξ₂)) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
            (fun t ↦ boundaryArcControl k₂₁ k₂₀ k₂₂ k₂₃ (mHat t)) ∧
          IsScaledPowerAllocationOn (Set.Icc (ξ₁ + ξ₂) 1) k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat
            (fun _ ↦ 0)) ↔
        (∀ i,
          transcribedPhi
            (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
            (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀
            (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃)
            k₂₀ k₂₂ k₂₃ qf r₀
            (bndF1 k₃₂ r₀) (bndF2 k₁₁ k₁₀ k₃₂ r₀) (bndF3 k₃₁ r₀) k₃₁ k₃₂ m₀
            i (WithLp.toLp 2 ![ξ₁, ξ₂, ξ₃, z]) = 0)) ∧
      (∀ i,
        transcribedPhi
          (maxArcH13 k₁₁ k₁₀ k₂₂) (maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ m₀)
          (maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ m₀) q₀
          (minArcG13 k₁₀ k₂₂) (minArcG12 k₁₀ k₂₂) (minArcG11 k₁₀ k₂₃)
          k₂₀ k₂₂ k₂₃ qf r₀
          (bndF1 k₃₂ r₀) (bndF2 k₁₁ k₁₀ k₃₂ r₀) (bndF3 k₃₁ r₀) k₃₁ k₃₂ m₀
          i (WithLp.toLp 2 ![ξ₁, ξ₂, ξ₃, z]) = 0) := by
  obtain ⟨ρ, S, cD0, K, g, v, ηp, ηm, U, pEmax, c₀, c₁, τMin, τMax, t₀, tf, a₁, b₁, a₂,
    m₀, q₀, qf, t₁, t₂, z, mHat, qHat, hρ, hS, hcD0, hK, hg, hv, hηp, hηm, hU, hpEmax, hc₀, hc₁,
    hτ, htf, ha₁, ha₂, ht₁, ht₁₂, ht₂, hk₂₁, hk₃₂, hdisc, hcos, _, _, _, _,
    hm0, hq0, hm2, hq1, hmax_dyn, hbnd_dyn, hs, hmin_dyn, hphi, _⟩ :=
    exists_phys_threeArc_transcription_witness
  set k₁₁ := physK11 a₁ t₀ tf c₁ pEmax τMin τMax
  set k₁₀ := physK10 a₁ t₀ tf c₀ c₁ pEmax τMin
  set k₂₁ := physK21 a₂ t₀ tf ηm U pEmax τMin τMax
  set k₂₀ := physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin
  set k₂₂ := physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U
  set k₂₃ := physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U
  set k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
  set k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
  set k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
  set r₀ := bndR0 k₃₀ k₃₁ k₃₂
  have hr₀_ne : r₀ ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  have hr₀_sq : r₀ ^ 2 = 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 := Real.sq_sqrt hdisc.le
  have hmax := (maxArc_trajectory_iff ht₁).mp ⟨hm0, hq0, hmax_dyn⟩
  have hbnd := eq_bndArcMass_of_isScaledPowerAllocationOn ht₁₂ hk₂₁ hk₃₂ hdisc hbnd_dyn
    (hmax t₁ (Set.right_mem_Icc.mpr ht₁.le)).1 hs
  have hcos_bnd : ∀ t ∈ Set.Icc t₁ (t₁ + (t₂ - t₁)),
      Real.cos
        (-(r₀ * (t - t₁)) / 2 +
          bndPhaseC0 k₃₁ k₃₂ r₀ (maxArcMass m₀ k₁₁ k₁₀ t₁)) ≠ 0 := by
    intro t ht
    rw [add_sub_cancel] at ht
    exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hbnd t ht).2.1)).ne'
  refine ⟨ρ, S, cD0, K, g, v, ηp, ηm, U, pEmax, c₀, c₁, τMin, τMax, t₀, tf, a₁, b₁, a₂,
    m₀, q₀, qf, t₁, t₂ - t₁, 1 - t₂, z, hρ, hS, hcD0, hK, hg, hv, hηp, hηm, hU, hpEmax, hc₀, hc₁,
    hτ, htf, ha₁, ha₂, ht₁, sub_pos.mpr ht₁₂, sub_pos.mpr ht₂, hk₂₁, hk₃₂, hr₀_ne, hr₀_sq,
    hcos, hcos_bnd, ?_, hphi⟩
  exact exists_threeArc_trajectory_iff_transcribedPhi_eq_zero ht₁ (sub_pos.mpr ht₁₂)
    (sub_pos.mpr ht₂) hk₂₁ hk₃₂ hr₀_ne hr₀_sq hcos hcos_bnd

end Dynamics

end Papers.arxiv_2208_08969

end

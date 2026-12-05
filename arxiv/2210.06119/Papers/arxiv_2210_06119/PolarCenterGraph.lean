/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06119.LocalCenterGraph

import PaperLib.Analysis.ODE.AnalyticFlow
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.Inverse

/-!
# Polar Morse Coordinates and Analytic `2π`-Periodic Invariant Cylinder

Polar Morse coordinates `(ρ, θ)` around `(p, q) = (0, 0)`, exact reparametrization of the
transformed vector field `transformedField κ` along polar curves, and implicit-function extraction
of the local real-analytic `2π`-periodic invariant cylinder `h_pol(ρ, θ)` for Murad Banaji,
Balázs Boros, and Josef Hofbauer, *The smallest bimolecular mass-action system with a vertical
Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.06119».polarP`, `Papers.«arxiv-2210.06119».polarQ`,
  `Papers.«arxiv-2210.06119».polarFreq`, `Papers.«arxiv-2210.06119».polarFieldR`: polar Morse
  coordinates and radial vector field.
- `Papers.«arxiv-2210.06119».hamiltonianH_polar`: Hamiltonian identity `H(p(ρ, θ), q(ρ, θ)) = ρ²/2`.
- `Papers.«arxiv-2210.06119».hasDerivAt_polarCurve_transformedField`: ODE reparametrization along
  `θ'(t) = polarFreq κ (q(ρ, θ(t)))`.
- `Papers.«arxiv-2210.06119».exists_polar_center_cylinder`: existence of the local real-analytic
  `2π`-periodic invariant cylinder `h_pol(ρ, θ)` near `ρ = 0`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Polar Morse coordinates `(ρ, θ)`, analytic flow tube on `[0, 2π]`, and `2π`-periodic invariant
    cylinder `h_pol(ρ, θ)` (`lines 113–126`): `polarP`, `polarQ`, `polarFreq`, `polarFieldR`,
    `hamiltonianH_polar`, `hasDerivAt_polarCurve_transformedField`,
    `exists_polar_center_cylinder`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped ContDiff Topology

namespace Papers.arxiv_2210_06119

/-! ## 1. Polar Morse Coordinates and Exact Reparametrization of the Transformed ODE -/

/-- Polar `p`-coordinate `p(ρ, θ) = (ρ cos θ) / √(κ_2)`. -/
noncomputable def polarP (κ : Fin 4 → ℝ) (ρ θ : ℝ) : ℝ :=
  (ρ * Real.cos θ) / Real.sqrt (κ 1)

theorem polarP_def (κ : Fin 4 → ℝ) (ρ θ : ℝ) :
    polarP κ ρ θ = (ρ * Real.cos θ) / Real.sqrt (κ 1) := rfl

/-- Polar `q`-coordinate `q(ρ, θ) = morseQInv ((ρ sin θ) / √(2 κ_4))`. -/
noncomputable def polarQ (κ : Fin 4 → ℝ) (morseQInv : ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3))

theorem polarQ_def (κ : Fin 4 → ℝ) (morseQInv : ℝ → ℝ) (ρ θ : ℝ) :
    polarQ κ morseQInv ρ θ = morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) := rfl

/-- Angular frequency `ω(q) = √(2 κ_2 κ_4) * (morseQ)'(q)` in Morse coordinates. -/
noncomputable def polarFreq (κ : Fin 4 → ℝ) (q : ℝ) : ℝ :=
  Real.sqrt (2 * κ 1 * κ 3) * deriv morseQ q

theorem polarFreq_def (κ : Fin 4 → ℝ) (q : ℝ) :
    polarFreq κ q = Real.sqrt (2 * κ 1 * κ 3) * deriv morseQ q := rfl

/-- Polar `r`-vector field `F_pol(ρ, θ, r) = (dr/dt) / ω(q(ρ, θ))`. -/
noncomputable def polarFieldR (κ : Fin 4 → ℝ) (morseQInv : ℝ → ℝ) (ρ θ r : ℝ) : ℝ :=
  transformedField κ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ, r] 2 /
    polarFreq κ (polarQ κ morseQInv ρ θ)

theorem polarFieldR_def (κ : Fin 4 → ℝ) (morseQInv : ℝ → ℝ) (ρ θ r : ℝ) :
    polarFieldR κ morseQInv ρ θ r =
      transformedField κ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ, r] 2 /
        polarFreq κ (polarQ κ morseQInv ρ θ) := rfl

private lemma morseQ_mul_deriv_eq_exp_sub_one {q : ℝ} (hq : 0 < potFactor q) :
    morseQ q * deriv morseQ q = Real.exp q - 1 := by
  have han : AnalyticAt ℝ morseQ q := analyticAt_morseQ_of_potFactor_pos hq
  have hd_m : HasDerivAt morseQ (deriv morseQ q) q := han.differentiableAt.hasDerivAt
  have hd_sq : HasDerivAt (fun u ↦ (morseQ u) ^ 2) (2 * morseQ q * deriv morseQ q) q :=
    (hd_m.pow 2).congr_deriv (by ring)
  have hev : (fun u ↦ (morseQ u) ^ 2) =ᶠ[𝓝 q] fun u ↦ 2 * (Real.exp u - u - 1) := by
    filter_upwards [(analyticOnNhd_potFactor q (mem_univ q)).continuousAt.eventually
      (Ioi_mem_nhds hq)] with u hu
    rw [morseQ_def, mul_pow, Real.sq_sqrt hu.le, sq_mul_potFactor u]
  have hd_rhs : HasDerivAt (fun u ↦ 2 * (Real.exp u - u - 1)) (2 * (Real.exp q - 1)) q :=
    (((Real.hasDerivAt_exp q).sub (hasDerivAt_id q)).sub (hasDerivAt_const q 1)).const_mul 2
      |>.congr_deriv (by ring)
  have heq := (hd_sq.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

theorem polarFreq_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hd : (1 / 2 : ℝ) < deriv morseQ q) :
    (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) < polarFreq κ q := by
  have h1 := hκ 1; have h3 := hκ 3
  have hsq : 0 < Real.sqrt (2 * κ 1 * κ 3) := by positivity
  dsimp [polarFreq]
  nlinarith

private lemma polarFreq_zero {κ : Fin 4 → ℝ} :
    polarFreq κ 0 = Real.sqrt (2 * κ 1 * κ 3) := by
  simp [polarFreq, hasDerivAt_morseQ_zero.deriv]

theorem polarFieldR_zero {κ : Fin 4 → ℝ} {morseQInv : ℝ → ℝ}
    (hm0 : morseQInv 0 = 0) (θ : ℝ) :
    polarFieldR κ morseQInv 0 θ 0 = 0 := by
  dsimp [polarFieldR, polarP, polarQ]
  simp [hm0]

private lemma hasDerivAt_polarFieldR_r_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {morseQInv : ℝ → ℝ} (hm0 : morseQInv 0 = 0) (θ : ℝ) :
    HasDerivAt (fun r ↦ polarFieldR κ morseQInv 0 θ r)
      (-2 * hopfAlpha κ / Real.sqrt (2 * κ 1 * κ 3)) 0 := by
  have h1 := hκ 1; have h3 := hκ 3
  have hsq : Real.sqrt (2 * κ 1 * κ 3) ≠ 0 := by positivity
  have hq0 : polarQ κ morseQInv 0 θ = 0 := by simp [polarQ, hm0]
  have hd2 := hasDerivAt_transformedField_two κ (polarP κ 0 θ) (polarQ κ morseQInv 0 θ) 0
  have hdiv : HasDerivAt (fun r ↦ polarFieldR κ morseQInv 0 θ r)
      ((-hopfAlpha κ * (Real.exp (-0) + Real.exp (0 + 0))) / Real.sqrt (2 * κ 1 * κ 3)) 0 := by
    simpa only [polarFieldR, hq0, polarFreq_zero] using hd2.div_const (Real.sqrt (2 * κ 1 * κ 3))
  refine hdiv.congr_deriv ?_
  simp only [neg_zero, Real.exp_zero, add_zero]
  ring

/-- Along `(p(ρ, θ), q(ρ, θ))` with `|ρ| < √(2 κ_4) r_w`, the planar Hamiltonian satisfies
`H(p(ρ, θ), q(ρ, θ)) = ρ² / 2`. -/
theorem hamiltonianH_polar {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {r_w : ℝ} {morseQInv : ℝ → ℝ}
    (hm_spec : ∀ w ∈ Metric.ball 0 r_w,
      morseQ (morseQInv w) = w ∧
      0 < potFactor (morseQInv w) ∧ (1 / 2 : ℝ) < deriv morseQ (morseQInv w))
    {ρ θ : ℝ} (hρ : |ρ| < Real.sqrt (2 * κ 3) * r_w) :
    hamiltonianH κ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ] = (1 / 2 : ℝ) * ρ ^ 2 := by
  have h1 := hκ 1; have h3 := hκ 3
  have hsq1 : Real.sqrt (κ 1) ^ 2 = κ 1 := Real.sq_sqrt h1.le
  have hsq3 : Real.sqrt (2 * κ 3) ^ 2 = 2 * κ 3 := Real.sq_sqrt (by positivity)
  have hw_mem : (ρ * Real.sin θ) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
    calc |ρ * Real.sin θ| = |ρ| * |Real.sin θ| := abs_mul _ _
      _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg ρ)
      _ = |ρ| := mul_one _
      _ < Real.sqrt (2 * κ 3) * r_w := hρ
      _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
  obtain ⟨hm_inv, hpot_pos, _⟩ := hm_spec _ hw_mem
  simp only [hamiltonianH_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp [polarP, polarQ]
  rw [potentialQ_eq_mul_morseQ_sq κ hpot_pos.le, hm_inv, div_pow, div_pow, hsq1, hsq3]
  have h1ne : κ 1 ≠ 0 := h1.ne'
  have h3ne : κ 3 ≠ 0 := h3.ne'
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc κ 1 / 2 * ((ρ * Real.cos θ) ^ 2 / κ 1) + κ 3 * ((ρ * Real.sin θ) ^ 2 / (2 * κ 3))
    _ = (1 / 2 : ℝ) * ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        field_simp [h1ne, h3ne]
    _ = (1 / 2 : ℝ) * ρ ^ 2 := by rw [hcs, mul_one]

/-- Reparametrizing a solution `r(θ)` of `r'(θ) = polarFieldR κ morseQInv ρ θ (r θ)` along
`θ'(t) = polarFreq κ (polarQ κ morseQInv ρ (θ t))` yields an exact solution of
`transformedField κ` in `(p, q, r)` coordinates. -/
theorem hasDerivAt_polarCurve_transformedField {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {r_w : ℝ} {morseQInv : ℝ → ℝ}
    (hm_an : AnalyticOnNhd ℝ morseQInv (Metric.ball 0 r_w))
    (hm_spec : ∀ w ∈ Metric.ball 0 r_w,
      morseQ (morseQInv w) = w ∧
      0 < potFactor (morseQInv w) ∧ (1 / 2 : ℝ) < deriv morseQ (morseQInv w))
    {ρ : ℝ} (hρ : |ρ| < Real.sqrt (2 * κ 3) * r_w)
    {r_fn θ_fn : ℝ → ℝ} {t : ℝ}
    (hr_d : HasDerivAt r_fn (polarFieldR κ morseQInv ρ (θ_fn t) (r_fn (θ_fn t))) (θ_fn t))
    (hθ_d : HasDerivAt θ_fn (polarFreq κ (polarQ κ morseQInv ρ (θ_fn t))) t) :
    HasDerivAt (fun s ↦ ![polarP κ ρ (θ_fn s), polarQ κ morseQInv ρ (θ_fn s), r_fn (θ_fn s)])
      (transformedField κ
        ![polarP κ ρ (θ_fn t), polarQ κ morseQInv ρ (θ_fn t), r_fn (θ_fn t)]) t := by
  have h1 := hκ 1; have h3 := hκ 3
  have hsq1_ne : Real.sqrt (κ 1) ≠ 0 := by positivity
  have hsq3_ne : Real.sqrt (2 * κ 3) ≠ 0 := by positivity
  have hsq13 : Real.sqrt (κ 1) * Real.sqrt (2 * κ 3) = Real.sqrt (2 * κ 1 * κ 3) := by
    rw [← Real.sqrt_mul h1.le]; congr 1; ring
  let θ := θ_fn t
  have hw_mem : (ρ * Real.sin θ) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
    calc |ρ * Real.sin θ| = |ρ| * |Real.sin θ| := abs_mul _ _
      _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg ρ)
      _ = |ρ| := mul_one _
      _ < Real.sqrt (2 * κ 3) * r_w := hρ
      _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
  obtain ⟨hm_inv, hpot_pos, hder_pos⟩ := hm_spec _ hw_mem
  have hfreq_lo : (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) <
      polarFreq κ (polarQ κ morseQInv ρ θ) := polarFreq_pos hκ hder_pos
  have hfreq_base : (0 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) := by positivity
  have hfreq_pos : 0 < polarFreq κ (polarQ κ morseQInv ρ θ) := lt_trans hfreq_base hfreq_lo
  have hmInv_d : HasDerivAt morseQInv (deriv morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)))
      ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) :=
    (hm_an _ hw_mem).differentiableAt.hasDerivAt
  have hmInv_deriv : deriv morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) *
      deriv morseQ (polarQ κ morseQInv ρ θ) = 1 := by
    have hcomp : HasDerivAt (fun w ↦ morseQ (morseQInv w)) 1
        ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) :=
      (hasDerivAt_id _).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw_mem) fun w hw ↦
          (hm_spec w hw).1)
    have hchain := ((analyticAt_morseQ_of_potFactor_pos hpot_pos).differentiableAt.hasDerivAt).comp
      ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) hmInv_d
    exact (mul_comm _ _).trans (hchain.unique hcomp)
  have hp_d : HasDerivAt (fun s ↦ polarP κ ρ (θ_fn s))
      (transformedField κ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ, r_fn θ] 0) t := by
    have hcos : HasDerivAt (fun s ↦ polarP κ ρ (θ_fn s))
        (((ρ * (-Real.sin θ)) / Real.sqrt (κ 1)) * polarFreq κ (polarQ κ morseQInv ρ θ)) t := by
      have h1' := (((Real.hasDerivAt_cos θ).comp t hθ_d).const_mul ρ).div_const (Real.sqrt (κ 1))
      refine h1'.congr_deriv ?_; dsimp [θ]; ring
    refine hcos.congr_deriv ?_
    simp only [transformedField_apply_zero, polarFreq]
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, polarQ]
    rw [← morseQ_mul_deriv_eq_exp_sub_one hpot_pos]
    have hmq : morseQ (morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3))) =
        (ρ * Real.sin θ) / Real.sqrt (2 * κ 3) := hm_inv
    rw [hmq]
    have hsq3 : Real.sqrt (2 * κ 3) ^ 2 = 2 * κ 3 := Real.sq_sqrt (by positivity)
    rw [← hsq13]
    field_simp [hsq1_ne, hsq3_ne]
    rw [hsq3]; ring
  have hq_d : HasDerivAt (fun s ↦ polarQ κ morseQInv ρ (θ_fn s))
      (transformedField κ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ, r_fn θ] 1) t := by
    have hsin : HasDerivAt (fun s ↦ (ρ * Real.sin (θ_fn s)) / Real.sqrt (2 * κ 3))
        (((ρ * Real.cos θ) / Real.sqrt (2 * κ 3)) * polarFreq κ (polarQ κ morseQInv ρ θ)) t := by
      have h1' := (((Real.hasDerivAt_sin θ).comp t hθ_d).const_mul ρ).div_const
        (Real.sqrt (2 * κ 3))
      refine h1'.congr_deriv ?_; dsimp [θ]; ring
    refine (hmInv_d.comp t hsin).congr_deriv ?_
    simp only [transformedField_apply_one, polarP, polarFreq]
    dsimp only [Matrix.cons_val_zero]
    have hsq1 : Real.sqrt (κ 1) ^ 2 = κ 1 := Real.sq_sqrt h1.le
    calc deriv morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) *
          (((ρ * Real.cos θ) / Real.sqrt (2 * κ 3)) *
            (Real.sqrt (2 * κ 1 * κ 3) * deriv morseQ (polarQ κ morseQInv ρ θ)))
      _ = ((ρ * Real.cos θ) / Real.sqrt (2 * κ 3)) * Real.sqrt (2 * κ 1 * κ 3) *
            (deriv morseQInv ((ρ * Real.sin θ) / Real.sqrt (2 * κ 3)) *
              deriv morseQ (polarQ κ morseQInv ρ θ)) := by ring
      _ = κ 1 * ((ρ * Real.cos θ) / Real.sqrt (κ 1)) := by
          rw [hmInv_deriv, mul_one, ← hsq13]
          field_simp [hsq1_ne, hsq3_ne]
          rw [hsq1]
  have hr_comp : HasDerivAt (fun s ↦ r_fn (θ_fn s))
      (transformedField κ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ, r_fn θ] 2) t := by
    refine (hr_d.comp t hθ_d).congr_deriv ?_
    dsimp [polarFieldR, θ]
    exact div_mul_cancel₀ _ hfreq_pos.ne'
  have hf_pi :
      HasFDerivAt (fun s ↦ ![polarP κ ρ (θ_fn s), polarQ κ morseQInv ρ (θ_fn s), r_fn (θ_fn s)])
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          (1 : ℝ →L[ℝ] ℝ).smulRight (transformedField κ
            ![polarP κ ρ (θ_fn t), polarQ κ morseQInv ρ (θ_fn t), r_fn (θ_fn t)] i)) t := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hp_d.hasFDerivAt
    · exact hq_d.hasFDerivAt
    · exact hr_comp.hasFDerivAt
  simpa using hf_pi.hasDerivAt

/-! ## 2. Analytic Polar Flow Tube and `2π`-Periodic Invariant Cylinder `h_pol(ρ, θ)` -/

private lemma hasDerivAt_coord {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (h : HasDerivAt f f' t) (i : Fin n) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h

private lemma eq_of_hasDerivAt_eq_zero_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : f x = f y := by
  have hab : 0 < b - a := by linarith [hx.1, hx.2]
  let φ : ℝ → ℝ := fun t ↦ a + (b - a) * (Real.exp t / (1 + Real.exp t))
  have hφ_mem : ∀ t : ℝ, φ t ∈ Ioo a b := by
    intro t
    have he : 0 < Real.exp t := Real.exp_pos t
    have hq0 : 0 < Real.exp t / (1 + Real.exp t) := by positivity
    have hq1 : Real.exp t / (1 + Real.exp t) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    exact ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith⟩
  have hφ_diff : ∀ t : ℝ, DifferentiableAt ℝ φ t := by
    intro t
    have hden : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
    exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (Real.differentiable_exp.differentiableAt.div
        ((differentiableAt_const _).add Real.differentiable_exp.differentiableAt) hden))
  have hg_ode : ∀ t : ℝ, HasDerivAt (fun s ↦ f (φ s)) 0 t := by
    intro t
    have hc := (hd (φ t) (hφ_mem t)).comp t (hφ_diff t).hasDerivAt
    exact hc.congr_deriv (zero_mul _)
  have hinv : ∀ z ∈ Ioo a b, ∃ t : ℝ, φ t = z := by
    intro z hz
    have h1 : 0 < z - a := sub_pos.mpr hz.1
    have h2 : 0 < b - z := sub_pos.mpr hz.2
    refine ⟨Real.log ((z - a) / (b - z)), ?_⟩
    dsimp [φ]
    rw [Real.exp_log (by positivity)]
    have hden : b - z ≠ 0 := h2.ne'
    have hden2 : 1 + (z - a) / (b - z) ≠ 0 := by positivity
    field_simp [hden, hden2]
    ring
  obtain ⟨tx, htx⟩ := hinv x hx
  obtain ⟨ty, hty⟩ := hinv y hy
  rw [← htx, ← hty]
  exact is_const_of_deriv_eq_zero (fun t ↦ (hg_ode t).differentiableAt)
    (fun t ↦ (hg_ode t).deriv) tx ty

/-- Existence of the local real-analytic `2π`-periodic invariant cylinder `h_pol(ρ, θ)` in polar
Morse coordinates `(ρ, θ)`. -/
theorem exists_polar_center_cylinder {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {r_w : ℝ} (hr_w : 0 < r_w) {morseQInv : ℝ → ℝ}
    (hm_an : AnalyticOnNhd ℝ morseQInv (Metric.ball 0 r_w))
    (hm0 : morseQInv 0 = 0)
    (hm_spec : ∀ w ∈ Metric.ball 0 r_w,
      morseQ (morseQInv w) = w ∧
      0 < potFactor (morseQInv w) ∧ (1 / 2 : ℝ) < deriv morseQ (morseQInv w)) :
    ∃ (δ₁ ε : ℝ) (h_pol : ℝ → ℝ → ℝ),
      0 < δ₁ ∧ 0 < ε ∧
      AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ ↦ h_pol (u 0) (u 1))
        {u : Fin 2 → ℝ | u 0 ∈ Metric.ball (0 : ℝ) δ₁ ∧ u 1 ∈ Ioo (-ε) (2 * Real.pi + ε)} ∧
      (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi + ε), h_pol 0 θ = 0) ∧
      (∀ ρ ∈ Metric.ball (0 : ℝ) δ₁, h_pol ρ (2 * Real.pi) = h_pol ρ 0) ∧
      (∀ ρ ∈ Metric.ball (0 : ℝ) δ₁, ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
        HasDerivAt (fun s ↦ h_pol ρ s) (polarFieldR κ morseQInv ρ θ (h_pol ρ θ)) θ) := by
  have h1 := hκ 1; have h3 := hκ 3; have ha := hopfAlpha_pos hκ
  let r_ρ : ℝ := Real.sqrt (2 * κ 3) * r_w
  have hr_ρ : 0 < r_ρ := by dsimp [r_ρ]; positivity
  let U_aug : Set (Fin 3 → ℝ) := {y | y 0 ∈ Metric.ball 0 r_ρ}
  have hU_open : IsOpen U_aug := Metric.isOpen_ball.preimage (continuous_apply 0)
  let augField : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ ![0, 1, polarFieldR κ morseQInv (y 0) (y 1) (y 2)]
  have hw_mem_of_aug : ∀ y ∈ U_aug,
      (y 0 * Real.sin (y 1)) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
    intro y hy
    change y 0 ∈ Metric.ball 0 r_ρ at hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
    calc |y 0 * Real.sin (y 1)| = |y 0| * |Real.sin (y 1)| := abs_mul _ _
      _ ≤ |y 0| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |y 0| := mul_one _
      _ < r_ρ := hy
      _ = r_w * Real.sqrt (2 * κ 3) := by dsimp [r_ρ]; ring
  have haug_an : AnalyticOnNhd ℝ augField U_aug := by
    intro y hy
    have hp (i : Fin 3) : AnalyticAt ℝ (fun z : Fin 3 → ℝ ↦ z i) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt y
    have hcos : AnalyticAt ℝ (fun z : Fin 3 → ℝ ↦ Real.cos (z 1)) y :=
      Real.analyticAt_cos.comp (hp 1)
    have hsin : AnalyticAt ℝ (fun z : Fin 3 → ℝ ↦ Real.sin (z 1)) y :=
      Real.analyticAt_sin.comp (hp 1)
    have hw_an : AnalyticAt ℝ
        (fun z : Fin 3 → ℝ ↦ (z 0 * Real.sin (z 1)) / Real.sqrt (2 * κ 3)) y :=
      ((hp 0).mul hsin).mul analyticAt_const
    have hq_an : AnalyticAt ℝ (fun z : Fin 3 → ℝ ↦ polarQ κ morseQInv (z 0) (z 1)) y :=
      AnalyticAt.comp (g := morseQInv) (hm_an _ (hw_mem_of_aug y hy)) hw_an
    obtain ⟨_, hpot_pos, hder_pos⟩ := hm_spec _ (hw_mem_of_aug y hy)
    have hdm_an : AnalyticAt ℝ (deriv morseQ) (polarQ κ morseQInv (y 0) (y 1)) := by
      have hfun : deriv morseQ = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
          (fderiv ℝ morseQ q) := by ext q; rfl
      rw [hfun]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt _).comp
        (analyticAt_morseQ_of_potFactor_pos hpot_pos).fderiv
    have hfreq_an : AnalyticAt ℝ
        (fun z : Fin 3 → ℝ ↦ polarFreq κ (polarQ κ morseQInv (z 0) (z 1))) y :=
      analyticAt_const.mul (AnalyticAt.comp (g := deriv morseQ) hdm_an hq_an)
    have hfreq_ne : polarFreq κ (polarQ κ morseQInv (y 0) (y 1)) ≠ 0 := by
      have hlo : (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) <
          polarFreq κ (polarQ κ morseQInv (y 0) (y 1)) := polarFreq_pos hκ hder_pos
      have hbase : (0 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) := by positivity
      linarith
    have hnum_an : AnalyticAt ℝ
        (fun z : Fin 3 → ℝ ↦ transformedField κ
          ![polarP κ (z 0) (z 1), polarQ κ morseQInv (z 0) (z 1), z 2] 2) y := by
      have hvec : AnalyticAt ℝ
          (fun z : Fin 3 → ℝ ↦
            (![polarP κ (z 0) (z 1), polarQ κ morseQInv (z 0) (z 1), z 2] : Fin 3 → ℝ)) y := by
        refine analyticAt_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact ((hp 0).mul hcos).mul analyticAt_const
        · exact hq_an
        · exact hp 2
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt _).comp
        ((analyticOnNhd_transformedField κ _ (mem_univ _)).comp hvec)
    refine analyticAt_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hnum_an.div hfreq_an hfreq_ne
  let γ₀ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, s, 0]
  have hγ₀_ode : ∀ s : ℝ, HasDerivAt γ₀ (augField (γ₀ s)) s := by
    intro s
    have hf : HasFDerivAt γ₀
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          (1 : ℝ →L[ℝ] ℝ).smulRight (augField (γ₀ s) i)) s := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (hasDerivAt_const s (0 : ℝ)).hasFDerivAt
      · exact (hasDerivAt_id s).hasFDerivAt
      · simp only [augField, γ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
        rw [polarFieldR_zero hm0 s]
        exact (hasDerivAt_const s (0 : ℝ)).hasFDerivAt
    simpa using hf.hasDerivAt
  obtain ⟨V, ε, hε, Φ, hVo, h0V, _, hΦan, hΦ0, _, hΦode, hΦ_uniq⟩ :=
    ODE.exists_analyticFlow_tube_of_trajectory_Icc hU_open haug_an
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (by fun_prop : ContinuousOn γ₀ (Icc 0 (2 * Real.pi)))
      (fun s _ ↦ show (0 : ℝ) ∈ Metric.ball 0 r_ρ from Metric.mem_ball_self hr_ρ)
      (fun s _ ↦ (hγ₀_ode s).hasDerivWithinAt)
  have h0_ioo : (0 : ℝ) ∈ Ioo (-ε) (2 * Real.pi + ε) := ⟨by linarith, by positivity⟩
  have hΦ_coords : ∀ y ∈ V, ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
      Φ (y, θ) 0 = y 0 ∧ Φ (y, θ) 1 = y 1 + θ := by
    intro y hy θ hθ
    have hc0 : ∀ s ∈ Ioo (-ε) (2 * Real.pi + ε),
        HasDerivAt (fun τ ↦ Φ (y, τ) 0) 0 s := fun s hs ↦ by
      simpa [augField] using hasDerivAt_coord (hΦode y hy s hs).2 0
    have hc1 : ∀ s ∈ Ioo (-ε) (2 * Real.pi + ε),
        HasDerivAt (fun τ ↦ Φ (y, τ) 1 - τ) 0 s := fun s hs ↦
      ((hasDerivAt_coord (hΦode y hy s hs).2 1).sub (hasDerivAt_id s)).congr_deriv
        (by simp [augField])
    have heq0 := eq_of_hasDerivAt_eq_zero_Ioo hc0 hθ h0_ioo
    have heq1 := eq_of_hasDerivAt_eq_zero_Ioo hc1 hθ h0_ioo
    rw [hΦ0 y hy] at heq0 heq1
    exact ⟨heq0, by linarith⟩
  have hΦ_zero_axis : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi + ε), Φ (![0, 0, 0], θ) = ![0, θ, 0] := by
    intro θ hθ
    have heq := hΦ_uniq ![0, 0, 0] h0V θ hθ γ₀
      (by fun_prop : ContinuousOn γ₀ (Icc 0 θ))
      (fun r _ ↦ show (0 : ℝ) ∈ Metric.ball 0 r_ρ from Metric.mem_ball_self hr_ρ)
      (fun r _ ↦ (hγ₀_ode r).hasDerivWithinAt)
      rfl (right_mem_Icc.mpr hθ.1)
    exact heq.symm
  obtain ⟨r_v, hr_v, hr_v_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds h0V)
  have hr₀_mem_V : ∀ r₀ ∈ Metric.ball (0 : ℝ) r_v, (![0, 0, r₀] : Fin 3 → ℝ) ∈ V := by
    intro r₀ hr₀
    apply hr_v_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr_v]
    intro i; fin_cases i
    · simpa [γ₀] using hr_v
    · simpa [γ₀] using hr_v
    · simpa [γ₀, Metric.mem_ball, dist_zero_right] using hr₀
  let g_var : ℝ × ℝ → ℝ := fun p ↦ Φ (![0, 0, p.1], p.2) 2
  have hg_var_an :
      AnalyticOnNhd ℝ g_var (Metric.ball (0 : ℝ) r_v ×ˢ Ioo (-ε) (2 * Real.pi + ε)) := by
    rintro ⟨r₀, θ⟩ ⟨hr₀, hθ⟩
    have hmap : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ((![0, 0, p.1] : Fin 3 → ℝ), p.2)) (r₀, θ) := by
      refine AnalyticAt.prod ?_ analyticAt_snd
      refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_fst
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt _).comp
      (AnalyticAt.comp (g := Φ) (hΦan (![0, 0, r₀], θ) ⟨hr₀_mem_V r₀ hr₀, hθ⟩) hmap)
  let lam : ℝ := 2 * hopfAlpha κ / Real.sqrt (2 * κ 1 * κ 3)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let v_var : ℝ → ℝ := fun θ ↦ deriv (fun r₀ ↦ g_var (r₀, θ)) 0
  have hv_var_ode : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi + ε),
      HasDerivAt v_var (-lam * v_var θ) θ := by
    intro θ hθ
    have hθ_big : θ ∈ Ioo (-ε) (2 * Real.pi + ε) := ⟨by linarith [hθ.1], hθ.2⟩
    have hop_prod : IsOpen (Metric.ball (0 : ℝ) r_v ×ˢ Ioo (-ε) (2 * Real.pi + ε)) :=
      Metric.isOpen_ball.prod isOpen_Ioo
    have hc2 : ContDiffAt ℝ 2 g_var (0, θ) :=
      (hg_var_an.contDiffOn (n := 2) hop_prod.uniqueDiffOn).contDiffAt
        (hop_prod.mem_nhds ⟨Metric.mem_ball_self hr_v, hθ_big⟩)
    have hv_eq : ∀ s ∈ Ioo (-ε) (2 * Real.pi + ε),
        v_var s = fderiv ℝ g_var (0, s) (1, 0) := by
      intro s hs
      have hd := ((hg_var_an (0, s)
        ⟨Metric.mem_ball_self hr_v, hs⟩).differentiableAt.hasFDerivAt.comp
          (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) s)).hasDerivAt
      exact hd.deriv
    have hsymm : fderiv ℝ (fun s ↦ fderiv ℝ g_var (0, s) (1, 0)) θ 1 =
        fderiv ℝ (fun r₀ ↦ fderiv ℝ g_var (r₀, θ) (0, 1)) 0 1 := by
      have h2 := ContDiffAt.isSymmSndFDerivAt hc2 (by norm_num : minSmoothness ℝ 2 ≤ 2)
      have hf1 : DifferentiableAt ℝ (fderiv ℝ g_var) (0, θ) :=
        (ContDiffAt.fderiv_right hc2 (m := 1) le_rfl).differentiableAt one_ne_zero
      have hd_s : HasFDerivAt (fun s ↦ fderiv ℝ g_var (0, s) (1, 0))
          (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ g_var) (0, θ))).comp
            (ContinuousLinearMap.inr ℝ ℝ ℝ)) θ := by
        have hcomp := hf1.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) θ)
        exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp θ hcomp
      have hd_r : HasFDerivAt (fun r₀ ↦ fderiv ℝ g_var (r₀, θ) (0, 1))
          (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ g_var) (0, θ))).comp
            (ContinuousLinearMap.inl ℝ ℝ ℝ)) 0 := by
        have hcomp := hf1.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) θ)
        exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (0 : ℝ) hcomp
      rw [hd_s.fderiv, hd_r.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.apply_apply]
      exact (h2.eq (1, 0) (0, 1)).symm
    have hθ_slice : ∀ r₀ ∈ Metric.ball (0 : ℝ) r_v,
        fderiv ℝ g_var (r₀, θ) (0, 1) = polarFieldR κ morseQInv 0 θ (g_var (r₀, θ)) := by
      intro r₀ hr₀
      have h1 : HasDerivAt (fun s ↦ g_var (r₀, s)) (fderiv ℝ g_var (r₀, θ) (0, 1)) θ :=
        (((hg_var_an (r₀, θ) ⟨hr₀, hθ_big⟩).differentiableAt.hasFDerivAt).comp θ
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) r₀ θ)).hasDerivAt
      have h2 : HasDerivAt (fun s ↦ g_var (r₀, s))
          (polarFieldR κ morseQInv 0 θ (g_var (r₀, θ))) θ := by
        obtain ⟨hc0, hc1⟩ := hΦ_coords ![0, 0, r₀] (hr₀_mem_V r₀ hr₀) θ hθ_big
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hc0 hc1
        have hd := hasDerivAt_coord (hΦode ![0, 0, r₀] (hr₀_mem_V r₀ hr₀) θ hθ_big).2 2
        simpa [g_var, augField, hc0, hc1] using hd
      exact h1.unique h2
    have hd_r_rhs : HasDerivAt (fun r₀ ↦ fderiv ℝ g_var (r₀, θ) (0, 1))
        (-lam * v_var θ) 0 := by
      have hg0 : g_var (0, θ) = 0 := by
        dsimp [g_var]; rw [hΦ_zero_axis θ ⟨hθ.1.le, hθ.2⟩]; rfl
      have hd_g : HasDerivAt (fun r₀ ↦ g_var (r₀, θ)) (v_var θ) 0 := by
        have h1 := ((hg_var_an (0, θ)
          ⟨Metric.mem_ball_self hr_v, hθ_big⟩).differentiableAt.hasFDerivAt.comp
            (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) θ)).hasDerivAt
        change HasDerivAt (fun r₀ ↦ g_var (r₀, θ)) (fderiv ℝ g_var (0, θ) (1, 0)) 0 at h1
        simpa [v_var, h1.deriv] using h1
      have hd_F : HasDerivAt (fun r ↦ polarFieldR κ morseQInv 0 θ r)
          (-2 * hopfAlpha κ / Real.sqrt (2 * κ 1 * κ 3)) (g_var (0, θ)) := by
        rw [hg0]; exact hasDerivAt_polarFieldR_r_zero hκ hm0 θ
      have hchain : HasDerivAt (fun r₀ ↦ polarFieldR κ morseQInv 0 θ (g_var (r₀, θ)))
          (-lam * v_var θ) 0 := by
        have hcomp_g := hd_F.comp (0 : ℝ) hd_g
        exact hcomp_g.congr_deriv (by dsimp [lam]; ring)
      exact hchain.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr_v) fun r₀ hr₀ ↦ hθ_slice r₀ hr₀)
    have hd_s_lhs : HasDerivAt v_var (fderiv ℝ (fun s ↦ fderiv ℝ g_var (0, s) (1, 0)) θ 1) θ := by
      have hf1 : DifferentiableAt ℝ (fderiv ℝ g_var) (0, θ) :=
        (ContDiffAt.fderiv_right hc2 (m := 1) le_rfl).differentiableAt one_ne_zero
      have hcomp : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g_var (0, s)) θ :=
        hf1.comp θ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) θ).differentiableAt
      have hdiff : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g_var (0, s) (1, 0)) θ :=
        DifferentiableAt.comp (g := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
          (f := fun s ↦ fderiv ℝ g_var (0, s)) θ
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt) hcomp
      exact (hdiff.hasFDerivAt.hasDerivAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ_big) fun s hs ↦ hv_eq s hs)
    have h_eq1 : fderiv ℝ (fun r₀ ↦ fderiv ℝ g_var (r₀, θ) (0, 1)) 0 1 = -lam * v_var θ := by
      have h1 := hd_r_rhs.hasFDerivAt.fderiv
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h1
    rw [hsymm, h_eq1] at hd_s_lhs
    exact hd_s_lhs
  have hv_var_val : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi + ε), v_var θ = Real.exp (-lam * θ) := by
    intro θ hθ
    let F_prod : ℝ → ℝ := fun τ ↦ v_var τ * Real.exp (lam * τ)
    have hd_prod : ∀ s ∈ Ioo (0 : ℝ) (2 * Real.pi + ε), HasDerivAt F_prod 0 s := fun s hs ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      have hexp : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (Real.exp (lam * s) * lam) s :=
        (Real.hasDerivAt_exp (lam * s)).comp s hlin
      exact ((hv_var_ode s hs).mul hexp).congr_deriv (by ring)
    have h0_mem : (0 : ℝ) ∈ Ioo (-ε) (2 * Real.pi + ε) := h0_ioo
    have hv0 : v_var 0 = 1 := by
      have hd0 : HasDerivAt (fun r₀ ↦ g_var (r₀, 0)) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr_v) fun r₀ hr₀ ↦ by
            dsimp [g_var]; rw [hΦ0 ![0, 0, r₀] (hr₀_mem_V r₀ hr₀)]; rfl)
      exact hd0.deriv
    have hcont0 : ContinuousAt F_prod 0 := by
      have hop_prod : IsOpen (Metric.ball (0 : ℝ) r_v ×ˢ Ioo (-ε) (2 * Real.pi + ε)) :=
        Metric.isOpen_ball.prod isOpen_Ioo
      have hc2 : ContDiffAt ℝ 2 g_var (0, 0) :=
        (hg_var_an.contDiffOn (n := 2) hop_prod.uniqueDiffOn).contDiffAt
          (hop_prod.mem_nhds ⟨Metric.mem_ball_self hr_v, h0_mem⟩)
      have hf1 : DifferentiableAt ℝ (fderiv ℝ g_var) (0, 0) :=
        (ContDiffAt.fderiv_right hc2 (m := 1) le_rfl).differentiableAt one_ne_zero
      have hcomp : DifferentiableAt ℝ (fun τ ↦ fderiv ℝ g_var (0, τ)) 0 :=
        hf1.comp (0 : ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : ℝ)).differentiableAt
      have hdiff : DifferentiableAt ℝ (fun τ ↦ fderiv ℝ g_var (0, τ) (1, 0)) 0 :=
        DifferentiableAt.comp (g := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
          (f := fun τ ↦ fderiv ℝ g_var (0, τ)) (0 : ℝ)
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt) hcomp
      have hv_cont : ContinuousAt v_var 0 :=
        hdiff.continuousAt.congr
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun τ hτ ↦ by
            have hd := ((hg_var_an (0, τ)
              ⟨Metric.mem_ball_self hr_v, hτ⟩).differentiableAt.hasFDerivAt.comp
                (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) τ)).hasDerivAt
            exact hd.deriv.symm)
      exact hv_cont.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))
    have ht_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (2 * Real.pi + ε) :=
      Ioo_mem_nhdsGT (by positivity)
    have hlim : Tendsto F_prod (𝓝[>] (0 : ℝ)) (𝓝 (F_prod 0)) :=
      hcont0.continuousWithinAt.tendsto
    have heq_const : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi + ε), F_prod t = F_prod 0 := by
      intro t ht
      have hconst_t : ∀ s ∈ Ioo (0 : ℝ) (2 * Real.pi + ε), F_prod s = F_prod t :=
        fun s hs ↦ eq_of_hasDerivAt_eq_zero_Ioo hd_prod hs ht
      have hev : F_prod =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ F_prod t :=
        Filter.eventuallyEq_of_mem ht_nhds fun s hs ↦ hconst_t s hs
      exact (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm
    have heq := heq_const θ hθ
    dsimp [F_prod] at heq
    rw [hv0, mul_zero, Real.exp_zero, mul_one] at heq
    calc v_var θ = (v_var θ * Real.exp (lam * θ)) * Real.exp (-lam * θ) := by
          rw [mul_assoc, ← Real.exp_add, show lam * θ + -lam * θ = 0 by ring, Real.exp_zero,
            mul_one]
      _ = Real.exp (-lam * θ) := by rw [heq, one_mul]
  let Δ : ℝ × ℝ → ℝ := fun p ↦ Φ (![p.1, 0, p.2], 2 * Real.pi) 2 - p.2
  have h2pi_mem : 2 * Real.pi ∈ Ioo (-ε) (2 * Real.pi + ε) := by
    have h2pi := Real.two_pi_pos
    exact ⟨by linarith, by linarith⟩
  have hΔ_an : AnalyticAt ℝ Δ (0, 0) := by
    have hmap :
        AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ((![p.1, 0, p.2] : Fin 3 → ℝ), 2 * Real.pi)) (0, 0) := by
      refine AnalyticAt.prod ?_ analyticAt_const
      refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact analyticAt_fst
      · exact analyticAt_const
      · exact analyticAt_snd
    have hΦ_comp : AnalyticAt ℝ
        (fun p : ℝ × ℝ ↦ Φ (![p.1, 0, p.2], 2 * Real.pi)) (0, 0) :=
      AnalyticAt.comp (g := Φ) (f := fun p : ℝ × ℝ ↦ ((![p.1, 0, p.2] : Fin 3 → ℝ), 2 * Real.pi))
        (hΦan (![0, 0, 0], 2 * Real.pi) ⟨h0V, h2pi_mem⟩) hmap
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt _).comp
      hΦ_comp).sub analyticAt_snd
  have hΔ_zero : Δ (0, 0) = 0 := by
    dsimp [Δ]; rw [hΦ_zero_axis (2 * Real.pi) ⟨by positivity, by linarith⟩]; simp
  have hΔ_deriv : deriv (fun r₀ ↦ Δ (0, r₀)) 0 ≠ 0 := by
    have hd_g : HasDerivAt (fun r₀ ↦ g_var (r₀, 2 * Real.pi)) (v_var (2 * Real.pi)) 0 := by
      have h1 := ((hg_var_an (0, 2 * Real.pi)
        ⟨Metric.mem_ball_self hr_v, h2pi_mem⟩).differentiableAt.hasFDerivAt.comp
          (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (2 * Real.pi))).hasDerivAt
      change HasDerivAt (fun r₀ ↦ g_var (r₀, 2 * Real.pi))
        (fderiv ℝ g_var (0, 2 * Real.pi) (1, 0)) 0 at h1
      simpa [v_var, h1.deriv] using h1
    have hd_Δ : HasDerivAt (fun r₀ ↦ Δ (0, r₀)) (v_var (2 * Real.pi) - 1) 0 :=
      hd_g.sub (hasDerivAt_id 0)
    rw [hd_Δ.deriv, hv_var_val (2 * Real.pi) ⟨Real.two_pi_pos, by linarith⟩]
    have hlt : Real.exp (-lam * (2 * Real.pi)) < 1 :=
      Real.exp_lt_one_iff.mpr (by have := Real.two_pi_pos; nlinarith)
    linarith
  obtain ⟨r_init, hr_init_an, hr_init_0, hr_init_eq, _⟩ :=
    hΔ_an.exists_analyticAt_eventually_eq_zero_iff hΔ_zero hΔ_deriv
  have hcont_init : ContinuousAt (fun ρ : ℝ ↦ (![ρ, 0, r_init ρ] : Fin 3 → ℝ)) 0 := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact continuousAt_id
    · exact continuousAt_const
    · exact hr_init_an.continuousAt
  have hV_nhds : {ρ : ℝ | (![ρ, 0, r_init ρ] : Fin 3 → ℝ) ∈ V} ∈ 𝓝 (0 : ℝ) :=
    hcont_init.preimage_mem_nhds (by simpa [hr_init_0] using hVo.mem_nhds h0V)
  have h_all_nhds :
      ({ρ : ℝ | AnalyticAt ℝ r_init ρ} ∩ {ρ : ℝ | Δ (ρ, r_init ρ) = 0} ∩
        {ρ : ℝ | (![ρ, 0, r_init ρ] : Fin 3 → ℝ) ∈ V}) ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem
      (Filter.inter_mem ((isOpen_analyticAt ℝ r_init).mem_nhds hr_init_an) hr_init_eq)
      hV_nhds
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp h_all_nhds
  let h_pol : ℝ → ℝ → ℝ := fun ρ θ ↦ Φ (![ρ, 0, r_init ρ], θ) 2
  have hh_an : AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ ↦ h_pol (u 0) (u 1))
      {u : Fin 2 → ℝ | u 0 ∈ Metric.ball (0 : ℝ) δ₁ ∧ u 1 ∈ Ioo (-ε) (2 * Real.pi + ε)} := by
    rintro u ⟨hu0, hu1⟩
    obtain ⟨⟨hr_an0, _⟩, huV⟩ := hδ₁_sub hu0
    have hp0 : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ v 0) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt u
    have hp1 : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ v 1) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt u
    have hr_an_u : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ r_init (v 0)) u :=
      AnalyticAt.comp (g := r_init) hr_an0 hp0
    have hmap : AnalyticAt ℝ
        (fun v : Fin 2 → ℝ ↦ ((![v 0, 0, r_init (v 0)] : Fin 3 → ℝ), v 1)) u := by
      refine AnalyticAt.prod ?_ hp1
      refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact hp0
      · exact analyticAt_const
      · exact hr_an_u
    have hΦ_u : AnalyticAt ℝ
        (fun v : Fin 2 → ℝ ↦ Φ (![v 0, 0, r_init (v 0)], v 1)) u :=
      AnalyticAt.comp (g := Φ)
        (f := fun v : Fin 2 → ℝ ↦ ((![v 0, 0, r_init (v 0)] : Fin 3 → ℝ), v 1))
        (hΦan (![u 0, 0, r_init (u 0)], u 1) ⟨huV, hu1⟩) hmap
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt _).comp hΦ_u
  refine ⟨δ₁, ε, h_pol, hδ₁, hε, hh_an, ?_, ?_, ?_⟩
  · intro θ hθ
    dsimp [h_pol]; rw [hr_init_0, hΦ_zero_axis θ hθ]; rfl
  · intro ρ hρ
    obtain ⟨⟨_, heq0⟩, hρV⟩ := hδ₁_sub hρ
    dsimp [h_pol, Δ] at heq0 ⊢
    rw [hΦ0 ![ρ, 0, r_init ρ] hρV]
    exact sub_eq_zero.mp heq0
  · intro ρ hρ θ hθ
    obtain ⟨_, hρV⟩ := hδ₁_sub hρ
    obtain ⟨hc0, hc1⟩ := hΦ_coords ![ρ, 0, r_init ρ] hρV θ hθ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hc0 hc1
    have hd := hasDerivAt_coord (hΦode ![ρ, 0, r_init ρ] hρV θ hθ).2 2
    simpa [h_pol, augField, hc0, hc1] using hd

end Papers.arxiv_2210_06119

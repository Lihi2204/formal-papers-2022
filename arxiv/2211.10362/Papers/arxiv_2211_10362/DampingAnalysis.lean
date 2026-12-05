module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Capaldo, Paul Mella, "Damping
   analysis of Floating Offshore Wind Turbine (FOWT): a new control strategy reducing the
   platform vibrations", arXiv:2211.10362 (v1), https://arxiv.org/abs/2211.10362. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2211_10362.StateSpace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coupled Characteristic Polynomial and Decoupled Damping Analysis

This module formalizes Section 1.4 (`sec:damping`, `main.tex:674-848`) of Capaldo and Mella
(`arXiv:2211.10362v1`) under standard Lean axioms:

- **Coupled characteristic polynomial** (Eqs. (10), (10b), `main.tex:693-708`): `chiRot`, `chiPlt`,
  `fowtCharPoly_eq_exact_coupled` (repairing Erratum 2), `fowtCharPoly_eq_mul_of_coupling_zero`,
  and the Erratum 2 counterexample `paperChiACoupled_ne_fowtCharPoly_counterexample`.
- **Simplified rotor dynamics and PI tuning** (Eqs. (1''), (9), `eq:PI_tuning`, ROSCO formulas,
  `main.tex:720-780`): `nuRot`, `zetaRot`, `nuRot_pos`, `chiRot_eq_standard_form`,
  `nuRot_sq_nonpos_of_kI_nonpos`, `rotorTransferExact`, `rotorTransferPaper`, Laplace derivations
  `laplace_rotor_decoupled_eq` and `laplace_rotor_decoupled_transfer_eq`, band-pass frequency
  responses `rotorTransferExact_freq_response` and `rotorTransferPaper_freq_response`, Erratum 3
  counterexample `rotorTransferPaper_ne_exact_counterexample`, and ROSCO PI tuning theorems
  `rosco_abs_kI_eq`, `rosco_abs_kP_eq`, and `rosco_pi_inversion`.
- **Simplified platform dynamics** (`eq:plt_dyn`, `eq:plt_dyn_param`, `main.tex:782-848`):
  `platformMatrix`, `platformDisturbanceMatrix`, `platformMatrix_eq_submatrix_closedLoopMatrix`,
  `platformMatrix_sisoDenomPoly_eq_chiPlt`, `platformTransferMatrix`,
  `platformTransferMatrix_row0_eq`, `laplace_platform_decoupled_eq`, `nuPlt`, `zetaPlt`,
  `nuPlt_pos`, `chiPlt_eq_standard_form`, and `platformTransferMatrix_row0_freq_response`.
-/

public section

namespace Papers.arxiv_2211_10362

open scoped Polynomial
open Polynomial Matrix Set MeasureTheory LaplaceTransform

/-! ## Coupled Characteristic Polynomial -/

/-- Decoupled rotor-speed characteristic polynomial $\chi_{\mathrm{rot}}(s) \in \mathbb{R}[X]$. -/
noncomputable def chiRot (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  X ^ 2 - C ((p.Ng / p.Jr) * p.dTaOmg) * X -
    C ((p.Ng / p.Jr) * p.dTaBeta) * (C K.kP * X + C K.kI)

/-- Definitional equation for `chiRot`. -/
lemma chiRot_def (p : FowtLinearization) (K : PitchController) :
    chiRot p K =
      X ^ 2 - C ((p.Ng / p.Jr) * p.dTaOmg) * X -
        C ((p.Ng / p.Jr) * p.dTaBeta) * (C K.kP * X + C K.kI) := by rfl

/-- Real evaluation of `chiRot`. -/
@[simp]
lemma chiRot_eval (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (chiRot p K).eval s =
      s ^ 2 - ((p.Ng / p.Jr) * p.dTaOmg) * s -
        ((p.Ng / p.Jr) * p.dTaBeta) * (K.kP * s + K.kI) := by
  rw [chiRot_def]; simp

/-- Complex evaluation of `chiRot`. -/
@[simp]
lemma chiRot_map_eval (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    ((chiRot p K).map Complex.ofRealHom).eval s =
      s ^ 2 - (((p.Ng / p.Jr) * p.dTaOmg : ℝ) : ℂ) * s -
        (((p.Ng / p.Jr) * p.dTaBeta : ℝ) : ℂ) * ((K.kP : ℂ) * s + (K.kI : ℂ)) := by
  rw [chiRot_def]; simp

/-- Decoupled platform-pitch characteristic polynomial
$\chi_{\mathrm{plt}}(s) \in \mathbb{R}[X]$. -/
noncomputable def chiPlt (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  X ^ 2 + C ((1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta)) * X +
    C (p.Kt / p.Jt)

/-- Definitional equation for `chiPlt`. -/
lemma chiPlt_def (p : FowtLinearization) (K : PitchController) :
    chiPlt p K =
      X ^ 2 + C ((1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta)) * X +
        C (p.Kt / p.Jt) := by rfl

/-- Real evaluation of `chiPlt`. -/
@[simp]
lemma chiPlt_eval (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (chiPlt p K).eval s =
      s ^ 2 + ((1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta)) * s +
        p.Kt / p.Jt := by
  rw [chiPlt_def]; simp

/-- Complex evaluation of `chiPlt`. -/
@[simp]
lemma chiPlt_map_eval (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    ((chiPlt p K).map Complex.ofRealHom).eval s =
      s ^ 2 +
        (((1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta) : ℝ) : ℂ) * s +
        ((p.Kt / p.Jt : ℝ) : ℂ) := by
  rw [chiPlt_def]; simp

/-- Exact coupled factorization of the closed-loop 4D characteristic polynomial $\chi_A(s)$. -/
theorem fowtCharPoly_eq_exact_coupled (p : FowtLinearization) (K : PitchController) :
    fowtCharPoly p K =
      chiRot p K * chiPlt p K +
        C (p.Ng * p.ht / (p.Jr * p.Jt)) * X *
          (C p.dFaBeta * (C K.kP * X + C K.kI) + C p.dFaOmg * X) *
          C (p.ht * p.dTaV - K.kBeta * p.dTaBeta + K.kTaug * p.Ng) := by
  apply Polynomial.funext
  intro s
  rw [fowtCharPoly_eval, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.submatrix_apply, Fin.succAbove]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    chiRot_eval, chiPlt_eval, closedLoopMatrix_eq_explicit]
  simp
  ring

/-- Exact decoupling of $\chi_A(s)$ into $\chi_{\mathrm{rot}}(s)\,\chi_{\mathrm{plt}}(s)$
whenever the torque-pitch coupling factor vanishes. -/
theorem fowtCharPoly_eq_mul_of_coupling_zero (p : FowtLinearization) (K : PitchController)
    (h : p.ht * p.dTaV - K.kBeta * p.dTaBeta + K.kTaug * p.Ng = 0) :
    fowtCharPoly p K = chiRot p K * chiPlt p K := by
  rw [fowtCharPoly_eq_exact_coupled, h]; simp

/-- Verbatim coupled characteristic polynomial formula printed in the source paper, containing
four algebraic slips in the coupling term. -/
noncomputable def paperChiACoupled (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  chiRot p K * chiPlt p K +
    C (p.Ng * p.ht / (p.Jr * p.Jt)) * X *
      ((C K.kP * X + C K.kI) * C (p.dFaBeta * p.ht * p.dTaV) +
        (C ((p.Jr / p.Ng) * p.dFaBeta) * (C K.kP * X + C K.kI) + C p.dFaOmg) *
          C (K.kBeta * p.dTaBeta + K.kTaug * p.Ng))

/-- Definitional equation for `paperChiACoupled`. -/
lemma paperChiACoupled_def (p : FowtLinearization) (K : PitchController) :
    paperChiACoupled p K =
      chiRot p K * chiPlt p K +
        C (p.Ng * p.ht / (p.Jr * p.Jt)) * X *
          ((C K.kP * X + C K.kI) * C (p.dFaBeta * p.ht * p.dTaV) +
            (C ((p.Jr / p.Ng) * p.dFaBeta) * (C K.kP * X + C K.kI) + C p.dFaOmg) *
              C (K.kBeta * p.dTaBeta + K.kTaug * p.Ng)) := by rfl

/-- Concrete counterexample showing that the printed coupled characteristic polynomial formula
disagrees with $\det(sI - A)$ at the baseline physical above-rated operating point. -/
theorem paperChiACoupled_ne_fowtCharPoly_counterexample :
    paperChiACoupled table1BaselinePoint ⟨1, 1, 1, 0⟩ ≠
      fowtCharPoly table1BaselinePoint ⟨1, 1, 1, 0⟩ := by
  obtain ⟨hp, har⟩ := table1BaselinePoint_isPhysical_and_aboveRated
  rw [FowtLinearization.isPhysical_iff] at hp
  rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, hJr, hJt, -, -, hht⟩
  rcases har with ⟨-, -, -, hdFaOmg, hdTaBeta, hdFaBeta⟩
  set p := table1BaselinePoint
  intro h
  rw [paperChiACoupled_def, fowtCharPoly_eq_exact_coupled] at h
  have hcancel := add_left_cancel h
  rw [mul_assoc (C (p.Ng * p.ht / (p.Jr * p.Jt)) * X)] at hcancel
  have hCaX : C (p.Ng * p.ht / (p.Jr * p.Jt)) * X ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (ne_of_gt (div_pos (mul_pos hNg hht) (mul_pos hJr hJt))))
      Polynomial.X_ne_zero
  have hPQ := mul_left_cancel₀ hCaX hcancel
  have heval0 := congr_arg (fun q : ℝ[X] ↦ q.eval 0) hPQ
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add, one_mul] at heval0
  have hpos : 0 < (p.Jr / p.Ng + 1) * (p.dFaBeta * p.dTaBeta) + p.dFaOmg * p.dTaBeta :=
    add_pos (mul_pos (add_pos (div_pos hJr hNg) one_pos) (mul_pos_of_neg_of_neg hdFaBeta hdTaBeta))
      (mul_pos_of_neg_of_neg hdFaOmg hdTaBeta)
  linarith

/-! ## Simplified Rotor Dynamics and PI Tuning -/

/-- Decoupled rotor natural angular frequency $\nu_{\mathrm{rot}}$. -/
noncomputable def nuRot (p : FowtLinearization) (K : PitchController) : ℝ :=
  Real.sqrt (-(p.Ng / p.Jr) * p.dTaBeta * K.kI)

/-- Definitional equation for `nuRot`. -/
lemma nuRot_def (p : FowtLinearization) (K : PitchController) :
    nuRot p K = Real.sqrt (-(p.Ng / p.Jr) * p.dTaBeta * K.kI) := by rfl

/-- Decoupled rotor damping ratio $\zeta_{\mathrm{rot}}$. -/
noncomputable def zetaRot (p : FowtLinearization) (K : PitchController) : ℝ :=
  -((p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP) / (2 * nuRot p K)

/-- Definitional equation for `zetaRot`. -/
lemma zetaRot_def (p : FowtLinearization) (K : PitchController) :
    zetaRot p K =
      -((p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP) / (2 * nuRot p K) := by rfl

private lemma rotor_radicand_pos {p : FowtLinearization} {K : PitchController}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    0 < -(p.Ng / p.Jr) * p.dTaBeta * K.kI := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, hJr, -, -, -, -⟩; rcases har with ⟨-, -, -, -, hdTaBeta, -⟩
  exact mul_pos (by nlinarith [div_pos hNg hJr]) hkI

/-- Positivity of $\nu_{\mathrm{rot}}$ at a physical above-rated point with $k_I > 0$. -/
theorem nuRot_pos (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    0 < nuRot p K := by
  rw [nuRot_def]; exact Real.sqrt_pos.mpr (rotor_radicand_pos hp har hkI)

private lemma nuRot_sq_eq {p : FowtLinearization} {K : PitchController}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    nuRot p K ^ 2 = -(p.Ng / p.Jr) * p.dTaBeta * K.kI := by
  rw [nuRot_def]; exact Real.sq_sqrt (le_of_lt (rotor_radicand_pos hp har hkI))

private lemma two_mul_zetaRot_mul_nuRot {p : FowtLinearization} {K : PitchController}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    2 * zetaRot p K * nuRot p K =
      -((p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP) := by
  have hnu : nuRot p K ≠ 0 := ne_of_gt (nuRot_pos p K hp har hkI)
  rw [zetaRot_def]; field_simp [hnu]

/-- Standard second-order oscillatory form of $\chi_{\mathrm{rot}}(s)$. -/
theorem chiRot_eq_standard_form (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    chiRot p K =
      X ^ 2 + C (2 * zetaRot p K * nuRot p K) * X + C (nuRot p K ^ 2) := by
  apply Polynomial.funext; intro s
  simp only [chiRot_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, two_mul_zetaRot_mul_nuRot hp har hkI,
    nuRot_sq_eq hp har hkI]
  ring

/-- Non-positivity of the $\nu_{\mathrm{rot}}$ radicand when $k_I \le 0$. -/
theorem nuRot_sq_nonpos_of_kI_nonpos (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : K.kI ≤ 0) :
    -(p.Ng / p.Jr) * p.dTaBeta * K.kI ≤ 0 := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, hJr, -, -, -, -⟩; rcases har with ⟨-, -, -, -, hdTaBeta, -⟩
  exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [div_pos hNg hJr]) hkI

/-- Exact decoupled rotor wind-to-speed transfer function $G_{\mathrm{rot}}(s)$ retaining the
drivetrain factor $N_g / J_r$. -/
noncomputable def rotorTransferExact (p : FowtLinearization) (K : PitchController) (s : ℂ) : ℂ :=
  (((p.Ng / p.Jr) * p.dTaV : ℝ) : ℂ) * s / ((chiRot p K).map Complex.ofRealHom).eval s

/-- Definitional equation for `rotorTransferExact`. -/
lemma rotorTransferExact_def (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    rotorTransferExact p K s =
      (((p.Ng / p.Jr) * p.dTaV : ℝ) : ℂ) * s /
        ((chiRot p K).map Complex.ofRealHom).eval s := by rfl

/-- Rotor transfer function formula printed in the source paper, omitting $N_g / J_r$. -/
noncomputable def rotorTransferPaper (p : FowtLinearization) (K : PitchController) (s : ℂ) : ℂ :=
  (p.dTaV : ℂ) * s / ((chiRot p K).map Complex.ofRealHom).eval s

/-- Definitional equation for `rotorTransferPaper`. -/
lemma rotorTransferPaper_def (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    rotorTransferPaper p K s =
      (p.dTaV : ℂ) * s / ((chiRot p K).map Complex.ofRealHom).eval s := by rfl

private lemma integrableOn_cexp_const_mul {f : ℝ → ℝ} {s : ℂ} (c : ℂ)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (f t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (c * (f t : ℂ))) (Ioi 0) := by
  have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * (c * (f t : ℂ))) =
      fun t : ℝ ↦ c * (Complex.exp (-s * t) * (f t : ℂ)) := by funext t; ring
  rw [heq]; exact hf.const_mul c

private lemma complexLaplace_linComb2 {f g : ℝ → ℝ} {s : ℂ} (a b : ℂ)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (f t : ℂ)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (g t : ℂ)) (Ioi 0)) :
    complexLaplace (fun t ↦ a * (f t : ℂ) + b * (g t : ℂ)) s =
      a * complexLaplace (fun t ↦ (f t : ℂ)) s + b * complexLaplace (fun t ↦ (g t : ℂ)) s := by
  change complexLaplace ((fun t ↦ a * (f t : ℂ)) + (fun t ↦ b * (g t : ℂ))) s = _
  rw [complexLaplace_add (integrableOn_cexp_const_mul a hf) (integrableOn_cexp_const_mul b hg),
    complexLaplace_const_mul, complexLaplace_const_mul]

/-- Laplace-domain polynomial relation for the decoupled rotor speed and PI controller ODEs under
zero initial conditions. -/
theorem laplace_rotor_decoupled_eq (p : FowtLinearization) (K : PitchController)
    {ω ω' β β' v : ℝ → ℝ} {s : ℂ}
    (hω_cont : ContinuousOn ω (Ici 0)) (hβ_cont : ContinuousOn β (Ici 0))
    (hω_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ω (ω' t) t)
    (hβ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt β (β' t) t)
    (hω0 : ω 0 = 0) (hβ0 : β 0 = 0)
    (hω_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (ω t : ℂ)) (Ioi 0))
    (hω'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (ω' t : ℂ)) (Ioi 0))
    (hβ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (β t : ℂ)) (Ioi 0))
    (hβ'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (β' t : ℂ)) (Ioi 0))
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (v t : ℂ)) (Ioi 0))
    (hode_ω : ∀ t ∈ Ioi (0 : ℝ),
      ω' t = (p.Ng / p.Jr) * (p.dTaOmg * ω t + p.dTaV * v t + p.dTaBeta * β t))
    (hode_β : ∀ t ∈ Ioi (0 : ℝ), β' t = K.kP * ω' t + K.kI * ω t) :
    ((chiRot p K).map Complex.ofRealHom).eval s * complexLaplace (fun t ↦ (ω t : ℂ)) s =
      (((p.Ng / p.Jr) * p.dTaV : ℝ) : ℂ) * s * complexLaplace (fun t ↦ (v t : ℂ)) s := by
  have hLω' : complexLaplace (fun t ↦ (ω' t : ℂ)) s =
      s * complexLaplace (fun t ↦ (ω t : ℂ)) s := by
    simpa [Function.comp_def, hω0] using
      complexLaplace_deriv_eq (Complex.continuous_ofReal.comp_continuousOn hω_cont)
        (fun t ht ↦ (hω_deriv t ht).ofReal_comp) hω_int hω'_int
  have hLβ' : complexLaplace (fun t ↦ (β' t : ℂ)) s =
      s * complexLaplace (fun t ↦ (β t : ℂ)) s := by
    simpa [Function.comp_def, hβ0] using
      complexLaplace_deriv_eq (Complex.continuous_ofReal.comp_continuousOn hβ_cont)
        (fun t ht ↦ (hβ_deriv t ht).ofReal_comp) hβ_int hβ'_int
  have hPI : s * complexLaplace (fun t ↦ (β t : ℂ)) s =
      ((K.kP : ℂ) * s + (K.kI : ℂ)) * complexLaplace (fun t ↦ (ω t : ℂ)) s := by
    have hc : complexLaplace (fun t ↦ (β' t : ℂ)) s =
        complexLaplace (fun t ↦ (K.kP : ℂ) * (ω' t : ℂ) + (K.kI : ℂ) * (ω t : ℂ)) s :=
      complexLaplace_congr_Ioi fun t ht ↦ by exact_mod_cast hode_β t ht
    rw [← hLβ', hc, complexLaplace_linComb2 _ _ hω'_int hω_int, hLω']; ring
  set c1 : ℂ := (((p.Ng / p.Jr) * p.dTaOmg : ℝ) : ℂ)
  set c2 : ℂ := (((p.Ng / p.Jr) * p.dTaV : ℝ) : ℂ)
  set c3 : ℂ := (((p.Ng / p.Jr) * p.dTaBeta : ℝ) : ℂ)
  have hRot : s * complexLaplace (fun t ↦ (ω t : ℂ)) s =
      c1 * complexLaplace (fun t ↦ (ω t : ℂ)) s + c2 * complexLaplace (fun t ↦ (v t : ℂ)) s +
      c3 * complexLaplace (fun t ↦ (β t : ℂ)) s := by
    have hc : complexLaplace (fun t ↦ (ω' t : ℂ)) s =
        complexLaplace ((fun t ↦ c1 * (ω t : ℂ) + c2 * (v t : ℂ)) +
          (fun t ↦ c3 * (β t : ℂ))) s := by
      refine complexLaplace_congr_Ioi fun t ht ↦ ?_
      simp only [Pi.add_apply, c1, c2, c3]
      have hreal : ω' t = ((p.Ng / p.Jr) * p.dTaOmg) * ω t +
          ((p.Ng / p.Jr) * p.dTaV) * v t + ((p.Ng / p.Jr) * p.dTaBeta) * β t := by
        rw [hode_ω t ht]; ring
      exact_mod_cast hreal
    have hInt12 : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * t) * (c1 * (ω t : ℂ) + c2 * (v t : ℂ))) (Ioi 0) := by
      have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * (c1 * (ω t : ℂ) + c2 * (v t : ℂ))) =
          (fun t : ℝ ↦ Complex.exp (-s * t) * (c1 * (ω t : ℂ))) +
          (fun t : ℝ ↦ Complex.exp (-s * t) * (c2 * (v t : ℂ))) := by
        funext t; simp only [Pi.add_apply]; ring
      rw [heq]; exact (integrableOn_cexp_const_mul c1 hω_int).add
        (integrableOn_cexp_const_mul c2 hv_int)
    rw [← hLω', hc, complexLaplace_add hInt12 (integrableOn_cexp_const_mul c3 hβ_int),
      complexLaplace_linComb2 c1 c2 hω_int hv_int, complexLaplace_const_mul]
  rw [chiRot_map_eval]
  linear_combination s * hRot + c3 * hPI

/-- Laplace-domain transfer relation
$\mathcal{L}[\omega](s) = G_{\mathrm{rot}}(s)\,\mathcal{L}[v](s)$ whenever
$\chi_{\mathrm{rot}}(s) \ne 0$. -/
theorem laplace_rotor_decoupled_transfer_eq (p : FowtLinearization) (K : PitchController)
    {ω ω' β β' v : ℝ → ℝ} {s : ℂ}
    (hs : ((chiRot p K).map Complex.ofRealHom).eval s ≠ 0)
    (hω_cont : ContinuousOn ω (Ici 0)) (hβ_cont : ContinuousOn β (Ici 0))
    (hω_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ω (ω' t) t)
    (hβ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt β (β' t) t)
    (hω0 : ω 0 = 0) (hβ0 : β 0 = 0)
    (hω_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (ω t : ℂ)) (Ioi 0))
    (hω'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (ω' t : ℂ)) (Ioi 0))
    (hβ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (β t : ℂ)) (Ioi 0))
    (hβ'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (β' t : ℂ)) (Ioi 0))
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (v t : ℂ)) (Ioi 0))
    (hode_ω : ∀ t ∈ Ioi (0 : ℝ),
      ω' t = (p.Ng / p.Jr) * (p.dTaOmg * ω t + p.dTaV * v t + p.dTaBeta * β t))
    (hode_β : ∀ t ∈ Ioi (0 : ℝ), β' t = K.kP * ω' t + K.kI * ω t) :
    complexLaplace (fun t ↦ (ω t : ℂ)) s =
      rotorTransferExact p K s * complexLaplace (fun t ↦ (v t : ℂ)) s := by
  have heq := laplace_rotor_decoupled_eq p K hω_cont hβ_cont hω_deriv hβ_deriv hω0 hβ0
    hω_int hω'_int hβ_int hβ'_int hv_int hode_ω hode_β
  rw [rotorTransferExact_def, div_mul_eq_mul_div, ← heq, mul_div_cancel_left₀ _ hs]

private lemma chiRot_imag_factorization {p : FowtLinearization} {K : PitchController}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI)
    {nu : ℝ} (hnu : nu ≠ 0) (hzeta : zetaRot p K ≠ 0) :
    ((chiRot p K).map Complex.ofRealHom).eval (Complex.I * (nu : ℂ)) =
      (2 * (zetaRot p K : ℂ) * (nuRot p K : ℂ)) * Complex.I * (nu : ℂ) *
        (1 + (Complex.I / (2 * (zetaRot p K : ℂ))) *
          ((nu : ℂ) / (nuRot p K : ℂ) - (nuRot p K : ℂ) / (nu : ℂ))) := by
  have hnuRot : (nuRot p K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (nuRot_pos p K hp har hkI))
  have hnuC : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu
  have hzetaC : (zetaRot p K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzeta
  rw [chiRot_eq_standard_form p K hp har hkI]
  simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  change (Complex.I * (nu : ℂ)) ^ 2 + ((2 * zetaRot p K * nuRot p K : ℝ) : ℂ) *
      (Complex.I * (nu : ℂ)) + ((nuRot p K ^ 2 : ℝ) : ℂ) = _
  push_cast
  have hI : (Complex.I * (nu : ℂ)) ^ 2 = -((nu : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI]
  field_simp [hnuRot, hnuC, hzetaC]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

private lemma bandpass_denom_ne_zero (z w nu : ℝ) :
    (1 : ℂ) + (Complex.I / (2 * (z : ℂ))) * ((nu : ℂ) / (w : ℂ) - (w : ℂ) / (nu : ℂ)) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  have hrew : (1 : ℂ) + (Complex.I / (2 * (z : ℂ))) * ((nu : ℂ) / (w : ℂ) - (w : ℂ) / (nu : ℂ)) =
      (1 : ℂ) + Complex.I * (((1 / (2 * z)) * (nu / w - w / nu) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrew] at hre; simp at hre

/-- Band-pass frequency-response identity for `rotorTransferExact` at $s = i \nu$. -/
theorem rotorTransferExact_freq_response (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI)
    {nu : ℝ} (hnu : nu ≠ 0) (hzeta : zetaRot p K ≠ 0) :
    rotorTransferExact p K (Complex.I * (nu : ℂ)) =
      (1 / (1 + (Complex.I / (2 * (zetaRot p K : ℂ))) *
        ((nu : ℂ) / (nuRot p K : ℂ) - (nuRot p K : ℂ) / (nu : ℂ)))) *
        (((-p.dTaV) / (p.dTaOmg + p.dTaBeta * K.kP) : ℝ) : ℂ) := by
  have hp' := (FowtLinearization.isPhysical_iff p).mp hp
  have hNgC : (p.Ng : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp'.1)
  have hJrC : (p.Jr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp'.2.1)
  have hnuC : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu
  have hlin : p.dTaOmg + p.dTaBeta * K.kP ≠ 0 := by
    intro hzero; apply hzeta; rw [zetaRot_def]
    have hnum : (p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP = 0 := by
      linear_combination (p.Ng / p.Jr) * hzero
    simp [hnum]
  have hlinC : (p.dTaOmg : ℂ) + (p.dTaBeta : ℂ) * (K.kP : ℂ) ≠ 0 := by exact_mod_cast hlin
  have hD_ne := bandpass_denom_ne_zero (zetaRot p K) (nuRot p K) nu
  have h2znC : 2 * (zetaRot p K : ℂ) * (nuRot p K : ℂ) =
      -((p.Ng : ℂ) / (p.Jr : ℂ)) * ((p.dTaOmg : ℂ) + (p.dTaBeta : ℂ) * (K.kP : ℂ)) := by
    have hreal : 2 * zetaRot p K * nuRot p K = -(p.Ng / p.Jr) * (p.dTaOmg + p.dTaBeta * K.kP) := by
      rw [two_mul_zetaRot_mul_nuRot hp har hkI]; ring
    exact_mod_cast hreal
  rw [rotorTransferExact_def, chiRot_imag_factorization hp har hkI hnu hzeta, h2znC]
  push_cast
  field_simp [hNgC, hJrC, hnuC, hlinC, hD_ne, Complex.I_ne_zero]

/-- Band-pass frequency-response identity for `rotorTransferPaper` at $s = i \nu$. -/
theorem rotorTransferPaper_freq_response (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI)
    {nu : ℝ} (hnu : nu ≠ 0) (hzeta : zetaRot p K ≠ 0) :
    rotorTransferPaper p K (Complex.I * (nu : ℂ)) =
      (1 / (1 + (Complex.I / (2 * (zetaRot p K : ℂ))) *
        ((nu : ℂ) / (nuRot p K : ℂ) - (nuRot p K : ℂ) / (nu : ℂ)))) *
        (((-p.dTaV) / ((p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP) : ℝ) : ℂ) := by
  have hnuC : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu
  have hdenC : ((p.Ng : ℂ) / (p.Jr : ℂ)) * (p.dTaOmg : ℂ) +
      ((p.Ng : ℂ) / (p.Jr : ℂ)) * (p.dTaBeta : ℂ) * (K.kP : ℂ) ≠ 0 := by
    have hreal : (p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP ≠ 0 :=
      fun hzero ↦ hzeta (by rw [zetaRot_def, hzero]; simp)
    exact_mod_cast hreal
  have hD_ne := bandpass_denom_ne_zero (zetaRot p K) (nuRot p K) nu
  have h2znC : 2 * (zetaRot p K : ℂ) * (nuRot p K : ℂ) =
      -(((p.Ng : ℂ) / (p.Jr : ℂ)) * (p.dTaOmg : ℂ) +
        ((p.Ng : ℂ) / (p.Jr : ℂ)) * (p.dTaBeta : ℂ) * (K.kP : ℂ)) := by
    exact_mod_cast two_mul_zetaRot_mul_nuRot hp har hkI
  rw [rotorTransferPaper_def, chiRot_imag_factorization hp har hkI hnu hzeta, h2znC]
  push_cast
  field_simp [hnuC, hdenC, hD_ne, Complex.I_ne_zero]

/-- At any physical above-rated operating point with $N_g \ne J_r$ and $k_P \ge 0$, $k_I > 0$,
the printed rotor transfer function disagrees with the exact one at $s = 1$. -/
theorem rotorTransferPaper_ne_exact_of_ng_ne_jr (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hng : p.Ng ≠ p.Jr)
    (hkP : 0 ≤ K.kP) (hkI : 0 < K.kI) :
    rotorTransferPaper p K 1 ≠ rotorTransferExact p K 1 := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, hJr, -, -, -, -⟩; rcases har with ⟨hdTaV, -, hdTaOmg, -, hdTaBeta, -⟩
  have hratio_pos : 0 < p.Ng / p.Jr := div_pos hNg hJr
  have hchi_pos : 0 < (chiRot p K).eval 1 := by
    rw [chiRot_eval]
    have h1 : 0 < -((p.Ng / p.Jr) * p.dTaOmg) := by nlinarith
    have h2 : 0 < -((p.Ng / p.Jr) * p.dTaBeta) * (K.kP * 1 + K.kI) :=
      mul_pos (by nlinarith) (by linarith)
    linarith
  have hchiC : ((chiRot p K).map Complex.ofRealHom).eval 1 = (((chiRot p K).eval 1 : ℝ) : ℂ) := by
    simp only [chiRot_map_eval, chiRot_eval]; push_cast; ring
  have hchiC_ne : (((chiRot p K).eval 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hchi_pos)
  intro h
  rw [rotorTransferPaper_def, rotorTransferExact_def, hchiC, mul_one, mul_one] at h
  have hreal : p.dTaV = (p.Ng / p.Jr) * p.dTaV :=
    Complex.ofReal_injective ((div_left_inj₀ hchiC_ne).mp h)
  have hratio : p.Ng / p.Jr = 1 := by
    rcases mul_eq_zero.mp (show (1 - p.Ng / p.Jr) * p.dTaV = 0 by linarith) with h1 | h2
    · linarith
    · exact absurd h2 (ne_of_gt hdTaV)
  exact hng ((div_eq_one_iff_eq (ne_of_gt hJr)).mp hratio)

/-- Concrete counterexample showing that the printed rotor transfer function disagrees with the
exact transfer function at a physical above-rated operating point matching the baseline parameters
($N_g = 1$, $J_r = 3.1 \times 10^5$, omitted $N_g / J_r$ factor). -/
theorem rotorTransferPaper_ne_exact_counterexample :
    ∃ p : FowtLinearization, p.IsPhysical ∧ p.IsAboveRated ∧
      rotorTransferPaper p ⟨1, 1, 0, 0⟩ 1 ≠ rotorTransferExact p ⟨1, 1, 0, 0⟩ 1 := by
  let p : FowtLinearization :=
    ⟨1, 310000, 30000000, 100000, 1450000, 150, 2980.9, 354.8,
      -58597.1, -5658.0, -152347.8, -16052.2, 1000⟩
  have hp : p.IsPhysical := by simp only [FowtLinearization.isPhysical_iff, p]; norm_num
  have har : p.IsAboveRated := by simp only [FowtLinearization.isAboveRated_iff, p]; norm_num
  exact ⟨p, hp, har, rotorTransferPaper_ne_exact_of_ng_ne_jr p ⟨1, 1, 0, 0⟩ hp har
    (by norm_num [p]) (by norm_num) (by norm_num)⟩

private lemma rosco_params_ne_zero {p : FowtLinearization}
    (hp : p.IsPhysical) (har : p.IsAboveRated) :
    p.Ng ≠ 0 ∧ p.Jr ≠ 0 ∧ p.dTaBeta ≠ 0 ∧ (p.Ng / p.Jr) * p.dTaBeta < 0 := by
  have hp' := (FowtLinearization.isPhysical_iff p).mp hp
  have har' := (FowtLinearization.isAboveRated_iff p).mp har
  exact ⟨ne_of_gt hp'.1, ne_of_gt hp'.2.1, ne_of_lt har'.2.2.2.2.1,
    mul_neg_of_pos_of_neg (div_pos hp'.1 hp'.2.1) har'.2.2.2.2.1⟩

/-- ROSCO integral-gain magnitude identity in terms of $\nu_{\mathrm{rot}}$. -/
theorem rosco_abs_kI_eq (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    |K.kI| = |(nuRot p K) ^ 2 / ((p.Ng / p.Jr) * p.dTaBeta)| := by
  obtain ⟨hNg, hJr, hdB, -⟩ := rosco_params_ne_zero hp har
  rw [nuRot_sq_eq hp har hkI]
  have hdiv : -(p.Ng / p.Jr) * p.dTaBeta * K.kI / ((p.Ng / p.Jr) * p.dTaBeta) = -K.kI := by
    field_simp [hNg, hJr, hdB]
  rw [hdiv, abs_neg]

/-- ROSCO proportional-gain magnitude identity in terms of $\nu_{\mathrm{rot}}$ and
$\zeta_{\mathrm{rot}}$. -/
theorem rosco_abs_kP_eq (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hkI : 0 < K.kI) :
    |K.kP| = |((p.Ng / p.Jr) * p.dTaOmg + 2 * zetaRot p K * nuRot p K) /
      ((p.Ng / p.Jr) * p.dTaBeta)| := by
  obtain ⟨hNg, hJr, hdB, -⟩ := rosco_params_ne_zero hp har
  rw [two_mul_zetaRot_mul_nuRot hp har hkI]
  have hdiv :
      ((p.Ng / p.Jr) * p.dTaOmg +
        -((p.Ng / p.Jr) * p.dTaOmg + (p.Ng / p.Jr) * p.dTaBeta * K.kP)) /
        ((p.Ng / p.Jr) * p.dTaBeta) = -K.kP := by
    field_simp [hNg, hJr, hdB]; ring
  rw [hdiv, abs_neg]

/-- ROSCO PI tuning inversion: prescribing target $\nu^* > 0$ and $\zeta^*$ yields gains with
$k_I > 0$, $\nu_{\mathrm{rot}} = \nu^*$, and $\zeta_{\mathrm{rot}} = \zeta^*$. -/
theorem rosco_pi_inversion (p : FowtLinearization)
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (nuStar zetaStar kBeta kTaug : ℝ) (hnu : 0 < nuStar) :
    let K : PitchController :=
      ⟨-((p.Ng / p.Jr) * p.dTaOmg + 2 * zetaStar * nuStar) / ((p.Ng / p.Jr) * p.dTaBeta),
        -(nuStar ^ 2) / ((p.Ng / p.Jr) * p.dTaBeta), kBeta, kTaug⟩
    0 < K.kI ∧ nuRot p K = nuStar ∧ zetaRot p K = zetaStar := by
  obtain ⟨hNg, hJr, hdB, hfac_neg⟩ := rosco_params_ne_zero hp har
  intro K
  have hkI_pos : 0 < K.kI := div_pos_of_neg_of_neg (by nlinarith) hfac_neg
  have hnuRot : nuRot p K = nuStar := by
    rw [nuRot_def]
    have hrad : -(p.Ng / p.Jr) * p.dTaBeta * K.kI = nuStar ^ 2 := by
      dsimp only [K]; field_simp [hNg, hJr, hdB]
    rw [hrad, Real.sqrt_sq (le_of_lt hnu)]
  have hzetaRot : zetaRot p K = zetaStar := by
    rw [zetaRot_def, hnuRot]
    have hnu_ne : nuStar ≠ 0 := ne_of_gt hnu
    dsimp only [K]; field_simp [hNg, hJr, hdB, hnu_ne]; ring
  exact ⟨hkI_pos, hnuRot, hzetaRot⟩

/-! ## Simplified Platform Dynamics -/

/-- Decoupled platform state matrix $A_{\mathrm{plt}} \in \mathbb{R}^{2 \times 2}$. -/
noncomputable def platformMatrix (p : FowtLinearization) (K : PitchController) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1],
    ![-(p.Kt / p.Jt), (1 / p.Jt) * (-p.Dt - p.ht ^ 2 * p.dFaV + K.kBeta * p.ht * p.dFaBeta)]]

/-- Definitional equation for `platformMatrix`. -/
lemma platformMatrix_def (p : FowtLinearization) (K : PitchController) :
    platformMatrix p K =
      ![![0, 1],
        ![-(p.Kt / p.Jt),
          (1 / p.Jt) * (-p.Dt - p.ht ^ 2 * p.dFaV + K.kBeta * p.ht * p.dFaBeta)]] := by rfl

/-- Decoupled platform disturbance input matrix $B_{d,\mathrm{plt}} \in \mathbb{R}^{2 \times 2}$. -/
noncomputable def platformDisturbanceMatrix (p : FowtLinearization) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 0], ![(p.ht / p.Jt) * p.dFaV, (1 / p.Jt) * p.dTaW]]

/-- Definitional equation for `platformDisturbanceMatrix`. -/
lemma platformDisturbanceMatrix_def (p : FowtLinearization) :
    platformDisturbanceMatrix p =
      ![![0, 0], ![(p.ht / p.Jt) * p.dFaV, (1 / p.Jt) * p.dTaW]] := by rfl

/-- The decoupled platform matrix $A_{\mathrm{plt}}$ equals the lower-right $2 \times 2$ block
of `closedLoopMatrix`. -/
theorem platformMatrix_eq_submatrix_closedLoopMatrix (p : FowtLinearization) (K : PitchController)
    (i j : Fin 2) :
    platformMatrix p K i j = closedLoopMatrix p K (i.natAdd 2) (j.natAdd 2) := by
  rw [platformMatrix_def, closedLoopMatrix_eq_explicit]
  fin_cases i <;> fin_cases j <;> rfl

/-- The characteristic polynomial of $A_{\mathrm{plt}}$ coincides with $\chi_{\mathrm{plt}}(s)$. -/
theorem platformMatrix_sisoDenomPoly_eq_chiPlt (p : FowtLinearization) (K : PitchController) :
    Matrix.sisoDenomPoly (platformMatrix p K) = chiPlt p K := by
  apply Polynomial.funext; intro s
  rw [Matrix.sisoDenomPoly_eval, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, chiPlt_eval]
  rw [platformMatrix_def]; simp; ring

/-- Decoupled platform transfer matrix
$G_{\mathrm{plt}}(s) = (s I - A_{\mathrm{plt}})^{-1} B_{d,\mathrm{plt}}$. -/
noncomputable def platformTransferMatrix (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (platformMatrix p K).map Complex.ofRealHom)⁻¹ *
    (platformDisturbanceMatrix p).map Complex.ofRealHom

/-- Definitional equation for `platformTransferMatrix`. -/
lemma platformTransferMatrix_def (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    platformTransferMatrix p K s =
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (platformMatrix p K).map Complex.ofRealHom)⁻¹ *
        (platformDisturbanceMatrix p).map Complex.ofRealHom := by rfl

/-- Explicit first-row entries $(G_{\mathrm{plt}, 1, 1}(s), G_{\mathrm{plt}, 1, 2}(s))$ whenever
$\chi_{\mathrm{plt}}(s) \ne 0$. -/
theorem platformTransferMatrix_row0_eq (p : FowtLinearization) (K : PitchController) {s : ℂ}
    (hs : ((chiPlt p K).map Complex.ofRealHom).eval s ≠ 0) :
    platformTransferMatrix p K s 0 0 =
      ((((p.ht / p.Jt) * p.dFaV : ℝ) : ℂ) / ((chiPlt p K).map Complex.ofRealHom).eval s) ∧
    platformTransferMatrix p K s 0 1 =
      ((((1 / p.Jt) * p.dTaW : ℝ) : ℂ) / ((chiPlt p K).map Complex.ofRealHom).eval s) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (platformMatrix p K).map Complex.ofRealHom
  set B : Matrix (Fin 2) (Fin 2) ℂ := (platformDisturbanceMatrix p).map Complex.ofRealHom
  have hdet : M.det = ((chiPlt p K).map Complex.ofRealHom).eval s := by
    have h := congr_arg (fun q : ℝ[X] ↦ (q.map Complex.ofRealHom).eval s)
      (platformMatrix_sisoDenomPoly_eq_chiPlt p K)
    rw [← Matrix.sisoDenomPoly_map, Matrix.sisoDenomPoly_eval] at h
    exact h
  have hdet_ne : M.det ≠ 0 := by rwa [hdet]
  have hmul : M.det • (M⁻¹ * B) = M.adjugate * B := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hdet_ne, one_smul]
  have hinvB : M⁻¹ * B = (M.det)⁻¹ • (M.adjugate * B) := by
    rw [← hmul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  rw [platformTransferMatrix_def, hinvB, Matrix.smul_apply, Matrix.smul_apply, hdet]
  constructor
  · rw [div_eq_inv_mul]; congr 1
    simp only [M, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply]
    rw [platformMatrix_def, platformDisturbanceMatrix_def]; simp
  · rw [div_eq_inv_mul]; congr 1
    simp only [M, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply]
    rw [platformMatrix_def, platformDisturbanceMatrix_def]; simp

/-- Laplace-domain platform pitch response
$\mathcal{L}[\phi](s) = G_{\mathrm{plt}, 1, 1}(s)\,\mathcal{L}[v](s) +
G_{\mathrm{plt}, 1, 2}(s)\,\mathcal{L}[w](s)$ derived from the decoupled second-order platform ODE
via `LaplaceTransform.complexLaplace_real_dampedSecondOrder_zero_init`. -/
theorem laplace_platform_decoupled_eq (p : FowtLinearization) (K : PitchController)
    {φ φ' φ'' v w : ℝ → ℝ} {s : ℂ}
    (hs : ((chiPlt p K).map Complex.ofRealHom).eval s ≠ 0)
    (hcont : ContinuousOn φ (Ici 0)) (hcont' : ContinuousOn φ' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ' (φ'' t) t)
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      φ'' t + ((1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta)) * φ' t +
        (p.Kt / p.Jt) * φ t =
      ((p.ht / p.Jt) * p.dFaV) * v t + ((1 / p.Jt) * p.dTaW) * w t)
    (hφ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (φ t : ℂ)) (Ioi 0))
    (hφ'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (φ' t : ℂ)) (Ioi 0))
    (hφ''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (φ'' t : ℂ)) (Ioi 0))
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (v t : ℂ)) (Ioi 0))
    (hw_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (w t : ℂ)) (Ioi 0))
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 0) :
    complexLaplace (fun t ↦ (φ t : ℂ)) s =
      platformTransferMatrix p K s 0 0 * complexLaplace (fun t ↦ (v t : ℂ)) s +
        platformTransferMatrix p K s 0 1 * complexLaplace (fun t ↦ (w t : ℂ)) s := by
  have hdenom :
      s ^ 2 +
        (((1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta) : ℝ) : ℂ) * s +
        ((p.Kt / p.Jt : ℝ) : ℂ) ≠ 0 := by simpa [chiPlt_map_eval] using hs
  have hsol := complexLaplace_real_dampedSecondOrder_zero_init hcont hcont' hderiv hderiv' hode
    hφ_int hφ'_int hφ''_int hφ0 hφ'0 hdenom
  have hcongr :
      complexLaplace
        (fun t ↦ ((((p.ht / p.Jt) * p.dFaV) * v t + ((1 / p.Jt) * p.dTaW) * w t : ℝ) : ℂ)) s =
      (((p.ht / p.Jt) * p.dFaV : ℝ) : ℂ) * complexLaplace (fun t ↦ (v t : ℂ)) s +
        (((1 / p.Jt) * p.dTaW : ℝ) : ℂ) * complexLaplace (fun t ↦ (w t : ℂ)) s := by
    have heq : (fun t ↦ ((((p.ht / p.Jt) * p.dFaV) * v t +
          ((1 / p.Jt) * p.dTaW) * w t : ℝ) : ℂ)) =
        fun t ↦ (((p.ht / p.Jt) * p.dFaV : ℝ) : ℂ) * (v t : ℂ) +
          (((1 / p.Jt) * p.dTaW : ℝ) : ℂ) * (w t : ℂ) := by funext t; push_cast; ring
    rw [heq, complexLaplace_linComb2 _ _ hv_int hw_int]
  rcases platformTransferMatrix_row0_eq p K hs with ⟨h00, h01⟩
  rw [hsol, hcongr, h00, h01, chiPlt_map_eval]
  ring

/-- Platform pitch natural angular frequency $\nu_{\mathrm{plt}} = \sqrt{K_t / J_t}$. -/
noncomputable def nuPlt (p : FowtLinearization) : ℝ :=
  Real.sqrt (p.Kt / p.Jt)

/-- Definitional equation for `nuPlt`. -/
lemma nuPlt_def (p : FowtLinearization) : nuPlt p = Real.sqrt (p.Kt / p.Jt) := by rfl

/-- Decoupled platform pitch damping ratio $\zeta_{\mathrm{plt}}$. -/
noncomputable def zetaPlt (p : FowtLinearization) (K : PitchController) : ℝ :=
  (1 / (2 * Real.sqrt (p.Kt * p.Jt))) *
    (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta)

/-- Definitional equation for `zetaPlt`. -/
lemma zetaPlt_def (p : FowtLinearization) (K : PitchController) :
    zetaPlt p K =
      (1 / (2 * Real.sqrt (p.Kt * p.Jt))) *
        (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta) := by rfl

/-- Positivity of $\nu_{\mathrm{plt}}$ at a physical operating point. -/
theorem nuPlt_pos (p : FowtLinearization) (hp : p.IsPhysical) : 0 < nuPlt p := by
  rw [FowtLinearization.isPhysical_iff] at hp; rcases hp with ⟨-, -, hJt, -, hKt, -⟩
  rw [nuPlt_def]; exact Real.sqrt_pos.mpr (div_pos hKt hJt)

private lemma nuPlt_sq_eq {p : FowtLinearization} (hp : p.IsPhysical) :
    nuPlt p ^ 2 = p.Kt / p.Jt := by
  rw [FowtLinearization.isPhysical_iff] at hp; rcases hp with ⟨-, -, hJt, -, hKt, -⟩
  rw [nuPlt_def]; exact Real.sq_sqrt (le_of_lt (div_pos hKt hJt))

private lemma two_mul_zetaPlt_mul_nuPlt {p : FowtLinearization} {K : PitchController}
    (hp : p.IsPhysical) :
    2 * zetaPlt p K * nuPlt p =
      (1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta) := by
  rw [FowtLinearization.isPhysical_iff] at hp; rcases hp with ⟨-, -, hJt, -, hKt, -⟩
  have hsKt : Real.sqrt p.Kt ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKt)
  have hsJt : Real.sqrt p.Jt ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hJt)
  have hJt_ne : p.Jt ≠ 0 := ne_of_gt hJt
  rw [zetaPlt_def, nuPlt_def, Real.sqrt_mul (le_of_lt hKt), Real.sqrt_div (le_of_lt hKt)]
  have hsq : Real.sqrt p.Jt ^ 2 = p.Jt := Real.sq_sqrt (le_of_lt hJt)
  field_simp [hsKt, hsJt, hJt_ne]; rw [hsq]; ring

/-- Standard second-order oscillatory form of $\chi_{\mathrm{plt}}(s)$. -/
theorem chiPlt_eq_standard_form (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) :
    chiPlt p K =
      X ^ 2 + C (2 * zetaPlt p K * nuPlt p) * X + C (nuPlt p ^ 2) := by
  apply Polynomial.funext; intro s
  simp only [chiPlt_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, two_mul_zetaPlt_mul_nuPlt hp, nuPlt_sq_eq hp]

/-- Low-pass frequency-response identities for the first row of `platformTransferMatrix`
at $s = i \nu$. -/
theorem platformTransferMatrix_row0_freq_response (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (nu : ℝ)
    (hs : ((chiPlt p K).map Complex.ofRealHom).eval (Complex.I * (nu : ℂ)) ≠ 0) :
    platformTransferMatrix p K (Complex.I * (nu : ℂ)) 0 0 =
      (1 - ((nu / nuPlt p : ℝ) : ℂ) ^ 2 +
        2 * Complex.I * (zetaPlt p K : ℂ) * ((nu / nuPlt p : ℝ) : ℂ))⁻¹ *
        (((p.ht / p.Kt) * p.dFaV : ℝ) : ℂ) ∧
    platformTransferMatrix p K (Complex.I * (nu : ℂ)) 0 1 =
      (1 - ((nu / nuPlt p : ℝ) : ℂ) ^ 2 +
        2 * Complex.I * (zetaPlt p K : ℂ) * ((nu / nuPlt p : ℝ) : ℂ))⁻¹ *
        (((1 / p.Kt) * p.dTaW : ℝ) : ℂ) := by
  have hp' := (FowtLinearization.isPhysical_iff p).mp hp
  have hnuPlt_ne : (nuPlt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (nuPlt_pos p hp))
  have hJt_ne : (p.Jt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp'.2.2.1)
  have hKt_ne : (p.Kt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp'.2.2.2.2.1)
  set D : ℂ := 1 - ((nu / nuPlt p : ℝ) : ℂ) ^ 2 +
    2 * Complex.I * (zetaPlt p K : ℂ) * ((nu / nuPlt p : ℝ) : ℂ)
  have hchi :
      ((chiPlt p K).map Complex.ofRealHom).eval (Complex.I * (nu : ℂ)) =
        ((p.Kt : ℂ) / (p.Jt : ℂ)) * D := by
    rw [chiPlt_eq_standard_form p K hp]
    simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    change (Complex.I * (nu : ℂ)) ^ 2 + ((2 * zetaPlt p K * nuPlt p : ℝ) : ℂ) *
        (Complex.I * (nu : ℂ)) + ((nuPlt p ^ 2 : ℝ) : ℂ) = _
    have hsq : (nuPlt p : ℂ) ^ 2 = (p.Kt : ℂ) / (p.Jt : ℂ) := by exact_mod_cast nuPlt_sq_eq hp
    have hI : (Complex.I * (nu : ℂ)) ^ 2 = -((nu : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    dsimp only [D]; push_cast; rw [hI, ← hsq]
    field_simp [hnuPlt_ne]; ring
  have hD_ne : D ≠ 0 := fun hzero ↦ hs (by rw [hchi, hzero, mul_zero])
  rcases platformTransferMatrix_row0_eq p K hs with ⟨h00, h01⟩
  rw [h00, h01, hchi]
  constructor
  · push_cast; field_simp [hD_ne, hJt_ne, hKt_ne]
  · push_cast; field_simp [hD_ne, hJt_ne, hKt_ne]

end Papers.arxiv_2211_10362

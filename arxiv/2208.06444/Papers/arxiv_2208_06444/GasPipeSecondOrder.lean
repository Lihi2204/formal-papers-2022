module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v2), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_06444.GasPipeCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Pipe Pressure Sensitivity Calculus

This module continues `Papers.arxiv_2208_06444.GasPipeCalculus` by establishing under standard
Lean axioms the closed-form second-order partial derivatives of the implicit subsonic pipe
pressure function $p(x, p_u, \chi)$, their exact sign laws, Schwarz symmetry across $\chi = 0$,
and the flow-reversal derivative identities and inequalities.

## Main declarations

- `Papers.arxiv_2208_06444.pipePressureDerivPuPu`,
  `Papers.arxiv_2208_06444.hasDerivAt_pipePressureDerivPu_pu`,
  `Papers.arxiv_2208_06444.pipePressureDerivPuPu_sign`:
  closed-form second partial derivative $\partial_{p_u}^2 p(x, p_u, \chi)$ and sign identity
  $\mathrm{sign}(\partial_{p_u}^2 p) = -\mathrm{sign}(\chi)$ for $x > 0$.
- `Papers.arxiv_2208_06444.pipePressureDerivPuFlux`,
  `Papers.arxiv_2208_06444.hasDerivAt_pipePressureDerivPu_flux`,
  `Papers.arxiv_2208_06444.hasDerivAt_pipePressureDerivFlux_pu`,
  `Papers.arxiv_2208_06444.pipePressureDerivPuFlux_pos`:
  closed-form mixed second partial derivative $\partial_\chi \partial_{p_u} p = \partial_{p_u}
  \partial_\chi p$, vanishing at $\chi = 0$, and strict positivity for $x > 0, \chi \ne 0$.
- `Papers.arxiv_2208_06444.massFluxAux`,
  `Papers.arxiv_2208_06444.massFluxAux_sign`,
  `Papers.arxiv_2208_06444.massFluxAuxDerivFlux`,
  `Papers.arxiv_2208_06444.massFluxAuxDerivFlux_pos`,
  `Papers.arxiv_2208_06444.pipePressureDerivFluxFlux`,
  `Papers.arxiv_2208_06444.hasDerivAt_pipePressureDerivFlux_flux`,
  `Papers.arxiv_2208_06444.pipePressureDerivFluxFlux_neg_of_flux_pos`:
  auxiliary sensitivity function $\xi(x, p_u, \chi)$, its derivative and sign laws, and strict
  concavity $\partial_\chi^2 p < 0$ for $x > 0, \chi > 0$.
- `Papers.arxiv_2208_06444.pipePressureDerivFlux_reverse_lt`,
  `Papers.arxiv_2208_06444.reversedFluxDerivDeriv`,
  `Papers.arxiv_2208_06444.hasDerivAt_reversedFluxDeriv`,
  `Papers.arxiv_2208_06444.reversedFluxDerivDeriv_pos_of_flux_neg`,
  `Papers.arxiv_2208_06444.slot3_pipePressureDerivFluxFlux_reverse_neg`,
  `Papers.arxiv_2208_06444.example_slot3_vs_composite_deriv`:
  flow-reversal derivative comparison for $\chi < 0$, positive total derivative of the reversed
  sensitivity, and concrete counterexample distinguishing the composite derivative from the
  literal slot-3 second partial derivative.

## Source correspondence

- `appendix.tex` (Appendix A, lines 61–478):
  Lemma A.2, Lemma A.3
  (`\label{thm:pressure_function_deriv_pq_sign}` and `\eqref{eq:pressure_function_deriv_qp_sign}`),
  Lemma A.4, Lemma A.5,
  and Lemma A.6.

## Formalization Notes

- In `appendix.tex` (Lemma A.6, lines 441–477, `arXiv:2208.06444v2`),
  the display $\frac{\partial^2 p}{\partial \chi^2}(x, p(x, p_u, \chi), -\chi) > 0$ for $\chi < 0$
  uses slot-3 partial-derivative notation for what the proof actually computes and uses in
  Theorem 5.5: the total derivative $\frac{\mathrm{d}}{\mathrm{d}\chi}\bigl[\partial_3 p(x,
  p(x, p_u, \chi), -\chi)\bigr] > 0$ holding $p_u$ fixed. Evaluating the literal slot-3 second
  partial derivative $\partial_3^2 p$ at $(x, p(x, p_u, \chi), -\chi)$ yields a strictly negative
  value ($< 0$) by Lemma A.4 since $-\chi > 0$; both the intended positive composite derivative and
  the concrete negative slot-3 counterexample are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

private theorem hasDerivAt_congr {f : ℝ → ℝ} {a d₁ d₂ : ℝ} (h : HasDerivAt f d₁ a)
    (hd : d₁ = d₂) : HasDerivAt f d₂ a :=
  hd ▸ h

/-! ### Second partial derivatives $\partial_{p_u}^2 p$, $\partial_\chi \partial_{p_u} p$, and
$\partial_{p_u} \partial_\chi p$ -/

/-- Closed-form second partial derivative $\frac{\partial^2 p}{\partial p_u^2}(x, p_u, \chi)$. -/
noncomputable def pipePressureDerivPuPu (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let p := pipePressure P x p_u χ
  ((p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) * (p ^ 2 - P.rsT * χ ^ 2) ^ 2 -
      (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) * (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2) /
    (pipeAuxFDeriv P χ p * p_u ^ 2 * (1 + P.agaAlpha * p_u) ^ 2 * (p ^ 2 - χ ^ 2 * P.rsT) ^ 2)

theorem pipePressureDerivPuPu_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressureDerivPuPu P x p_u χ =
      let p := pipePressure P x p_u χ
      ((p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) * (p ^ 2 - P.rsT * χ ^ 2) ^ 2 -
          (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) * (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2) /
        (pipeAuxFDeriv P χ p * p_u ^ 2 * (1 + P.agaAlpha * p_u) ^ 2 *
          (p ^ 2 - χ ^ 2 * P.rsT) ^ 2) := rfl

/-- Differentiation of $\frac{\partial p}{\partial p_u}(x, p_u, \chi)$ with respect to $p_u$. -/
theorem hasDerivAt_pipePressureDerivPu_pu {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun u ↦ pipePressureDerivPu P x u χ) (pipePressureDerivPuPu P x p_u χ) p_u := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hdp := hasDerivAt_pipePressure_pu hP hOut
  have hd_u := hasDerivAt_pipeAuxFDeriv hP hOut.1
  have hd_p := (hasDerivAt_pipeAuxFDeriv hP hp_sub).comp p_u hdp
  have hden_ne : pipeAuxFDeriv P χ p ≠ 0 := (pipeAuxFDeriv_pos hP hp_sub).ne'
  refine hasDerivAt_congr (hd_u.div hd_p hden_ne) ?_
  rw [pipePressureDerivPuPu_def, pipePressureDerivPu_def]
  change (pipeAuxFDeriv2 P χ p_u * pipeAuxFDeriv P χ p -
      pipeAuxFDeriv P χ p_u *
        (pipeAuxFDeriv2 P χ p * (pipeAuxFDeriv P χ p_u / pipeAuxFDeriv P χ p))) /
      pipeAuxFDeriv P χ p ^ 2 =
    ((p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) * (p ^ 2 - P.rsT * χ ^ 2) ^ 2 -
        (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) * (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2) /
      (pipeAuxFDeriv P χ p * p_u ^ 2 * (1 + P.agaAlpha * p_u) ^ 2 * (p ^ 2 - χ ^ 2 * P.rsT) ^ 2)
  rw [pipeAuxFDeriv_def P χ p_u, pipeAuxFDeriv_def P χ p,
    pipeAuxFDeriv2_def P χ p_u, pipeAuxFDeriv2_def P χ p]
  have hp_ne := hp_pos.ne'; have hpu_ne := hpu_pos.ne'
  have hcf_p_ne := hcf_p.ne'; have hcf_u_ne := hcf_u.ne'
  field_simp

/-- Sign law $\mathrm{sign}\!\left(\frac{\partial^2 p}{\partial p_u^2}(x, p_u, \chi)\right) =
-\mathrm{sign}(\chi)$ for $x > 0$. -/
theorem pipePressureDerivPuPu_sign {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hOut : HasSubsonicOutlet P x p_u χ) :
    Real.sign (pipePressureDerivPuPu P x p_u χ) = -Real.sign χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hFp := pipeAuxFDeriv_pos hP hp_sub
  have hden_pos : 0 < pipeAuxFDeriv P χ p * p_u ^ 2 * (1 + P.agaAlpha * p_u) ^ 2 *
      (p ^ 2 - χ ^ 2 * P.rsT) ^ 2 :=
    mul_pos (mul_pos (mul_pos hFp (sq_pos_of_pos hpu_pos)) (sq_pos_of_pos hcf_u))
      (sq_pos_of_pos hsub_p)
  rcases lt_trichotomy 0 χ with hpos | rfl | hneg
  · have hlt : p < p_u := pipePressure_lt_pu_of_flux_pos hP hx hpos hOut
    have hsm : StrictAntiOn (fun q ↦ 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * q) / q ^ 2))
        (subsonicInterval P χ) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
      · intro q hq
        have hq_pos := (subsonicInterval_bounds hP hq).2.2
        have hd1 : HasDerivAt (fun r ↦ 1 + 2 * P.agaAlpha * r) (2 * P.agaAlpha) q :=
          hasDerivAt_congr (((hasDerivAt_id q).const_mul (2 * P.agaAlpha)).const_add 1) (by ring)
        have hd : HasDerivAt (fun r ↦ 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * r) / r ^ 2))
            (P.rsT * χ ^ 2 * ((2 * P.agaAlpha * q ^ 2 -
              (1 + 2 * P.agaAlpha * q) * ((2 : ℕ) * q ^ (2 - 1))) / (q ^ 2) ^ 2)) q :=
          ((hd1.div (hasDerivAt_pow 2 q) (sq_pos_of_pos hq_pos).ne').const_mul
            (P.rsT * χ ^ 2)).const_add 1
        exact hd.continuousAt.continuousWithinAt
      · intro q hq; rw [interior_Ioo] at hq
        rcases subsonicInterval_bounds hP hq with ⟨-, hq_cf, hq_pos⟩
        have hd1 : HasDerivAt (fun r ↦ 1 + 2 * P.agaAlpha * r) (2 * P.agaAlpha) q :=
          hasDerivAt_congr (((hasDerivAt_id q).const_mul (2 * P.agaAlpha)).const_add 1) (by ring)
        have hd : HasDerivAt (fun r ↦ 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * r) / r ^ 2))
            (P.rsT * χ ^ 2 * ((2 * P.agaAlpha * q ^ 2 -
              (1 + 2 * P.agaAlpha * q) * ((2 : ℕ) * q ^ (2 - 1))) / (q ^ 2) ^ 2)) q :=
          ((hd1.div (hasDerivAt_pow 2 q) (sq_pos_of_pos hq_pos).ne').const_mul
            (P.rsT * χ ^ 2)).const_add 1
        rw [hd.deriv]
        have hq_ne := hq_pos.ne'
        have heq_d : P.rsT * χ ^ 2 * ((2 * P.agaAlpha * q ^ 2 -
              (1 + 2 * P.agaAlpha * q) * ((2 : ℕ) * q ^ (2 - 1))) / (q ^ 2) ^ 2) =
            -(2 * P.rsT * χ ^ 2 * q * (1 + P.agaAlpha * q) / q ^ 4) := by field_simp; ring
        rw [heq_d]
        exact neg_neg_of_pos (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hP.rsT_pos)
          (sq_pos_of_pos hpos)) hq_pos) hq_cf) (pow_pos hq_pos 4))
    have hg_lt := hsm hp_sub hOut.1 hlt
    have hg_u_pos : 0 < 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p_u) / p_u ^ 2) := by
      have h2 := two_alpha_press_pos hP hOut.1
      have hrew : 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p_u) / p_u ^ 2) =
          (p_u ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p_u)) / p_u ^ 2 := by
        field_simp [hpu_pos.ne']
      rw [hrew]; exact div_pos h2 (sq_pos_of_pos hpu_pos)
    have hm_p_pos : 0 < 1 - P.rsT * χ ^ 2 / p ^ 2 := by
      have hr : 1 - P.rsT * χ ^ 2 / p ^ 2 = (p ^ 2 - χ ^ 2 * P.rsT) / p ^ 2 := by
        field_simp [hp_pos.ne']
      rw [hr]; exact div_pos hsub_p (sq_pos_of_pos hp_pos)
    have hm_lt : 1 - P.rsT * χ ^ 2 / p ^ 2 < 1 - P.rsT * χ ^ 2 / p_u ^ 2 := by
      have hdiv : P.rsT * χ ^ 2 / p_u ^ 2 < P.rsT * χ ^ 2 / p ^ 2 :=
        div_lt_div_of_pos_left (mul_pos hP.rsT_pos (sq_pos_of_pos hpos)) (sq_pos_of_pos hp_pos)
          (pow_lt_pow_left₀ hlt hp_pos.le (by norm_num))
      linarith
    have hsq_lt : (1 - P.rsT * χ ^ 2 / p ^ 2) ^ 2 < (1 - P.rsT * χ ^ 2 / p_u ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hm_lt hm_p_pos.le (by norm_num)
    have hnum_neg :
        (p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) * (p ^ 2 - P.rsT * χ ^ 2) ^ 2 -
          (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) *
            (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2 < 0 := by
      have hid1 : (p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) *
          (p ^ 2 - P.rsT * χ ^ 2) ^ 2 =
          p_u ^ 2 * p ^ 4 * ((1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p_u) / p_u ^ 2)) *
            (1 - P.rsT * χ ^ 2 / p ^ 2) ^ 2) := by field_simp [hp_pos.ne', hpu_pos.ne']
      have hid2 : (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) *
          (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2 =
          p_u ^ 4 * p ^ 2 * ((1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p) / p ^ 2)) *
            (1 - P.rsT * χ ^ 2 / p_u ^ 2) ^ 2) := by field_simp [hp_pos.ne', hpu_pos.ne']
      rw [hid1, hid2]
      have hp2lt : p ^ 2 < p_u ^ 2 := pow_lt_pow_left₀ hlt hp_pos.le (by norm_num)
      have hfac1 : p_u ^ 2 * p ^ 4 < p_u ^ 4 * p ^ 2 := by
        have : p_u ^ 2 * p ^ 2 * p ^ 2 < p_u ^ 2 * p ^ 2 * p_u ^ 2 :=
          mul_lt_mul_of_pos_left hp2lt (mul_pos (sq_pos_of_pos hpu_pos) (sq_pos_of_pos hp_pos))
        linarith
      have hfac2 := mul_lt_mul'' hg_lt hsq_lt hg_u_pos.le (sq_nonneg _)
      have hcomb := mul_lt_mul'' hfac1 hfac2 (by positivity) (mul_nonneg hg_u_pos.le (sq_nonneg _))
      linarith
    rw [pipePressureDerivPuPu_def, Real.sign_of_neg (div_neg_of_neg_of_pos hnum_neg hden_pos),
      Real.sign_of_pos hpos]
  · simp [pipePressureDerivPuPu_def, pipePressure_zero_flux hP x hOut.1]
  · have hlt : p_u < p := pu_lt_pipePressure_of_flux_neg hP hx hneg hOut
    have hsm : StrictAntiOn (fun q ↦ 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * q) / q ^ 2))
        (subsonicInterval P χ) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
      · intro q hq
        have hq_pos := (subsonicInterval_bounds hP hq).2.2
        have hd1 : HasDerivAt (fun r ↦ 1 + 2 * P.agaAlpha * r) (2 * P.agaAlpha) q :=
          hasDerivAt_congr (((hasDerivAt_id q).const_mul (2 * P.agaAlpha)).const_add 1) (by ring)
        have hd : HasDerivAt (fun r ↦ 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * r) / r ^ 2))
            (P.rsT * χ ^ 2 * ((2 * P.agaAlpha * q ^ 2 -
              (1 + 2 * P.agaAlpha * q) * ((2 : ℕ) * q ^ (2 - 1))) / (q ^ 2) ^ 2)) q :=
          ((hd1.div (hasDerivAt_pow 2 q) (sq_pos_of_pos hq_pos).ne').const_mul
            (P.rsT * χ ^ 2)).const_add 1
        exact hd.continuousAt.continuousWithinAt
      · intro q hq; rw [interior_Ioo] at hq
        rcases subsonicInterval_bounds hP hq with ⟨-, hq_cf, hq_pos⟩
        have hd1 : HasDerivAt (fun r ↦ 1 + 2 * P.agaAlpha * r) (2 * P.agaAlpha) q :=
          hasDerivAt_congr (((hasDerivAt_id q).const_mul (2 * P.agaAlpha)).const_add 1) (by ring)
        have hd : HasDerivAt (fun r ↦ 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * r) / r ^ 2))
            (P.rsT * χ ^ 2 * ((2 * P.agaAlpha * q ^ 2 -
              (1 + 2 * P.agaAlpha * q) * ((2 : ℕ) * q ^ (2 - 1))) / (q ^ 2) ^ 2)) q :=
          ((hd1.div (hasDerivAt_pow 2 q) (sq_pos_of_pos hq_pos).ne').const_mul
            (P.rsT * χ ^ 2)).const_add 1
        rw [hd.deriv]
        have hq_ne := hq_pos.ne'
        have heq_d : P.rsT * χ ^ 2 * ((2 * P.agaAlpha * q ^ 2 -
              (1 + 2 * P.agaAlpha * q) * ((2 : ℕ) * q ^ (2 - 1))) / (q ^ 2) ^ 2) =
            -(2 * P.rsT * χ ^ 2 * q * (1 + P.agaAlpha * q) / q ^ 4) := by field_simp; ring
        rw [heq_d]
        exact neg_neg_of_pos (div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hP.rsT_pos)
          (sq_pos_of_neg hneg)) hq_pos) hq_cf) (pow_pos hq_pos 4))
    have hg_lt := hsm hOut.1 hp_sub hlt
    have hg_p_pos : 0 < 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p) / p ^ 2) := by
      have h2 := two_alpha_press_pos hP hp_sub
      have hrew : 1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p) / p ^ 2) =
          (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) / p ^ 2 := by
        field_simp [hp_pos.ne']
      rw [hrew]; exact div_pos h2 (sq_pos_of_pos hp_pos)
    have hm_u_pos : 0 < 1 - P.rsT * χ ^ 2 / p_u ^ 2 := by
      have hr : 1 - P.rsT * χ ^ 2 / p_u ^ 2 = (p_u ^ 2 - χ ^ 2 * P.rsT) / p_u ^ 2 := by
        field_simp [hpu_pos.ne']
      rw [hr]; exact div_pos hsub_u (sq_pos_of_pos hpu_pos)
    have hm_lt : 1 - P.rsT * χ ^ 2 / p_u ^ 2 < 1 - P.rsT * χ ^ 2 / p ^ 2 := by
      have hdiv : P.rsT * χ ^ 2 / p ^ 2 < P.rsT * χ ^ 2 / p_u ^ 2 :=
        div_lt_div_of_pos_left (mul_pos hP.rsT_pos (sq_pos_of_neg hneg)) (sq_pos_of_pos hpu_pos)
          (pow_lt_pow_left₀ hlt hpu_pos.le (by norm_num))
      linarith
    have hsq_lt : (1 - P.rsT * χ ^ 2 / p_u ^ 2) ^ 2 < (1 - P.rsT * χ ^ 2 / p ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hm_lt hm_u_pos.le (by norm_num)
    have hnum_pos : 0 <
        (p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) * (p ^ 2 - P.rsT * χ ^ 2) ^ 2 -
          (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) * (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2 := by
      have hid1 : (p_u ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p_u)) *
          (p ^ 2 - P.rsT * χ ^ 2) ^ 2 =
          p_u ^ 2 * p ^ 4 * ((1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p_u) / p_u ^ 2)) *
            (1 - P.rsT * χ ^ 2 / p ^ 2) ^ 2) := by field_simp [hp_pos.ne', hpu_pos.ne']
      have hid2 : (p ^ 2 + P.rsT * χ ^ 2 * (1 + 2 * P.agaAlpha * p)) *
          (p_u ^ 2 - P.rsT * χ ^ 2) ^ 2 =
          p_u ^ 4 * p ^ 2 * ((1 + P.rsT * χ ^ 2 * ((1 + 2 * P.agaAlpha * p) / p ^ 2)) *
            (1 - P.rsT * χ ^ 2 / p_u ^ 2) ^ 2) := by field_simp [hp_pos.ne', hpu_pos.ne']
      rw [hid1, hid2]
      have hp2lt : p_u ^ 2 < p ^ 2 := pow_lt_pow_left₀ hlt hpu_pos.le (by norm_num)
      have hfac1 : p_u ^ 4 * p ^ 2 < p_u ^ 2 * p ^ 4 := by
        have : p_u ^ 2 * p ^ 2 * p_u ^ 2 < p_u ^ 2 * p ^ 2 * p ^ 2 :=
          mul_lt_mul_of_pos_left hp2lt (mul_pos (sq_pos_of_pos hpu_pos) (sq_pos_of_pos hp_pos))
        linarith
      have hfac2 := mul_lt_mul'' hg_lt hsq_lt hg_p_pos.le (sq_nonneg _)
      have hcomb := mul_lt_mul'' hfac1 hfac2 (by positivity) (mul_nonneg hg_p_pos.le (sq_nonneg _))
      linarith
    rw [pipePressureDerivPuPu_def, Real.sign_of_pos (div_pos hnum_pos hden_pos),
      Real.sign_of_neg hneg]
    norm_num

/-- Closed-form mixed partial derivative $\frac{\partial^2 p}{\partial \chi \partial p_u} =
\frac{\partial^2 p}{\partial p_u \partial \chi}$. -/
noncomputable def pipePressureDerivPuFlux (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let p := pipePressure P x p_u χ
  (2 * χ * P.rsT * p * (1 + P.agaAlpha * p) * (p_u ^ 2 - p ^ 2) -
      (p_u ^ 2 - χ ^ 2 * P.rsT) * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) *
        pipePressureDerivFlux P x p_u χ) /
    ((p ^ 2 - χ ^ 2 * P.rsT) ^ 2 * p_u * (1 + P.agaAlpha * p_u))

theorem pipePressureDerivPuFlux_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressureDerivPuFlux P x p_u χ =
      let p := pipePressure P x p_u χ
      (2 * χ * P.rsT * p * (1 + P.agaAlpha * p) * (p_u ^ 2 - p ^ 2) -
          (p_u ^ 2 - χ ^ 2 * P.rsT) * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) *
            pipePressureDerivFlux P x p_u χ) /
        ((p ^ 2 - χ ^ 2 * P.rsT) ^ 2 * p_u * (1 + P.agaAlpha * p_u)) := rfl

/-- Differentiation of $\frac{\partial p}{\partial p_u}(x, p_u, \chi)$ with respect to $\chi$
(including at $\chi = 0$). -/
theorem hasDerivAt_pipePressureDerivPu_flux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun q ↦ pipePressureDerivPu P x p_u q) (pipePressureDerivPuFlux P x p_u χ) χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hdp := hasDerivAt_pipePressure_flux hP hOut
  have hq2 : HasDerivAt (fun q : ℝ ↦ q ^ 2 * P.rsT) (2 * χ * P.rsT) χ :=
    hasDerivAt_congr ((hasDerivAt_pow 2 χ).mul_const P.rsT) (by ring)
  have hnum_u : HasDerivAt (fun q ↦ p_u ^ 2 - q ^ 2 * P.rsT) (-(2 * χ * P.rsT)) χ :=
    hq2.const_sub (p_u ^ 2)
  have hcf_pq : HasDerivAt (fun q ↦ 1 + P.agaAlpha * pipePressure P x p_u q)
      (P.agaAlpha * pipePressureDerivFlux P x p_u χ) χ :=
    hasDerivAt_congr ((hdp.const_mul P.agaAlpha).const_add 1) (by ring)
  have hp_cf :
      HasDerivAt (fun q ↦ pipePressure P x p_u q * (1 + P.agaAlpha * pipePressure P x p_u q))
      ((1 + 2 * P.agaAlpha * p) * pipePressureDerivFlux P x p_u χ) χ :=
    hasDerivAt_congr (hdp.mul hcf_pq) (by dsimp [p]; ring)
  have hnum := hnum_u.mul hp_cf
  have hp2 : HasDerivAt (fun q ↦ pipePressure P x p_u q ^ 2)
      (2 * p * pipePressureDerivFlux P x p_u χ) χ := by
    have hmul : HasDerivAt (fun q ↦ pipePressure P x p_u q * pipePressure P x p_u q)
        (2 * p * pipePressureDerivFlux P x p_u χ) χ :=
      hasDerivAt_congr (hdp.mul hdp) (by dsimp [p]; ring)
    exact hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp only [sq])
  have hden := (hp2.sub hq2).mul_const (p_u * (1 + P.agaAlpha * p_u))
  have hden_ne : (p ^ 2 - χ ^ 2 * P.rsT) * (p_u * (1 + P.agaAlpha * p_u)) ≠ 0 :=
    mul_ne_zero hsub_p.ne' (mul_ne_zero hpu_pos.ne' hcf_u.ne')
  have hquot := hnum.div hden hden_ne
  have hcongr_val : HasDerivAt
      (fun q ↦ ((p_u ^ 2 - q ^ 2 * P.rsT) *
          (pipePressure P x p_u q * (1 + P.agaAlpha * pipePressure P x p_u q))) /
        ((pipePressure P x p_u q ^ 2 - q ^ 2 * P.rsT) * (p_u * (1 + P.agaAlpha * p_u))))
      (pipePressureDerivPuFlux P x p_u χ) χ := by
    refine hasDerivAt_congr hquot ?_
    change ((-(2 * χ * P.rsT) * (p * (1 + P.agaAlpha * p)) +
        (p_u ^ 2 - χ ^ 2 * P.rsT) * ((1 + 2 * P.agaAlpha * p) *
          pipePressureDerivFlux P x p_u χ)) *
        ((p ^ 2 - χ ^ 2 * P.rsT) * (p_u * (1 + P.agaAlpha * p_u))) -
      ((p_u ^ 2 - χ ^ 2 * P.rsT) * (p * (1 + P.agaAlpha * p))) *
        ((2 * p * pipePressureDerivFlux P x p_u χ - 2 * χ * P.rsT) *
          (p_u * (1 + P.agaAlpha * p_u)))) /
      ((p ^ 2 - χ ^ 2 * P.rsT) * (p_u * (1 + P.agaAlpha * p_u))) ^ 2 =
      pipePressureDerivPuFlux P x p_u χ
    rw [pipePressureDerivPuFlux_def]
    dsimp [p]
    set a := P.agaAlpha; set r := P.rsT; set dχ := pipePressureDerivFlux P x p_u χ
    have hpu_ne := hpu_pos.ne'; have hcf_u_ne := hcf_u.ne'; have hsub_p_ne := hsub_p.ne'
    field_simp [hpu_ne, hcf_u_ne, hsub_p_ne]; ring
  refine hcongr_val.congr_of_eventuallyEq ?_
  filter_upwards [eventually_hasSubsonicOutlet_flux hP hOut] with q hOut_q
  rcases subsonicInterval_bounds hP (pipePressure_mem_subsonicInterval hP hOut_q) with
    ⟨hsub_pq', hcf_pq', hpq_pos⟩
  symm
  rw [pipePressureDerivPu_def, pipeAuxFDeriv_def, pipeAuxFDeriv_def]
  have hpq_ne := hpq_pos.ne'; have hcf_pq_ne := hcf_pq'.ne'
  have hpu_ne := hpu_pos.ne'; have hcf_u_ne := hcf_u.ne'; have hsub_pq_ne := hsub_pq'.ne'
  field_simp [hpq_ne, hcf_pq_ne, hpu_ne, hcf_u_ne, hsub_pq_ne]

/-- Differentiation of $\frac{\partial p}{\partial \chi}(x, p_u, \chi)$ with respect to $p_u$
(establishing Schwarz symmetry $\partial_{p_u} \partial_\chi p = \partial_\chi \partial_{p_u} p$
at all $\chi \in \mathbb{R}$, including $\chi = 0$). -/
theorem hasDerivAt_pipePressureDerivFlux_pu {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun u ↦ pipePressureDerivFlux P x u χ) (pipePressureDerivPuFlux P x p_u χ) p_u := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hdp := hasDerivAt_pipePressure_pu hP hOut
  have hcf_u_d : HasDerivAt (fun u ↦ 1 + P.agaAlpha * u) P.agaAlpha p_u :=
    hasDerivAt_congr (((hasDerivAt_id p_u).const_mul P.agaAlpha).const_add 1) (by ring)
  have hcf_p_d : HasDerivAt (fun u ↦ 1 + P.agaAlpha * pipePressure P x u χ)
      (P.agaAlpha * pipePressureDerivPu P x p_u χ) p_u :=
    hasDerivAt_congr ((hdp.const_mul P.agaAlpha).const_add 1) (by ring)
  have hlog1 : HasDerivAt (fun u ↦ Real.log (1 + P.agaAlpha * u))
      (P.agaAlpha / (1 + P.agaAlpha * p_u)) p_u := hcf_u_d.log hcf_u.ne'
  have hlog2 : HasDerivAt (fun u ↦ Real.log (pipePressure P x u χ))
      (pipePressureDerivPu P x p_u χ / p) p_u := hdp.log hp_pos.ne'
  have hlog3 : HasDerivAt (fun u ↦ Real.log (1 + P.agaAlpha * pipePressure P x u χ))
      (P.agaAlpha * pipePressureDerivPu P x p_u χ / (1 + P.agaAlpha * p)) p_u :=
    hcf_p_d.log hcf_p.ne'
  have hlog4 : HasDerivAt (fun u ↦ Real.log u) (1 / p_u) p_u :=
    hasDerivAt_congr (Real.hasDerivAt_log hpu_pos.ne') (one_div p_u).symm
  have hnum := ((((hlog1.add hlog2).sub hlog3).sub hlog4).const_mul (2 * χ * P.rsT)).sub_const
    (P.rsT * |χ| * P.scaledFriction * x)
  have hFp_d := (hasDerivAt_pipeAuxFDeriv hP hp_sub).comp p_u hdp
  have hFp_ne : pipeAuxFDeriv P χ p ≠ 0 := (pipeAuxFDeriv_pos hP hp_sub).ne'
  have hquot := hnum.div hFp_d hFp_ne
  have hclean : HasDerivAt
      (fun u ↦ (2 * χ * P.rsT *
          ((Real.log (1 + P.agaAlpha * u) + Real.log (pipePressure P x u χ)) -
            Real.log (1 + P.agaAlpha * pipePressure P x u χ) - Real.log u) -
          P.rsT * |χ| * P.scaledFriction * x) /
        pipeAuxFDeriv P χ (pipePressure P x u χ))
      (pipePressureDerivPuFlux P x p_u χ) p_u := by
    refine hasDerivAt_congr hquot ?_
    have hflux_eq : 2 * χ * P.rsT *
          ((Real.log (1 + P.agaAlpha * p_u) + Real.log p) -
            Real.log (1 + P.agaAlpha * p) - Real.log p_u) -
        P.rsT * |χ| * P.scaledFriction * x =
        pipePressureDerivFlux P x p_u χ * pipeAuxFDeriv P χ p := by
      have hle : Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) =
          (Real.log (1 + P.agaAlpha * p_u) + Real.log p) -
            Real.log (1 + P.agaAlpha * p) - Real.log p_u := by
        rw [Real.log_div (mul_pos hcf_u hp_pos).ne' (mul_pos hcf_p hpu_pos).ne',
          Real.log_mul hcf_u.ne' hp_pos.ne', Real.log_mul hcf_p.ne' hpu_pos.ne']; ring
      rw [pipePressureDerivFlux_def]; dsimp [p]
      rw [hle, div_mul_cancel₀ _ hFp_ne]
    change (2 * χ * P.rsT *
          (P.agaAlpha / (1 + P.agaAlpha * p_u) + pipePressureDerivPu P x p_u χ / p -
            P.agaAlpha * pipePressureDerivPu P x p_u χ / (1 + P.agaAlpha * p) - 1 / p_u) *
          pipeAuxFDeriv P χ p -
        (2 * χ * P.rsT *
          ((Real.log (1 + P.agaAlpha * p_u) + Real.log p) -
            Real.log (1 + P.agaAlpha * p) - Real.log p_u) -
          P.rsT * |χ| * P.scaledFriction * x) *
          (pipeAuxFDeriv2 P χ p * pipePressureDerivPu P x p_u χ)) /
        pipeAuxFDeriv P χ p ^ 2 = pipePressureDerivPuFlux P x p_u χ
    rw [hflux_eq, pipePressureDerivPuFlux_def, pipePressureDerivPu_def,
      pipeAuxFDeriv_def P χ p_u, pipeAuxFDeriv_def P χ p, pipeAuxFDeriv2_def P χ p]
    dsimp [p]
    set a := P.agaAlpha; set r := P.rsT; set dχ := pipePressureDerivFlux P x p_u χ
    have hp_ne := hp_pos.ne'; have hpu_ne := hpu_pos.ne'
    have hcf_p_ne : 1 + a * p ≠ 0 := hcf_p.ne'
    have hcf_p_ne' : 1 + p * a ≠ 0 := by rwa [mul_comm] at hcf_p_ne
    have hcf_u_ne : 1 + a * p_u ≠ 0 := hcf_u.ne'
    have hcf_u_ne' : 1 + p_u * a ≠ 0 := by rwa [mul_comm] at hcf_u_ne
    have hsub_p_ne : p ^ 2 - χ ^ 2 * r ≠ 0 := hsub_p.ne'
    set Fp := (p ^ 2 - χ ^ 2 * r) / (p * (1 + a * p))
    set Fu := (p_u ^ 2 - χ ^ 2 * r) / (p_u * (1 + a * p_u))
    set F2 := (p ^ 2 + χ ^ 2 * r * (1 + 2 * a * p)) / (p ^ 2 * (1 + a * p) ^ 2)
    have hFp_nz : Fp ≠ 0 := div_ne_zero hsub_p_ne (mul_ne_zero hp_ne hcf_p_ne)
    have hnum_eq : 2 * χ * r * (a / (1 + a * p_u) + Fu / Fp / p -
          a * (Fu / Fp) / (1 + a * p) - 1 / p_u) * Fp - dχ * Fp * (F2 * (Fu / Fp)) =
        2 * χ * r * ((p_u ^ 2 - p ^ 2) / (p * (1 + a * p) * p_u * (1 + a * p_u))) -
          dχ * F2 * Fu := by
      have h1 : 2 * χ * r * (a / (1 + a * p_u) + Fu / Fp / p -
            a * (Fu / Fp) / (1 + a * p) - 1 / p_u) * Fp - dχ * Fp * (F2 * (Fu / Fp)) =
          2 * χ * r * ((a / (1 + a * p_u) - 1 / p_u) * Fp +
            (1 / p - a / (1 + a * p)) * Fu) - dχ * F2 * Fu := by field_simp [hFp_nz]; ring
      have h2 : a / (1 + a * p_u) - 1 / p_u = -1 / (p_u * (1 + a * p_u)) := by
        field_simp [hpu_ne, hcf_u_ne, hcf_u_ne']; ring
      have h3 : 1 / p - a / (1 + a * p) = 1 / (p * (1 + a * p)) := by
        field_simp [hp_ne, hcf_p_ne, hcf_p_ne']; ring
      rw [h1, h2, h3]
      have h4 : (-1 / (p_u * (1 + a * p_u))) * Fp + (1 / (p * (1 + a * p))) * Fu =
          (p_u ^ 2 - p ^ 2) / (p * (1 + a * p) * p_u * (1 + a * p_u)) := by
        dsimp [Fp, Fu]
        field_simp [hp_ne, hpu_ne, hcf_p_ne, hcf_p_ne', hcf_u_ne, hcf_u_ne']; ring
      rw [h4]
    rw [hnum_eq]
    have htermA : 2 * χ * r * ((p_u ^ 2 - p ^ 2) / (p * (1 + a * p) * p_u * (1 + a * p_u))) /
        Fp ^ 2 =
        (2 * χ * r * p * (1 + a * p) * (p_u ^ 2 - p ^ 2)) /
          ((p ^ 2 - χ ^ 2 * r) ^ 2 * p_u * (1 + a * p_u)) := by
      dsimp [Fp]
      field_simp [hp_ne, hpu_ne, hcf_p_ne, hcf_p_ne', hcf_u_ne, hcf_u_ne', hsub_p_ne]
    have htermB : (dχ * F2 * Fu) / Fp ^ 2 =
        ((p_u ^ 2 - χ ^ 2 * r) * (p ^ 2 + χ ^ 2 * r * (1 + 2 * a * p)) * dχ) /
          ((p ^ 2 - χ ^ 2 * r) ^ 2 * p_u * (1 + a * p_u)) := by
      dsimp [Fp, Fu, F2]
      field_simp [hp_ne, hpu_ne, hcf_p_ne, hcf_p_ne', hcf_u_ne, hcf_u_ne', hsub_p_ne]
    rw [sub_div, htermA, htermB, ← sub_div]
  refine hclean.congr_of_eventuallyEq ?_
  filter_upwards [eventually_hasSubsonicOutlet_pu hP hOut] with u hOut_u
  rcases subsonicInterval_bounds hP (pipePressure_mem_subsonicInterval hP hOut_u) with
    ⟨_, hcf_pu', hpu'_pos⟩
  rcases subsonicInterval_bounds hP hOut_u.1 with ⟨_, hcf_u', hu_pos⟩
  have hle_u : Real.log (((1 + P.agaAlpha * u) * pipePressure P x u χ) /
      ((1 + P.agaAlpha * pipePressure P x u χ) * u)) =
      (Real.log (1 + P.agaAlpha * u) + Real.log (pipePressure P x u χ)) -
        Real.log (1 + P.agaAlpha * pipePressure P x u χ) - Real.log u := by
    rw [Real.log_div (mul_pos hcf_u' hpu'_pos).ne' (mul_pos hcf_pu' hu_pos).ne',
      Real.log_mul hcf_u'.ne' hpu'_pos.ne', Real.log_mul hcf_pu'.ne' hu_pos.ne']; ring
  symm
  rw [pipePressureDerivFlux_def, hle_u]

/-- Vanishing of the mixed partial derivative at $\chi = 0$. -/
theorem pipePressureDerivPuFlux_zero {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u : ℝ} (hpu : p_u ∈ subsonicInterval P 0) :
    pipePressureDerivPuFlux P x p_u 0 = 0 := by
  simp [pipePressureDerivPuFlux_def, pipePressure_zero_flux hP x hpu]

/-- Strict positivity $\frac{\partial^2 p}{\partial \chi \partial p_u} =
\frac{\partial^2 p}{\partial p_u \partial \chi} > 0$ for $x > 0$ and $\chi \ne 0$. -/
theorem pipePressureDerivPuFlux_pos {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ ≠ 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    0 < pipePressureDerivPuFlux P x p_u χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hden_pos : 0 < (p ^ 2 - χ ^ 2 * P.rsT) ^ 2 * p_u * (1 + P.agaAlpha * p_u) :=
    mul_pos (mul_pos (sq_pos_of_pos hsub_p) hpu_pos) hcf_u
  have hflux_neg := pipePressureDerivFlux_neg hP hx hχ hOut
  have h2α := two_alpha_press_pos hP hp_sub
  have hterm2_neg : (p_u ^ 2 - χ ^ 2 * P.rsT) *
      (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) * pipePressureDerivFlux P x p_u χ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hsub_u h2α) hflux_neg
  have hχ_diff_pos : 0 < χ * (p_u ^ 2 - p ^ 2) := by
    rcases lt_or_gt_of_ne hχ with hneg | hpos
    · have hlt := pu_lt_pipePressure_of_flux_neg hP hx hneg hOut
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (pow_lt_pow_left₀ hlt hpu_pos.le (by norm_num)))
    · have hlt := pipePressure_lt_pu_of_flux_pos hP hx hpos hOut
      exact mul_pos hpos (sub_pos.mpr (pow_lt_pow_left₀ hlt hp_pos.le (by norm_num)))
  have hterm1_pos : 0 < 2 * χ * P.rsT * p * (1 + P.agaAlpha * p) * (p_u ^ 2 - p ^ 2) := by
    have : 2 * χ * P.rsT * p * (1 + P.agaAlpha * p) * (p_u ^ 2 - p ^ 2) =
        (2 * P.rsT * p * (1 + P.agaAlpha * p)) * (χ * (p_u ^ 2 - p ^ 2)) := by ring
    rw [this]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hP.rsT_pos) hp_pos) hcf_p) hχ_diff_pos
  rw [pipePressureDerivPuFlux_def]
  exact div_pos (by linarith) hden_pos

/-! ### Auxiliary function $\xi(x, p_u, \chi)$ and $\partial_\chi^2 p$ -/

/-- Auxiliary mass-flux sensitivity function
$\xi(x, p_u, \chi) = R_{\mathrm{s}} T \ln\!\left(\frac{(1 + \alpha p) p_u}{(1 + \alpha p_u)
p}\right) + \frac{1}{2} R_{\mathrm{s}} T \mathrm{sign}(\chi) \theta x$. -/
noncomputable def massFluxAux (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let p := pipePressure P x p_u χ
  P.rsT * Real.log (((1 + P.agaAlpha * p) * p_u) / ((1 + P.agaAlpha * p_u) * p)) +
    (1 / 2 : ℝ) * P.rsT * Real.sign χ * P.scaledFriction * x

theorem massFluxAux_def (P : PipeParams) (x p_u χ : ℝ) :
    massFluxAux P x p_u χ =
      let p := pipePressure P x p_u χ
      P.rsT * Real.log (((1 + P.agaAlpha * p) * p_u) / ((1 + P.agaAlpha * p_u) * p)) +
        (1 / 2 : ℝ) * P.rsT * Real.sign χ * P.scaledFriction * x := rfl

/-- Representation $\frac{\partial p}{\partial \chi} = \frac{-2 \chi \xi p (1 + \alpha p)}{p^2 -
\chi^2 R_{\mathrm{s}} T}$ on every subsonic state. -/
theorem pipePressureDerivFlux_eq_massFluxAux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFlux P x p_u χ =
      let p := pipePressure P x p_u χ
      (-2 * χ * massFluxAux P x p_u χ * p * (1 + P.agaAlpha * p)) /
        (p ^ 2 - χ ^ 2 * P.rsT) := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨-, hcf_u, hpu_pos⟩
  have hlog_inv : Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) =
      -Real.log (((1 + P.agaAlpha * p) * p_u) / ((1 + P.agaAlpha * p_u) * p)) := by
    rw [Real.log_div (mul_pos hcf_u hp_pos).ne' (mul_pos hcf_p hpu_pos).ne',
      Real.log_div (mul_pos hcf_p hpu_pos).ne' (mul_pos hcf_u hp_pos).ne']; ring
  have hχ_sign : χ * Real.sign χ = |χ| := by
    rcases lt_trichotomy 0 χ with hpos | rfl | hneg
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
    · simp
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  rw [pipePressureDerivFlux_def, massFluxAux_def, pipeAuxFDeriv_def]
  dsimp [p]
  rw [hlog_inv]
  have hp_ne := hp_pos.ne'; have hcf_p_ne := hcf_p.ne'; have hsub_p_ne := hsub_p.ne'
  have h1 : (2 * χ * P.rsT * -Real.log (((1 + P.agaAlpha * p) * p_u) /
        ((1 + P.agaAlpha * p_u) * p)) - P.rsT * |χ| * P.scaledFriction * x) /
      ((p ^ 2 - χ ^ 2 * P.rsT) / (p * (1 + P.agaAlpha * p))) =
      (-2 * χ * (P.rsT * Real.log (((1 + P.agaAlpha * p) * p_u) /
        ((1 + P.agaAlpha * p_u) * p)) +
        (1 / 2 : ℝ) * P.rsT * Real.sign χ * P.scaledFriction * x) * p *
        (1 + P.agaAlpha * p)) / (p ^ 2 - χ ^ 2 * P.rsT) := by
    have h2 : P.rsT * |χ| * P.scaledFriction * x =
        P.rsT * (χ * Real.sign χ) * P.scaledFriction * x := by rw [hχ_sign]
    rw [h2]; field_simp [hp_ne, hcf_p_ne, hsub_p_ne]; ring
  exact h1

/-- Sign law $\mathrm{sign}(\xi(x, p_u, \chi)) = \mathrm{sign}(\chi)$ for $x > 0$. -/
theorem massFluxAux_sign {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hOut : HasSubsonicOutlet P x p_u χ) :
    Real.sign (massFluxAux P x p_u χ) = Real.sign χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases lt_trichotomy 0 χ with hpos | rfl | hneg
  · have hf := pipePressureDerivFlux_neg hP hx hpos.ne' hOut
    rw [pipePressureDerivFlux_eq_massFluxAux hP hOut] at hf
    dsimp [p] at hf
    have hnum_neg : -2 * χ * massFluxAux P x p_u χ * p * (1 + P.agaAlpha * p) < 0 := by
      rcases div_neg_iff.mp hf with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact False.elim (by linarith [hsub_p])
      · exact h1
    have hξ_pos : 0 < massFluxAux P x p_u χ := by
      by_contra hle; push Not at hle
      have : 0 ≤ -2 * χ * massFluxAux P x p_u χ * p * (1 + P.agaAlpha * p) :=
        mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hle) hp_pos.le)
          hcf_p.le
      linarith
    rw [Real.sign_of_pos hξ_pos, Real.sign_of_pos hpos]
  · simp [massFluxAux_def, pipePressure_zero_flux hP x hOut.1]
  · have hf := pipePressureDerivFlux_neg hP hx hneg.ne hOut
    rw [pipePressureDerivFlux_eq_massFluxAux hP hOut] at hf
    dsimp [p] at hf
    have hnum_neg : -2 * χ * massFluxAux P x p_u χ * p * (1 + P.agaAlpha * p) < 0 := by
      rcases div_neg_iff.mp hf with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact False.elim (by linarith [hsub_p])
      · exact h1
    have hξ_neg : massFluxAux P x p_u χ < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ -2 * χ * massFluxAux P x p_u χ * p * (1 + P.agaAlpha * p) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hge) hp_pos.le) hcf_p.le
      linarith
    rw [Real.sign_of_neg hξ_neg, Real.sign_of_neg hneg]

/-- Closed-form derivative $\frac{\partial \xi}{\partial \chi}(x, p_u, \chi) =
\frac{2 \chi R_{\mathrm{s}} T \xi(x, p_u, \chi)}{p^2 - \chi^2 R_{\mathrm{s}} T}$
for $\chi \ne 0$. -/
noncomputable def massFluxAuxDerivFlux (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let p := pipePressure P x p_u χ
  (2 * χ * P.rsT * massFluxAux P x p_u χ) / (p ^ 2 - χ ^ 2 * P.rsT)

theorem massFluxAuxDerivFlux_def (P : PipeParams) (x p_u χ : ℝ) :
    massFluxAuxDerivFlux P x p_u χ =
      let p := pipePressure P x p_u χ
      (2 * χ * P.rsT * massFluxAux P x p_u χ) / (p ^ 2 - χ ^ 2 * P.rsT) := rfl

/-- Differentiation of $\xi(x, p_u, \chi)$ with respect to $\chi$ for $\chi \ne 0$. -/
theorem hasDerivAt_massFluxAux_flux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hχ : χ ≠ 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun q ↦ massFluxAux P x p_u q) (massFluxAuxDerivFlux P x p_u χ) χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨-, hcf_u, hpu_pos⟩
  have hdp := hasDerivAt_pipePressure_flux hP hOut
  have hcf_d : HasDerivAt (fun q ↦ 1 + P.agaAlpha * pipePressure P x p_u q)
      (P.agaAlpha * pipePressureDerivFlux P x p_u χ) χ :=
    hasDerivAt_congr ((hdp.const_mul P.agaAlpha).const_add 1) (by ring)
  have hlog1 : HasDerivAt (fun q ↦ Real.log (1 + P.agaAlpha * pipePressure P x p_u q))
      (P.agaAlpha * pipePressureDerivFlux P x p_u χ / (1 + P.agaAlpha * p)) χ := hcf_d.log hcf_p.ne'
  have hlog2 : HasDerivAt (fun q ↦ Real.log (pipePressure P x p_u q))
      (pipePressureDerivFlux P x p_u χ / p) χ := hdp.log hp_pos.ne'
  have hlog_c := (((hlog1.add_const (Real.log p_u)).sub_const
    (Real.log (1 + P.agaAlpha * p_u))).sub hlog2).const_mul P.rsT
  have hsign_ev : ∀ᶠ q : ℝ in nhds χ, Real.sign q = Real.sign χ := by
    rcases lt_or_gt_of_ne hχ with hneg | hpos
    · filter_upwards [isOpen_Iio.mem_nhds hneg] with q hq
      rw [Real.sign_of_neg hq, Real.sign_of_neg hneg]
    · filter_upwards [isOpen_Ioi.mem_nhds hpos] with q hq
      rw [Real.sign_of_pos hq, Real.sign_of_pos hpos]
  have hclean : HasDerivAt
      (fun q ↦ P.rsT * ((Real.log (1 + P.agaAlpha * pipePressure P x p_u q) + Real.log p_u) -
          Real.log (1 + P.agaAlpha * p_u) - Real.log (pipePressure P x p_u q)) +
        (1 / 2 : ℝ) * P.rsT * Real.sign χ * P.scaledFriction * x)
      (massFluxAuxDerivFlux P x p_u χ) χ := by
    refine hasDerivAt_congr (hlog_c.add_const _) ?_
    change P.rsT * (P.agaAlpha * pipePressureDerivFlux P x p_u χ / (1 + P.agaAlpha * p) -
        pipePressureDerivFlux P x p_u χ / p) = massFluxAuxDerivFlux P x p_u χ
    rw [pipePressureDerivFlux_eq_massFluxAux hP hOut, massFluxAuxDerivFlux_def]; dsimp only
    have hp_ne := hp_pos.ne'; have hcf_p_ne := hcf_p.ne'; have hsub_p_ne := hsub_p.ne'
    field_simp [hp_ne, hcf_p_ne, hsub_p_ne]; ring
  refine hclean.congr_of_eventuallyEq ?_
  filter_upwards [eventually_hasSubsonicOutlet_flux hP hOut, hsign_ev] with q hOut_q hsq
  rcases subsonicInterval_bounds hP (pipePressure_mem_subsonicInterval hP hOut_q) with
    ⟨_, hcf_pq, hpq_pos⟩
  have hle_q : Real.log (((1 + P.agaAlpha * pipePressure P x p_u q) * p_u) /
      ((1 + P.agaAlpha * p_u) * pipePressure P x p_u q)) =
      (Real.log (1 + P.agaAlpha * pipePressure P x p_u q) + Real.log p_u) -
        Real.log (1 + P.agaAlpha * p_u) - Real.log (pipePressure P x p_u q) := by
    rw [Real.log_div (mul_pos hcf_pq hpu_pos).ne' (mul_pos hcf_u hpq_pos).ne',
      Real.log_mul hcf_pq.ne' hpu_pos.ne', Real.log_mul hcf_u.ne' hpq_pos.ne']; ring
  symm
  rw [massFluxAux_def]; dsimp only; rw [hsq, hle_q]

/-- Strict positivity $\frac{\partial \xi}{\partial \chi}(x, p_u, \chi) > 0$ for $x > 0$ and
$\chi \ne 0$. -/
theorem massFluxAuxDerivFlux_pos {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ ≠ 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    0 < massFluxAuxDerivFlux P x p_u χ := by
  have hsub_p := (subsonicInterval_bounds hP (pipePressure_mem_subsonicInterval hP hOut)).1
  have hsign := massFluxAux_sign hP hx hOut
  rw [massFluxAuxDerivFlux_def]
  refine div_pos ?_ hsub_p
  rcases lt_or_gt_of_ne hχ with hneg | hpos
  · rw [Real.sign_of_neg hneg] at hsign
    have hξ : massFluxAux P x p_u χ < 0 := by
      rcases lt_trichotomy (massFluxAux P x p_u χ) 0 with h | h | h
      · exact h
      · simp [h] at hsign
      · rw [Real.sign_of_pos h] at hsign; norm_num at hsign
    have : 2 * χ * P.rsT * massFluxAux P x p_u χ = (2 * P.rsT) * (χ * massFluxAux P x p_u χ) := by
      ring
    rw [this]; exact mul_pos (mul_pos (by norm_num) hP.rsT_pos) (mul_pos_of_neg_of_neg hneg hξ)
  · rw [Real.sign_of_pos hpos] at hsign
    have hξ : 0 < massFluxAux P x p_u χ := by
      rcases lt_trichotomy 0 (massFluxAux P x p_u χ) with h | h | h
      · exact h
      · simp [← h] at hsign
      · rw [Real.sign_of_neg h] at hsign; norm_num at hsign
    exact mul_pos (mul_pos (mul_pos (by norm_num) hpos) hP.rsT_pos) hξ

/-- Closed-form second partial derivative $\frac{\partial^2 p}{\partial \chi^2}(x, p_u, \chi)$ for
$\chi \ne 0$. -/
noncomputable def pipePressureDerivFluxFlux (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let p := pipePressure P x p_u χ
  let ξ := massFluxAux P x p_u χ
  (-2 * ξ * (p * (1 + P.agaAlpha * p) * (p ^ 2 + χ ^ 2 * P.rsT) -
        χ * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) * pipePressureDerivFlux P x p_u χ)) /
      (p ^ 2 - χ ^ 2 * P.rsT) ^ 2 -
    (2 * χ * p * (1 + P.agaAlpha * p) * massFluxAuxDerivFlux P x p_u χ) / (p ^ 2 - χ ^ 2 * P.rsT)

theorem pipePressureDerivFluxFlux_def (P : PipeParams) (x p_u χ : ℝ) :
    pipePressureDerivFluxFlux P x p_u χ =
      let p := pipePressure P x p_u χ
      let ξ := massFluxAux P x p_u χ
      (-2 * ξ * (p * (1 + P.agaAlpha * p) * (p ^ 2 + χ ^ 2 * P.rsT) -
            χ * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) *
              pipePressureDerivFlux P x p_u χ)) /
          (p ^ 2 - χ ^ 2 * P.rsT) ^ 2 -
        (2 * χ * p * (1 + P.agaAlpha * p) * massFluxAuxDerivFlux P x p_u χ) /
          (p ^ 2 - χ ^ 2 * P.rsT) := rfl

/-- Differentiation of $\frac{\partial p}{\partial \chi}(x, p_u, \chi)$ with respect to $\chi$ for
$\chi \ne 0$. -/
theorem hasDerivAt_pipePressureDerivFlux_flux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hχ : χ ≠ 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun q ↦ pipePressureDerivFlux P x p_u q)
      (pipePressureDerivFluxFlux P x p_u χ) χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  have hdp := hasDerivAt_pipePressure_flux hP hOut
  have hdξ := hasDerivAt_massFluxAux_flux hP hχ hOut
  have hcf_d : HasDerivAt (fun q ↦ 1 + P.agaAlpha * pipePressure P x p_u q)
      (P.agaAlpha * pipePressureDerivFlux P x p_u χ) χ :=
    hasDerivAt_congr ((hdp.const_mul P.agaAlpha).const_add 1) (by ring)
  have hp_cf :
      HasDerivAt (fun q ↦ pipePressure P x p_u q * (1 + P.agaAlpha * pipePressure P x p_u q))
      ((1 + 2 * P.agaAlpha * p) * pipePressureDerivFlux P x p_u χ) χ :=
    hasDerivAt_congr (hdp.mul hcf_d) (by dsimp [p]; ring)
  have hqξ : HasDerivAt (fun q ↦ -2 * q * massFluxAux P x p_u q)
      (-2 * massFluxAux P x p_u χ + -2 * χ * massFluxAuxDerivFlux P x p_u χ) χ := by
    have h2q : HasDerivAt (fun q : ℝ ↦ -2 * q) (-2) χ :=
      hasDerivAt_congr ((hasDerivAt_id χ).const_mul (-2)) (mul_one _)
    exact hasDerivAt_congr (h2q.mul hdξ) (by ring)
  have hnum := hqξ.mul hp_cf
  have hp2 : HasDerivAt (fun q ↦ pipePressure P x p_u q ^ 2)
      (2 * p * pipePressureDerivFlux P x p_u χ) χ := by
    have hmul : HasDerivAt (fun q ↦ pipePressure P x p_u q * pipePressure P x p_u q)
        (2 * p * pipePressureDerivFlux P x p_u χ) χ :=
      hasDerivAt_congr (hdp.mul hdp) (by dsimp [p]; ring)
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by simp only [sq])
  have hq2 : HasDerivAt (fun q : ℝ ↦ q ^ 2 * P.rsT) (2 * χ * P.rsT) χ :=
    hasDerivAt_congr ((hasDerivAt_pow 2 χ).mul_const P.rsT) (by ring)
  have hquot := hnum.div (hp2.sub hq2) hsub_p.ne'
  have hclean : HasDerivAt
      (fun q ↦ (-2 * q * massFluxAux P x p_u q *
          (pipePressure P x p_u q * (1 + P.agaAlpha * pipePressure P x p_u q))) /
        (pipePressure P x p_u q ^ 2 - q ^ 2 * P.rsT))
      (pipePressureDerivFluxFlux P x p_u χ) χ := by
    refine hasDerivAt_congr hquot ?_
    change (((-2 * massFluxAux P x p_u χ + -2 * χ * massFluxAuxDerivFlux P x p_u χ) *
          (p * (1 + P.agaAlpha * p)) +
        (-2 * χ * massFluxAux P x p_u χ) *
          ((1 + 2 * P.agaAlpha * p) * pipePressureDerivFlux P x p_u χ)) *
        (p ^ 2 - χ ^ 2 * P.rsT) -
      ((-2 * χ * massFluxAux P x p_u χ) * (p * (1 + P.agaAlpha * p))) *
        (2 * p * pipePressureDerivFlux P x p_u χ - 2 * χ * P.rsT)) /
      (p ^ 2 - χ ^ 2 * P.rsT) ^ 2 = pipePressureDerivFluxFlux P x p_u χ
    rw [pipePressureDerivFluxFlux_def]; dsimp [p]
    have hsub_ne := hsub_p.ne'; field_simp [hsub_ne]; ring
  refine hclean.congr_of_eventuallyEq ?_
  filter_upwards [eventually_hasSubsonicOutlet_flux hP hOut] with q hOut_q
  symm; rw [pipePressureDerivFlux_eq_massFluxAux hP hOut_q]; dsimp only; ring

/-- Strict concavity in mass flux for positive flow: $\frac{\partial^2 p}{\partial \chi^2}(x, p_u,
\chi) < 0$ for $x > 0$ and $\chi > 0$. -/
theorem pipePressureDerivFluxFlux_neg_of_flux_pos {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : 0 < χ) (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFluxFlux P x p_u χ < 0 := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  have hξ_sign := massFluxAux_sign hP hx hOut
  rw [Real.sign_of_pos hχ] at hξ_sign
  have hξ_pos : 0 < massFluxAux P x p_u χ := by
    rcases lt_trichotomy 0 (massFluxAux P x p_u χ) with h | h | h
    · exact h
    · simp [← h] at hξ_sign
    · rw [Real.sign_of_neg h] at hξ_sign; norm_num at hξ_sign
  have hflux_neg := pipePressureDerivFlux_neg hP hx hχ.ne' hOut
  have hdξ_pos := massFluxAuxDerivFlux_pos hP hx hχ.ne' hOut
  have h2α := two_alpha_press_pos hP hp_sub
  have hinner_pos : 0 < p * (1 + P.agaAlpha * p) * (p ^ 2 + χ ^ 2 * P.rsT) -
      χ * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) * pipePressureDerivFlux P x p_u χ := by
    have ht1 : 0 < p * (1 + P.agaAlpha * p) * (p ^ 2 + χ ^ 2 * P.rsT) :=
      mul_pos (mul_pos hp_pos hcf_p) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp_pos)
        (mul_nonneg (sq_nonneg χ) hP.rsT_pos.le))
    have ht2 : χ * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) *
        pipePressureDerivFlux P x p_u χ < 0 := mul_neg_of_pos_of_neg (mul_pos hχ h2α) hflux_neg
    linarith
  have hfrac1_neg : (-2 * massFluxAux P x p_u χ *
      (p * (1 + P.agaAlpha * p) * (p ^ 2 + χ ^ 2 * P.rsT) -
        χ * (p ^ 2 + χ ^ 2 * P.rsT * (1 + 2 * P.agaAlpha * p)) * pipePressureDerivFlux P x p_u χ)) /
      (p ^ 2 - χ ^ 2 * P.rsT) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hinner_pos) (sq_pos_of_pos hsub_p)
  have hfrac2_pos : 0 < (2 * χ * p * (1 + P.agaAlpha * p) * massFluxAuxDerivFlux P x p_u χ) /
      (p ^ 2 - χ ^ 2 * P.rsT) :=
    div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hχ) hp_pos) hcf_p) hdξ_pos) hsub_p
  rw [pipePressureDerivFluxFlux_def]; dsimp only; linarith

/-! ### Flow-reversal derivative bounds and composite vs. slot-3 second derivative -/

/-- Exact proportionality $\frac{\partial p}{\partial \chi}(x, p_u, \chi) =
\frac{F'(p_u; \chi)}{F'(p(x, p_u, \chi); \chi)} \frac{\partial p}{\partial \chi}(x,
p(x, p_u, \chi), -\chi)$. -/
theorem pipePressureDerivFlux_eq_mul_reverse {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFlux P x p_u χ =
      (pipeAuxFDeriv P χ p_u / pipeAuxFDeriv P χ (pipePressure P x p_u χ)) *
        pipePressureDerivFlux P x (pipePressure P x p_u χ) (-χ) := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨-, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨-, hcf_u, hpu_pos⟩
  have hpu_ne : pipeAuxFDeriv P χ p_u ≠ 0 := (pipeAuxFDeriv_pos hP hOut.1).ne'
  have hp_ne : pipeAuxFDeriv P χ p ≠ 0 := (pipeAuxFDeriv_pos hP hp_sub).ne'
  have hlog_inv : Real.log (((1 + P.agaAlpha * p) * p_u) / ((1 + P.agaAlpha * p_u) * p)) =
      -Real.log (((1 + P.agaAlpha * p_u) * p) / ((1 + P.agaAlpha * p) * p_u)) := by
    rw [Real.log_div (mul_pos hcf_p hpu_pos).ne' (mul_pos hcf_u hp_pos).ne',
      Real.log_div (mul_pos hcf_u hp_pos).ne' (mul_pos hcf_p hpu_pos).ne']; ring
  rw [pipePressureDerivFlux_def P x p (-χ), pipePressure_reverse hP hOut, pipeAuxFDeriv_neg_flux,
    abs_neg, hlog_inv, pipePressureDerivFlux_def]
  dsimp [p]
  field_simp [hpu_ne, hp_ne]

/-- Flow-reversal mass-flux derivative comparison: for $x > 0$ and $\chi < 0$,
$\frac{\partial p}{\partial \chi}(x, p(x, p_u, \chi), -\chi) <
\frac{\partial p}{\partial \chi}(x, p_u, \chi)$. -/
theorem pipePressureDerivFlux_reverse_lt {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ < 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFlux P x (pipePressure P x p_u χ) (-χ) <
      pipePressureDerivFlux P x p_u χ := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  have hlt : p_u < p := pu_lt_pipePressure_of_flux_neg hP hx hχ hOut
  have hF_lt : pipeAuxFDeriv P χ p_u < pipeAuxFDeriv P χ p :=
    (strictMonoOn_pipeAuxFDeriv hP χ) hOut.1 hp_sub hlt
  have hratio_lt : pipeAuxFDeriv P χ p_u / pipeAuxFDeriv P χ p < 1 :=
    (div_lt_one (pipeAuxFDeriv_pos hP hp_sub)).mpr hF_lt
  have hrev_neg : pipePressureDerivFlux P x p (-χ) < 0 :=
    pipePressureDerivFlux_neg hP hx (neg_ne_zero.mpr hχ.ne) (hasSubsonicOutlet_reverse hP hOut)
  rw [pipePressureDerivFlux_eq_mul_reverse hP hOut]; nlinarith

/-- Representation $\partial_3 p(x, p(x, p_u, \chi), -\chi) =
\frac{-2 \chi \xi(x, p_u, \chi) p_u (1 + \alpha p_u)}{p_u^2 - \chi^2 R_{\mathrm{s}} T}$. -/
theorem pipePressureDerivFlux_reverse_eq_massFluxAux {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFlux P x (pipePressure P x p_u χ) (-χ) =
      (-2 * χ * massFluxAux P x p_u χ * p_u * (1 + P.agaAlpha * p_u)) /
        (p_u ^ 2 - χ ^ 2 * P.rsT) := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  rcases subsonicInterval_bounds hP hp_sub with ⟨hsub_p, hcf_p, hp_pos⟩
  have hFp_ne : pipeAuxFDeriv P χ p ≠ 0 := (pipeAuxFDeriv_pos hP hp_sub).ne'
  have hFu_ne : pipeAuxFDeriv P χ p_u ≠ 0 := (pipeAuxFDeriv_pos hP hOut.1).ne'
  have hrel := pipePressureDerivFlux_eq_mul_reverse hP hOut
  rw [pipePressureDerivFlux_eq_massFluxAux hP hOut] at hrel; dsimp only at hrel
  have h1 : pipePressureDerivFlux P x p (-χ) =
      ((-2 * χ * massFluxAux P x p_u χ * p * (1 + P.agaAlpha * p)) / (p ^ 2 - χ ^ 2 * P.rsT)) /
        (pipeAuxFDeriv P χ p_u / pipeAuxFDeriv P χ p) := by
    rw [hrel, mul_div_cancel_left₀ _ (div_ne_zero hFu_ne hFp_ne)]
  rw [h1, pipeAuxFDeriv_def P χ p_u, pipeAuxFDeriv_def P χ p]
  have hp_ne := hp_pos.ne'; have hcf_p_ne := hcf_p.ne'; have hsub_p_ne := hsub_p.ne'
  have hpu_ne := hpu_pos.ne'; have hcf_u_ne := hcf_u.ne'; have hsub_u_ne := hsub_u.ne'
  have hcf_p_ne' : 1 + p * P.agaAlpha ≠ 0 := by rwa [mul_comm] at hcf_p_ne
  field_simp [hp_ne, hcf_p_ne, hcf_p_ne', hsub_p_ne, hpu_ne, hcf_u_ne, hsub_u_ne]

/-- Closed-form total derivative $\frac{\mathrm{d}}{\mathrm{d}\chi}\bigl[\partial_3 p(x,
p(x, p_u, \chi), -\chi)\bigr]$ holding $p_u$ fixed. -/
noncomputable def reversedFluxDerivDeriv (P : PipeParams) (x p_u χ : ℝ) : ℝ :=
  let ξ := massFluxAux P x p_u χ
  p_u * (1 + P.agaAlpha * p_u) *
    (((-2 * ξ - 2 * χ * massFluxAuxDerivFlux P x p_u χ) * (p_u ^ 2 - χ ^ 2 * P.rsT) -
        4 * χ ^ 2 * ξ * P.rsT) /
      (p_u ^ 2 - χ ^ 2 * P.rsT) ^ 2)

theorem reversedFluxDerivDeriv_def (P : PipeParams) (x p_u χ : ℝ) :
    reversedFluxDerivDeriv P x p_u χ =
      let ξ := massFluxAux P x p_u χ
      p_u * (1 + P.agaAlpha * p_u) *
        (((-2 * ξ - 2 * χ * massFluxAuxDerivFlux P x p_u χ) * (p_u ^ 2 - χ ^ 2 * P.rsT) -
            4 * χ ^ 2 * ξ * P.rsT) /
          (p_u ^ 2 - χ ^ 2 * P.rsT) ^ 2) := rfl

/-- Total derivative with respect to $\chi \ne 0$ of the flow-reversed sensitivity
$q \mapsto \partial_3 p(x, p(x, p_u, q), -q)$. -/
theorem hasDerivAt_reversedFluxDeriv (P : PipeParams) (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hχ : χ ≠ 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    HasDerivAt (fun q ↦ pipePressureDerivFlux P x (pipePressure P x p_u q) (-q))
      (reversedFluxDerivDeriv P x p_u χ) χ := by
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hdξ := hasDerivAt_massFluxAux_flux hP hχ hOut
  have h2q : HasDerivAt (fun q : ℝ ↦ -2 * q) (-2) χ :=
    hasDerivAt_congr ((hasDerivAt_id χ).const_mul (-2)) (mul_one _)
  have hnum := (h2q.mul hdξ).mul_const (p_u * (1 + P.agaAlpha * p_u))
  have hden : HasDerivAt (fun q ↦ p_u ^ 2 - q ^ 2 * P.rsT) (-(2 * χ * P.rsT)) χ :=
    (hasDerivAt_congr ((hasDerivAt_pow 2 χ).mul_const P.rsT) (by ring)).const_sub (p_u ^ 2)
  have hquot := hnum.div hden hsub_u.ne'
  have hclean : HasDerivAt
      (fun q ↦ (-2 * q * massFluxAux P x p_u q * (p_u * (1 + P.agaAlpha * p_u))) /
        (p_u ^ 2 - q ^ 2 * P.rsT))
      (reversedFluxDerivDeriv P x p_u χ) χ := by
    refine hasDerivAt_congr hquot ?_
    change ((-2 * massFluxAux P x p_u χ + -2 * χ * massFluxAuxDerivFlux P x p_u χ) *
          (p_u * (1 + P.agaAlpha * p_u)) * (p_u ^ 2 - χ ^ 2 * P.rsT) -
        (-2 * χ * massFluxAux P x p_u χ * (p_u * (1 + P.agaAlpha * p_u))) *
          (-(2 * χ * P.rsT))) /
      (p_u ^ 2 - χ ^ 2 * P.rsT) ^ 2 = reversedFluxDerivDeriv P x p_u χ
    rw [reversedFluxDerivDeriv_def]; dsimp only
    have hsub_ne := hsub_u.ne'; field_simp [hsub_ne]; ring
  refine hclean.congr_of_eventuallyEq ?_
  filter_upwards [eventually_hasSubsonicOutlet_flux hP hOut] with q hOut_q
  symm; rw [pipePressureDerivFlux_reverse_eq_massFluxAux hP hOut_q]; ring

/-- Strict positivity $\frac{\mathrm{d}}{\mathrm{d}\chi}\bigl[\partial_3 p(x, p(x, p_u, \chi),
-\chi)\bigr] > 0$ for $x > 0$ and $\chi < 0$ (the total derivative holding $p_u$ fixed). -/
theorem reversedFluxDerivDeriv_pos_of_flux_neg {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ < 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    0 < reversedFluxDerivDeriv P x p_u χ := by
  rcases subsonicInterval_bounds hP hOut.1 with ⟨hsub_u, hcf_u, hpu_pos⟩
  have hξ_sign := massFluxAux_sign hP hx hOut
  rw [Real.sign_of_neg hχ] at hξ_sign
  have hξ_neg : massFluxAux P x p_u χ < 0 := by
    rcases lt_trichotomy (massFluxAux P x p_u χ) 0 with h | h | h
    · exact h
    · simp [h] at hξ_sign
    · rw [Real.sign_of_pos h] at hξ_sign; norm_num at hξ_sign
  have hdξ_pos := massFluxAuxDerivFlux_pos hP hx hχ.ne hOut
  have ht1 : 0 < (-2 * massFluxAux P x p_u χ - 2 * χ * massFluxAuxDerivFlux P x p_u χ) *
      (p_u ^ 2 - χ ^ 2 * P.rsT) := by
    have ha : 0 < -2 * massFluxAux P x p_u χ := by linarith
    have hb : -2 * χ * massFluxAuxDerivFlux P x p_u χ > 0 := mul_pos (by linarith) hdξ_pos
    exact mul_pos (by linarith) hsub_u
  have ht2 : 4 * χ ^ 2 * massFluxAux P x p_u χ * P.rsT < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_neg hχ)) hξ_neg) hP.rsT_pos
  rw [reversedFluxDerivDeriv_def]; dsimp only
  exact mul_pos (mul_pos hpu_pos hcf_u) (div_pos (by linarith) (sq_pos_of_pos hsub_u))

/-- Literal slot-3 second partial derivative $\partial_3^2 p(x, p(x, p_u, \chi), -\chi) < 0$ for
$x > 0$ and $\chi < 0$ (since $-\chi > 0$), contrasting with the positive total derivative in
`reversedFluxDerivDeriv_pos_of_flux_neg`. -/
theorem slot3_pipePressureDerivFluxFlux_reverse_neg {P : PipeParams} (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ < 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivFluxFlux P x (pipePressure P x p_u χ) (-χ) < 0 :=
  pipePressureDerivFluxFlux_neg_of_flux_pos hP hx (neg_pos.mpr hχ)
    (hasSubsonicOutlet_reverse hP hOut)

/-- Concrete witness on `examplePhysicalPipe` at $(x, p_u, \chi) = (1, 2, -1/2)$ confirming that
all physical and subsonic assumptions hold, the intended composite derivative is strictly positive,
and the literal slot-3 second partial derivative $\partial_3^2 p(x, p(x, p_u, \chi), -\chi)$ is
strictly negative. -/
theorem example_slot3_vs_composite_deriv :
    let P := examplePhysicalPipe
    IsPhysicalPipe P ∧
      0 < (1 : ℝ) ∧ (-1 / 2 : ℝ) < 0 ∧
      HasSubsonicOutlet P 1 2 (-1 / 2) ∧
      0 < reversedFluxDerivDeriv P 1 2 (-1 / 2) ∧
      pipePressureDerivFluxFlux P 1 (pipePressure P 1 2 (-1 / 2)) (-(-1 / 2 : ℝ)) < 0 := by
  have hP := isPhysicalPipe_examplePhysicalPipe
  have hpu : (2 : ℝ) ∈ subsonicInterval examplePhysicalPipe (-1 / 2) := by
    have h2 := two_mem_subsonicInterval_examplePhysicalPipe
    have heq : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rwa [heq, subsonicInterval_neg]
  have hOut := hasSubsonicOutlet_of_flux_nonpos hP (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) hpu
  exact ⟨hP, by norm_num, by norm_num, hOut,
    reversedFluxDerivDeriv_pos_of_flux_neg hP (by norm_num) (by norm_num) hOut,
    slot3_pipePressureDerivFluxFlux_reverse_neg hP (by norm_num) (by norm_num) hOut⟩

end Papers.arxiv_2208_06444

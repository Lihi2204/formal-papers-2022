module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12246.TopologicalDerivative

import TauCeti.MeasureTheory.Function.Holder

/-!
# The Non-Strongly Convex Case (`arXiv:2211.12246v7`, Section 5)

Sensitivity analysis and topological derivatives without strong convexity of $g$, replacing `(A4)`
and `(A5)` by boundedness of $\mathrm{dom}\,g$ (`(A4')`, `HasBoundedDom g`) and $L^q$-smoothing of
$S^* \in \mathcal{L}(Y, L^q(\Omega))$ for $q > 3$ (`(A5')`, `HasAdjointSmoothing S q`). Subproblem
existence (`top.tex:992–995`) is proved in `exists_subproblemMin_of_hasBoundedDom`.

## Main declarations

- `Papers.arxiv_2211_12246.boundMNsc`, `Papers.arxiv_2211_12246.boundPNsc`,
  `Papers.arxiv_2211_12246.lem_bounds_nsc` (`lem_bounds_nsc`): uniform bounds on
  $\|y_A - y_d\|_Y$, $\|u_A\|_{L^\infty(\Omega)}$, and $\|p_A\|_{L^q(\Omega)}$.
- `Papers.arxiv_2211_12246.stabilityConstKNsc`, `Papers.arxiv_2211_12246.thm_stability_nsc`
  (`thm_stability_nsc`): Hölder stability of $(p_A, y_A)$ with exponent $\frac{1}{2}(1 - 1/q)$.
- `Papers.arxiv_2211_12246.eq_est_barH_nsc` (Eq. (5.1)),
  `Papers.arxiv_2211_12246.lem_expJ_nsc` (Lemma 3.5, $\mu = 0$),
  `Papers.arxiv_2211_12246.thm_exp_valuef_nsc` (Theorem 5.4),
  `Papers.arxiv_2211_12246.lowerSemicontinuous_valueFuncOnAlg_of_hasBoundedDom`,
  `Papers.arxiv_2211_12246.continuous_valueFuncOnAlg_nsc`: $L^q$ Lipschitz bound for $\bar{H}$,
  one-sided and two-sided value-function expansions with remainder
  $O(|A \triangle B|^{\frac{3}{2}(1 - 1/q)})$, and regularity of `valueFuncOnAlg`.
- `Papers.arxiv_2211_12246.thm_top_der_nsc` (`thm_top_der_nsc`),
  `Papers.arxiv_2211_12246.topDeriv_ae_eq_nsc`, `Papers.arxiv_2211_12246.thm_opt_con_nsc`,
  `Papers.arxiv_2211_12246.exists_ekeland_approx_topDeriv_nsc`,
  `Papers.arxiv_2211_12246.lem_error_est_nsc`: topological derivative formula, necessary
  optimality, Ekeland $\varepsilon$-optimality, and optimality-defect error estimate.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 5:
- Proposition 5.1 (`top.tex:992–995`): `exists_subproblemMin_of_hasBoundedDom`
- Lemma 5.2 (`top.tex:1006–1017`): `boundMNsc`, `boundPNsc`, `lem_bounds_nsc`
- Theorem 5.3 (`top.tex:1027–1035`): `stabilityConstKNsc`, `thm_stability_nsc`
- Eq. (5.1) (`top.tex:1081–1083`): `eq_est_barH_nsc`
- Lemma 3.5 ($\mu = 0$, `top.tex:692–705`): `lem_expJ_nsc`
- Theorem 5.4 (`top.tex:1066–1077`): `thm_exp_valuef_nsc`, `continuous_valueFuncOnAlg_nsc`
- Theorem 5.5 (`top.tex:1095–1101`): `thm_top_der_nsc`, `topDeriv_ae_eq_nsc`, `thm_opt_con_nsc`,
  `exists_ekeland_approx_topDeriv_nsc`, `lem_error_est_nsc`

## Formalization notes

- `lem_error_est_nsc` supplies the non-strongly-convex (`(A4')` + `(A5')`) counterpart to Corollary
  4.5 (`top.tex:937–954`; see `## Formalization Notes` in `README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section UniformBoundsNsc

/-- Canonical positive tracking bound `M := ‖y_d‖ + 1` for `lem_bounds_nsc` (`top.tex:1006`). -/
def boundMNsc {Y : Type*} [NormedAddCommGroup Y] (yd : Y) : ℝ := ‖yd‖ + 1

/-- Definitional unfolding of `boundMNsc`. -/
theorem boundMNsc_def {Y : Type*} [NormedAddCommGroup Y] (yd : Y) :
    boundMNsc yd = ‖yd‖ + 1 := by rfl

/-- Positivity `0 < boundMNsc yd`. -/
theorem boundMNsc_pos {Y : Type*} [NormedAddCommGroup Y] (yd : Y) : 0 < boundMNsc yd := by
  rw [boundMNsc_def]; positivity

/-- Canonical uniform $L^\infty(\Omega)$ control and $L^q(\Omega)$ adjoint bound `P'`
(`top.tex:1006–1015`). -/
def boundPNsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) : ℝ :=
  max (domBound g) (‖sstarLift hS‖ * ‖yd‖ + 1)

/-- Definitional unfolding of `boundPNsc`. -/
theorem boundPNsc_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) :
    boundPNsc hS yd g = max (domBound g) (‖sstarLift hS‖ * ‖yd‖ + 1) := by rfl

/-- Lower bound `1 ≤ boundPNsc hS yd g`. -/
theorem one_le_boundPNsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) : 1 ≤ boundPNsc hS yd g :=
  (one_le_domBound g).trans (le_max_left _ _)

/-- Positivity `0 < boundPNsc hS yd g`. -/
theorem boundPNsc_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) : 0 < boundPNsc hS yd g :=
  zero_lt_one.trans_le (one_le_boundPNsc hS yd g)

/-- **Uniform state, control, and adjoint bounds without strong convexity**
(Lemma 5.2, `top.tex:1006–1017`): under `(A1)`–`(A3)`, `(A4')`, and `(A5')`, every minimizer `uA` of
`(P_A)` satisfies `‖y_A - y_d‖_Y ≤ ‖y_d‖_Y ≤ boundMNsc yd`, `‖u_A‖_{L^∞} ≤ boundPNsc hS yd g`,
and `‖p_A‖_{L^q} ≤ boundPNsc hS yd g`. -/
theorem lem_bounds_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {hA : NullMeasurableSet A (volume.restrict Ω)}
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hmin : IsSubproblemMin Ω S yd g β A hA uA) :
    ‖stateOf Ω S A hA uA - yd‖ ≤ ‖yd‖ ∧ ‖stateOf Ω S A hA uA - yd‖ ≤ boundMNsc yd ∧
      (∀ᵐ x ∂(volume.restrict Ω), |uA x| ≤ boundPNsc hS yd g) ∧
      MemLp (uA : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ (volume.restrict Ω) ∧
      (eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ (volume.restrict Ω)).toReal ≤
        boundPNsc hS yd g ∧
      MemLp (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω) ∧
      (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict Ω)).toReal ≤ boundPNsc hS yd g := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let P' : ℝ := boundPNsc hS yd g
  have hP'_pos : 0 < P' := boundPNsc_pos hS yd g
  have hle0 : controlObj Ω S yd g β A hA uA ≤ controlObj Ω S yd g β A hA 0 :=
    isSubproblemMin_iff.mp hmin 0
  rw [controlObj_zero S yd hg.map_zero β hA, controlObj_def, ← stateOf_def] at hle0
  have htrack : (((1 / 2 : ℝ) * ‖stateOf Ω S A hA uA - yd‖ ^ 2 +
      ∫ x in A, β x ∂μ_vol : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖yd‖ ^ 2 + ∫ x in A, β x ∂μ_vol : ℝ) : EReal) :=
    (le_add_of_nonneg_right (costIntegral_nonneg μ_vol g uA)).trans hle0
  rw [EReal.coe_le_coe_iff] at htrack
  have hy_le : ‖stateOf Ω S A hA uA - yd‖ ≤ ‖yd‖ := by
    nlinarith [norm_nonneg (stateOf Ω S A hA uA - yd), norm_nonneg yd]
  obtain ⟨hgu_nt, -, -⟩ :=
    costIntegral_integrable_of_ne_top hg (controlObj_ne_top_of_isMin hg hmin).2
  have hu_ae : ∀ᵐ x ∂μ_vol, |uA x| ≤ P' := by
    filter_upwards [hgu_nt] with x hx
    exact (hbdd.abs_le_domBound (mem_effDom_iff_ne_top.mpr hx)).trans (le_max_left _ _)
  have hu_norm_ae : ∀ᵐ x ∂μ_vol, ‖(uA : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ P' := by
    filter_upwards [hu_ae] with x hx; rwa [Real.norm_eq_abs]
  have hu_eLp : eLpNorm (uA : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ μ_vol ≤ ENNReal.ofReal P' := by
    have hb := eLpNorm_le_of_ae_bound (p := ⊤) (Lp.aestronglyMeasurable uA) hu_norm_ae
    simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, ENNReal.rpow_zero, one_mul] using hb
  have hp_ae : (sstarLift hS (stateOf Ω S A hA uA - yd) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ_vol]
      (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [adjointOf_def]; exact sstarLift_coeFn hS (stateOf Ω S A hA uA - yd)
  have hp_toReal : (eLpNorm (adjointOf Ω S yd A hA uA : EuclideanSpace ℝ (Fin d) → ℝ) q
      μ_vol).toReal ≤ P' := by
    rw [eLpNorm_congr_ae hp_ae.symm, ← Lp.norm_def]
    exact ((sstarLift hS).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
  exact ⟨hy_le, by rw [boundMNsc_def]; linarith, hu_ae,
    MemLp.of_bound (Lp.aestronglyMeasurable uA) P' hu_norm_ae,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_eLp).trans_eq (ENNReal.toReal_ofReal hP'_pos.le),
    (Lp.memLp (sstarLift hS (stateOf Ω S A hA uA - yd))).ae_eq hp_ae, hp_toReal⟩

end UniformBoundsNsc

section StabilityNsc

private lemma integral_diffChar_mul_lq_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f q (volume.restrict Ω)) :
    |∫ x, (charFun A x - charFun B x) * f x ∂(volume.restrict Ω)| ≤
      ((volume.restrict Ω).real (A ∆ B)) ^ (1 - (q⁻¹).toReal) *
        (eLpNorm f q (volume.restrict Ω)).toReal := by
  let μ := volume.restrict Ω
  let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  let s : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hq_inv_le1 : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr Fact.out
  have hs_inv : s⁻¹ = 1 - q⁻¹ := inv_inv _
  have hsq : s.HolderConjugate q := ⟨by rw [hs_inv, tsub_add_cancel_of_le hq_inv_le1, inv_one]⟩
  have heLp_full : ‖∫ x, (charFun A x - charFun B x) • f x ∂μ‖ₑ ≤
      eLpNorm (fun x ↦ charFun A x - charFun B x) s μ * eLpNorm f q μ :=
    TauCeti.enorm_integral_smul_le (p := s) (q := q)
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have := congrArg (·⁻¹) h0; simp only [ENNReal.inv_zero, hs_inv] at this
    exact ENNReal.sub_ne_top (by norm_num) this
  have hchi_le : (eLpNorm (fun x ↦ charFun A x - charFun B x) s μ).toReal ≤
      (μ.real (A ∆ B)) ^ (1 - (q⁻¹).toReal) := by
    by_cases hst : s = ⊤
    · have hs_inv0 : s⁻¹ = 0 := by rw [hst, ENNReal.inv_top]
      have hq_inv1 : q⁻¹ = 1 := by have h1 := hsq.inv_add_inv_eq_one; rwa [hs_inv0, zero_add] at h1
      rw [hq_inv1, ENNReal.toReal_one, sub_self, Real.rpow_zero, hst]
      have hb := eLpNorm_le_of_ae_bound (p := ⊤) ((aesm_charFun hA).sub (aesm_charFun hB))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Pi.sub_apply, abs_charFun_sub]; exact (charFun_nonneg_le_one _ _).2)
      have hb' : eLpNorm (charFun A - charFun B) ⊤ μ ≤ 1 := by
        simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, ENNReal.rpow_zero,
          ENNReal.ofReal_one, one_mul] using hb
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hb').trans_eq ENNReal.toReal_one
    · rw [toReal_eLpNorm_charFun_sub_eq μ hA hB hs0 hst]
      refine le_of_eq (congrArg ((μ.real (A ∆ B)) ^ ·) ?_)
      have hreal := congrArg ENNReal.toReal hsq.inv_add_inv_eq_one
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hs0)
        (ne_top_of_le_ne_top (by norm_num) hq_inv_le1), ENNReal.toReal_one, ENNReal.toReal_inv,
        ← one_div] at hreal
      linarith
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_charFun_sub hA hB s).eLpNorm_ne_top hf.eLpNorm_ne_top) heLp_full
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hreal
  simp only [smul_eq_mul] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right hchi_le ENNReal.toReal_nonneg)

private lemma adjoint_sub_eLpNorm_le_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    (uA uB : Lp ℝ 2 (volume.restrict Ω)) :
    (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
        EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤
      ‖sstarLift hS‖ * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ := by
  have hadj_diff : adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB =
      S.adjoint (stateOf Ω S A hA uA - stateOf Ω S B hB uB) := by
    rw [adjointOf_def, adjointOf_def, ← S.adjoint.map_sub]; congr 1; abel
  have hae : (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      ⇑(sstarLift hS (stateOf Ω S A hA uA - stateOf Ω S B hB uB)) := by
    filter_upwards [Lp.coeFn_sub (adjointOf Ω S yd A hA uA) (adjointOf Ω S yd B hB uB),
      sstarLift_coeFn hS (stateOf Ω S A hA uA - stateOf Ω S B hB uB)] with x hsub hlift
    have heq : (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
        Lp ℝ 2 (volume.restrict Ω)) x =
        S.adjoint (stateOf Ω S A hA uA - stateOf Ω S B hB uB) x := by rw [hadj_diff]
    rw [← hsub, heq, ← hlift]
  rw [eLpNorm_congr_ae hae, ← Lp.norm_def, ← norm_sub_rev (stateOf Ω S A hA uA)]
  exact (sstarLift hS).le_opNorm _

/-- Canonical positive Hölder stability constant `K'` for `thm_stability_nsc` (`top.tex:1029`). -/
def stabilityConstKNsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) : ℝ :=
  3 * (‖sstarLift hS‖ + 1) * boundPNsc hS yd g

/-- Definitional unfolding of `stabilityConstKNsc`. -/
theorem stabilityConstKNsc_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) :
    stabilityConstKNsc hS yd g = 3 * (‖sstarLift hS‖ + 1) * boundPNsc hS yd g := by rfl

/-- Positivity `0 < stabilityConstKNsc hS yd g`. -/
theorem stabilityConstKNsc_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) (yd : Y) (g : ℝ → EReal) : 0 < stabilityConstKNsc hS yd g := by
  rw [stabilityConstKNsc_def]; have := boundPNsc_pos hS yd g; positivity

/-- **Hölder stability of state and adjoint without strong convexity**
(Theorem 5.3, `top.tex:1027–1035`): under `(A1)`–`(A3)`, `(A4')`, and `(A5')`,
`‖pA - pB‖_{L^q} + ‖yB - yA‖_Y ≤ stabilityConstKNsc hS yd g * |A ∆ B|^{(1/2)(1 - 1/q)}`. -/
theorem thm_stability_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA) (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
        EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal +
      ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ≤
      stabilityConstKNsc hS yd g *
        ((volume.restrict Ω).real (A ∆ B)) ^ ((1 / 2 : ℝ) * (1 - (q⁻¹).toReal)) := by
  let μ_vol := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  let P' : ℝ := boundPNsc hS yd g
  have hP'_pos : 0 < P' := boundPNsc_pos hS yd g
  obtain ⟨-, -, huA_ae, -, -, hpA_mem, hpA_le⟩ := lem_bounds_nsc hΩ hg hbdd hS hminA
  obtain ⟨-, -, huB_ae, -, -, hpB_mem, hpB_le⟩ := lem_bounds_nsc hΩ hg hbdd hS hminB
  let prodFn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ pA x * uB x - pB x * uA x
  let envFn : EuclideanSpace ℝ (Fin d) → ℝ := P' • fun x ↦ |pA x| + |pB x|
  have hprod_aesm : AEStronglyMeasurable prodFn μ_vol :=
    ((Lp.aestronglyMeasurable pA).mul (Lp.aestronglyMeasurable uB)).sub
      ((Lp.aestronglyMeasurable pB).mul (Lp.aestronglyMeasurable uA))
  have hprod_dom : ∀ᵐ x ∂μ_vol, ‖prodFn x‖ ≤ ‖envFn x‖ := by
    filter_upwards [huA_ae, huB_ae] with x huAx huBx
    dsimp only [prodFn, envFn, Pi.smul_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hP'_pos.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
    calc |pA x * uB x - pB x * uA x|
        ≤ |pA x| * |uB x| + |pB x| * |uA x| := (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |pA x| * P' + |pB x| * P' :=
          add_le_add (mul_le_mul_of_nonneg_left huBx (abs_nonneg _))
            (mul_le_mul_of_nonneg_left huAx (abs_nonneg _))
      _ = P' * (|pA x| + |pB x|) := by ring
  have hprod_mem : MemLp prodFn q μ_vol :=
    MemLp.mono ((hpA_mem.abs.add hpB_mem.abs).const_smul P') hprod_aesm hprod_dom
  have hprod_norm : (eLpNorm prodFn q μ_vol).toReal ≤ 2 * P' ^ 2 := by
    have hadd := eLpNorm_add_le (μ := μ_vol) (p := q)
      (f := fun x ↦ |pA x|) (g := fun x ↦ |pB x|) Fact.out
    have hna : (fun x ↦ |pA x|) = fun x ↦ ‖(pA : _ → ℝ) x‖ :=
      funext fun _ ↦ (Real.norm_eq_abs _).symm
    have hnb : (fun x ↦ |pB x|) = fun x ↦ ‖(pB : _ → ℝ) x‖ :=
      funext fun _ ↦ (Real.norm_eq_abs _).symm
    have heLp_le : eLpNorm prodFn q μ_vol ≤
        ENNReal.ofReal P' * (eLpNorm (pA : _ → ℝ) q μ_vol + eLpNorm (pB : _ → ℝ) q μ_vol) := by
      refine (eLpNorm_mono_ae hprod_aesm hprod_dom).trans ?_
      rw [eLpNorm_const_smul P' _ q μ_vol, Real.eNorm_of_nonneg hP'_pos.le,
        ← eLpNorm_norm (pA : _ → ℝ) hpA_mem.aestronglyMeasurable,
        ← eLpNorm_norm (pB : _ → ℝ) hpB_mem.aestronglyMeasurable, ← hna, ← hnb]
      exact mul_le_mul_of_nonneg_left hadd bot_le
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hpA_mem.eLpNorm_ne_top, hpB_mem.eLpNorm_ne_top⟩)) heLp_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP'_pos.le,
      ENNReal.toReal_add hpA_mem.eLpNorm_ne_top hpB_mem.eLpNorm_ne_top] at htoReal
    exact htoReal.trans ((mul_le_mul_of_nonneg_left (add_le_add hpA_le hpB_le)
      hP'_pos.le).trans_eq (by ring))
  have hdiff_uy := lem_diff_uy hΩ hg hg.isStrongConvexCost_zero hA hB hminA hminB
  rw [zero_mul, zero_add] at hdiff_uy
  let rpowHalf : ℝ := (μ_vol.real (A ∆ B)) ^ ((1 / 2 : ℝ) * (1 - (q⁻¹).toReal))
  have hrpow_sq : (μ_vol.real (A ∆ B)) ^ (1 - (q⁻¹).toReal) = rpowHalf ^ 2 := by
    dsimp only [rpowHalf]; rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
    congr 1; norm_num; ring
  let yNorm : ℝ := ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖
  have hy_sq_le : yNorm ^ 2 ≤ 2 * P' ^ 2 * rpowHalf ^ 2 :=
    (hdiff_uy.trans ((le_abs_self _).trans (integral_diffChar_mul_lq_le hΩ hA hB hprod_mem))).trans
      ((mul_le_mul_of_nonneg_left hprod_norm (Real.rpow_nonneg measureReal_nonneg _)).trans_eq
        (by rw [hrpow_sq]; ring))
  let pNorm : ℝ := (eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol).toReal
  let M_op : ℝ := ‖sstarLift hS‖ + 1
  have hM_pos : 0 < M_op := by dsimp only [M_op]; positivity
  have hp_le_y : pNorm ≤ M_op * yNorm :=
    (adjoint_sub_eLpNorm_le_nsc hS hA hB uA uB).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [M_op]; linarith) (norm_nonneg _))
  let μ' : ℝ := 1 / M_op ^ 2
  have hp_sq_le : (μ' / 2) * pNorm ^ 2 + (1 / 2 : ℝ) * yNorm ^ 2 ≤ yNorm ^ 2 := by
    have hsq := (pow_le_pow_left₀ ENNReal.toReal_nonneg hp_le_y 2).trans_eq (mul_pow _ _ 2)
    have hmul : (μ' / 2) * pNorm ^ 2 ≤ (1 / 2 : ℝ) * yNorm ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (by dsimp only [μ']; positivity)).trans_eq
        (by dsimp only [μ']; field_simp [hM_pos.ne'])
    linarith
  have hsum_sq : (pNorm + yNorm) ^ 2 ≤ (stabilityConstKNsc hS yd g * rpowHalf) ^ 2 := by
    have hμ'_le1 : μ' ≤ 1 := div_le_one_of_le₀
      (one_le_pow₀ (by dsimp only [M_op]; linarith [norm_nonneg (sstarLift hS)])) (sq_nonneg _)
    have h2 : (μ' / 2) * (pNorm + yNorm) ^ 2 ≤ 4 * P' ^ 2 * rpowHalf ^ 2 := by
      have hcs : (pNorm + yNorm) ^ 2 ≤ 2 * (pNorm ^ 2 + yNorm ^ 2) := by
        nlinarith [sq_nonneg (pNorm - yNorm)]
      have hμ'2_nn : 0 ≤ μ' / 2 := by dsimp only [μ']; positivity
      linarith [mul_le_mul_of_nonneg_left hcs hμ'2_nn,
        mul_le_mul_of_nonneg_right hμ'_le1 (sq_nonneg yNorm), hp_sq_le.trans hy_sq_le]
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * M_op ^ 2 by positivity)
    have hlhs : 2 * M_op ^ 2 * ((μ' / 2) * (pNorm + yNorm) ^ 2) = (pNorm + yNorm) ^ 2 := by
      dsimp only [μ']; field_simp [hM_pos.ne']
    rw [hlhs] at hmul
    rw [stabilityConstKNsc_def]
    dsimp only [M_op, P'] at hmul
    nlinarith [sq_nonneg ((‖sstarLift hS‖ + 1) * boundPNsc hS yd g * rpowHalf)]
  have hrhs_nn : 0 ≤ stabilityConstKNsc hS yd g * rpowHalf :=
    mul_nonneg (stabilityConstKNsc_pos hS yd g).le (Real.rpow_nonneg measureReal_nonneg _)
  nlinarith [add_nonneg (ENNReal.toReal_nonneg : 0 ≤ pNorm) (norm_nonneg (stateOf Ω S B hB uB -
    stateOf Ω S A hA uA)), hrhs_nn]

end StabilityNsc

section ValueFunctionExpansionNsc

private lemma abs_sub_minHamiltonian_le_domBound {g : ℝ → EReal}
    (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g) (p₁ p₂ : ℝ) :
    |(minHamiltonian g p₁).toReal - (minHamiltonian g p₂).toReal| ≤ domBound g * |p₁ - p₂| := by
  obtain ⟨u₁, h1, hu₁, -, -, -, -⟩ := exists_isMinOn_hamiltonian_of_hasBoundedDom hg hbdd p₁
  obtain ⟨u₂, h2, hu₂, -, -, -, -⟩ := exists_isMinOn_hamiltonian_of_hasBoundedDom hg hbdd p₂
  exact (abs_sub_minHamiltonian_le hg h1 h2).trans
    ((mul_le_mul_of_nonneg_left (max_le hu₁ hu₂) (abs_nonneg _)).trans_eq (mul_comm _ _))

private lemma continuous_minHamiltonian_of_hasBoundedDom {g : ℝ → EReal}
    (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g) :
    Continuous (fun p : ℝ ↦ (minHamiltonian g p).toReal) := by
  rw [Metric.continuous_iff]; intro p ε hε
  have hD_pos : 0 < domBound g := zero_lt_one.trans_le (one_le_domBound g)
  refine ⟨ε / domBound g, div_pos hε hD_pos, fun q hq ↦ ?_⟩
  rw [Real.dist_eq] at hq ⊢
  exact (abs_sub_minHamiltonian_le_domBound hg hbdd q p).trans_lt
    ((mul_lt_mul_of_pos_left hq hD_pos).trans_eq (mul_div_cancel₀ ε hD_pos.ne'))

private lemma q_inv_toReal_lt_one_third {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hS : HasAdjointSmoothing S q) : (q⁻¹).toReal < 1 / 3 := by
  rcases eq_or_ne q ⊤ with rfl | _
  · simp
  · have hlt : (3 : ℝ≥0∞) < q := hS.three_lt_q
    have h3 : ((3 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by simp [one_div]
    rw [← h3, ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (lt_trans (by norm_num) hlt).ne')
      (by simp)]
    exact ENNReal.inv_lt_inv.mpr hlt

/-- **$L^q(\Omega)$ Lipschitz estimate for the reduced Hamiltonian** (Eq. (5.1),
`top.tex:1081–1083`): under `(A1)`–`(A3)`, `(A4')`, and `(A5')`,
`‖barH(pA) - barH(pB)‖_{L^q(Ω)} ≤ boundPNsc hS yd g * ‖pA - pB‖_{L^q(Ω)}`. -/
theorem eq_est_barH_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q) {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA) (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    MemLp (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
        (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) q (volume.restrict Ω) ∧
      (eLpNorm (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
        (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) q (volume.restrict Ω)).toReal ≤
        boundPNsc hS yd g * (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
          EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal := by
  let μ_vol := volume.restrict Ω
  let pA := adjointOf Ω S yd A hA uA
  let pB := adjointOf Ω S yd B hB uB
  let P' : ℝ := boundPNsc hS yd g
  have hP'_pos : 0 < P' := boundPNsc_pos hS yd g
  obtain ⟨-, -, -, -, -, hpA_mem, -⟩ := lem_bounds_nsc hΩ hg hbdd hS hminA
  obtain ⟨-, -, -, -, -, hpB_mem, -⟩ := lem_bounds_nsc hΩ hg hbdd hS hminB
  have hp_sub_mem : MemLp (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol := hpA_mem.sub hpB_mem
  have hcont := continuous_minHamiltonian_of_hasBoundedDom hg hbdd
  have haesm_barH : AEStronglyMeasurable
      (fun x ↦ (minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) μ_vol :=
    (hcont.comp_aestronglyMeasurable hpA_mem.aestronglyMeasurable).sub
      (hcont.comp_aestronglyMeasurable hpB_mem.aestronglyMeasurable)
  have hae_dom : ∀ᵐ x ∂μ_vol,
      ‖(minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal‖ ≤
        ‖(P' • (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ :=
    Eventually.of_forall fun x ↦ by
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos hP'_pos, Pi.sub_apply]
      exact (abs_sub_minHamiltonian_le_domBound hg hbdd (pA x) (pB x)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have heLp_le : eLpNorm
      (fun x ↦ (minHamiltonian g (pA x)).toReal - (minHamiltonian g (pB x)).toReal) q μ_vol ≤
      ENNReal.ofReal P' * eLpNorm (pA - pB : EuclideanSpace ℝ (Fin d) → ℝ) q μ_vol :=
    (eLpNorm_mono_ae haesm_barH hae_dom).trans_eq
      (by rw [eLpNorm_const_smul P' _ q μ_vol, Real.eNorm_of_nonneg hP'_pos.le])
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_sub_mem.eLpNorm_ne_top) heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP'_pos.le] at htoReal
  exact ⟨MemLp.mono (hp_sub_mem.const_smul P') haesm_barH hae_dom, htoReal⟩

/-- **One-sided expansion of the value function without strong convexity** (Lemma 3.5 with
$\mu = 0$, `top.tex:695–705`): under `(A1)`–`(A3)`, `(A4')`, and `(A6)`,
`J(A) - J(B) + (1/2) ‖y_B - y_A‖_Y^2 ≤ ∫_Ω (χ_A - χ_B) (β + barH(p_A))`. -/
theorem lem_expJ_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA) (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
        (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
      ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
        ∂(volume.restrict Ω) := by
  have hexp := lem_expJ_of_integrable hΩ hg hg.isStrongConvexCost_zero hβ hA hB hminA hminB
    (Eventually.of_forall fun _ ↦ minHamiltonian_ne_bot_of_hasBoundedDom hg hbdd _)
    (integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hA uA)
  rwa [zero_div, zero_mul, add_zero] at hexp

/-- **Higher-order expansion of the value function without strong convexity**
(Theorem 5.4, `top.tex:1066–1077`): under `(A1)`–`(A3)`, `(A4')`, `(A5')`, and `(A6)`,
`|J(A) - J(B) - ∫_Ω (χ_A - χ_B)(β + barH(p_B))| + (1/2) ‖y_B - y_A‖_Y^2 ≤
boundPNsc hS yd g * stabilityConstKNsc hS yd g * |A ∆ B|^{(3/2)(1 - 1/q)}`. -/
theorem thm_exp_valuef_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    {uA uB : Lp ℝ 2 (volume.restrict Ω)}
    (hminA : IsSubproblemMin Ω S yd g β A hA uA) (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    |valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB -
        ∫ x, (charFun A x - charFun B x) *
          (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal)
          ∂(volume.restrict Ω)| +
      (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
      boundPNsc hS yd g * stabilityConstKNsc hS yd g *
        ((volume.restrict Ω).real (A ∆ B)) ^ ((3 / 2 : ℝ) * (1 - (q⁻¹).toReal)) := by
  have hbarH_intA := integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hA uA
  have hbarH_intB := integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hB uB
  have hexpAB := lem_expJ_nsc hΩ hg hbdd hβ hA hB hminA hminB
  have hexpBA := lem_expJ_nsc hΩ hg hbdd hβ hB hA hminB hminA
  obtain ⟨hlip_mem, hlip_p⟩ := eq_est_barH_nsc hΩ hg hbdd hS hA hB hminA hminB
  have hp_stab : (eLpNorm (adjointOf Ω S yd A hA uA - adjointOf Ω S yd B hB uB :
      EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤
      stabilityConstKNsc hS yd g *
        ((volume.restrict Ω).real (A ∆ B)) ^ ((1 / 2 : ℝ) * (1 - (q⁻¹).toReal)) := by
    linarith [thm_stability_nsc hΩ hg hbdd hS hA hB hminA hminB,
      norm_nonneg (stateOf Ω S B hB uB - stateOf Ω S A hA uA)]
  have hholder := integral_diffChar_mul_lq_le hΩ hA hB hlip_mem
  have hrpow_mul : ((volume.restrict Ω).real (A ∆ B)) ^ (1 - (q⁻¹).toReal) *
      ((volume.restrict Ω).real (A ∆ B)) ^ ((1 / 2 : ℝ) * (1 - (q⁻¹).toReal)) =
      ((volume.restrict Ω).real (A ∆ B)) ^ ((3 / 2 : ℝ) * (1 - (q⁻¹).toReal)) := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume.restrict Ω) (s := A ∆ B)) with hm0 | hm
    · rw [← hm0]; have hq3 := q_inv_toReal_lt_one_third hS
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul,
        Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add hm]; congr 1; ring
  have herr_le : |∫ x, (charFun A x - charFun B x) *
      ((minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
        (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) ∂(volume.restrict Ω)| ≤
      boundPNsc hS yd g * stabilityConstKNsc hS yd g *
        ((volume.restrict Ω).real (A ∆ B)) ^ ((3 / 2 : ℝ) * (1 - (q⁻¹).toReal)) := by
    refine (hholder.trans (mul_le_mul_of_nonneg_left
      (hlip_p.trans (mul_le_mul_of_nonneg_left hp_stab (boundPNsc_pos hS yd g).le))
      (Real.rpow_nonneg measureReal_nonneg _))).trans_eq ?_
    rw [← hrpow_mul]; ring
  have hi_diff (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f (volume.restrict Ω)) :
      Integrable (fun x ↦ (charFun A x - charFun B x) * (β x + f x)) (volume.restrict Ω) := by
    refine (((hβ.add hf).indicator₀ hA).sub ((hβ.add hf).indicator₀ hB)).congr
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Pi.add_apply]
  have hsplit_int : ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) ∂(volume.restrict Ω) -
      ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) ∂(volume.restrict Ω) =
      ∫ x, (charFun A x - charFun B x) *
        ((minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal -
          (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) ∂(volume.restrict Ω) := by
    rw [← integral_sub (hi_diff _ hbarH_intA) (hi_diff _ hbarH_intB)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hrev_int : ∫ x, (charFun B x - charFun A x) *
      (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) ∂(volume.restrict Ω) =
      - ∫ x, (charFun A x - charFun B x) *
        (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) ∂(volume.restrict Ω) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  rw [hrev_int, norm_sub_rev (stateOf Ω S A hA uA) (stateOf Ω S B hB uB)] at hexpBA
  have hdiff_le := (le_abs_self _).trans herr_le
  rw [← hsplit_int] at hdiff_le
  have hnn_sq : 0 ≤ (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [abs_of_nonneg (by linarith [hexpBA, hnn_sq])]
  linarith [hexpAB, hdiff_le]

/-- Under `(A1)`–`(A3)`, `(A4')`, and `(A6)` (without `(A5')`), `valueFuncOnAlg` is lower
semicontinuous on `MeasureAlgebra (volume.restrict Ω)`. -/
theorem lowerSemicontinuous_valueFuncOnAlg_of_hasBoundedDom {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    LowerSemicontinuous (valueFuncOnAlg Ω S yd g β) := by
  refine lowerSemicontinuous_valueFuncOnAlg_of_expJ hΩ hg hg.isStrongConvexCost_zero le_rfl hβ
    fun B hB ↦ ?_
  obtain ⟨uB, hminB, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hB
  exact ⟨uB, hminB, Eventually.of_forall fun _ ↦ minHamiltonian_ne_bot_of_hasBoundedDom hg hbdd _,
    integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hB uB⟩

/-- Under `(A1)`–`(A3)`, `(A4')`, `(A5')`, and `(A6)`, `valueFuncOnAlg` is continuous on
`MeasureAlgebra (volume.restrict Ω)`. -/
theorem continuous_valueFuncOnAlg_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    Continuous (valueFuncOnAlg Ω S yd g β) := by
  have hγ : 0 < (3 / 2 : ℝ) * (1 - (q⁻¹).toReal) := by linarith [q_inv_toReal_lt_one_third hS]
  refine continuous_valueFuncOnAlg_of_expansion hΩ
    (C := boundPNsc hS yd g * stabilityConstKNsc hS yd g) hγ fun B hB ↦ ?_
  obtain ⟨uB, hminB, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hB
  have hbarH_int := integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hB uB
  refine ⟨fun x ↦ β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal,
    hβ.add hbarH_int, fun A hA ↦ ?_⟩
  obtain ⟨uA, hminA, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hA
  linarith [thm_exp_valuef_nsc hΩ hg hbdd hS hβ hA hB hminA hminB,
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (sq_nonneg ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖)]

end ValueFunctionExpansionNsc

section TopologicalDerivativeNsc

/-- **Existence and formula for the topological derivative without strong convexity**
(Theorem 5.5, `top.tex:1095–1101`): under `(A1)`–`(A3)`, `(A4')`, `(A5')`, and `(A6)` for
$d \ge 1$, for almost every $x \in \Omega$ the topological derivative $DJ(B)(x)$ exists and
equals $\sigma(B, x) (\beta(x) + \bar{H}(p_B(x)))$. -/
theorem thm_top_der_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    {uB : Lp ℝ 2 (volume.restrict Ω)} (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    ∀ᵐ x ∂(volume.restrict Ω), HasTopDerivAt Ω S yd g β B hB x
      (topSign B x * (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal)) := by
  have hbarH_int := integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hB uB
  let ν : ℝ := (1 / 2 : ℝ) - (3 / 2 : ℝ) * (q⁻¹).toReal
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith [q_inv_toReal_lt_one_third hS]
  have hexp_eq : 1 + ν = (3 / 2 : ℝ) * (1 - (q⁻¹).toReal) := by dsimp only [ν]; ring
  have hC_nn : 0 ≤ boundPNsc hS yd g * stabilityConstKNsc hS yd g :=
    mul_nonneg (boundPNsc_pos hS yd g).le (stabilityConstKNsc_pos hS yd g).le
  refine hasTopDerivAt_of_valueFunc_expansion hΩ hB (hβ.add hbarH_int) hC_nn hν_pos fun A hA ↦ ?_
  obtain ⟨uA, hminA, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hA
  rw [hexp_eq]
  linarith [thm_exp_valuef_nsc hΩ hg hbdd hS hβ hA hB hminA hminB,
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (sq_nonneg ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖)]

/-- Almost-everywhere evaluation of `topDeriv` under `(A1)`–`(A3)`, `(A4')`, `(A5')`, and `(A6)`. -/
theorem topDeriv_ae_eq_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    {uB : Lp ℝ 2 (volume.restrict Ω)} (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    ∀ᵐ x ∂(volume.restrict Ω), topDeriv Ω S yd g β B hB x =
      topSign B x * (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) := by
  filter_upwards [thm_top_der_nsc hΩ hg hbdd hS hβ hB hminB] with x hx; exact hx.topDeriv_eq

/-- **Necessary optimality condition without strong convexity**: if `B` solves `(1.6)`, then
`DJ(B)(x) ≥ 0` a.e. on `Ω`. -/
theorem thm_opt_con_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    (hopt : IsShapeOptimal Ω S yd g β B hB) :
    (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ topDeriv Ω S yd g β B hB x) ∧
      ∀ {uB : Lp ℝ 2 (volume.restrict Ω)}, IsSubproblemMin Ω S yd g β B hB uB →
        ∀ᵐ x ∂(volume.restrict Ω),
          0 ≤ topSign B x * (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) := by
  obtain ⟨uB₀, hmin₀, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hB
  refine ⟨?_, fun {uB} hminB ↦ ?_⟩
  · filter_upwards [thm_top_der_nsc hΩ hg hbdd hS hβ hB hmin₀] with x hx
    rw [hx.topDeriv_eq]; exact nonneg_of_isShapeOptimal_of_hasTopDerivAt hopt hx
  · filter_upwards [thm_top_der_nsc hΩ hg hbdd hS hβ hB hminB] with x hx
    exact nonneg_of_isShapeOptimal_of_hasTopDerivAt hopt hx

/-- **Ekeland $\varepsilon$-optimality condition without strong convexity** (Eqs. `(4.2)`–`(4.3)`,
and `DJ(B_ε) ≥ -ε` a.e.). -/
theorem exists_ekeland_approx_topDeriv_nsc {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Bε : Set (EuclideanSpace ℝ (Fin d))) (hBε : NullMeasurableSet Bε (volume.restrict Ω)),
      Bε ⊆ Ω ∧
      valueFunc Ω S yd g β Bε hBε ≤
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)), r = valueFunc Ω S yd g β B hB} + ε ∧
      (∀ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)),
        valueFunc Ω S yd g β Bε hBε -
          ε * (volume.restrict Ω).real (A ∆ Bε) ≤ valueFunc Ω S yd g β A hA) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -ε ≤ topDeriv Ω S yd g β Bε hBε x) := by
  have hlsc := (continuous_valueFuncOnAlg_nsc (yd := yd) hΩ hg hbdd hS hβ).lowerSemicontinuous
  obtain ⟨Bε, hBε, hsub, heq1, heq2, hpt⟩ := exists_ekeland_approx_solution hΩ hg hβ hlsc hε
  obtain ⟨uBε, hminBε, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hBε
  refine ⟨Bε, hBε, hsub, heq1, heq2, ?_⟩
  filter_upwards [thm_top_der_nsc hΩ hg hbdd hS hβ hBε hminBε] with x hx
  rw [hx.topDeriv_eq]; exact hpt x _ hx

/-- **Optimality-defect error estimate without strong convexity**: $\delta_A = -\int_\Omega
(DJ(A))^-$, $J(A) - \inf_B J(B) \le \delta_A$, and $J(A) - J(B) + \frac{1}{2}\|y_B - y_A\|_Y^2 \le
\delta_A$. -/
theorem lem_error_est_nsc {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd : HasBoundedDom g)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasAdjointSmoothing S q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hminA : IsSubproblemMin Ω S yd g β A hA uA) :
    defectDelta Ω S yd g β A hA uA =
        - ∫ x, min (topDeriv Ω S yd g β A hA x) 0 ∂(volume.restrict Ω) ∧
      valueFunc Ω S yd g β A hA -
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)), r = valueFunc Ω S yd g β B hB} ≤
        defectDelta Ω S yd g β A hA uA ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
        {uB : Lp ℝ 2 (volume.restrict Ω)}, IsSubproblemMin Ω S yd g β B hB uB →
          valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
            (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
            defectDelta Ω S yd g β A hA uA := by
  have hbarH_nb : ∀ᵐ x ∂(volume.restrict Ω),
      minHamiltonian g (adjointOf Ω S yd A hA uA x) ≠ ⊥ :=
    Eventually.of_forall fun _ ↦ minHamiltonian_ne_bot_of_hasBoundedDom hg hbdd _
  have hbarH_int := integrable_minHamiltonian_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd hA uA
  have htop_ae := topDeriv_ae_eq_nsc hΩ hg hbdd hS hβ hA hminA
  have hdef_eq := (defectDelta_eq_neg_integral_min_topDeriv hβ hA hbarH_int htop_ae).1
  obtain ⟨hB_est, hinf_est⟩ := lem_error_est_general hΩ hg hg.isStrongConvexCost_zero le_rfl
    hβ hA hminA hbarH_nb hbarH_int
  have hsol : ∀ (B : Set (EuclideanSpace ℝ (Fin d)))
      (hB : NullMeasurableSet B (volume.restrict Ω)),
      ∃ uB : Lp ℝ 2 (volume.restrict Ω), IsSubproblemMin Ω S yd g β B hB uB := fun B hB ↦ by
    obtain ⟨uB, hminB, -, -⟩ := exists_subproblemMin_of_hasBoundedDom hΩ S yd hg hbdd β hB
    exact ⟨uB, hminB⟩
  refine ⟨hdef_eq, hinf_est hsol, fun {B} hB {uB} hminB ↦ ?_⟩
  have hb := hB_est hB hminB
  rwa [zero_div, zero_mul, add_zero] at hb

end TopologicalDerivativeNsc

end Papers.arxiv_2211_12246

end

end

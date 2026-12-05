module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10453.PerturbedRegression

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Robust Fixed-Time Parameter Adaptation

This module formalizes under standard Lean axioms the robust fixed-time parameter adaptation
theorems (`Theorem 3`), unconditional global convergence improvement, and counterexamples from
Section 4 of Black, Arabi, and Panagou, *Fixed-Time Parameter Adaptation for Safe Control
Synthesis* (`arXiv:2204.10453v2`). See `Papers/arxiv_2204_10453/README.md` for detailed
formalization notes.

## Main declarations

- **Robust fixed-time parameter adaptation, unconditional global improvement, and counterexamples**:
  `robustKVUpper`, `robustAlpha1`, `robustAlpha2`, `robustAlpha3`, `robustThresholdY`,
  `robustAlpha3_lt_two_sqrt_iff`, `two_sqrt_le_robustAlpha3_iff`,
  `robust_subspace_lyapunov_ineq`, `robust_fxt_parameter_adaptation_lt`,
  `robust_fxt_parameter_adaptation_ge`, `robust_fxt_parameter_adaptation_unconditional_global`,
  `tanSqSol`, `tanSqSol_props`, `hasDerivWithinAt_fxtUpdateLaw_tanSqSol`,
  `robust_alpha2_paper_counterexample`, `robust_fxt_lambdaMax_settling_counterexample`.

## Source correspondence

- Source file: `root_colorless.tex` (`arXiv:2204.10453v2`), Section 4 (*Robust Adaptive Safety*),
  Theorem 3 (Eqs. (21)–(27)): `robustKVUpper`, `robustAlpha1`, `robustAlpha2`, `robustAlpha3`,
  `robustThresholdY`, `robust_subspace_lyapunov_ineq`, `robust_fxt_parameter_adaptation_lt`,
  `robust_fxt_parameter_adaptation_ge`, `robust_fxt_parameter_adaptation_unconditional_global`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2204_10453

/-! ## Robust Fixed-Time Parameter Adaptation, Global Improvement, and Counterexamples -/

section RobustFixedTimeAdaptation

private lemma continuous_subspaceEnergy {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) : Continuous (subspaceEnergy hΓ R) := by
  rw [funext (subspaceEnergy_def hΓ R)]
  exact continuous_const.mul (R.orthogonalProjectionOnto.continuous.inner
    ((subspacePosEquiv hΓ R).symm.continuous.comp R.orthogonalProjectionOnto.continuous))

private lemma continuousOn_subspaceEnergy_rowProj {n p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : ℝ → Euc n)
    (θStar : Euc p) {θHat : ℝ → Euc p} (hcont : ContinuousOn θHat (Ici 0)) :
    ContinuousOn (fun t ↦ subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))) (Ici 0) :=
  (continuous_subspaceEnergy hΓ (rowSpace (Δ (x 0)))).comp_continuousOn
    ((rowProj (Δ (x 0))).continuous.comp_continuousOn (continuousOn_const.sub hcont))

/-- Upper gain-singular-value factor
$\overline{k}_V = \sigma_{\max}(M)\,\sqrt{2\,\lambda_{\max}(\Gamma)}$. -/
noncomputable def robustKVUpper {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (smax : ℝ) : ℝ := smax * √(2 * lambdaMax hΓ.isHermitian)
theorem robustKVUpper_def {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (smax : ℝ) :
    robustKVUpper hΓ smax = smax * √(2 * lambdaMax hΓ.isHermitian) := rfl
theorem robustKVUpper_pos {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {smax : ℝ} (hsmax : 0 < smax) : 0 < robustKVUpper hΓ smax := by
  rw [robustKVUpper_def]; have := lambdaMax_pos_of_posDef hΓ
  exact mul_pos hsmax (Real.sqrt_pos.mpr (by positivity))

/-- Upper-exponent robust bi-power coefficient $\alpha_1 = 2^{-2/\mu}\,a\,k_V^{2 + 2/\mu}$. -/
noncomputable def robustAlpha1 (a μ kV : ℝ) : ℝ := 2 ^ (-(2 / μ)) * a * kV ^ (2 + 2 / μ)
theorem robustAlpha1_def (a μ kV : ℝ) :
    robustAlpha1 a μ kV = 2 ^ (-(2 / μ)) * a * kV ^ (2 + 2 / μ) := rfl
theorem robustAlpha1_pos {a μ kV : ℝ} (ha : 0 < a) (hkV : 0 < kV) : 0 < robustAlpha1 a μ kV := by
  rw [robustAlpha1_def]; positivity

/-- Repaired lower-exponent robust bi-power coefficient
$\alpha_2 = (2/3)^{2/\mu}\,b\,k_V^{2 - 2/\mu}$. -/
noncomputable def robustAlpha2 (b μ kV : ℝ) : ℝ := (2 / 3 : ℝ) ^ (2 / μ) * b * kV ^ (2 - 2 / μ)
theorem robustAlpha2_def (b μ kV : ℝ) :
    robustAlpha2 b μ kV = (2 / 3 : ℝ) ^ (2 / μ) * b * kV ^ (2 - 2 / μ) := rfl
theorem robustAlpha2_pos {b μ kV : ℝ} (hb : 0 < b) (hkV : 0 < kV) : 0 < robustAlpha2 b μ kV := by
  rw [robustAlpha2_def]; positivity

/-- Repaired linear perturbation coefficient
$\alpha_3 = a\,\Upsilon\,\overline{k}_V^{1 + 2/\mu} +
2^{2/\mu}\,b\,\Upsilon\,\overline{k}_V^{1 - 2/\mu}$. -/
noncomputable def robustAlpha3 (a b μ Υ kVbar : ℝ) : ℝ :=
  a * Υ * kVbar ^ (1 + 2 / μ) + 2 ^ (2 / μ) * b * Υ * kVbar ^ (1 - 2 / μ)
theorem robustAlpha3_def (a b μ Υ kVbar : ℝ) :
    robustAlpha3 a b μ Υ kVbar =
      a * Υ * kVbar ^ (1 + 2 / μ) + 2 ^ (2 / μ) * b * Υ * kVbar ^ (1 - 2 / μ) := rfl
theorem robustAlpha3_pos {a b μ Υ kVbar : ℝ} (ha : 0 < a) (hb : 0 < b) (hΥ : 0 < Υ)
    (hkVbar : 0 < kVbar) : 0 < robustAlpha3 a b μ Υ kVbar := by
  rw [robustAlpha3_def]; positivity

/-- Critical perturbation threshold
$Y = \frac{2\sqrt{\alpha_1 \alpha_2}}{a\,\overline{k}_V^{1 + 2/\mu} +
2^{2/\mu}\,b\,\overline{k}_V^{1 - 2/\mu}}$ separating the global and local convergence regimes. -/
noncomputable def robustThresholdY (a b μ kV kVbar : ℝ) : ℝ :=
  2 * √(robustAlpha1 a μ kV * robustAlpha2 b μ kV) /
    (a * kVbar ^ (1 + 2 / μ) + 2 ^ (2 / μ) * b * kVbar ^ (1 - 2 / μ))
theorem robustThresholdY_def (a b μ kV kVbar : ℝ) :
    robustThresholdY a b μ kV kVbar =
      2 * √(robustAlpha1 a μ kV * robustAlpha2 b μ kV) /
        (a * kVbar ^ (1 + 2 / μ) + 2 ^ (2 / μ) * b * kVbar ^ (1 - 2 / μ)) := rfl
theorem robustThresholdY_pos {a b μ kV kVbar : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hkV : 0 < kV) (hkVbar : 0 < kVbar) : 0 < robustThresholdY a b μ kV kVbar := by
  rw [robustThresholdY_def]
  have := Real.sqrt_pos.mpr (mul_pos (robustAlpha1_pos (μ := μ) ha hkV)
    (robustAlpha2_pos (μ := μ) hb hkV))
  positivity

/-- Exact equivalence $\alpha_3 < 2\sqrt{\alpha_1 \alpha_2} \iff \Upsilon < Y$ for $a, b,
\overline{k}_V > 0$. -/
theorem robustAlpha3_lt_two_sqrt_iff {a b μ Υ kV kVbar : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hkVbar : 0 < kVbar) :
    robustAlpha3 a b μ Υ kVbar < 2 * √(robustAlpha1 a μ kV * robustAlpha2 b μ kV) ↔
      Υ < robustThresholdY a b μ kV kVbar := by
  rw [robustAlpha3_def, robustThresholdY_def, lt_div_iff₀ (by positivity)]
  rw [show a * Υ * kVbar ^ (1 + 2 / μ) + 2 ^ (2 / μ) * b * Υ * kVbar ^ (1 - 2 / μ)
    = Υ * (a * kVbar ^ (1 + 2 / μ) + 2 ^ (2 / μ) * b * kVbar ^ (1 - 2 / μ)) by ring]

/-- Complementary equivalence $2\sqrt{\alpha_1 \alpha_2} \le \alpha_3 \iff Y \le \Upsilon$ for
$a, b, \overline{k}_V > 0$. -/
theorem two_sqrt_le_robustAlpha3_iff {a b μ Υ kV kVbar : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hkVbar : 0 < kVbar) :
    2 * √(robustAlpha1 a μ kV * robustAlpha2 b μ kV) ≤ robustAlpha3 a b μ Υ kVbar ↔
      robustThresholdY a b μ kV kVbar ≤ Υ := by
  rw [← not_lt, robustAlpha3_lt_two_sqrt_iff ha hb hkVbar, not_lt]

private lemma norm_q_gt_two_upsilon_and_ge_kV {q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {R : Submodule ℝ (Euc p)} {M : Matrix (Fin q) (Fin p) ℝ} {w : Euc p} {s Υ : ℝ}
    (hs : 0 < s) (hΥ : 0 < Υ) (hw_mem : w ∈ R) (hR_eq : rowSpace M = R)
    (hsing_min : s ≤ minNonzeroSingularValue M)
    (hgain : 2 * (Υ / s) ^ 2 ≤ lambdaMin hΓ.isHermitian)
    (hV_gt1 : 1 < subspaceEnergy hΓ R w) :
    2 * Υ < ‖M.toEuclideanLin w‖ ∧
      fxtKV hΓ s * √(subspaceEnergy hΓ R w) ≤ ‖M.toEuclideanLin w‖ := by
  set V := subspaceEnergy hΓ R w
  have hlmin : 0 < lambdaMin hΓ.isHermitian := lambdaMin_pos_of_posDef hΓ
  have h2lV : 2 * lambdaMin hΓ.isHermitian * V ≤ ‖w‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (subspaceEnergy_le_norm_sq_div_two_lambdaMin hΓ R hw_mem)
      (by positivity : 0 ≤ 2 * lambdaMin hΓ.isHermitian)
    rwa [div_mul_cancel₀ _ (by positivity), mul_comm] at hm
  have hM_low : s * ‖w‖ ≤ ‖M.toEuclideanLin w‖ :=
    (mul_le_mul_of_nonneg_right hsing_min (norm_nonneg _)).trans
      (minNonzeroSingularValue_mul_norm_le (hR_eq.symm ▸ hw_mem))
  have hM_sq : s ^ 2 * ‖w‖ ^ 2 ≤ ‖M.toEuclideanLin w‖ ^ 2 :=
    (mul_pow s ‖w‖ 2).symm.trans_le (pow_le_pow_left₀ (by positivity) hM_low 2)
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  · have h3 : s ^ 2 * (4 * (Υ / s) ^ 2) < s ^ 2 * ‖w‖ ^ 2 :=
      mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_pos hs)
    have h4 : s ^ 2 * (4 * (Υ / s) ^ 2) = (2 * Υ) ^ 2 := by field_simp [hs.ne']; ring
    linarith
  · rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hV_gt1.le), fxtKV_def, mul_pow,
      Real.sq_sqrt (by positivity), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2lV (sq_nonneg s)).trans hM_sq

private lemma bipower_lower_terms {q : ℕ} {a b μ Υ kV V : ℝ} {qVec δ : Euc q}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hkV : 0 < kV) (hV_nn : 0 ≤ V)
    (hδ : ‖δ‖ ≤ Υ) (hq_gt : 2 * Υ < ‖qVec‖) (hq_kV : kV * √V ≤ ‖qVec‖) :
    robustAlpha1 a μ kV * V ^ (1 + 1 / μ) ≤ ‖qVec‖ ^ 2 * (a * ‖qVec + δ‖ ^ (2 / μ)) ∧
      robustAlpha2 b μ kV * V ^ (1 - 1 / μ) ≤ ‖qVec‖ ^ 2 * (b / ‖qVec + δ‖ ^ (2 / μ)) := by
  have hμ_pos : 0 < μ := by linarith
  have h2m_pos : 0 < 2 / μ := div_pos zero_lt_two hμ_pos
  have h2m_lt2 : 2 / μ < 2 := by linarith [div_lt_div_of_pos_left zero_lt_two zero_lt_two hμ]
  have hq_pos : 0 < ‖qVec‖ := by linarith [norm_nonneg δ]
  have hqδ_low : ‖qVec‖ / 2 < ‖qVec + δ‖ := by
    have htri : ‖qVec‖ ≤ ‖qVec + δ‖ + ‖δ‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (qVec + δ) δ
    linarith
  have hqδ_high : ‖qVec + δ‖ < (3 / 2 : ℝ) * ‖qVec‖ := by linarith [norm_add_le qVec δ]
  have hqδ_pos : 0 < ‖qVec + δ‖ := (half_pos hq_pos).trans hqδ_low
  constructor
  · have hr1 := Real.rpow_le_rpow (half_pos hq_pos).le hqδ_low.le h2m_pos.le
    have hq1 : 2 ^ (-(2 / μ)) * a * ‖qVec‖ ^ (2 + 2 / μ) ≤
        ‖qVec‖ ^ 2 * (a * ‖qVec + δ‖ ^ (2 / μ)) := by
      have hrew : 2 ^ (-(2 / μ)) * a * ‖qVec‖ ^ (2 + 2 / μ) =
          ‖qVec‖ ^ 2 * (a * (‖qVec‖ / 2) ^ (2 / μ)) := by
        rw [Real.div_rpow hq_pos.le zero_le_two,
          div_eq_mul_inv (‖qVec‖ ^ (2 / μ)) ((2 : ℝ) ^ (2 / μ)), ← Real.rpow_neg zero_le_two,
          show ‖qVec‖ ^ (2 + 2 / μ) = ‖qVec‖ ^ 2 * ‖qVec‖ ^ (2 / μ) by
            rw [← Real.rpow_natCast ‖qVec‖ 2, ← Real.rpow_add hq_pos]; congr 1]
        ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 ha.le) (sq_nonneg _)
    have hV1 := Real.rpow_le_rpow (by positivity) hq_kV (by positivity : 0 ≤ 2 + 2 / μ)
    rw [Real.mul_rpow hkV.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hV_nn,
      show (1 / 2 : ℝ) * (2 + 2 / μ) = 1 + 1 / μ by ring] at hV1
    exact ((mul_le_mul_of_nonneg_left hV1 (by positivity)).trans'
      (by rw [robustAlpha1_def]; ring_nf; rfl)).trans hq1
  · have hdiv := div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos hqδ_pos _)
      (Real.rpow_le_rpow hqδ_pos.le hqδ_high.le h2m_pos.le)
    have hq2 : (2 / 3 : ℝ) ^ (2 / μ) * b * ‖qVec‖ ^ (2 - 2 / μ) ≤
        ‖qVec‖ ^ 2 * (b / ‖qVec + δ‖ ^ (2 / μ)) := by
      have h32_inv : ((3 / 2 : ℝ) ^ (2 / μ))⁻¹ = (2 / 3 : ℝ) ^ (2 / μ) := by
        rw [← Real.inv_rpow (by positivity)]; norm_num
      have hrew : (2 / 3 : ℝ) ^ (2 / μ) * b * ‖qVec‖ ^ (2 - 2 / μ) =
          ‖qVec‖ ^ 2 * (b / ((3 / 2 : ℝ) * ‖qVec‖) ^ (2 / μ)) := by
        rw [Real.mul_rpow (by positivity) hq_pos.le, div_mul_eq_div_div,
          div_eq_mul_inv b ((3 / 2 : ℝ) ^ (2 / μ)), h32_inv,
          div_eq_mul_inv _ (‖qVec‖ ^ (2 / μ)), ← Real.rpow_neg hq_pos.le,
          show ‖qVec‖ ^ (2 - 2 / μ) = ‖qVec‖ ^ 2 * ‖qVec‖ ^ (-(2 / μ)) by
            rw [← Real.rpow_natCast ‖qVec‖ 2, ← Real.rpow_add hq_pos]; congr 1]
        ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    have hV2 := Real.rpow_le_rpow (by positivity) hq_kV (sub_pos.mpr h2m_lt2).le
    rw [Real.mul_rpow hkV.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hV_nn,
      show (1 / 2 : ℝ) * (2 - 2 / μ) = 1 - 1 / μ by ring] at hV2
    exact ((mul_le_mul_of_nonneg_left hV2 (by positivity)).trans'
      (by rw [robustAlpha2_def]; ring_nf; rfl)).trans hq2

private lemma robust_energy_deriv_core {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v δ : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s Υ t : ℝ}
    (hs : 0 < s) (hΥ : 0 < Υ)
    (hreg : (M t).toEuclideanLin (paramError θStar (θHat t)) = v t - δ t)
    (hnullM : nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing_min : rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hgain : 2 * (Υ / s) ^ 2 ≤ lambdaMin hΓ.isHermitian)
    (hderiv : HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t)
    (hV_gt1 : 1 < subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))) :
    let R := rowSpace (Δ (x 0))
    let w : ℝ → Euc p := fun τ ↦ rowProj (Δ (x 0)) (paramError θStar (θHat τ))
    let qVec : Euc q := (M t).toEuclideanLin (w t)
    v t = qVec + δ t ∧ 2 * Υ < ‖qVec‖ ∧
      fxtKV hΓ s * √(subspaceEnergy hΓ R (w t)) ≤ ‖qVec‖ ∧
      HasDerivWithinAt (fun τ ↦ subspaceEnergy hΓ R (w τ))
        (-((a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ)) * inner ℝ qVec (v t))) (Ici t) t := by
  intro R w qVec
  have hw_ne : w t ≠ 0 := fun h0 ↦ by
    have : subspaceEnergy hΓ R (w t) = 0 := by simp [w, h0]
    linarith [hV_gt1]
  have hnull_eq : nullSpace (M t) = nullSpace (Δ (x 0)) := hnullM.trans hnullΔ
  have hR_eq : rowSpace (M t) = R := rowSpace_eq_of_nullSpace_eq hnull_eq
  have hw_mem : w t ∈ R := rowProj_mem (Δ (x 0)) (paramError θStar (θHat t))
  have hv_eq : v t = qVec + δ t := by
    have hq_eq : qVec = v t - δ t := by
      dsimp only [qVec, w]
      rw [← rowProj_eq_of_nullSpace_eq hnull_eq, toEuclideanLin_rowProj, hreg]
    rw [hq_eq, sub_add_cancel]
  obtain ⟨hq_gt, hq_kV⟩ := norm_q_gt_two_upsilon_and_ge_kV hΓ hs hΥ hw_mem hR_eq
    (hsing_min hw_ne) hgain hV_gt1
  let sc : ℝ := a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ)
  let z : Euc p := sc • (M t)ᵀ.toEuclideanLin (v t)
  have hz_mem : z ∈ R := R.smul_mem sc (by
    rw [← hR_eq, rowSpace_eq_range_transpose]; exact LinearMap.mem_range_self _ _)
  have hdw : HasDerivWithinAt w (-Submodule.starProjection R (Γ.toEuclideanLin z)) (Ici t) t := by
    have hdθ : HasDerivWithinAt (fun τ ↦ paramError θStar (θHat τ)) (-Γ.toEuclideanLin z)
        (Ici t) t :=
      (hasDerivWithinAt_paramError θStar hderiv).congr_deriv (by rw [fxtUpdateLaw_def, map_smul])
    exact ((rowProj (Δ (x 0))).hasFDerivAt.comp_hasDerivWithinAt t hdθ).congr_deriv (map_neg _ _)
  have hct : (M t)ᴴ = (M t)ᵀ := by ext i j; simp
  have hadj : (M t)ᵀ.toEuclideanLin = LinearMap.adjoint (M t).toEuclideanLin := by
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine ⟨hv_eq, hq_gt, hq_kV,
    (hasDerivWithinAt_subspaceEnergy_neg_proj hΓ R hw_mem hz_mem hdw).congr_deriv ?_⟩
  dsimp only [z, sc]; rw [inner_smul_right, hadj, LinearMap.adjoint_inner_right]

/-- **Perturbed subspace-Lyapunov differential inequality on `{1 < V}`**: when
$2(\Upsilon / s)^2 \le \lambda_{\min}(\Gamma)$, $\underline{\sigma}(M(t)) \ge s > 0$,
$\sigma_{\max}(M(t)) \le s_{\max}$, and $V(t) > 1$, the subspace quadratic energy along
`fxtUpdateLaw` satisfies $2\Upsilon < \|M(t)\tilde{\theta}_R(t)\|$ and
$\dot{V}(t) \le -\alpha_1 V(t)^{1 + 1/\mu} - \alpha_2 V(t)^{1 - 1/\mu} + \alpha_3 V(t)$. -/
theorem robust_subspace_lyapunov_ineq {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v δ : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s smax Υ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s) (hΥ : 0 < Υ)
    (hreg : (M t).toEuclideanLin (paramError θStar (θHat t)) = v t - δ t)
    (hδ : ‖δ t‖ ≤ Υ)
    (hnullM : nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing_min : rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hsing_max : maxSingularValue (M t) ≤ smax)
    (hgain : 2 * (Υ / s) ^ 2 ≤ lambdaMin hΓ.isHermitian)
    (hderiv : HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t)
    (hV_gt1 : 1 < subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))) :
    let kV := fxtKV hΓ s
    let kVbar := robustKVUpper hΓ smax
    let R := rowSpace (Δ (x 0))
    let w : ℝ → Euc p := fun τ ↦ rowProj (Δ (x 0)) (paramError θStar (θHat τ))
    let V : ℝ → ℝ := fun τ ↦ subspaceEnergy hΓ R (w τ)
    2 * Υ < ‖(M t).toEuclideanLin (w t)‖ ∧
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -robustAlpha1 a μ kV * V t ^ (1 + 1 / μ) -
          robustAlpha2 b μ kV * V t ^ (1 - 1 / μ) +
          robustAlpha3 a b μ Υ kVbar * V t := by
  intro kV kVbar R w V
  have hμ_pos : 0 < μ := by linarith
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  obtain ⟨hv_eq, hq_gt, hq_kV, hdV⟩ := robust_energy_deriv_core hΓ hs hΥ hreg hnullM hnullΔ
    hsing_min hgain hderiv hV_gt1
  set qVec : Euc q := (M t).toEuclideanLin (w t)
  refine ⟨hq_gt, -((a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ)) * inner ℝ qVec (v t)), hdV, ?_⟩
  have hsplit : (a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ)) * inner ℝ qVec (v t) =
      ‖qVec‖ ^ 2 * (a * ‖qVec + δ t‖ ^ (2 / μ) + b / ‖qVec + δ t‖ ^ (2 / μ)) +
        perturbationProduct a b μ qVec (δ t) := by
    rw [hv_eq, inner_add_right, real_inner_self_eq_norm_sq, perturbationProduct_def]; ring
  obtain ⟨ht1, ht2⟩ := bipower_lower_terms ha hb hμ hkV_pos (zero_le_one.trans hV_gt1.le)
    hδ hq_gt hq_kV
  have hw_ne : w t ≠ 0 := fun h0 ↦ by have : V t = 0 := by simp [V, w, h0]
                                      linarith
  have hsmax_pos : 0 < smax := (hs.trans_le (hsing_min hw_ne)).trans_le
    ((minNonzeroSingularValue_le_maxSingularValue (M t)).trans hsing_max)
  have hkVbar_pos : 0 < kVbar := robustKVUpper_pos hΓ hsmax_pos
  have hq_upper : ‖qVec‖ ≤ kVbar * √(V t) := by
    have h1 : ‖qVec‖ ≤ smax * ‖w t‖ := (norm_toEuclideanLin_le_maxSingularValue (M t) (w t)).trans
      (mul_le_mul_of_nonneg_right hsing_max (norm_nonneg _))
    have hlmax : 0 < lambdaMax hΓ.isHermitian := lambdaMax_pos_of_posDef hΓ
    have h2 : ‖w t‖ ^ 2 ≤ 2 * lambdaMax hΓ.isHermitian * V t := by
      have hm := mul_le_mul_of_nonneg_right (norm_sq_div_two_lambdaMax_le_subspaceEnergy hΓ R
        (rowProj_mem (Δ (x 0)) (paramError θStar (θHat t))))
        (by positivity : 0 ≤ 2 * lambdaMax hΓ.isHermitian)
      rwa [div_mul_cancel₀ _ (by positivity), mul_comm] at hm
    have h3 : ‖w t‖ ≤ √(2 * lambdaMax hΓ.isHermitian) * √(V t) :=
      le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (zero_le_one.trans hV_gt1.le)]) (by positivity)
    exact (h1.trans (mul_le_mul_of_nonneg_left h3 hsmax_pos.le)).trans_eq
      (by dsimp only [kVbar]; rw [robustKVUpper_def, mul_assoc])
  have hp_up1 : ‖qVec‖ ^ (1 + 2 / μ) ≤ kVbar ^ (1 + 2 / μ) * V t := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hq_upper (by positivity : 0 ≤ 1 + 2 / μ)
    rw [Real.mul_rpow hkVbar_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (zero_le_one.trans hV_gt1.le),
      show (1 / 2 : ℝ) * (1 + 2 / μ) = 1 / 2 + 1 / μ by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (x := V t) (y := 1 / 2 + 1 / μ) (z := 1) hV_gt1.le
        (by linarith [div_lt_div_of_pos_left one_pos zero_lt_two hμ])).trans_eq (Real.rpow_one _))
      (by positivity))
  have hp_up2 : ‖qVec‖ ^ (1 - 2 / μ) ≤ kVbar ^ (1 - 2 / μ) * V t := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hq_upper
      (sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)).le
    rw [Real.mul_rpow hkVbar_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (zero_le_one.trans hV_gt1.le),
      show (1 / 2 : ℝ) * (1 - 2 / μ) = 1 / 2 - 1 / μ by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (x := V t) (y := 1 / 2 - 1 / μ) (z := 1) hV_gt1.le
        (by linarith [show 0 ≤ 1 / μ by positivity])).trans_eq (Real.rpow_one _)) (by positivity))
  have hpert_V : -perturbationProduct a b μ qVec (δ t) ≤ robustAlpha3 a b μ Υ kVbar * V t := by
    have hpert := perturbationProduct_ge (a := a) (b := b) (m := μ) ha hb hμ hΥ hδ hq_gt
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp_up1 ha.le)
      (mul_le_mul_of_nonneg_left hp_up2 (by positivity : 0 ≤ 2 ^ (2 / μ) * b))) hΥ.le
    have h3 : Υ * (a * (kVbar ^ (1 + 2 / μ) * V t) +
        2 ^ (2 / μ) * b * (kVbar ^ (1 - 2 / μ) * V t)) = robustAlpha3 a b μ Υ kVbar * V t := by
      rw [robustAlpha3_def]; ring
    linarith
  rw [hsplit, mul_add]; linarith

private lemma norm_rowProj_le_of_subspaceEnergy_le_one {n p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {θStar : Euc p} {θHat : ℝ → Euc p} {t : ℝ}
    (hnullΔ : nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hV_le1 : subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t))) ≤ 1) :
    ‖rowProj (Δ (x t)) (paramError θStar (θHat t))‖ ≤ √(2 * lambdaMax hΓ.isHermitian) := by
  have hlmax : 0 < lambdaMax hΓ.isHermitian := lambdaMax_pos_of_posDef hΓ
  rw [rowProj_eq_of_nullSpace_eq hnullΔ]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have hm := mul_le_mul_of_nonneg_right ((norm_sq_div_two_lambdaMax_le_subspaceEnergy hΓ
    (rowSpace (Δ (x 0))) (rowProj_mem (Δ (x 0)) (paramError θStar (θHat t)))).trans hV_le1)
    (by positivity : 0 ≤ 2 * lambdaMax hΓ.isHermitian)
  rwa [div_mul_cancel₀ _ (by positivity), one_mul] at hm

/-- **Robust fixed-time parameter adaptation (small-perturbation global regime $\Upsilon < Y$)**:
under `IsPerturbedRegression`, constant regressor nullspace, singular-value bounds
$s \le \underline{\sigma}(M(t))$ and $\sigma_{\max}(M(t)) \le s_{\max}$, gain condition
$2(\Upsilon / s)^2 \le \lambda_{\min}(\Gamma)$, and $\Upsilon < Y$, for every initial estimate
$\hat{\theta}(0) \in \mathbb{R}^p$ ($D_0 = \mathbb{R}^p$), $V(t) \le \max(V(0), 1)$ for all
$t \ge 0$ and $V(t) \le 1$ (hence $\|\tilde{\theta}_R(t)\| \le \sqrt{2\lambda_{\max}(\Gamma)}$)
for all $t \ge \frac{\mu}{\alpha_1 k_1}\left(\frac{\pi}{2} - \arctan k_2\right)$. -/
theorem robust_fxt_parameter_adaptation_lt {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v δ : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s smax Υ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hass : IsPerturbedRegression Δ x M v δ θStar θHat Υ)
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing_min : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hsing_max : ∀ t ≥ 0, maxSingularValue (M t) ≤ smax)
    (hgain : 2 * (Υ / s) ^ 2 ≤ lambdaMin hΓ.isHermitian)
    (hΥ_lt : Υ < robustThresholdY a b μ (fxtKV hΓ s) (robustKVUpper hΓ smax))
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t) :
    let kV := fxtKV hΓ s; let kVbar := robustKVUpper hΓ smax
    let α₁ := robustAlpha1 a μ kV; let α₂ := robustAlpha2 b μ kV
    let α₃ := robustAlpha3 a b μ Υ kVbar
    let V : ℝ → ℝ := fun t ↦ subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))
    let T := μ / (α₁ * robustFxtsK1 α₁ α₂ α₃) * (Real.pi / 2 - Real.arctan (robustFxtsK2 α₁ α₂ α₃))
    (∀ t ≥ 0, V t ≤ max (V 0) 1) ∧
      (∀ t ≥ T, V t ≤ 1 ∧
        ‖rowProj (Δ (x t)) (paramError θStar (θHat t))‖ ≤ √(2 * lambdaMax hΓ.isHermitian)) := by
  intro kV kVbar α₁ α₂ α₃ V T
  have hμ_pos : 0 < μ := by linarith
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hα₁ : 0 < α₁ := robustAlpha1_pos ha hkV_pos
  have hα₂ : 0 < α₂ := robustAlpha2_pos hb hkV_pos
  have hΥ_pos : 0 < Υ := hass.2.1.1
  have hkVbar_pos : 0 < kVbar := robustKVUpper_pos hΓ <|
    lt_of_le_of_ne ((maxSingularValue_nonneg (M 0)).trans (hsing_max 0 le_rfl)) fun h0 ↦ by
      have hk0 : kVbar = 0 := by simp [kVbar, robustKVUpper_def, ← h0]
      have h1p : 1 + 2 / μ ≠ 0 := by positivity
      have h1m : 1 - 2 / μ ≠ 0 := (sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)).ne'
      have hY0 : robustThresholdY a b μ kV kVbar = 0 := by
        rw [robustThresholdY_def, hk0, Real.zero_rpow h1p, Real.zero_rpow h1m]; simp
      linarith [hΥ_lt.trans_eq hY0]
  have hα₃_abs : |α₃| < 2 * √(α₁ * α₂) := by
    rw [abs_of_pos (robustAlpha3_pos ha hb hΥ_pos hkVbar_pos)]
    exact (robustAlpha3_lt_two_sqrt_iff ha hb hkVbar_pos).mpr hΥ_lt
  obtain ⟨hstay, hentry⟩ := le_one_of_perturbed_bipower_lt hα₁ hα₂ hα₃_abs (by linarith)
    (continuousOn_subspaceEnergy_rowProj hΓ Δ x θStar hcont)
    fun t ht hgt1 ↦ (robust_subspace_lyapunov_ineq hΓ ha hb hμ hs hΥ_pos (hass.1 t ht)
      (hass.2.1.2 t ht) (hass.2.2.2 t ht) (hnullΔ t ht) (hsing_min t ht) (hsing_max t ht)
      hgain (hderiv t ht) hgt1).2
  refine ⟨hstay, fun t ht ↦ ?_⟩
  have hV1 : V t ≤ 1 := hentry t ht
  have hk1_pos : 0 < robustFxtsK1 α₁ α₂ α₃ := robustFxtsK1_pos hα₁ hα₂ hα₃_abs
  have hT_pos : 0 < T := mul_pos (by positivity : 0 < μ / (α₁ * robustFxtsK1 α₁ α₂ α₃))
    (sub_pos.mpr (Real.arctan_lt_pi_div_two _))
  exact ⟨hV1, norm_rowProj_le_of_subspaceEnergy_le_one hΓ (hnullΔ t (hT_pos.le.trans ht)) hV1⟩

/-- **Robust fixed-time parameter adaptation (large-perturbation local regime $Y \le \Upsilon$)**:
when $Y \le \Upsilon$, $0 < k < 1$, and
$1 < k \frac{\alpha_3 - \sqrt{\alpha_3^2 - 4\alpha_1\alpha_2}}{2\alpha_1}$, every trajectory with
$V(0) \le \left(k \frac{\alpha_3 - \sqrt{\alpha_3^2 - 4\alpha_1\alpha_2}}{2\alpha_1}\right)^\mu$
remains in that sublevel set for all $t \ge 0$ and enters $\{V \le 1\}$ within fixed time
$T = \frac{\mu k}{(1 - k)\sqrt{\alpha_1\alpha_2}}$. -/
theorem robust_fxt_parameter_adaptation_ge {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v δ : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s smax Υ k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hass : IsPerturbedRegression Δ x M v δ θStar θHat Υ)
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing_min : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hsing_max : ∀ t ≥ 0, maxSingularValue (M t) ≤ smax)
    (hgain : 2 * (Υ / s) ^ 2 ≤ lambdaMin hΓ.isHermitian)
    (hΥ_ge : robustThresholdY a b μ (fxtKV hΓ s) (robustKVUpper hΓ smax) ≤ Υ)
    (hr : 1 < k * ((robustAlpha3 a b μ Υ (robustKVUpper hΓ smax) -
      √(robustAlpha3 a b μ Υ (robustKVUpper hΓ smax) ^ 2 -
        4 * robustAlpha1 a μ (fxtKV hΓ s) * robustAlpha2 b μ (fxtKV hΓ s))) /
      (2 * robustAlpha1 a μ (fxtKV hΓ s))))
    (hV₀ : subspaceEnergy hΓ (rowSpace (Δ (x 0))) (rowProj (Δ (x 0)) (paramError θStar (θHat 0))) ≤
      (k * ((robustAlpha3 a b μ Υ (robustKVUpper hΓ smax) -
        √(robustAlpha3 a b μ Υ (robustKVUpper hΓ smax) ^ 2 -
          4 * robustAlpha1 a μ (fxtKV hΓ s) * robustAlpha2 b μ (fxtKV hΓ s))) /
        (2 * robustAlpha1 a μ (fxtKV hΓ s)))) ^ μ)
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t) :
    let kV := fxtKV hΓ s; let kVbar := robustKVUpper hΓ smax
    let α₁ := robustAlpha1 a μ kV; let α₂ := robustAlpha2 b μ kV
    let α₃ := robustAlpha3 a b μ Υ kVbar
    let Vstar := (k * ((α₃ - √(α₃ ^ 2 - 4 * α₁ * α₂)) / (2 * α₁))) ^ μ
    let V : ℝ → ℝ := fun t ↦ subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))
    let T := μ * k / ((1 - k) * √(α₁ * α₂))
    (∀ t ≥ 0, V t ≤ Vstar) ∧
      (∀ t ≥ T, V t ≤ 1 ∧
        ‖rowProj (Δ (x t)) (paramError θStar (θHat t))‖ ≤ √(2 * lambdaMax hΓ.isHermitian)) := by
  intro kV kVbar α₁ α₂ α₃ Vstar V T
  have hμ_pos : 0 < μ := by linarith
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hα₁ : 0 < α₁ := robustAlpha1_pos ha hkV_pos
  have hα₂ : 0 < α₂ := robustAlpha2_pos hb hkV_pos
  have hΥ_pos : 0 < Υ := hass.2.1.1
  have hkVbar_pos : 0 < kVbar := robustKVUpper_pos hΓ <|
    lt_of_le_of_ne ((maxSingularValue_nonneg (M 0)).trans (hsing_max 0 le_rfl)) fun h0 ↦ by
      have hk0 : kVbar = 0 := by simp [kVbar, robustKVUpper_def, ← h0]
      have h1p : 1 + 2 / μ ≠ 0 := by positivity
      have h1m : 1 - 2 / μ ≠ 0 := (sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)).ne'
      have hα₃0 : α₃ = 0 := by
        dsimp only [α₃]; rw [robustAlpha3_def, hk0, Real.zero_rpow h1p, Real.zero_rpow h1m]; simp
      have hr' : 1 < k * ((α₃ - √(α₃ ^ 2 - 4 * α₁ * α₂)) / (2 * α₁)) := hr
      rw [hα₃0, zero_pow two_ne_zero, zero_sub,
        Real.sqrt_eq_zero_of_nonpos (by nlinarith [mul_pos hα₁ hα₂])] at hr'
      simp at hr'; linarith
  have hc₃_ge : 2 * √(α₁ * α₂) ≤ α₃ := (two_sqrt_le_robustAlpha3_iff ha hb hkVbar_pos).mpr hΥ_ge
  obtain ⟨hstay, hentry⟩ := le_one_of_perturbed_bipower_ge hα₁ hα₂ hc₃_ge (by linarith) hk₀ hk₁
    hr (continuousOn_subspaceEnergy_rowProj hΓ Δ x θStar hcont) hV₀ fun t ht hgt1 _ ↦
      (robust_subspace_lyapunov_ineq hΓ ha hb hμ hs hΥ_pos (hass.1 t ht) (hass.2.1.2 t ht)
        (hass.2.2.2 t ht) (hnullΔ t ht) (hsing_min t ht) (hsing_max t ht) hgain
        (hderiv t ht) hgt1).2
  refine ⟨hstay, fun t ht ↦ ?_⟩
  have hV1 : V t ≤ 1 := hentry t ht
  have h1mk : 0 < 1 - k := sub_pos.mpr hk₁
  have hsq : 0 < √(α₁ * α₂) := Real.sqrt_pos.mpr (mul_pos hα₁ hα₂)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  exact ⟨hV1, norm_rowProj_le_of_subspaceEnergy_le_one hΓ (hnullΔ t (hT_pos.le.trans ht)) hV1⟩

/-- **Unconditional global fixed-time parameter adaptation under arbitrary bounded perturbation**:
for *every* $\Upsilon > 0$ (without $\Upsilon < Y$ and without any upper singular-value bound
$s_{\max}$), whenever $2(\Upsilon / s)^2 \le \lambda_{\min}(\Gamma)$, on $\{V > 1\}$ we have
$\langle q, q + \delta \rangle > \frac{1}{2}\|q\|^2$, yielding the unperturbed bi-power inequality
$\dot{V} \le -\frac{1}{2}\alpha_1 V^{1 + 1/\mu} - \frac{1}{2}\alpha_2 V^{1 - 1/\mu}$, so from
*every* $\hat{\theta}(0) \in \mathbb{R}^p$ ($D_0 = \mathbb{R}^p$), $V(t) \le \max(V(0), 1)$ for
$t \ge 0$ and $V(t) \le 1$ for all
$t \ge \mathrm{parsegovTimeBound}(\frac{1}{2}\alpha_1, \frac{1}{2}\alpha_2, \mu)$. -/
theorem robust_fxt_parameter_adaptation_unconditional_global {n q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v δ : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s Υ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hass : IsPerturbedRegression Δ x M v δ θStar θHat Υ)
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing_min : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hgain : 2 * (Υ / s) ^ 2 ≤ lambdaMin hΓ.isHermitian)
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ a b μ (M t) (v t)) (Ici t) t) :
    let kV := fxtKV hΓ s
    let c₁ := (1 / 2 : ℝ) * robustAlpha1 a μ kV
    let c₂ := (1 / 2 : ℝ) * robustAlpha2 b μ kV
    let V : ℝ → ℝ := fun t ↦ subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))
    (∀ t ≥ 0, 1 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ)) ∧
      (∀ t ≥ 0, V t ≤ max (V 0) 1) ∧
      (∀ t ≥ parsegovTimeBound c₁ c₂ μ, V t ≤ 1 ∧
        ‖rowProj (Δ (x t)) (paramError θStar (θHat t))‖ ≤ √(2 * lambdaMax hΓ.isHermitian)) := by
  intro kV c₁ c₂ V
  have hμ_pos : 0 < μ := by linarith
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hc₁ : 0 < c₁ := mul_pos (by norm_num) (robustAlpha1_pos ha hkV_pos)
  have hc₂ : 0 < c₂ := mul_pos (by norm_num) (robustAlpha2_pos hb hkV_pos)
  have hlyap : ∀ t ≥ 0, 1 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) := fun t ht hV_gt1 ↦ by
    obtain ⟨hv_eq, hq_gt, hq_kV, hdV⟩ := robust_energy_deriv_core hΓ hs hass.2.1.1 (hass.1 t ht)
      (hass.2.2.2 t ht) (hnullΔ t ht) (hsing_min t ht) hgain (hderiv t ht) hV_gt1
    set qVec : Euc q := (M t).toEuclideanLin (rowProj (Δ (x 0)) (paramError θStar (θHat t)))
    refine ⟨-((a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ)) * inner ℝ qVec (v t)), hdV, ?_⟩
    have hinner_q : (1 / 2 : ℝ) * ‖qVec‖ ^ 2 ≤ inner ℝ qVec (v t) := by
      rw [hv_eq, inner_add_right, real_inner_self_eq_norm_sq]
      have hcs : -inner ℝ qVec (δ t) ≤ ‖qVec‖ * ‖δ t‖ := by
        linarith [(abs_le.mp (abs_real_inner_le_norm qVec (δ t))).1]
      have hδ_le : ‖δ t‖ ≤ (1 / 2 : ℝ) * ‖qVec‖ := by linarith [hass.2.1.2 t ht]
      nlinarith [norm_nonneg qVec, mul_le_mul_of_nonneg_left hδ_le (norm_nonneg qVec)]
    have hmul := mul_le_mul_of_nonneg_left hinner_q
      (by positivity : 0 ≤ a * ‖v t‖ ^ (2 / μ) + b / ‖v t‖ ^ (2 / μ))
    rw [hv_eq] at hmul ⊢
    obtain ⟨ht1, ht2⟩ := bipower_lower_terms ha hb hμ hkV_pos (zero_le_one.trans hV_gt1.le)
      (hass.2.1.2 t ht) hq_gt hq_kV
    dsimp only [c₁, c₂]; linarith
  have h0_lt : |(0 : ℝ)| < 2 * √(c₁ * c₂) := by
    rw [abs_zero]; exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hc₁ hc₂))
  obtain ⟨hstay, hentry⟩ := le_one_of_perturbed_bipower_lt (c₃ := 0) (μ := μ) hc₁ hc₂ h0_lt
    (by linarith) (continuousOn_subspaceEnergy_rowProj hΓ Δ x θStar hcont)
    fun t ht hgt1 ↦ by
      obtain ⟨d, hd, hdle⟩ := hlyap t ht hgt1; exact ⟨d, hd, by linarith⟩
  have hT0_le : μ / (c₁ * robustFxtsK1 c₁ c₂ 0) *
      (Real.pi / 2 - Real.arctan (robustFxtsK2 c₁ c₂ 0)) ≤ parsegovTimeBound c₁ c₂ μ := by
    have hsq_pos : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
    have h4pos : 0 ≤ (4 * c₁ * c₂ - (0 : ℝ) ^ 2) / (4 * c₁ ^ 2) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]; positivity
    have hk1_eq : c₁ * robustFxtsK1 c₁ c₂ 0 = √(c₁ * c₂) := by
      have hk1_sq : (c₁ * robustFxtsK1 c₁ c₂ 0) ^ 2 = c₁ * c₂ := by
        rw [robustFxtsK1_def, mul_pow, Real.sq_sqrt h4pos]; field_simp [hc₁.ne']; linarith
      have hk1_nn : 0 ≤ c₁ * robustFxtsK1 c₁ c₂ 0 := by rw [robustFxtsK1_def]; positivity
      exact le_antisymm
        (le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_pos hc₁ hc₂).le, hk1_sq]) (Real.sqrt_nonneg _))
        (le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_pos hc₁ hc₂).le, hk1_sq]) hk1_nn)
    have hk2_nn : 0 ≤ Real.arctan (robustFxtsK2 c₁ c₂ 0) :=
      Real.arctan_nonneg.mpr (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hsub : Real.pi / 2 - Real.arctan (robustFxtsK2 c₁ c₂ 0) ≤ Real.pi / 2 :=
      sub_le_self _ hk2_nn
    rw [hk1_eq, parsegovTimeBound_def]
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
  refine ⟨hlyap, hstay, fun t ht ↦ ?_⟩
  have hV1 : V t ≤ 1 := hentry t (hT0_le.trans ht)
  have ht0 : 0 ≤ t := (parsegovTimeBound_pos hc₁ hc₂ hμ_pos).le.trans ht
  exact ⟨hV1, norm_rowProj_le_of_subspaceEnergy_le_one hΓ (hnullΔ t ht0) hV1⟩

private lemma le_lambdaMin_and_lambdaMax_le {p : ℕ} [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) {c C : ℝ}
    (hc : ∀ x : Euc p, c * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x))
    (hC : ∀ x : Euc p, inner ℝ x (M.toEuclideanLin x) ≤ C * ‖x‖ ^ 2) :
    c ≤ lambdaMin hM ∧ lambdaMax hM ≤ C := by
  have heig : ∀ i : Fin p, M.toEuclideanLin (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hM.mulVec_eigenvectorBasis i
  refine ⟨Finset.le_inf' _ _ fun i _ ↦ ?_, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  · have hv := hc (hM.eigenvectorBasis i)
    rwa [heig i, inner_smul_right, real_inner_self_eq_norm_sq,
      hM.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at hv
  · have hv := hC (hM.eigenvectorBasis i)
    rwa [heig i, inner_smul_right, real_inner_self_eq_norm_sq,
      hM.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at hv

private lemma subspaceEnergy_eq_of_toEuclideanLin {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (R : Submodule ℝ (Euc p)) {w v : Euc p}
    (hw : w ∈ R) (hv : v ∈ R) (hΓv : Γ.toEuclideanLin v = w) :
    subspaceEnergy hΓ R w = (1 / 2 : ℝ) * inner ℝ w v := by
  have hop : subspacePosOp Γ R ⟨v, hv⟩ = R.orthogonalProjectionOnto w := by
    apply Subtype.ext; change R.starProjection (Γ.toEuclideanLin v) = R.starProjection w; rw [hΓv]
  have hsymm : (subspacePosEquiv hΓ R).symm (R.orthogonalProjectionOnto w) = ⟨v, hv⟩ := by
    rw [← hop]; exact (subspacePosEquiv hΓ R).symm_apply_apply ⟨v, hv⟩
  rw [subspaceEnergy_def, hsymm]
  change (1 / 2 : ℝ) * inner ℝ (R.starProjection w) (v : Euc p) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hw]

/-- Clamped squared-tangent exact solution to the scalar bi-power ODE
$\dot{\psi} = -(c_1 \psi^{3/2} + c_2 \psi^{1/2})$ from initial value $\psi_0$. -/
noncomputable def tanSqSol (c₁ c₂ ψ₀ t : ℝ) : ℝ :=
  (√(c₂ / c₁) * Real.tan (max (Real.arctan (√(c₁ / c₂) * √ψ₀) - √(c₁ * c₂) / 2 * t) 0)) ^ 2
theorem tanSqSol_def (c₁ c₂ ψ₀ t : ℝ) :
    tanSqSol c₁ c₂ ψ₀ t =
      (√(c₂ / c₁) *
        Real.tan (max (Real.arctan (√(c₁ / c₂) * √ψ₀) - √(c₁ * c₂) / 2 * t) 0)) ^ 2 := rfl

/-- Regularity, monotonicity bounds, and right-hand bi-power ODE derivative for `tanSqSol`. -/
theorem tanSqSol_props {c₁ c₂ ψ₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hψ₀ : 0 ≤ ψ₀) :
    tanSqSol c₁ c₂ ψ₀ 0 = ψ₀ ∧
      (∀ t, 0 ≤ tanSqSol c₁ c₂ ψ₀ t) ∧
      (∀ t ≥ 0, tanSqSol c₁ c₂ ψ₀ t ≤ ψ₀) ∧
      ContinuousOn (tanSqSol c₁ c₂ ψ₀) (Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt (tanSqSol c₁ c₂ ψ₀)
        (-(c₁ * (tanSqSol c₁ c₂ ψ₀ t) ^ (3 / 2 : ℝ) +
          c₂ * (tanSqSol c₁ c₂ ψ₀ t) ^ (1 / 2 : ℝ))) (Ici t) t) := by
  set α := √(c₂ / c₁); set s₀ := Real.arctan (√(c₁ / c₂) * √ψ₀); set r := √(c₁ * c₂) / 2
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)) zero_lt_two
  have hs₀_nn : 0 ≤ s₀ := Real.arctan_nonneg.mpr (by positivity)
  have hs₀_lt : s₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have harg : ∀ t ≥ (0 : ℝ), max (s₀ - r * t) 0 ∈ Ico 0 (Real.pi / 2) := fun t ht ↦
    ⟨le_max_right _ _, max_lt (by linarith [mul_nonneg hr.le ht]) Real.pi_div_two_pos⟩
  have h0 : tanSqSol c₁ c₂ ψ₀ 0 = ψ₀ := by
    dsimp only [tanSqSol]
    rw [mul_zero, sub_zero, max_eq_left hs₀_nn, Real.tan_arctan, ← mul_assoc,
      ← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le), div_mul_div_cancel₀ hc₁.ne', div_self hc₂.ne',
      Real.sqrt_one, one_mul, Real.sq_sqrt hψ₀]
  have hle : ∀ t ≥ 0, tanSqSol c₁ c₂ ψ₀ t ≤ ψ₀ := fun t ht ↦ by
    refine (?_ : tanSqSol c₁ c₂ ψ₀ t ≤ tanSqSol c₁ c₂ ψ₀ 0).trans_eq h0
    dsimp only [tanSqSol]
    have htan_nn := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (harg t ht).1 (harg t ht).2.le
    have htan_le := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [(harg t ht).1, Real.pi_div_two_pos], (harg t ht).2⟩
      ⟨by linarith [(harg 0 le_rfl).1, Real.pi_div_two_pos], (harg 0 le_rfl).2⟩
      (max_le_max_right 0 (by linarith [mul_nonneg hr.le ht]))
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htan_le hα.le) 2
  have hcont : ContinuousOn (tanSqSol c₁ c₂ ψ₀) (Ici 0) :=
    ((continuousOn_const.mul (Real.continuousOn_tan.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).max
        continuous_const).continuousOn
      fun t ht ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(harg t ht).1, Real.pi_div_two_pos], (harg t ht).2⟩).ne')).pow 2)
  refine ⟨h0, fun _ ↦ sq_nonneg _, hle, hcont, fun t ht ↦ ?_⟩
  rcases le_or_gt (s₀ - r * t) 0 with hnonpos | hpos
  · have hzero_on : ∀ τ ∈ Ici t, tanSqSol c₁ c₂ ψ₀ τ = 0 := fun τ (hτ : t ≤ τ) ↦ by
      dsimp only [tanSqSol]
      rw [max_eq_right (by nlinarith : s₀ - r * τ ≤ 0), Real.tan_zero, mul_zero,
        zero_pow two_ne_zero]
    have ht0 : tanSqSol c₁ c₂ ψ₀ t = 0 := hzero_on t le_rfl
    rw [ht0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero, mul_zero,
      add_zero, neg_zero]
    exact (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr hzero_on ht0
  · have hlt_pi2 : s₀ - r * t < Real.pi / 2 := by linarith [mul_nonneg hr.le ht]
    have hcos_ne : Real.cos (s₀ - r * t) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hlt_pi2⟩).ne'
    have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt_pi2
    have hlin : HasDerivAt (fun τ ↦ s₀ - r * τ) (-r) t :=
      (((hasDerivAt_id t).const_mul r).const_sub s₀).congr_deriv (by ring)
    have htan_d := ((Real.hasDerivAt_tan hcos_ne).comp t hlin).const_mul α |>.pow 2
    have hev : tanSqSol c₁ c₂ ψ₀ =ᶠ[𝓝 t] fun τ ↦ (α * Real.tan (s₀ - r * τ)) ^ 2 := by
      have hop : IsOpen {τ : ℝ | 0 < s₀ - r * τ} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
      filter_upwards [hop.mem_nhds hpos] with τ hτ
      dsimp only [tanSqSol]; rw [max_eq_left hτ.le]
    refine (htan_d.congr_of_eventuallyEq hev).hasDerivWithinAt.congr_deriv ?_
    have hval : tanSqSol c₁ c₂ ψ₀ t = (α * Real.tan (s₀ - r * t)) ^ 2 := by
      dsimp only [tanSqSol]; rw [max_eq_left hpos.le]
    have h12 : (tanSqSol c₁ c₂ ψ₀ t) ^ (1 / 2 : ℝ) = α * Real.tan (s₀ - r * t) := by
      rw [hval, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hnn : 0 ≤ tanSqSol c₁ c₂ ψ₀ t := sq_nonneg _
    have h32 : (tanSqSol c₁ c₂ ψ₀ t) ^ (3 / 2 : ℝ) = (α * Real.tan (s₀ - r * t)) ^ 3 := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hnn,
        Real.rpow_natCast, h12]
    have hsec : 1 / Real.cos (s₀ - r * t) ^ 2 = 1 + Real.tan (s₀ - r * t) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq]
    have h2αr : 2 * α ^ 2 * r = c₂ * α := by
      dsimp only [α, r]
      rw [Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), Real.sqrt_mul hc₁.le c₂, Real.sqrt_div hc₂.le c₁]
      field_simp [hc₁.ne', (Real.sqrt_pos.mpr hc₁).ne']
      nlinarith [Real.sq_sqrt hc₁.le, Real.sq_sqrt hc₂.le]
    have h2r : 2 * r / α = c₁ := by
      dsimp only [α, r]; rw [Real.sqrt_mul hc₁.le c₂, Real.sqrt_div hc₂.le c₁]
      field_simp [hc₁.ne', (Real.sqrt_pos.mpr hc₁).ne', (Real.sqrt_pos.mpr hc₂).ne']
      exact Real.sq_sqrt hc₁.le
    rw [h12, h32, Nat.cast_ofNat, pow_one, hsec]
    calc 2 * (α * Real.tan (s₀ - r * t)) * (α * ((1 + Real.tan (s₀ - r * t) ^ 2) * (-r)))
        = -(2 * α ^ 2 * r * Real.tan (s₀ - r * t) +
            (2 * r / α) * (α * Real.tan (s₀ - r * t)) ^ 3) := by field_simp [hα.ne']
      _ = -(c₁ * (α * Real.tan (s₀ - r * t)) ^ 3 + c₂ * (α * Real.tan (s₀ - r * t))) := by
          rw [h2αr, h2r]; ring

/-- Single-mode exact `tanSqSol` solution to the fixed-time update law (`μ = 4`) along a right
singular mode `M₀ᵀ u = σ • e` that is an eigenvector `Γ e = γ • e`. -/
theorem hasDerivWithinAt_fxtUpdateLaw_tanSqSol {q p : ℕ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {M₀ : Matrix (Fin q) (Fin p) ℝ}
    {θ₀ e : Euc p} {u : Euc q} {a b γ σ ψ₀ t : ℝ} {v : ℝ → Euc q}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hσ : 0 < σ) (hψ₀ : 0 ≤ ψ₀) (ht : 0 ≤ t)
    (hu : ‖u‖ = 1)
    (hv : v t = (σ * tanSqSol (a * γ * σ ^ 2 * √σ) (b * γ * σ ^ 2 / √σ) ψ₀ t) • u)
    (hMT : M₀ᵀ.toEuclideanLin u = σ • e) (hΓe : Γ.toEuclideanLin e = γ • e) :
    let ψ := tanSqSol (a * γ * σ ^ 2 * √σ) (b * γ * σ ^ 2 / √σ) ψ₀
    HasDerivWithinAt (fun τ ↦ θ₀ - ψ τ • e) (fxtUpdateLaw Γ a b 4 M₀ (v t)) (Ici t) t := by
  intro ψ
  obtain ⟨_, hψ_nn, _, _, hψ_d⟩ := tanSqSol_props (c₁ := a * γ * σ ^ 2 * √σ)
    (c₂ := b * γ * σ ^ 2 / √σ) (by positivity) (by positivity) hψ₀
  refine ((hasDerivWithinAt_const t (Ici t) θ₀).sub ((hψ_d t ht).smul_const e)).congr_deriv ?_
  rw [zero_sub, neg_smul, neg_neg, hv, fxtUpdateLaw_def, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (mul_nonneg hσ.le (hψ_nn t)), map_smul, hMT, map_smul, smul_smul, map_smul,
    hΓe, smul_smul, smul_smul]
  congr 1
  have hy_nn : 0 ≤ tanSqSol (a * γ * σ ^ 2 * √σ) (b * γ * σ ^ 2 / √σ) ψ₀ t := hψ_nn t
  generalize tanSqSol (a * γ * σ ^ 2 * √σ) (b * γ * σ ^ 2 / √σ) ψ₀ t = y at hy_nn ⊢
  rcases eq_or_lt_of_le hy_nn with h0 | hpos
  · subst h0; simp
  · have h12 : (σ * y) ^ (2 / (4 : ℝ)) = √σ * y ^ (1 / 2 : ℝ) := by
      rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, Real.mul_rpow hσ.le hpos.le,
        ← Real.sqrt_eq_rpow]
    have hy32 : y ^ (1 / 2 : ℝ) * y = y ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hpos.ne']; congr 1; norm_num
    have hy12 : y / y ^ (1 / 2 : ℝ) = y ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hpos _).ne', ← Real.rpow_add hpos,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    rw [h12]; symm
    calc (a * (√σ * y ^ (1 / 2 : ℝ)) + b / (√σ * y ^ (1 / 2 : ℝ))) * (σ * y) * σ * γ
        = a * γ * σ ^ 2 * √σ * (y ^ (1 / 2 : ℝ) * y) +
            (b * γ * σ ^ 2 / √σ) * (y / y ^ (1 / 2 : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hσ).ne', (Real.rpow_pos_of_pos hpos _).ne']
      _ = a * γ * σ ^ 2 * √σ * y ^ (3 / 2 : ℝ) +
            b * γ * σ ^ 2 / √σ * y ^ (1 / 2 : ℝ) := by rw [hy32, hy12]

/-- **Counterexample to the unperturbed/perturbed $\alpha_2$ factor $2^{2/\mu}$**: at $p = q = 1$,
$M = \Delta = 1$, $\Gamma = \mathrm{diag}(2)$, $s = 1$, $\Upsilon = 1/2$, $a = 1$, $b = 10$,
$\mu = 4$, and $\delta = 0$ (satisfying $2(\Upsilon/s)^2 = 1/2 \le 2 = \lambda_{\min}(\Gamma)$,
$V(0) = 4 > 1$, and $\|q(0)\| = 4 > 2\Upsilon = 1$), the exact right derivative $\dot{V}(0) = -112$
along `fxtUpdateLaw` is strictly greater than the $2^{2/\mu}$-formula
$-\alpha_1 V(0)^{5/4} - (2^{2/4} b k_V^{2 - 2/4}) V(0)^{3/4} = -96\sqrt{2}$. -/
theorem robust_alpha2_paper_counterexample :
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let hΓ : Γ.PosDef := (Matrix.posDef_diagonal_iff).mpr fun i ↦ by fin_cases i; norm_num
    let Δ : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let M : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let x : ℝ → Euc 1 := fun _ ↦ 0
    let θStar : Euc 1 := !₂[4]
    let θHat : ℝ → Euc 1 := fun t ↦ t • fxtUpdateLaw Γ 1 10 4 1 (!₂[4])
    let v : ℝ → Euc 1 := fun t ↦ (M t).toEuclideanLin (paramError θStar (θHat t))
    let V : ℝ → ℝ := fun t ↦ subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj (Δ (x 0)) (paramError θStar (θHat t)))
    let kV := fxtKV hΓ 1
    let α₂Paper := (2 : ℝ) ^ (2 / (4 : ℝ)) * 10 * kV ^ (2 - 2 / (4 : ℝ))
    2 * ((1 / 2 : ℝ) / 1) ^ 2 ≤ lambdaMin hΓ.isHermitian ∧
      1 < V 0 ∧ 2 * (1 / 2 : ℝ) < ‖(M 0).toEuclideanLin (paramError θStar (θHat 0))‖ ∧
      HasDerivWithinAt θHat (fxtUpdateLaw Γ 1 10 4 (M 0) (v 0)) (Ici 0) 0 ∧
      HasDerivWithinAt V (-112) (Ici 0) 0 ∧
      -robustAlpha1 1 4 kV * V 0 ^ (1 + 1 / (4 : ℝ)) - α₂Paper * V 0 ^ (1 - 1 / (4 : ℝ)) <
        -112 := by
  intro Γ hΓ Δ M x θStar θHat v V kV α₂Paper
  have hinner_Γ : ∀ u : Euc 1, inner ℝ u (Γ.toEuclideanLin u) = 2 * ‖u‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp [Γ, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_assoc,
      sq]
  have hl_bounds := le_lambdaMin_and_lambdaMax_le hΓ.isHermitian
    (fun u ↦ (hinner_Γ u).symm.le) (fun u ↦ (hinner_Γ u).le)
  have hlmin : lambdaMin hΓ.isHermitian = 2 :=
    le_antisymm (hl_bounds.2.trans' (lambdaMin_le_lambdaMax hΓ.isHermitian)) hl_bounds.1
  have hkV : kV = 2 := by
    dsimp only [kV]; rw [fxtKV_def, hlmin, one_mul, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hR_top : rowSpace (Δ (x 0)) = ⊤ := by
    have hnull1 : nullSpace (1 : Matrix (Fin 1) (Fin 1) ℝ) = ⊥ :=
      Submodule.eq_bot_iff _ |>.mpr fun u hu ↦ by simpa using mem_nullSpace_iff.mp hu
    change (nullSpace 1)ᗮ = ⊤; rw [hnull1, Submodule.bot_orthogonal_eq_top]
  have hproj_id : ∀ u : Euc 1, rowProj (Δ (x 0)) u = u := fun u ↦
    Submodule.starProjection_eq_self_iff.mpr (by rw [hR_top]; trivial)
  have hp0 : paramError θStar (θHat 0) = !₂[4] := by simp [paramError_def, θStar, θHat]
  have hnorm4 : ‖(!₂[4] : Euc 1)‖ = 4 := by rw [EuclideanSpace.norm_eq]; simp
  have hV0 : V 0 = 4 := by
    dsimp only [V]; rw [hproj_id, hp0]
    have hΓv : Γ.toEuclideanLin (!₂[2] : Euc 1) = !₂[4] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [Γ, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; norm_num
    rw [subspaceEnergy_eq_of_toEuclideanLin hΓ _ (by rw [hR_top]; trivial)
      (by rw [hR_top]; trivial) hΓv, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hdθ0 : HasDerivWithinAt θHat (fxtUpdateLaw Γ 1 10 4 (M 0) (v 0)) (Ici 0) 0 := by
    have hv0 : v 0 = !₂[4] := by simp [v, M, hp0]
    rw [hv0]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const
      (fxtUpdateLaw Γ 1 10 4 1 (!₂[4]))).congr_deriv (one_smul _ _)).hasDerivWithinAt
  have hdV0 : HasDerivWithinAt V (-112) (Ici 0) 0 := by
    set z : Euc 1 := (1 * ‖v 0‖ ^ (2 / (4 : ℝ)) + 10 / ‖v 0‖ ^ (2 / (4 : ℝ))) •
      (M 0)ᵀ.toEuclideanLin (v 0)
    have hd1 : HasDerivWithinAt (fun τ ↦ paramError θStar (θHat τ)) (-Γ.toEuclideanLin z)
        (Ici 0) 0 :=
      (hasDerivWithinAt_paramError θStar hdθ0).congr_deriv (by rw [fxtUpdateLaw_def, map_smul])
    have hdw := ((rowProj (Δ (x 0))).hasFDerivAt.comp_hasDerivWithinAt 0 hd1).congr_deriv
      (map_neg _ _)
    refine (hasDerivWithinAt_subspaceEnergy_neg_proj hΓ (rowSpace (Δ (x 0)))
      (rowProj_mem _ _) (by rw [hR_top]; trivial) hdw).congr_deriv ?_
    have hv0 : v 0 = !₂[4] := by simp [v, M, hp0]
    have hr4 : (4 : ℝ) ^ (2 / (4 : ℝ)) = 2 := by
      rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp only [z, Function.comp_apply]; rw [hproj_id, hp0, hv0, hnorm4, hr4]
    simp [M, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  refine ⟨by rw [hlmin]; norm_num, by rw [hV0]; norm_num, by rw [hp0]; simp [M, hnorm4],
    hdθ0, hdV0, ?_⟩
  dsimp only [α₂Paper]; rw [robustAlpha1_def, hkV, hV0]
  have h2_52 : (2 : ℝ) ^ (2 + 2 / (4 : ℝ)) = 4 * √2 := by
    rw [show (2 + 2 / (4 : ℝ)) = 2 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, ← Real.sqrt_eq_rpow]
  have h2_32 : (2 : ℝ) ^ (2 - 2 / (4 : ℝ)) = 2 * √2 := by
    rw [show (2 - 2 / (4 : ℝ)) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h4_54 : (4 : ℝ) ^ (1 + 1 / (4 : ℝ)) = 4 * √2 := by
    rw [show (4 : ℝ) ^ (1 + 1 / (4 : ℝ)) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 + 1 / (4 : ℝ)) by norm_num,
      ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) * (1 + 1 / (4 : ℝ)) = 2 + 2 / (4 : ℝ) by norm_num, h2_52]
  have h4_34 : (4 : ℝ) ^ (1 - 1 / (4 : ℝ)) = 2 * √2 := by
    rw [show (4 : ℝ) ^ (1 - 1 / (4 : ℝ)) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 - 1 / (4 : ℝ)) by norm_num,
      ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) * (1 - 1 / (4 : ℝ)) = 2 - 2 / (4 : ℝ) by norm_num, h2_32]
  rw [show -(2 / (4 : ℝ)) = -(1 / 2) by norm_num, Real.rpow_neg zero_le_two,
    show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    show (2 : ℝ) ^ (2 + (1 / 2 : ℝ)) = 4 * √2 by
      simpa [show (2 / (4 : ℝ)) = 1 / 2 by norm_num] using h2_52,
    show (2 : ℝ) ^ (2 - (1 / 2 : ℝ)) = 2 * √2 by
      simpa [show (2 / (4 : ℝ)) = 1 / 2 by norm_num] using h2_32,
    h4_54, h4_34]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsimp : -((√2)⁻¹ * 1 * (4 * √2)) * (4 * √2) - √2 * 10 * (2 * √2) * (2 * √2) = -96 * √2 := by
    have hcancel : (√2)⁻¹ * 1 * (4 * √2) = 4 := by field_simp [hs2_ne]
    rw [hcancel]
    calc -4 * (4 * √2) - √2 * 10 * (2 * √2) * (2 * √2)
        = -16 * √2 - 40 * (√2 * √2) * √2 := by ring
      _ = -96 * √2 := by rw [hsq2]; ring
  rw [hsimp]
  have hlt : (112 : ℝ) < 96 * √2 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
  linarith

/-- **Counterexample to using $\lambda_{\max}(\Gamma)$ simultaneously in $\alpha_1, \alpha_2,
\alpha_3$**: on $p = q = 2$, $M = \Delta = I_2$, $\Gamma = \mathrm{diag}(1, 1000)$, $\delta = 0$,
$\Upsilon = 1/10$, $a = b = 1$, $\mu = 4$, and exact $C^1$ trajectory starting at
$\hat{\theta}(0) = (-1000, 0)$, all standing hypotheses hold with $\Upsilon < Y_{\mathrm{paper}}$,
yet at the $\lambda_{\max}$-based settling time $T_{\mathrm{paper}}$ we still have
$V(T_{\mathrm{paper}}) > 1$. -/
theorem robust_fxt_lambdaMax_settling_counterexample :
    ∃ (Γ : Matrix (Fin 2) (Fin 2) ℝ) (hΓ : Γ.PosDef)
      (Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ → Euc 2)
      (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v δ : ℝ → Euc 2)
      (θStar : Euc 2) (θHat : ℝ → Euc 2),
      IsPerturbedRegression Δ x M v δ θStar θHat (1 / 10) ∧
      (∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0))) ∧
      (∀ t ≥ 0, 1 ≤ minNonzeroSingularValue (M t) ∧ maxSingularValue (M t) ≤ 1) ∧
      2 * ((1 / 10 : ℝ) / 1) ^ 2 ≤ lambdaMin hΓ.isHermitian ∧
      ContinuousOn θHat (Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ 1 1 4 (M t) (v t)) (Ici t) t) ∧
      (let kVp := 1 * √(2 * lambdaMax hΓ.isHermitian)
       let α₁p := (2 : ℝ) ^ (-(2 / (4 : ℝ))) * 1 * kVp ^ (2 + 2 / (4 : ℝ))
       let α₂p := (2 : ℝ) ^ (2 / (4 : ℝ)) * 1 * kVp ^ (2 - 2 / (4 : ℝ))
       let α₃p := robustAlpha3 1 1 4 (1 / 10) kVp
       let Yp := 2 * kVp ^ 2 * √(1 * 1) /
         (1 * kVp ^ (1 + 2 / (4 : ℝ)) + (2 : ℝ) ^ (2 / (4 : ℝ)) * 1 * kVp ^ (1 - 2 / (4 : ℝ)))
       let Tp := 4 / (α₁p * robustFxtsK1 α₁p α₂p α₃p) *
         (Real.pi / 2 - Real.arctan (robustFxtsK2 α₁p α₂p α₃p))
       (1 / 10 : ℝ) < Yp ∧ 0 < Tp ∧
         1 < subspaceEnergy hΓ (rowSpace (Δ (x 0)))
           (rowProj (Δ (x 0)) (paramError θStar (θHat Tp)))) := by
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1000]
  have hΓ : Γ.PosDef := (Matrix.posDef_diagonal_iff).mpr fun i ↦ by fin_cases i <;> norm_num
  let Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let x : ℝ → Euc 2 := fun _ ↦ 0; let δ : ℝ → Euc 2 := fun _ ↦ 0
  let θStar : Euc 2 := 0; let e0 : Euc 2 := !₂[1, 0]
  let ψ : ℝ → ℝ := tanSqSol (1 * 1 * 1 ^ 2 * √1) (1 * 1 * 1 ^ 2 / √1) 1000
  let θHat : ℝ → Euc 2 := fun t ↦ 0 - ψ t • e0
  let v : ℝ → Euc 2 := fun t ↦ (M t).toEuclideanLin (paramError θStar (θHat t))
  have hc1_eq : (1 : ℝ) * 1 * 1 ^ 2 * √1 = 1 := by simp
  have hc2_eq : (1 : ℝ) * 1 * 1 ^ 2 / √1 = 1 := by simp
  obtain ⟨_, hψ_nn, hψ_le, hψ_cont, _⟩ :=
    tanSqSol_props (c₁ := 1 * 1 * 1 ^ 2 * √1) (c₂ := 1 * 1 * 1 ^ 2 / √1) (ψ₀ := 1000)
      (by rw [hc1_eq]; exact zero_lt_one) (by rw [hc2_eq]; exact zero_lt_one) (by norm_num)
  have hl_bounds := le_lambdaMin_and_lambdaMax_le hΓ.isHermitian (c := 1) (C := 1000)
    (fun u ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Γ, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)])
    (fun u ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Γ, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)])
  have hlmax : lambdaMax hΓ.isHermitian = 1000 := by
    refine le_antisymm hl_bounds.2 ?_
    have hq := inner_le_lambdaMax_mul_norm_sq hΓ.isHermitian (!₂[0, 1] : Euc 2)
    have hn : ‖(!₂[0, 1] : Euc 2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
    have hi : inner ℝ (!₂[0, 1] : Euc 2) (Γ.toEuclideanLin (!₂[0, 1])) = 1000 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Γ, dotProduct, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rwa [hi, hn, one_pow, mul_one] at hq
  have hsing1 : 1 ≤ minNonzeroSingularValue (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      maxSingularValue (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
    set A := (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    have hA_id : A = LinearMap.id := by ext u i; simp [A]
    refine ⟨?_, ?_⟩
    · rw [minNonzeroSingularValue_def,
        ite_eq_right (one_ne_zero : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0)]
      have hr2 : Module.finrank ℝ (LinearMap.range A) = 2 := by rw [hA_id, LinearMap.range_id]; simp
      rw [hr2, ← A.norm_apply_rightSingularBasis ⟨1, by simp⟩]
      exact (show ‖A (A.rightSingularBasis ⟨1, by simp⟩)‖ = 1 by
        rw [show A (A.rightSingularBasis ⟨1, by simp⟩) = A.rightSingularBasis ⟨1, by simp⟩ by
          rw [hA_id]; rfl]; exact A.rightSingularBasis.norm_eq_one _).ge
    · rw [maxSingularValue_def]
      refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun u ↦ ?_) 0
      rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u = u from by
        rw [← show A = (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin from rfl, hA_id]; rfl, one_mul]
  have hunit10 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
  have hp_all : ∀ t, paramError θStar (θHat t) = ψ t • e0 := fun t ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [paramError_def, θStar, θHat, e0]
  have hΓ_smul : ∀ r : ℝ, Γ.toEuclideanLin (r • e0) = r • e0 := fun r ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [Γ, e0, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hv_eq : ∀ t, v t = (1 * ψ t) • e0 := fun t ↦ by simp [v, M, hp_all t]
  have hass : IsPerturbedRegression Δ x M v δ θStar θHat (1 / 10) := by
    refine ⟨fun t _ ↦ by simp [v, δ], ⟨by norm_num, fun _ _ ↦ by simp [δ]⟩, ⟨fun _ ↦ ⟨?_, ?_⟩,
      fun _ _ ↦ rfl⟩⟩
    · refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1000, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_closedBall_zero_iff, hv_eq t, one_mul, norm_smul, hunit10, mul_one,
        Real.norm_of_nonneg (hψ_nn t)]
      exact hψ_le t ht
    · exact Metric.isBounded_iff_subset_closedBall 0 |>.mpr
        ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖, fun _ ⟨_, _, h⟩ ↦ by simp [← h, M]⟩
  have hθ_deriv : ∀ t ≥ 0, HasDerivWithinAt θHat (fxtUpdateLaw Γ 1 1 4 (M t) (v t)) (Ici t) t :=
    fun t ht ↦ hasDerivWithinAt_fxtUpdateLaw_tanSqSol zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) ht hunit10 (hv_eq t) (by simp [M])
      (by simpa only [one_smul] using hΓ_smul 1)
  have hR_top : rowSpace (Δ (x 0)) = ⊤ := by
    have hnull1 : nullSpace (1 : Matrix (Fin 2) (Fin 2) ℝ) = ⊥ :=
      Submodule.eq_bot_iff _ |>.mpr fun u hu ↦ by simpa using mem_nullSpace_iff.mp hu
    change (nullSpace 1)ᗮ = ⊤; rw [hnull1, Submodule.bot_orthogonal_eq_top]
  have hproj_id : ∀ u : Euc 2, rowProj (Δ (x 0)) u = u := fun u ↦
    Submodule.starProjection_eq_self_iff.mpr (by rw [hR_top]; trivial)
  have hV_gt1_of_lt : ∀ τ : ℝ, 0 < τ → τ < 1 / 10 →
      1 < subspaceEnergy hΓ (rowSpace (Δ (x 0)))
        (rowProj (Δ (x 0)) (paramError θStar (θHat τ))) := fun τ hτ_pos hτ_lt ↦ by
    rw [hproj_id, hp_all τ, subspaceEnergy_eq_of_toEuclideanLin hΓ _ (by rw [hR_top]; trivial)
      (by rw [hR_top]; trivial) (hΓ_smul (ψ τ)), inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hunit10, one_pow, mul_one]
    suffices hψ_gt2 : 2 < ψ τ by nlinarith
    dsimp only [ψ, tanSqSol]
    rw [hc1_eq, hc2_eq, div_self one_ne_zero, mul_one, Real.sqrt_one, one_mul, one_mul]
    have h5pi12 : 5 * Real.pi / 12 < Real.arctan √1000 := by
      have htan_512 : Real.tan (Real.pi / 4 + Real.pi / 6) < √1000 := by
        rw [Real.tan_eq_sin_div_cos, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six,
          Real.sin_pi_div_four, Real.sin_pi_div_six]
        have hs2 : 1 < √(2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt zero_le_two]; norm_num)
        have hs3 : (3 / 2 : ℝ) < √(3 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
        have hcos_gt : 1 / 8 < √2 / 2 * (√3 / 2) - √2 / 2 * (1 / 2) := by nlinarith
        have hdiv_le : Real.sin (Real.pi / 4 + Real.pi / 6) /
            (√2 / 2 * (√3 / 2) - √2 / 2 * (1 / 2)) ≤ 8 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.sin_le_one (Real.pi / 4 + Real.pi / 6)]
        exact hdiv_le.trans_lt (lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt (by norm_num)]; norm_num))
      rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring]
      by_contra hge; push Not at hge
      have hmono := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.arctan_nonneg.mpr (Real.sqrt_nonneg 1000), Real.pi_div_two_pos],
          Real.arctan_lt_pi_div_two _⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hge
      rw [Real.tan_arctan] at hmono; linarith
    have harg_gt : Real.pi / 3 < Real.arctan √1000 - 1 / 2 * τ := by linarith [Real.pi_gt_three]
    rw [max_eq_left (by linarith [Real.pi_pos])]
    have htan_gt : √3 < Real.tan (Real.arctan √1000 - 1 / 2 * τ) := by
      rw [← Real.tan_pi_div_three]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos],
          by linarith [Real.arctan_lt_pi_div_two (√(1000 : ℝ)), hτ_pos]⟩ harg_gt
    calc (2 : ℝ) < (√3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ < (Real.tan (Real.arctan √1000 - 1 / 2 * τ)) ^ 2 :=
          pow_lt_pow_left₀ htan_gt (Real.sqrt_nonneg _) two_ne_zero
  refine ⟨Γ, hΓ, Δ, x, M, v, δ, θStar, θHat, hass, fun _ _ ↦ rfl, fun _ _ ↦ hsing1,
    by linarith [hl_bounds.1], continuousOn_const.sub (hψ_cont.smul continuousOn_const),
    hθ_deriv, ?_⟩
  intro kVp α₁p α₂p α₃p Yp Tp
  have hkVp : kVp = √2000 := by dsimp only [kVp]; rw [hlmax, one_mul]; norm_num
  have hkVp_pos : 0 < kVp := by rw [hkVp]; positivity
  have hkVp_sq : kVp ^ 2 = 2000 := by rw [hkVp, Real.sq_sqrt (by norm_num)]
  have hkVp_12 : kVp ^ (1 - 2 / (4 : ℝ)) < 7 := by
    rw [show (1 - 2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hkVp]
    have h49 : √(2000 : ℝ) < 49 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      (by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; linarith)
  have hkVp_32 : kVp ^ (1 + 2 / (4 : ℝ)) < 343 := by
    rw [show kVp ^ (1 + 2 / (4 : ℝ)) = (kVp ^ (1 - 2 / (4 : ℝ))) ^ 3 by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hkVp_pos.le]; congr 1; norm_num]
    exact (pow_lt_pow_left₀ hkVp_12 (by positivity) (by decide)).trans_eq (by norm_num)
  have hs2_lt2 : (2 : ℝ) ^ (2 / (4 : ℝ)) < 2 := by
    rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_two (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hden_lt : 1 * kVp ^ (1 + 2 / (4 : ℝ)) +
      (2 : ℝ) ^ (2 / (4 : ℝ)) * 1 * kVp ^ (1 - 2 / (4 : ℝ)) < 400 := by
    nlinarith [Real.rpow_nonneg hkVp_pos.le (1 - 2 / (4 : ℝ)),
      Real.rpow_nonneg zero_le_two (2 / (4 : ℝ))]
  have hYp : (1 / 10 : ℝ) < Yp := by
    dsimp only [Yp]
    rw [hkVp_sq, show √((1 : ℝ) * 1) = 1 by norm_num, mul_one, lt_div_iff₀ (by positivity)]
    linarith
  have hα_prod : α₁p * α₂p = 4000000 := by
    dsimp only [α₁p, α₂p]
    have h2 : (2 : ℝ) ^ (-(2 / (4 : ℝ))) * (2 : ℝ) ^ (2 / (4 : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    have hk4 : kVp ^ (2 + 2 / (4 : ℝ)) * kVp ^ (2 - 2 / (4 : ℝ)) = 4000000 := by
      rw [← Real.rpow_add hkVp_pos, show (2 + 2 / (4 : ℝ)) + (2 - 2 / 4) = ((4 : ℕ) : ℝ) by
        norm_num, Real.rpow_natCast, show kVp ^ 4 = (kVp ^ 2) ^ 2 by ring, hkVp_sq]; norm_num
    linear_combination (kVp ^ (2 + 2 / (4 : ℝ)) * kVp ^ (2 - 2 / (4 : ℝ))) * h2 + hk4
  have hα₃p_lt : α₃p < 40 := by dsimp only [α₃p]; rw [robustAlpha3_def]; linarith
  have hα₃p_pos : 0 < α₃p := robustAlpha3_pos zero_lt_one zero_lt_one (by norm_num) hkVp_pos
  have hdisc_gt : (1000 : ℝ) ^ 2 < 4 * α₁p * α₂p - α₃p ^ 2 := by rw [mul_assoc, hα_prod]; nlinarith
  have hα₁k₁_gt : 500 < α₁p * robustFxtsK1 α₁p α₂p α₃p := by
    have hα₁_pos : 0 < α₁p := by dsimp only [α₁p]; positivity
    have hsq_eq : (α₁p * robustFxtsK1 α₁p α₂p α₃p) ^ 2 = (4 * α₁p * α₂p - α₃p ^ 2) / 4 := by
      rw [robustFxtsK1_def, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
      field_simp [hα₁_pos.ne']
    exact lt_of_pow_lt_pow_left₀ 2 (by rw [robustFxtsK1_def]; positivity) (by linarith)
  have h2α₁_ge : α₃p ≤ 2 * α₁p := by
    have h2inv : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(2 / (4 : ℝ))) := by
      rw [show -(2 / (4 : ℝ)) = -(1 / 2) by norm_num, Real.rpow_neg zero_le_two,
        ← Real.sqrt_eq_rpow, one_div, inv_lt_inv₀ zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)]
      simpa only [← Real.sqrt_eq_rpow, show (2 / (4 : ℝ)) = 1 / 2 by norm_num] using hs2_lt2
    have hk52 : 2000 < kVp ^ (2 + 2 / (4 : ℝ)) := by
      rw [show (2 + 2 / (4 : ℝ)) = 2 + 1 / 2 by norm_num, Real.rpow_add hkVp_pos,
        show kVp ^ (2 : ℝ) = kVp ^ (2 : ℕ) by norm_num, pow_two, ← sq, hkVp_sq,
        ← Real.sqrt_eq_rpow]
      have hk1 : 1 < kVp := lt_of_pow_lt_pow_left₀ 2 hkVp_pos.le (by linarith)
      have hgt1 : 1 < Real.sqrt kVp := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt hkVp_pos.le]; linarith)
      nlinarith
    exact hα₃p_lt.le.trans (by dsimp only [α₁p]; nlinarith)
  have hTp_pos : 0 < Tp := mul_pos (div_pos (by norm_num) (by linarith))
    (sub_pos.mpr (Real.arctan_lt_pi_div_two _))
  have hTp_lt : Tp < 1 / 10 := by
    dsimp only [Tp]
    have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by norm_num) hα₁k₁_gt
    have hk2_nn : 0 ≤ Real.arctan (robustFxtsK2 α₁p α₂p α₃p) := Real.arctan_nonneg.mpr
      (by rw [robustFxtsK2_def]; exact div_nonneg (sub_nonneg.mpr h2α₁_ge) (Real.sqrt_nonneg _))
    have hsub_pos := sub_pos.mpr (Real.arctan_lt_pi_div_two (robustFxtsK2 α₁p α₂p α₃p))
    nlinarith [Real.pi_lt_four]
  exact ⟨hYp, hTp_pos, hV_gt1_of_lt Tp hTp_pos hTp_lt⟩

end RobustFixedTimeAdaptation

end Papers.arxiv_2204_10453

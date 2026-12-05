module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v1),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2204_07329.Defs
public import Papers.arxiv_2204_07329.Lyapunov
public import Papers.arxiv_2204_07329.Preliminaries

/-!
# Counterexample to Literal Relative Trigger in Corollary 5.4 (`cor:et4`)

In `Corollary 5.4` (`root2.tex:767-777`), the paper prints the relative triggering condition
`\phi(x_t, \hat{x}_t) = \|K(\hat{x}_t - x_t)\| > \sigma_4 \|x_t\|` (`eq. (33)`) alongside the
static threshold bound `\sigma_4 \leq \|B\|^{-1} ((1 - \|A + B K\|) r - \sqrt{\varepsilon^{-1}
\mathrm{Tr}(\Sigma_w E^\top E)})` (`eq. (34)`). Because `Theorem 4.6` requires a uniform bound
`\|d_t\| \leq d` on the additive perturbation `d_t = B K e_t`, the intended trigger in
`Corollary 5.4` is the static threshold `\|K(\hat{x}_t - x_t)\| > \sigma_4` (formalized in
`cor_et4`).

This module constructs an explicit one-dimensional system satisfying every hypothesis of
`Corollary 5.4` (`\Sigma_w \succ 0`, `\|A + B K\| < 1`, `(A + B K, E)` reachable, `eq. (32)`,
`eq. (34)`, and `\|x_0\|^2 - r^2 \leq 0`) for which the literal relative trigger
`\|K(\hat{x}_t - x_t)\| > \sigma_4 \|x_t\|` fails to trigger at `t = 1` and violates
worst-case CVaR positive invariance at `k = 2`.

## Main declarations

- `Papers.arxiv_2204_07329.ceA`, `ceB`, `ceK`, `ceE`, `ceSigmaw`, `ceEps`, `ceR`, `ceSigma4`,
  `ceX0`: Scalar (`n_x = n_u = n_w = 1`) system and controller parameters.
- `Papers.arxiv_2204_07329.cor_et4_relative_trigger_counterexample`: Proof that all hypotheses
  of `Corollary 5.4` hold while the literal relative trigger yields positive worst-case CVaR
  at horizon `k = 2`.

## Source correspondence

- Corollary 5.4 (`cor:et4`, `root2.tex:767-777`), equations `(32)–(34)`.

## Formalization Notes

Documents the erratum in `Corollary 5.4` (`root2.tex:771`); see `README.md#formalization-notes`.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2204_07329

public section

/-! ### 1. Scalar Counterexample Parameters -/

/-- Open-loop scalar plant `A = [5]`. -/
def ceA : Matrix (Fin 1) (Fin 1) ℝ := !![(5 : ℝ)]

/-- Control input gain `B = [10]`. -/
def ceB : Matrix (Fin 1) (Fin 1) ℝ := !![(10 : ℝ)]

/-- State-feedback gain `K = [-1/2]`, yielding `A + B K = 0`. -/
noncomputable def ceK : Matrix (Fin 1) (Fin 1) ℝ := !![(-(1 / 2 : ℝ))]

/-- Disturbance gain `E = [10]`. -/
def ceE : Matrix (Fin 1) (Fin 1) ℝ := !![(10 : ℝ)]

/-- Unit disturbance variance `\Sigma_w = [1]`. -/
def ceSigmaw : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Tail risk level `\varepsilon = 1/50`. -/
noncomputable def ceEps : ℝ := 1 / 50

/-- Invariant ball radius `r = 100`. -/
def ceR : ℝ := 100

/-- Trigger threshold `\sigma_4 = 1`. -/
def ceSigma4 : ℝ := 1

/-- Zero initial state `x_0 = 0`. -/
noncomputable def ceX0 : EuclideanSpace ℝ (Fin 1) := 0

end

section CounterexampleProof

private noncomputable def ceAtomPos : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ)]

private noncomputable def ceAtomNeg : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(-2 : ℝ)]

private noncomputable def ceSeqPP : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![ceAtomPos, ceAtomPos]
private noncomputable def ceSeqPN : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![ceAtomPos, ceAtomNeg]
private noncomputable def ceSeqNP : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![ceAtomNeg, ceAtomPos]
private noncomputable def ceSeqNN : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![ceAtomNeg, ceAtomNeg]

private noncomputable def ceMeasure : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
  (16 / 25 : ℝ≥0∞) • Measure.dirac ceSeqPP +
  (4 / 25 : ℝ≥0∞) • Measure.dirac ceSeqPN +
  (4 / 25 : ℝ≥0∞) • Measure.dirac ceSeqNP +
  (1 / 25 : ℝ≥0∞) • Measure.dirac ceSeqNN

private theorem integrable_ceMeasure_atom {E : Type*} [NormedAddCommGroup E]
    (f : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → E)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (s : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    Integrable f (c • Measure.dirac s) :=
  (integrable_dirac eNorm_lt_top).smul_measure hc

private theorem integrable_ceMeasure_of_normed {E : Type*} [NormedAddCommGroup E]
    (f : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → E) :
    Integrable f ceMeasure :=
  (((integrable_ceMeasure_atom f _
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) ceSeqPP).add_measure
    (integrable_ceMeasure_atom f _
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) ceSeqPN)).add_measure
    (integrable_ceMeasure_atom f _
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) ceSeqNP)).add_measure
    (integrable_ceMeasure_atom f _
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) ceSeqNN)

private theorem integral_ceMeasure_real
    (f : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ) :
    (∫ w, f w ∂ceMeasure) =
      (16 / 25 : ℝ) * f ceSeqPP + (4 / 25 : ℝ) * f ceSeqPN +
      (4 / 25 : ℝ) * f ceSeqNP + (1 / 25 : ℝ) * f ceSeqNN := by
  have hc : ∀ q : ℝ≥0∞, q = 16 / 25 ∨ q = 4 / 25 ∨ q = 1 / 25 → q ≠ ⊤ := by
    rintro q (rfl | rfl | rfl) <;> exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  unfold ceMeasure
  rw [integral_add_measure
      (((integrable_ceMeasure_atom f _ (hc _ (Or.inl rfl)) ceSeqPP).add_measure
        (integrable_ceMeasure_atom f _ (hc _ (Or.inr (Or.inl rfl))) ceSeqPN)).add_measure
        (integrable_ceMeasure_atom f _ (hc _ (Or.inr (Or.inl rfl))) ceSeqNP))
      (integrable_ceMeasure_atom f _ (hc _ (Or.inr (Or.inr rfl))) ceSeqNN),
    integral_add_measure
      ((integrable_ceMeasure_atom f _ (hc _ (Or.inl rfl)) ceSeqPP).add_measure
        (integrable_ceMeasure_atom f _ (hc _ (Or.inr (Or.inl rfl))) ceSeqPN))
      (integrable_ceMeasure_atom f _ (hc _ (Or.inr (Or.inl rfl))) ceSeqNP),
    integral_add_measure
      (integrable_ceMeasure_atom f _ (hc _ (Or.inl rfl)) ceSeqPP)
      (integrable_ceMeasure_atom f _ (hc _ (Or.inr (Or.inl rfl))) ceSeqPN),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]

private theorem ceMeasure_mem_iidAmbiguitySet :
    ceMeasure ∈ IidAmbiguitySet 2 ceSigmaw := by
  rw [mem_iidAmbiguitySet_iff]
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · have h1 : ENNReal.ofReal ((16 : ℝ) / 25 + 4 / 25 + 4 / 25 + 1 / 25) = 1 := by
      rw [show ((16 : ℝ) / 25 + 4 / 25 + 4 / 25 + 1 / 25) = 1 by norm_num, ENNReal.ofReal_one]
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by norm_num)] at h1
    simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 25)] at h1
    norm_num at h1
    simpa [ceMeasure, Measure.dirac_apply' _ MeasurableSet.univ] using h1
  · intro s
    exact integrable_ceMeasure_of_normed (fun w ↦ ‖w s‖ ^ 2)
  · intro s i
    rw [integral_ceMeasure_real]
    fin_cases i; fin_cases s <;>
      simp [ceSeqPP, ceSeqPN, ceSeqNP, ceSeqNN, ceAtomPos, ceAtomNeg] <;>
      norm_num
  · intro s t i j
    rw [integral_ceMeasure_real]
    fin_cases i; fin_cases j
    fin_cases s <;> fin_cases t <;>
      simp [ceSeqPP, ceSeqPN, ceSeqNP, ceSeqNN, ceAtomPos, ceAtomNeg, ceSigmaw] <;>
      norm_num

private theorem ce_state_two (w : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (eventTriggeredState ceA ceB ceE ceK
      (fun x xhat ↦ ceSigma4 * ‖x‖ < ‖ceK.toEuclideanLin (xhat - x)‖)
      ceX0 (extendFin w) 2).ofLp 0 =
      50 * (w 0).ofLp 0 + 10 * (w 1).ofLp 0 := by
  let trig : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop :=
    fun x xhat ↦ ceSigma4 * ‖x‖ < ‖ceK.toEuclideanLin (xhat - x)‖
  have hx0 : eventTriggeredState ceA ceB ceE ceK trig ceX0 (extendFin w) 0 = 0 := by
    rw [eventTriggeredState_zero]; rfl
  have hhat0 : eventTriggeredHeld ceA ceB ceE ceK trig ceX0 (extendFin w) 0 = 0 := by
    rw [eventTriggeredHeld_zero]; rfl
  have hx1 : eventTriggeredState ceA ceB ceE ceK trig ceX0 (extendFin w) 1 =
      ceE.toEuclideanLin (w 0) := by
    rw [eventTriggeredState_succ, hx0, hhat0]
    simp
  have hnot1 : ¬ trig (eventTriggeredState ceA ceB ceE ceK trig ceX0 (extendFin w) 1)
      (eventTriggeredHeld ceA ceB ceE ceK trig ceX0 (extendFin w) 0) := by
    rw [hx1, hhat0]
    simp only [trig, ceSigma4, ceK, ceE, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_fin_one,
      WithLp.ofLp_zero, WithLp.ofLp_sub, Pi.neg_apply, zero_sub, one_mul, not_lt, abs_abs]
    have habs : |-(1 / 2 : ℝ) * -(10 * (w 0).ofLp 0)| = 5 * |(w 0).ofLp 0| := by
      have heq : -(1 / 2 : ℝ) * -(10 * (w 0).ofLp 0) = 5 * (w 0).ofLp 0 := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have habs10 : |10 * (w 0).ofLp 0| = 10 * |(w 0).ofLp 0| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    rw [habs, habs10]
    nlinarith [abs_nonneg ((w 0).ofLp 0)]
  have hhat1 : eventTriggeredHeld ceA ceB ceE ceK trig ceX0 (extendFin w) 1 = 0 := by
    rw [eventTriggeredHeld_succ, ite_eq_right, hhat0]
    intro h; exact absurd h hnot1
  rw [eventTriggeredState_succ, hx1, hhat1]
  simp [ceA, ceB, ceK, ceE, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  ring

end CounterexampleProof

public section

/-- **Counterexample to the literal relative trigger in `Corollary 5.4` (`cor:et4`)**:
All standing hypotheses of `Corollary 5.4` hold (`\Sigma_w \succ 0`, `\|A + B K\| < 1`,
`(A + B K, E)` reachable, `eq. (32)`, `eq. (34)`, and `\|x_0\|^2 - r^2 \leq 0`), yet the
relative trigger `\|K(\hat{x}_t - x_t)\| > \sigma_4 \|x_t\|` printed in `eq. (33)` fails to
preserve worst-case CVaR non-positivity at horizon `k = 2`. -/
theorem cor_et4_relative_trigger_counterexample :
    ceSigmaw.PosDef ∧
    Matrix.spectralNorm (ceA + ceB * ceK) < 1 ∧
    IsReachable (ceA + ceB * ceK) ceE ∧
    ceEps ∈ Set.Ioo (0 : ℝ) 1 ∧
    0 < ceR ∧
    0 ≤ ceSigma4 ∧
    (1 - Matrix.spectralNorm (ceA + ceB * ceK))⁻¹ ^ 2 *
      (ceEps⁻¹ * (ceSigmaw * ceEᵀ * ceE).trace) < ceR ^ 2 ∧
    ceSigma4 ≤ (Matrix.spectralNorm ceB)⁻¹ *
      ((1 - Matrix.spectralNorm (ceA + ceB * ceK)) * ceR -
        Real.sqrt (ceEps⁻¹ * (ceSigmaw * ceEᵀ * ceE).trace)) ∧
    ‖ceX0‖ ^ 2 - ceR ^ 2 ≤ 0 ∧
    let relativeTrigger : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop :=
      fun x xhat ↦ ceSigma4 * ‖x‖ < ‖ceK.toEuclideanLin (xhat - x)‖
    0 < worstCaseCVaR (IidAmbiguitySet 2 ceSigmaw) ceEps
      (fun w ↦ ‖eventTriggeredState ceA ceB ceE ceK relativeTrigger ceX0 (extendFin w) 2‖ ^ 2 -
        ceR ^ 2) := by
  have hcl : ceA + ceB * ceK = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [ceA, ceB, ceK]; norm_num
  have hcl_norm : Matrix.spectralNorm (ceA + ceB * ceK) = 0 := by
    rw [hcl, Matrix.spectralNorm_zero]
  have htrace : (ceSigmaw * ceEᵀ * ceE).trace = 100 := by
    simp only [Matrix.trace, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ceSigmaw, ceE, Matrix.of_apply, Matrix.cons_val_fin_one]
    norm_num
  have hSigma : ceSigmaw.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, ceSigmaw,
      Matrix.of_apply, Matrix.cons_val_fin_one, one_mul]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    exact mul_self_pos.mpr hx0
  have hreach : IsReachable (ceA + ceB * ceK) ceE := by
    rw [IsReachable_def]
    intro y
    refine ⟨WithLp.toLp 2 fun _ : Fin 1 × Fin 1 ↦ y.ofLp 0 / 10, ?_⟩
    ext i; fin_cases i
    simp [hcl, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      blockControllabilityMatrix_apply, ceE]
    ring
  have hB_norm : Matrix.spectralNorm ceB ≤ 10 := by
    rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    simp [ceB, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, dotProduct, Real.sqrt_sq_eq_abs]
  have hB_pos : 0 < Matrix.spectralNorm ceB := by
    by_contra hle
    push Not at hle
    have hB0 : ceB = 0 :=
      (Matrix.spectralNorm_eq_zero_iff ceB).mp (le_antisymm hle (Matrix.spectralNorm_nonneg ceB))
    have h00 : ceB 0 0 = 0 := by rw [hB0]; rfl
    simp [ceB] at h00
  have hsqrt_lt : Real.sqrt (ceEps⁻¹ * (ceSigmaw * ceEᵀ * ceE).trace) < 71 := by
    rw [htrace, ceEps]
    refine Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsig4 : ceSigma4 ≤ (Matrix.spectralNorm ceB)⁻¹ *
      ((1 - Matrix.spectralNorm (ceA + ceB * ceK)) * ceR -
        Real.sqrt (ceEps⁻¹ * (ceSigmaw * ceEᵀ * ceE).trace)) := by
    rw [hcl_norm, sub_zero, one_mul]
    have hinv : (1 / 10 : ℝ) ≤ (Matrix.spectralNorm ceB)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hB_pos hB_norm
    have hdiff : (29 : ℝ) ≤ ceR - Real.sqrt (ceEps⁻¹ * (ceSigmaw * ceEᵀ * ceE).trace) := by
      dsimp [ceR]; linarith
    dsimp [ceSigma4]
    nlinarith
  refine ⟨hSigma, ?_, hreach, ?_, ?_, ?_, ?_, hsig4, ?_, ?_⟩
  · rw [hcl_norm]; norm_num
  · exact ⟨by norm_num [ceEps], by norm_num [ceEps]⟩
  · norm_num [ceR]
  · norm_num [ceSigma4]
  · rw [hcl_norm, htrace]; norm_num [ceEps, ceR]
  · simp [ceX0, ceR]
  · dsimp only
    let L : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun w ↦ ‖eventTriggeredState ceA ceB ceE ceK
        (fun x xhat ↦ ceSigma4 * ‖x‖ < ‖ceK.toEuclideanLin (xhat - x)‖)
        ceX0 (extendFin w) 2‖ ^ 2 - ceR ^ 2
    have hL_eq : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 1),
        L w = (50 * (w 0).ofLp 0 + 10 * (w 1).ofLp 0) ^ 2 - 10000 := by
      intro w
      dsimp [L]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, ce_state_two]
      norm_num [ceR]
    have hcvar_ge : (88 : ℝ) ≤ cvar ceMeasure ceEps L := by
      apply le_cvar_of_forall_le
      intro β
      have hint_max := integral_ceMeasure_real (fun w ↦ max (L w - β) 0)
      have hnn_val : max (L ceSeqNN - β) 0 = max (4400 - β) 0 := by
        rw [hL_eq]
        simp [ceSeqNN, ceAtomNeg]
        norm_num
      have hge_nn : (1 / 25 : ℝ) * (4400 - β) ≤ ∫ w, max (L w - β) 0 ∂ceMeasure := by
        rw [hint_max, hnn_val]
        have h1 : (0 : ℝ) ≤ max (L ceSeqPP - β) 0 := le_max_right _ _
        have h2 : (0 : ℝ) ≤ max (L ceSeqPN - β) 0 := le_max_right _ _
        have h3 : (0 : ℝ) ≤ max (L ceSeqNP - β) 0 := le_max_right _ _
        have h4 : 4400 - β ≤ max (4400 - β) 0 := le_max_left _ _
        linarith
      have heps_inv : ceEps⁻¹ = 50 := by norm_num [ceEps]
      rw [heps_inv]
      by_cases hβ : β ≤ 4400
      · linarith
      · push Not at hβ
        have hint_nn : 0 ≤ ∫ w, max (L w - β) 0 ∂ceMeasure :=
          integral_nonneg fun _ ↦ le_max_right _ _
        linarith
    have hbdd : BddAbove
        ((fun P ↦ cvar P ceEps L) '' IidAmbiguitySet 2 ceSigmaw) := by
      refine ⟨30 * ((Matrix.spectralNorm
          (blockControllabilityMatrix (ceA + ceB * ceK) ceE 2) ^ 2) *
          (ceEps⁻¹ * (ceSigmaw.trace * 2))) + 2 * ceR ^ 2, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨hprobP, hsq, _, hcov⟩ := mem_iidAmbiguitySet_iff.mp hP
      have hint_L : Integrable L P := by
        have h0 : Integrable (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
            ((w 0).ofLp 0) ^ 2) P := by
          simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] using hsq 0
        have h1 : Integrable (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
            ((w 1).ofLp 0) ^ 2) P := by
          simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] using hsq 1
        have hdom : Integrable (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
            5000 * ((w 0).ofLp 0) ^ 2 + 200 * ((w 1).ofLp 0) ^ 2 + 10000) P :=
          ((h0.const_mul 5000).add (h1.const_mul 200)).add (integrable_const 10000)
        have hcont : Continuous (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
            (50 * (w 0).ofLp 0 + 10 * (w 1).ofLp 0) ^ 2 - 10000) := by
          fun_prop
        have hsub : Integrable (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
            (50 * (w 0).ofLp 0 + 10 * (w 1).ofLp 0) ^ 2 - 10000) P := by
          refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> nlinarith [sq_nonneg ((w 0).ofLp 0), sq_nonneg ((w 1).ofLp 0),
            sq_nonneg (50 * (w 0).ofLp 0 - 10 * (w 1).ofLp 0)]
        have heq_fn : L = fun w ↦ (50 * (w 0).ofLp 0 + 10 * (w 1).ofLp 0) ^ 2 - 10000 :=
          funext hL_eq
        rwa [heq_fn]
      have hobj := cvar_le_obj (ε := ceEps) hint_L ⟨by norm_num [ceEps], by norm_num [ceEps]⟩ 0
      have hmax : (fun w ↦ max (L w - 0) 0) ≤ᵐ[P] fun w ↦
          5000 * ((w 0).ofLp 0) ^ 2 + 200 * ((w 1).ofLp 0) ^ 2 := by
        filter_upwards with w
        rw [sub_zero, hL_eq]
        exact max_le (by nlinarith [sq_nonneg (50 * (w 0).ofLp 0 - 10 * (w 1).ofLp 0)])
          (by positivity)
      have h0 : Integrable (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
          ((w 0).ofLp 0) ^ 2) P := by
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] using hsq 0
      have h1 : Integrable (fun w : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
          ((w 1).ofLp 0) ^ 2) P := by
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] using hsq 1
      have hint_max0 : Integrable (fun w ↦ max (L w - 0) 0) P :=
        (hint_L.sub (integrable_const 0)).sup (integrable_const 0)
      have hint_le := integral_mono_ae hint_max0
        ((h0.const_mul 5000).add (h1.const_mul 200)) hmax
      dsimp only [Pi.add_apply] at hint_le
      rw [integral_add (h0.const_mul 5000) (h1.const_mul 200),
        integral_const_mul, integral_const_mul] at hint_le
      have hi0 : (∫ w, ((w 0).ofLp 0) ^ 2 ∂P) = 1 := by
        have h := hcov 0 0 0 0
        simpa [sq, ceSigmaw] using h
      have hi1 : (∫ w, ((w 1).ofLp 0) ^ 2 ∂P) = 1 := by
        have h := hcov 1 1 0 0
        simpa [sq, ceSigmaw] using h
      rw [hi0, hi1] at hint_le
      have heps_inv : ceEps⁻¹ = 50 := by norm_num [ceEps]
      have htr1 : ceSigmaw.trace = 1 := by simp [Matrix.trace, ceSigmaw]
      have hnorm_ge : 10 ≤ Matrix.spectralNorm
          (blockControllabilityMatrix (ceA + ceB * ceK) ceE 2) := by
        have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm
          (blockControllabilityMatrix (ceA + ceB * ceK) ceE 2)
          (WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦ if p.1 = 1 then (1 : ℝ) else 0)
        have hvec_norm : ‖(WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦
            if p.1 = 1 then (1 : ℝ) else 0 :
            EuclideanSpace ℝ (Fin 2 × Fin 1))‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
          simp
        have hout_norm : 10 ≤ ‖(blockControllabilityMatrix (ceA + ceB * ceK) ceE 2).toEuclideanLin
            (WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦ if p.1 = 1 then (1 : ℝ) else 0)‖ := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
          simp [hcl, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type, blockControllabilityMatrix_apply, ceE]
        rw [hvec_norm, mul_one] at h1
        linarith
      have hsq_ge : (100 : ℝ) ≤ Matrix.spectralNorm
          (blockControllabilityMatrix (ceA + ceB * ceK) ceE 2) ^ 2 := by nlinarith
      rw [heps_inv, htr1, ceR, ceEps] at *
      dsimp only at *
      norm_num at *
      have h3000 : (300000 : ℝ) ≤ 30 *
          ((blockControllabilityMatrix (ceA + ceB * ceK) ceE 2).spectralNorm ^ 2 * 100) := by
        linarith
      linarith
    have hle := le_worstCaseCVaR ceMeasure_mem_iidAmbiguitySet ceEps L hbdd
    linarith

end

end Papers.arxiv_2204_07329

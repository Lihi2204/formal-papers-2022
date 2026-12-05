module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06619.ProximalAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generalized ADMM and Fixed-Point ADMM Variant for BPR

Formalization of Section 3.4 of Chang, Yang, and Marchesini (`arXiv:2211.06619v1`):
- Penalized intensity and amplitude Gaussian metrics (`penalizedAGM`, `penalizedIPM`,
  `penalized_zero_eq`), Fourier-probe prior-penalized BPR models (`priorPenalizedBPRObj`,
  `priorPenalizedBPRERealObj`, `priorPenalizedBPRERealObj_eq_coe_of_mem`,
  `priorPenalizedBPRObj_zero_eq`), and the BPR augmented Lagrangian (`augLagBPR`,
  `admm_zero_multiplier_eq_proxPtycho`, `augLagBPR_complete_sq`).
- Closed-form ADMM Steps 1–2 (`admmStep1W`, `admmStep2U`) with exact optimality and uniqueness
  (`isMinOn_admmStep1W`, `isMinOn_admmStep2U`), Step 3 radial reduction (`pipmRadialObj`,
  `pagmRadialObj`, `hasDerivAt_pipmRadialObj`, `hasDerivAt_pagmRadialObj`,
  `admmStep3Radial_mem_complexProxSet`, `admmStep3_zero_eps_closed_form`), projected-gradient
  erratum comparison (`pipmGradProjStep`, `pipmGradProjStepPaper`, `pagmGradProjStep`,
  `pagmGradProjStepPaper`, `erratum_admm_step3_abs_zplus_counterexample`), and Step 4 dual
  ascent (`admmStep4`, `admmStep4_sub_self`, `admmStep4_eq_self_iff`).
- Fixed-point ADMM variant linear slice subspaces (`rangeW`, `rangeU`,
  `rangeW_subset_and_cone_bilinearConstraintSet`, `rangeU_subset_and_cone_bilinearConstraintSet`),
  least-squares normal-equation characterization (`fixedPointADMM_ls_normal_iff`), splitting
  equivalence (`admmVariant_constr_iff`), and the 3-frame overlapping ptychography witness
  (`witness_phebie_and_admm_wellPosed`).

## Main declarations

- `Papers.arxiv_2211_06619.penalizedAGM`, `Papers.arxiv_2211_06619.penalizedIPM`,
  `Papers.arxiv_2211_06619.penalized_zero_eq`, `Papers.arxiv_2211_06619.priorPenalizedBPRObj`,
  `Papers.arxiv_2211_06619.priorPenalizedBPRERealObj`,
  `Papers.arxiv_2211_06619.augLagBPR`,
  `Papers.arxiv_2211_06619.admm_zero_multiplier_eq_proxPtycho`,
  `Papers.arxiv_2211_06619.augLagBPR_complete_sq`.
- `Papers.arxiv_2211_06619.admmStep1W`, `Papers.arxiv_2211_06619.admmStep2U`,
  `Papers.arxiv_2211_06619.isMinOn_admmStep1W`,
  `Papers.arxiv_2211_06619.isMinOn_admmStep2U`, `Papers.arxiv_2211_06619.pipmRadialObj`,
  `Papers.arxiv_2211_06619.pagmRadialObj`, `Papers.arxiv_2211_06619.hasDerivAt_pipmRadialObj`,
  `Papers.arxiv_2211_06619.hasDerivAt_pagmRadialObj`,
  `Papers.arxiv_2211_06619.admmStep3Radial_mem_complexProxSet`,
  `Papers.arxiv_2211_06619.admmStep3_zero_eps_closed_form`,
  `Papers.arxiv_2211_06619.erratum_admm_step3_abs_zplus_counterexample`,
  `Papers.arxiv_2211_06619.admmStep4`, `Papers.arxiv_2211_06619.admmStep4_eq_self_iff`.
- `Papers.arxiv_2211_06619.rangeW`, `Papers.arxiv_2211_06619.rangeU`,
  `Papers.arxiv_2211_06619.rangeW_subset_and_cone_bilinearConstraintSet`,
  `Papers.arxiv_2211_06619.rangeU_subset_and_cone_bilinearConstraintSet`,
  `Papers.arxiv_2211_06619.fixedPointADMM_ls_normal_iff`,
  `Papers.arxiv_2211_06619.admmVariant_constr_iff`,
  `Papers.arxiv_2211_06619.witness_phebie_and_admm_wellPosed`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2211.06619v1`), Section 3.4:
- `\label{eqModel}`, `\label{eqI-1}`–`\label{eqZ-3}`,
  `\label{model: ADMM-variant}`–`\label{eq:LS}`: `penalizedAGM`, `penalizedIPM`,
  `priorPenalizedBPRObj`, `priorPenalizedBPRERealObj`, `augLagBPR`,
  `admm_zero_multiplier_eq_proxPtycho`, `isMinOn_admmStep1W`, `isMinOn_admmStep2U`,
  `admmStep3Radial_mem_complexProxSet`, `hasDerivAt_pipmRadialObj`, `hasDerivAt_pagmRadialObj`,
  `erratum_admm_step3_abs_zplus_counterexample`, `admmStep4`, `admmStep4_eq_self_iff`, `rangeW`,
  `rangeU`, `rangeW_subset_and_cone_bilinearConstraintSet`,
  `rangeU_subset_and_cone_bilinearConstraintSet`, `admmVariant_constr_iff`,
  `fixedPointADMM_ls_normal_iff`.

## Formalization Notes

- **ADMM Step 3 radial gradient projection (`\label{eqZ-4}`, lines 745 & 748)**:
  prints `-\beta z^+(t)` instead of `-\beta |z^+(t)|`. Even for real negative `z^+(t) = -1 < 0`
  (`\varepsilon = 1`, `f(t) = 1`, `\beta = 2`, `\delta = 1/4`), the literal update stalls at
  `x = 0`, strictly suboptimal compared to `z = -1`
  (`erratum_admm_step3_abs_zplus_counterexample`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix NNReal ZMod

namespace Papers.arxiv_2211_06619

/-! ### 1. Section 3.4: Generalized ADMM and Fixed-Point ADMM Variant -/

section DiagProxCompleteSq

private lemma weighted_norm_sub_sum {γ : Type*} [Fintype γ]
    (w : γ → ℝ) (x y : EuclideanSpace ℂ γ) :
    ∑ s : γ, w s * ‖x s - y s‖ ^ 2 =
      ∑ s : γ, w s * ‖x s‖ ^ 2 - 2 * ∑ s : γ, w s * (⟪y s, x s⟫_ℂ).re +
        ∑ s : γ, w s * ‖y s‖ ^ 2 := by
  simp only [norm_sub_complex_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsymm : ∀ s : γ, (⟪x s, y s⟫_ℂ).re = (⟪y s, x s⟫_ℂ).re := fun s ↦ by
    rw [← Complex.conj_re, inner_conj_symm]
  simp_rw [hsymm, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]

private lemma diag_prox_ls_complete_sq {γ ι : Type*} [Fintype γ] [Fintype ι]
    (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) {q : γ → ℝ}
    (hLnorm : ∀ x, L.adjoint (L x) = realMulVec q x)
    {βParam αParam : ℝ} {M : γ → ℝ}
    (hden : ∀ s, 0 < βParam * q s + αParam * M s)
    (zHat : EuclideanSpace ℂ ι) (xk : EuclideanSpace ℂ γ) :
    let a : γ → ℝ := fun s ↦ βParam * q s + αParam * M s
    let num := (βParam : ℂ) • L.adjoint zHat + (αParam : ℂ) • realMulVec M xk
    let xHat : EuclideanSpace ℂ γ := WithLp.toLp 2 fun s ↦ num s / (a s : ℂ)
    ∃ C_const : ℝ, ∀ x : EuclideanSpace ℂ γ,
      (βParam / 2) * ‖zHat - L x‖ ^ 2 + (αParam / 2) * ∑ s : γ, M s * ‖x s - xk s‖ ^ 2 =
        (1 / 2 : ℝ) * (∑ s : γ, a s * ‖x s - xHat s‖ ^ 2) + C_const := by
  intro a num xHat
  have ha_ne : ∀ s, (a s : ℂ) ≠ 0 := fun s ↦ Complex.ofReal_ne_zero.mpr (hden s).ne'
  refine ⟨(βParam / 2) * ‖zHat‖ ^ 2 + (αParam / 2) * (∑ s : γ, M s * ‖xk s‖ ^ 2) -
    (1 / 2 : ℝ) * (∑ s : γ, a s * ‖xHat s‖ ^ 2), fun x ↦ ?_⟩
  have hLx : ‖L x‖ ^ 2 = ∑ s : γ, q s * ‖x s‖ ^ 2 := by
    have hin : (⟪x, L.adjoint (L x)⟫_ℂ).re = ‖L x‖ ^ 2 := by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [← hin, hLnorm x, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RCLike.inner_apply', realMulVec_apply, mul_left_comm, mul_comm (starRingEnd ℂ (x s)) (x s),
      Complex.mul_conj, Complex.sq_norm, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hlin : βParam * (⟪zHat, L x⟫_ℂ).re + αParam * ∑ s : γ, M s * (⟪xk s, x s⟫_ℂ).re =
      ∑ s : γ, a s * (⟪xHat s, x s⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hnum_s : (a s : ℂ) * xHat s = (βParam : ℂ) * (L.adjoint zHat s) +
        (αParam : ℂ) * ((M s : ℂ) * xk s) := by
      simp only [xHat, num, PiLp.add_apply, PiLp.smul_apply, realMulVec_apply, smul_eq_mul]
      exact mul_div_cancel₀ _ (ha_ne s)
    have hlhs : a s * (⟪xHat s, x s⟫_ℂ).re = (⟪(a s : ℂ) * xHat s, x s⟫_ℂ).re := by
      rw [RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.re_ofReal_mul]
    rw [hlhs, hnum_s, inner_add_left, Complex.add_re]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp_rw [mul_left_comm (x s), Complex.re_ofReal_mul]
  rw [norm_sub_complex_sq zHat (L x), hLx]
  have hdiff1 := weighted_norm_sub_sum M x xk
  have hdiff2 := weighted_norm_sub_sum a x xHat
  have ha_split : ∑ s : γ, a s * ‖x s‖ ^ 2 =
      βParam * ∑ s : γ, q s * ‖x s‖ ^ 2 + αParam * ∑ s : γ, M s * ‖x s‖ ^ 2 := by
    simp only [a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdiff1, hdiff2, ha_split]; linarith

end DiagProxCompleteSq

section PenalizedMetrics
variable {ι : Type*} [Fintype ι]

/-- Penalized AGM (pAGM) objective $\mathcal M_{\mathrm{AGM}}(|z|^2 + \varepsilon \mathbf 1,
f + \varepsilon \mathbf 1)$ (`\label{eqModel}`, line 647). -/
def penalizedAGM (ε : ℝ) (f : ι → ℝ) (z : EuclideanSpace ℂ ι) : ℝ :=
  agmMetric (fun t ↦ ‖z t‖ ^ 2 + ε) (fun t ↦ f t + ε)

theorem penalizedAGM_def (ε : ℝ) (f : ι → ℝ) (z : EuclideanSpace ℂ ι) :
    penalizedAGM ε f z = agmMetric (fun t ↦ ‖z t‖ ^ 2 + ε) (fun t ↦ f t + ε) := by rfl

/-- Penalized IPM (pIPM) objective $\mathcal M_{\mathrm{IPM}}(|z|^2 + \varepsilon \mathbf 1,
f + \varepsilon \mathbf 1)$ (`\label{eqModel}`, line 647). -/
def penalizedIPM (ε : ℝ) (f : ι → ℝ) (z : EuclideanSpace ℂ ι) : ℝ :=
  ipmMetric (fun t ↦ ‖z t‖ ^ 2 + ε) (fun t ↦ f t + ε)

theorem penalizedIPM_def (ε : ℝ) (f : ι → ℝ) (z : EuclideanSpace ℂ ι) :
    penalizedIPM ε f z = ipmMetric (fun t ↦ ‖z t‖ ^ 2 + ε) (fun t ↦ f t + ε) := by rfl

/-- At `ε = 0`, `penalizedAGM` and `penalizedIPM` reduce identically to `agmObj` and `ipmObj`. -/
@[simp] theorem penalized_zero_eq (f : ι → ℝ) (z : EuclideanSpace ℂ ι) :
    penalizedAGM 0 f z = agmObj f z ∧ penalizedIPM 0 f z = ipmObj f z := by
  simp [penalizedAGM_def, penalizedIPM_def, agmObj_def, ipmObj_def]

end PenalizedMetrics

section PriorPenalizedBPR
variable {ι α β : Type*} [Fintype α]

/-- Smooth objective of the Fourier-probe prior-penalized BPR model
$\mathcal G(\mathcal A(w, u)) + \tau \widehat{\mathcal G}(\mathcal F w)$ (`\label{eqModelpriorII}`,
lines 650–658). -/
def priorPenalizedBPRObj (G : EuclideanSpace ℂ ι → ℝ) (Ghat : EuclideanSpace ℂ α → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (τ : ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) : ℝ :=
  G (A w u) + τ * Ghat (F w)

theorem priorPenalizedBPRObj_def (G : EuclideanSpace ℂ ι → ℝ) (Ghat : EuclideanSpace ℂ α → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (τ : ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    priorPenalizedBPRObj G Ghat A F τ w u = G (A w u) + τ * Ghat (F w) := by rfl

/-- Extended-real objective for the constrained prior-penalized BPR model
`\label{eqModelpriorII}`, encoding `I_{infBallSet Cw}(w) + I_{infBallSet Cu}(u)`. -/
def priorPenalizedBPRERealObj (G : EuclideanSpace ℂ ι → ℝ) (Ghat : EuclideanSpace ℂ α → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (Cw Cu τ : ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) : EReal := by
  classical
  exact if w ∈ infBallSet Cw ∧ u ∈ infBallSet Cu
    then (priorPenalizedBPRObj G Ghat A F τ w u : EReal) else ⊤

/-- When `(w, u)` lies in `infBallSet Cw × infBallSet Cu`, `priorPenalizedBPRERealObj` coincides
with `priorPenalizedBPRObj`. -/
theorem priorPenalizedBPRERealObj_eq_coe_of_mem (G : EuclideanSpace ℂ ι → ℝ)
    (Ghat : EuclideanSpace ℂ α → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    {Cw Cu τ : ℝ} {w : EuclideanSpace ℂ α} {u : EuclideanSpace ℂ β}
    (hw : w ∈ infBallSet Cw) (hu : u ∈ infBallSet Cu) :
    priorPenalizedBPRERealObj G Ghat A F Cw Cu τ w u =
      (priorPenalizedBPRObj G Ghat A F τ w u : EReal) := by
  classical
  unfold priorPenalizedBPRERealObj
  exact ite_eq_left ⟨hw, hu⟩

/-- At `τ = 0`, `priorPenalizedBPRObj` reduces to `G (A w u)`. -/
@[simp] theorem priorPenalizedBPRObj_zero_eq (G : EuclideanSpace ℂ ι → ℝ)
    (Ghat : EuclideanSpace ℂ α → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    priorPenalizedBPRObj G Ghat A F 0 w u = G (A w u) := by
  rw [priorPenalizedBPRObj_def, zero_mul, add_zero]

end PriorPenalizedBPR

section AugLagBPR
variable {ι α β : Type*} [Fintype ι]

/-- Smooth part of the BPR augmented Lagrangian (`\label{eqAL}`, lines 673–678). -/
def augLagBPR (G : EuclideanSpace ℂ ι → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (βParam : ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (z Λ : EuclideanSpace ℂ ι) : ℝ :=
  G z + (⟪z - A w u, Λ⟫_ℂ).re + (βParam / 2) * ‖z - A w u‖ ^ 2

theorem augLagBPR_def (G : EuclideanSpace ℂ ι → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (βParam : ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (z Λ : EuclideanSpace ℂ ι) :
    augLagBPR G A βParam w u z Λ =
      G z + (⟪z - A w u, Λ⟫_ℂ).re + (βParam / 2) * ‖z - A w u‖ ^ 2 := by rfl

/-- **Zero-multiplier reduction of ADMM to `eq:proximal-ptycho`** (line 634 remark). -/
theorem admm_zero_multiplier_eq_proxPtycho (G : EuclideanSpace ℂ ι → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    (βParam : ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (z : EuclideanSpace ℂ ι) :
    augLagBPR G A βParam w u z 0 = G z + (βParam / 2) * ‖z - A w u‖ ^ 2 ∧
      (z ∈ proxPtychoStep1Set (fun y ↦ (G y : EReal)) βParam A w u ↔
        ∀ y, augLagBPR G A βParam w u z 0 ≤ augLagBPR G A βParam w u y 0) := by
  have h0 : ∀ y, augLagBPR G A βParam w u y 0 = G y + (βParam / 2) * ‖y - A w u‖ ^ 2 := fun y ↦ by
    rw [augLagBPR_def, inner_zero_right, Complex.zero_re, add_zero]
  refine ⟨h0 z, ?_⟩
  rw [proxPtychoStep1Set_def, mem_complexProxSet_iff]
  exact forall_congr' fun y ↦ by rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    h0 z, h0 y]

/-- Completion of the square in `augLagBPR` with respect to `(w, u)` and `z`. -/
theorem augLagBPR_complete_sq (G : EuclideanSpace ℂ ι → ℝ)
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι)
    {βParam : ℝ} (hβ : 0 < βParam) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (z Λ : EuclideanSpace ℂ ι) :
    augLagBPR G A βParam w u z Λ =
      G z + (βParam / 2) * ‖(z + ((1 / βParam : ℝ) : ℂ) • Λ) - A w u‖ ^ 2 -
        (1 / (2 * βParam)) * ‖Λ‖ ^ 2 ∧
    augLagBPR G A βParam w u z Λ =
      G z + (βParam / 2) * ‖z - (A w u - ((1 / βParam : ℝ) : ℂ) • Λ)‖ ^ 2 -
        (1 / (2 * βParam)) * ‖Λ‖ ^ 2 := by
  have h1 : (z + ((1 / βParam : ℝ) : ℂ) • Λ) - A w u = (z - A w u) + ((1 / βParam : ℝ) : ℂ) • Λ :=
    by abel
  have h2 : z - (A w u - ((1 / βParam : ℝ) : ℂ) • Λ) = (z - A w u) + ((1 / βParam : ℝ) : ℂ) • Λ :=
    by abel
  have hexp : (βParam / 2) * ‖(z - A w u) + ((1 / βParam : ℝ) : ℂ) • Λ‖ ^ 2 -
      (1 / (2 * βParam)) * ‖Λ‖ ^ 2 =
      (⟪z - A w u, Λ⟫_ℂ).re + (βParam / 2) * ‖z - A w u‖ ^ 2 := by
    rw [norm_add_complex_sq, inner_smul_right, Complex.re_ofReal_mul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [hβ.ne']; ring
  rw [augLagBPR_def, h1, h2]; constructor <;> linarith

end AugLagBPR

section GeneralizedADMMSteps
variable {ι ιJ α β : Type*} [Fintype ι] [Fintype ιJ] [Fintype α] [Fintype β]

/-- Closed-form ADMM Step 1 probe update `w^{k+1}` (`\label{eqOmega}`, lines 722–724). -/
def admmStep1W (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cw βParam α₁ : ℝ) (M₁ : α → ℝ) (c : ℂ)
    (wk : EuclideanSpace ℂ α) (uk : EuclideanSpace ℂ β)
    (zk Λk : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ α :=
  let zHat := zk + ((1 / βParam : ℝ) : ℂ) • Λk
  let num := (βParam : ℂ) • (ptychoAu F σ uk).adjoint zHat + (α₁ : ℂ) • realMulVec M₁ wk
  infBallProj Cw c (WithLp.toLp 2 fun t ↦
    num t / ((βParam * (∑ j : ιJ, vecNormSq uk (σ j t)) + α₁ * M₁ t : ℝ) : ℂ))

theorem admmStep1W_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cw βParam α₁ : ℝ) (M₁ : α → ℝ) (c : ℂ)
    (wk : EuclideanSpace ℂ α) (uk : EuclideanSpace ℂ β)
    (zk Λk : EuclideanSpace ℂ (ιJ × α)) :
    admmStep1W F σ Cw βParam α₁ M₁ c wk uk zk Λk =
      let zHat := zk + ((1 / βParam : ℝ) : ℂ) • Λk
      let num := (βParam : ℂ) • (ptychoAu F σ uk).adjoint zHat + (α₁ : ℂ) • realMulVec M₁ wk
      infBallProj Cw c (WithLp.toLp 2 fun t ↦
        num t / ((βParam * (∑ j : ιJ, vecNormSq uk (σ j t)) + α₁ * M₁ t : ℝ) : ℂ)) := by rfl

/-- Closed-form ADMM Step 2 sample update `u^{k+1}` (`\label{eqOmega}`, line 726). -/
def admmStep2U (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cu βParam α₂ : ℝ) (M₂ : β → ℝ) (c : ℂ)
    (wNext : EuclideanSpace ℂ α) (uk : EuclideanSpace ℂ β)
    (zk Λk : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ β :=
  let zHat := zk + ((1 / βParam : ℝ) : ℂ) • Λk
  let num := (βParam : ℂ) • (ptychoAw F σ wNext).adjoint zHat + (α₂ : ℂ) • realMulVec M₂ uk
  infBallProj Cu c (WithLp.toLp 2 fun k ↦
    num k / ((βParam * (∑ j : ιJ, realPatchAdj (σ j) (vecNormSq wNext) k) + α₂ * M₂ k : ℝ) : ℂ))

theorem admmStep2U_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (Cu βParam α₂ : ℝ) (M₂ : β → ℝ) (c : ℂ)
    (wNext : EuclideanSpace ℂ α) (uk : EuclideanSpace ℂ β)
    (zk Λk : EuclideanSpace ℂ (ιJ × α)) :
    admmStep2U F σ Cu βParam α₂ M₂ c wNext uk zk Λk =
      let zHat := zk + ((1 / βParam : ℝ) : ℂ) • Λk
      let num := (βParam : ℂ) • (ptychoAw F σ wNext).adjoint zHat + (α₂ : ℂ) • realMulVec M₂ uk
      infBallProj Cu c (WithLp.toLp 2 fun k ↦
        num k / ((βParam * (∑ j : ιJ, realPatchAdj (σ j) (vecNormSq wNext) k) +
          α₂ * M₂ k : ℝ) : ℂ)) := by rfl

private lemma weighted_augLag_prox_opt {γ ι' : Type*} [Fintype γ] [Fintype ι']
    (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι') {q M : γ → ℝ}
    (hLnorm : ∀ x, L.adjoint (L x) = realMulVec q x)
    {C βParam αParam : ℝ} {c : ℂ} (hC : 0 ≤ C) (hβ : 0 < βParam) (hc : ‖c‖ = 1)
    (hCond : ∀ s, 0 < q s + (αParam / βParam) * M s)
    (zHat : EuclideanSpace ℂ ι') (xk : EuclideanSpace ℂ γ) (K0 : ℝ)
    (obj : EuclideanSpace ℂ γ → ℝ)
    (hobj : ∀ x, obj x = (βParam / 2) * ‖zHat - L x‖ ^ 2 +
      (αParam / 2) * (∑ s : γ, M s * ‖x s - xk s‖ ^ 2) + K0) :
    let a : γ → ℝ := fun s ↦ βParam * q s + αParam * M s
    let num := (βParam : ℂ) • L.adjoint zHat + (αParam : ℂ) • realMulVec M xk
    let xNext := infBallProj C c (WithLp.toLp 2 fun s ↦ num s / (a s : ℂ))
    xNext ∈ infBallSet C ∧ IsMinOn obj (infBallSet C) xNext ∧
      ∀ x ∈ infBallSet C, obj x ≤ obj xNext → x = xNext := by
  have hden : ∀ s, 0 < βParam * q s + αParam * M s := fun s ↦ by
    have hmul := mul_pos hβ (hCond s)
    have heq : βParam * (q s + (αParam / βParam) * M s) = βParam * q s + αParam * M s := by
      field_simp [hβ.ne']
    linarith
  set xHat : EuclideanSpace ℂ γ := WithLp.toLp 2 fun s ↦
    (((βParam : ℂ) • L.adjoint zHat + (αParam : ℂ) • realMulVec M xk) s /
      ((βParam * q s + αParam * M s : ℝ) : ℂ))
  obtain ⟨C0, hcomp⟩ := diag_prox_ls_complete_sq L hLnorm hden zHat xk
  have hopt := isMinOn_weighted_infBallProj hden hC hc xHat
  have hrew : ∀ x, obj x = (1 / 2 : ℝ) *
      (∑ s : γ, (βParam * q s + αParam * M s) * ‖x s - xHat s‖ ^ 2) + (C0 + K0) :=
    fun x ↦ by rw [hobj x]; linarith [hcomp x]
  refine ⟨infBallProj_mem hC hc xHat, fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩
  · change obj (infBallProj C c xHat) ≤ obj x
    have h1 := hopt.1 hx
    change ∑ s : γ, (βParam * q s + αParam * M s) * ‖infBallProj C c xHat s - xHat s‖ ^ 2 ≤
      ∑ s : γ, (βParam * q s + αParam * M s) * ‖x s - xHat s‖ ^ 2 at h1
    rw [hrew, hrew]; linarith
  · refine hopt.2 x hx ?_; rw [hrew, hrew] at hle; linarith

/-- **Exact closed-form optimality and uniqueness of ADMM Step 1** under
`\label{eqM1-Cond}`. -/
theorem isMinOn_admmStep1W (G : EuclideanSpace ℂ (ιJ × α) → ℝ)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    {Cw βParam α₁ : ℝ} {M₁ : α → ℝ} {c : ℂ} {uk : EuclideanSpace ℂ β}
    (hCw : 0 ≤ Cw) (hβ : 0 < βParam) (hc : ‖c‖ = 1)
    (hCond : ∀ t, 0 < (∑ j : ιJ, vecNormSq uk (σ j t)) + (α₁ / βParam) * M₁ t)
    (wk : EuclideanSpace ℂ α) (zk Λk : EuclideanSpace ℂ (ιJ × α)) :
    let wNext := admmStep1W F σ Cw βParam α₁ M₁ c wk uk zk Λk
    let obj := fun w ↦ augLagBPR G (ptychoOp F σ) βParam w uk zk Λk +
      (α₁ / 2) * ∑ t : α, M₁ t * ‖w t - wk t‖ ^ 2
    wNext ∈ infBallSet Cw ∧ IsMinOn obj (infBallSet Cw) wNext ∧
      ∀ w ∈ infBallSet Cw, obj w ≤ obj wNext → w = wNext := by
  exact weighted_augLag_prox_opt (ptychoAu F σ uk) (ptychoAu_normal F σ uk) hCw hβ hc hCond
    (zk + ((1 / βParam : ℝ) : ℂ) • Λk) wk (G zk - (1 / (2 * βParam)) * ‖Λk‖ ^ 2) _ fun w ↦ by
      rw [(augLagBPR_complete_sq G (ptychoOp F σ) hβ w uk zk Λk).1, ← ptychoAu_apply]; ring

/-- **Exact closed-form optimality and uniqueness of ADMM Step 2** under
`\label{eqM1-Cond}`. -/
theorem isMinOn_admmStep2U (G : EuclideanSpace ℂ (ιJ × α) → ℝ)
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    {Cu βParam α₂ : ℝ} {M₂ : β → ℝ} {c : ℂ} {wNext : EuclideanSpace ℂ α}
    (hCu : 0 ≤ Cu) (hβ : 0 < βParam) (hc : ‖c‖ = 1)
    (hCond : ∀ k, 0 < (∑ j : ιJ, realPatchAdj (σ j) (vecNormSq wNext) k) + (α₂ / βParam) * M₂ k)
    (uk : EuclideanSpace ℂ β) (zk Λk : EuclideanSpace ℂ (ιJ × α)) :
    let uNext := admmStep2U F σ Cu βParam α₂ M₂ c wNext uk zk Λk
    let obj := fun u ↦ augLagBPR G (ptychoOp F σ) βParam wNext u zk Λk +
      (α₂ / 2) * ∑ k : β, M₂ k * ‖u k - uk k‖ ^ 2
    uNext ∈ infBallSet Cu ∧ IsMinOn obj (infBallSet Cu) uNext ∧
      ∀ u ∈ infBallSet Cu, obj u ≤ obj uNext → u = uNext := by
  exact weighted_augLag_prox_opt (ptychoAw F σ wNext) (ptychoAw_normal F σ wNext) hCu hβ hc hCond
    (zk + ((1 / βParam : ℝ) : ℂ) • Λk) uk (G zk - (1 / (2 * βParam)) * ‖Λk‖ ^ 2) _ fun u ↦ by
      rw [(augLagBPR_complete_sq G (ptychoOp F σ) hβ wNext u zk Λk).1, ← ptychoAw_apply]; ring

/-- 1D radial objective for ADMM Step 3 under `penalizedIPM` (line 736). -/
def pipmRadialObj (ε βParam b a x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ^ 2 + ε - (b + ε) * Real.log (x ^ 2 + ε)) + (βParam / 2) * (x - a) ^ 2

theorem pipmRadialObj_def (ε βParam b a x : ℝ) : pipmRadialObj ε βParam b a x =
    (1 / 2 : ℝ) * (x ^ 2 + ε - (b + ε) * Real.log (x ^ 2 + ε)) + (βParam / 2) * (x - a) ^ 2 := by
  rfl

/-- 1D radial objective for ADMM Step 3 under `penalizedAGM`. -/
def pagmRadialObj (ε βParam b a x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (x ^ 2 + ε) - Real.sqrt (b + ε)) ^ 2 + (βParam / 2) * (x - a) ^ 2

theorem pagmRadialObj_def (ε βParam b a x : ℝ) : pagmRadialObj ε βParam b a x =
    (1 / 2 : ℝ) * (Real.sqrt (x ^ 2 + ε) - Real.sqrt (b + ε)) ^ 2 + (βParam / 2) * (x - a) ^ 2 :=
  by rfl

/-- Exact derivative of `pipmRadialObj` for `ε > 0`. -/
theorem hasDerivAt_pipmRadialObj {ε : ℝ} (hε : 0 < ε) (βParam b a x : ℝ) :
    HasDerivAt (pipmRadialObj ε βParam b a)
      ((1 + βParam - (b + ε) / (x ^ 2 + ε)) * x - βParam * a) x := by
  have hpos : 0 < x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg x) hε
  have hq : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const ε using 1; simp
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (r ^ 2 + ε)) ((2 * x) / (x ^ 2 + ε)) x := by
    simpa [div_eq_inv_mul, mul_comm] using hq.log hpos.ne'
  have h1 := (hq.fun_sub (hlog.const_mul (b + ε))).const_mul (1 / 2 : ℝ)
  have h2 := (((hasDerivAt_id' x).sub_const a).pow 2).const_mul (βParam / 2)
  refine (h1.fun_add h2).congr_deriv ?_
  norm_num; field_simp [hpos.ne']; ring

/-- Exact derivative of `pagmRadialObj` for `ε > 0`. -/
theorem hasDerivAt_pagmRadialObj {ε : ℝ} (hε : 0 < ε) (βParam b a x : ℝ) :
    HasDerivAt (pagmRadialObj ε βParam b a)
      ((1 + βParam - Real.sqrt (b + ε) / Real.sqrt (x ^ 2 + ε)) * x - βParam * a) x := by
  have hpos : 0 < x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg x) hε
  have hs_ne : Real.sqrt (x ^ 2 + ε) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hq : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const ε using 1; simp
  have hsqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε))
      (x / Real.sqrt (x ^ 2 + ε)) x := by
    convert (Real.hasDerivAt_sqrt hpos.ne').comp x hq using 1
    · ext r; simp [add_comm]
    · field_simp [hs_ne]
  have h1 := ((hsqrt.sub_const (Real.sqrt (b + ε))).pow 2).const_mul (1 / 2 : ℝ)
  have h2 := (((hasDerivAt_id' x).sub_const a).pow 2).const_mul (βParam / 2)
  refine (h1.fun_add h2).congr_deriv ?_
  norm_num; field_simp [hs_ne]; ring

/-- **ADMM Step 3 radial reduction** for `penalizedIPM` with `ε > 0`. -/
theorem admmStep3Radial_mem_complexProxSet {βParam ε : ℝ} {c : ℂ} (hβ : 0 ≤ βParam) (hc : ‖c‖ = 1)
    (hε : 0 < ε) (f : ι → ℝ) (zPlus : EuclideanSpace ℂ ι) {ρ : ι → ℝ} (hρ : ∀ t, 0 ≤ ρ t)
    (hmin : ∀ t, IsMinOn (pipmRadialObj ε βParam (f t) ‖zPlus t‖) (Set.Ici 0) (ρ t)) :
    WithLp.toLp 2 (fun t ↦ (ρ t : ℂ) * unitPhase c (zPlus t)) ∈
      complexProxSet (fun z ↦ (penalizedIPM ε f z : EReal)) βParam zPlus :=
  mem_complexProxSet_of_radial_min_guarded
    (φ := fun t s ↦ (1 / 2 : ℝ) * (s ^ 2 + ε - (f t + ε) * Real.log (s ^ 2 + ε)))
    (P := fun _ s ↦ 0 < s ^ 2 + ε)
    hβ hc hρ (fun _ ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
    (fun z _ ↦ by rw [penalizedIPM_def, ipmMetric_def, Finset.mul_sum])
    (fun _ hnot ↦ absurd (fun t ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) hε) hnot)
    fun t s hs _ ↦ hmin t hs

/-- At `ε = 0`, ADMM Step 3 reduces directly to `proxAGM` and `proxIPM` (line 751 remark). -/
theorem admmStep3_zero_eps_closed_form {βParam : ℝ} {f : ι → ℝ} {c : ℂ}
    (hβ : 0 < βParam) (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1) (zPlus : EuclideanSpace ℂ ι) :
    proxAGM f βParam c zPlus ∈
        complexProxSet (fun z ↦ (penalizedAGM 0 f z : EReal)) βParam zPlus ∧
      proxIPM f βParam c zPlus ∈ complexProxSet (ipmERealObj f) βParam zPlus := by
  simp only [penalized_zero_eq]
  exact ⟨proxAGM_mem_complexProxSet hβ hf hc zPlus, proxIPM_mem_complexProxSet hβ hf hc zPlus⟩

/-- Repaired projected-gradient step for `pipmRadialObj` (`\label{eqZ-4}` with `‖zPlus‖`). -/
def pipmGradProjStep (ε βParam δ b : ℝ) (zPlus : ℂ) (x : ℝ) : ℝ :=
  max 0 (x - δ * ((1 + βParam - (b + ε) / (x ^ 2 + ε)) * x - βParam * ‖zPlus‖))

/-- Paper's literal projected-gradient step for real `zPlus` (`\label{eqZ-4}` without `|zPlus|`). -/
def pipmGradProjStepPaper (ε βParam δ b zPlusReal x : ℝ) : ℝ :=
  max 0 (x - δ * ((1 + βParam - (b + ε) / (x ^ 2 + ε)) * x - βParam * zPlusReal))

/-- Repaired projected-gradient step for `pagmRadialObj` (`\label{eqZ-3}` with `‖zPlus‖`). -/
def pagmGradProjStep (ε βParam δ b : ℝ) (zPlus : ℂ) (x : ℝ) : ℝ :=
  max 0 (x - δ * ((1 + βParam - Real.sqrt (b + ε) / Real.sqrt (x ^ 2 + ε)) * x - βParam * ‖zPlus‖))

/-- Paper's literal projected-gradient step for real `zPlus` (`\label{eqZ-3}` without `|zPlus|`). -/
def pagmGradProjStepPaper (ε βParam δ b zPlusReal x : ℝ) : ℝ :=
  max 0 (x - δ * ((1 + βParam - Real.sqrt (b + ε) / Real.sqrt (x ^ 2 + ε)) * x -
    βParam * zPlusReal))

/-- **Erratum counterexample for ADMM Step 3 (`\label{eqZ-4}` & `\label{eqZ-3}`)**: for `ε = 1 > 0`,
`f = 1 ≥ 0`, `β = 2 > 0`, `δ = 1/4 > 0`, and real negative `z⁺ = -1`, both literal updates stall at
`x = 0` (`z = 0`, strictly suboptimal compared to `z = -1`), whereas the repaired updates step to
`x = 1/2`. -/
theorem erratum_admm_step3_abs_zplus_counterexample :
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let zPlus : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℂ)
    let zZero : EuclideanSpace ℂ (Fin 1) := 0
    pipmGradProjStepPaper 1 2 (1 / 4) 1 (-1) 0 = 0 ∧
      pagmGradProjStepPaper 1 2 (1 / 4) 1 (-1) 0 = 0 ∧
      pipmGradProjStep 1 2 (1 / 4) 1 (-1 : ℂ) 0 = 1 / 2 ∧
      pagmGradProjStep 1 2 (1 / 4) 1 (-1 : ℂ) 0 = 1 / 2 ∧
      penalizedIPM 1 f zPlus + (2 / 2 : ℝ) * ‖zPlus - zPlus‖ ^ 2 <
        penalizedIPM 1 f zZero + (2 / 2 : ℝ) * ‖zZero - zPlus‖ ^ 2 ∧
      penalizedAGM 1 f zPlus + (2 / 2 : ℝ) * ‖zPlus - zPlus‖ ^ 2 <
        penalizedAGM 1 f zZero + (2 / 2 : ℝ) * ‖zZero - zPlus‖ ^ 2 := by
  intro f zPlus zZero
  have hp1 : pipmGradProjStepPaper 1 2 (1 / 4) 1 (-1) 0 = 0 := by
    rw [pipmGradProjStepPaper]; norm_num
  have hp2 : pagmGradProjStepPaper 1 2 (1 / 4) 1 (-1) 0 = 0 := by
    rw [pagmGradProjStepPaper]; norm_num
  have hr1 : pipmGradProjStep 1 2 (1 / 4) 1 (-1 : ℂ) 0 = 1 / 2 := by
    rw [pipmGradProjStep]; norm_num
  have hr2 : pagmGradProjStep 1 2 (1 / 4) 1 (-1 : ℂ) 0 = 1 / 2 := by
    rw [pagmGradProjStep]; norm_num
  have hnorm_sub : ‖zZero - zPlus‖ ^ 2 = 1 := by
    rw [norm_sub_rev, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [zPlus]
  have hipm : penalizedIPM 1 f zPlus + (2 / 2 : ℝ) * ‖zPlus - zPlus‖ ^ 2 <
      penalizedIPM 1 f zZero + (2 / 2 : ℝ) * ‖zZero - zPlus‖ ^ 2 := by
    rw [sub_self, norm_zero, hnorm_sub, penalizedIPM_def, penalizedIPM_def, ipmMetric_def,
      ipmMetric_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [f, zPlus, zZero, PiLp.zero_apply, norm_neg, norm_one, norm_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith
  have hagm : penalizedAGM 1 f zPlus + (2 / 2 : ℝ) * ‖zPlus - zPlus‖ ^ 2 <
      penalizedAGM 1 f zZero + (2 / 2 : ℝ) * ‖zZero - zPlus‖ ^ 2 := by
    rw [sub_self, norm_zero, hnorm_sub, penalizedAGM_def, penalizedAGM_def, agmMetric_def,
      agmMetric_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [f, zPlus, zZero, PiLp.zero_apply, norm_neg, norm_one, norm_zero]
    have hnn : 0 ≤ (Real.sqrt 1 - Real.sqrt 2) ^ 2 := sq_nonneg _
    norm_num at hnn ⊢; linarith
  exact ⟨hp1, hp2, hr1, hr2, hipm, hagm⟩

end GeneralizedADMMSteps

section GeneralizedADMMDualStep

/-- ADMM Step 4 dual multiplier ascent update
`Λ^{k+1} = Λ^k + β (z^{k+1} - A(w^{k+1}, u^{k+1}))` (`\label{eqADMM}`, line 692). -/
def admmStep4 {W U ι : Type*} (A : W → U → EuclideanSpace ℂ ι) (βParam : ℝ)
    (wNext : W) (uNext : U) (zNext Λk : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  Λk + (βParam : ℂ) • (zNext - A wNext uNext)

/-- Defining formula for `admmStep4`. -/
theorem admmStep4_def {W U ι : Type*} (A : W → U → EuclideanSpace ℂ ι) (βParam : ℝ)
    (wNext : W) (uNext : U) (zNext Λk : EuclideanSpace ℂ ι) :
    admmStep4 A βParam wNext uNext zNext Λk =
      Λk + (βParam : ℂ) • (zNext - A wNext uNext) := by rfl

/-- Dual residual identity for `admmStep4`:
`admmStep4 A βParam wNext uNext zNext Λk - Λk = β • (zNext - A wNext uNext)`. -/
theorem admmStep4_sub_self {W U ι : Type*} (A : W → U → EuclideanSpace ℂ ι) (βParam : ℝ)
    (wNext : W) (uNext : U) (zNext Λk : EuclideanSpace ℂ ι) :
    admmStep4 A βParam wNext uNext zNext Λk - Λk =
      (βParam : ℂ) • (zNext - A wNext uNext) := by
  rw [admmStep4_def, add_sub_cancel_left]

/-- For `βParam ≠ 0`, `admmStep4` fixes `Λk` if and only if primal feasibility
`zNext = A wNext uNext` holds. -/
theorem admmStep4_eq_self_iff {W U ι : Type*} (A : W → U → EuclideanSpace ℂ ι) {βParam : ℝ}
    (hβ : βParam ≠ 0) (wNext : W) (uNext : U) (zNext Λk : EuclideanSpace ℂ ι) :
    admmStep4 A βParam wNext uNext zNext Λk = Λk ↔ zNext = A wNext uNext := by
  rw [← sub_eq_zero, admmStep4_sub_self, smul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.mpr hβ), sub_eq_zero]

end GeneralizedADMMDualStep

section SliceSubspaces
variable {ι α β : Type*}

/-- Fixed-probe `ℂ`-linear slice subspace $X_1^k = \{A_w(u) : u \in \mathbb C^\beta\}$
(line 777). -/
def rangeW (Aw : EuclideanSpace ℂ α → EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (w : EuclideanSpace ℂ α) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range (Aw w).toLinearMap

/-- Fixed-sample `ℂ`-linear slice subspace $X_2^k = \{A_u(w) : w \in \mathbb C^\alpha\}$
(line 778). -/
def rangeU (Au : EuclideanSpace ℂ β → EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ β) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range (Au u).toLinearMap

@[simp, grind =] theorem mem_rangeW_iff
    {Aw : EuclideanSpace ℂ α → EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι}
    {w : EuclideanSpace ℂ α} {z : EuclideanSpace ℂ ι} :
    z ∈ rangeW Aw w ↔ ∃ u, Aw w u = z := LinearMap.mem_range

@[simp, grind =] theorem mem_rangeU_iff
    {Au : EuclideanSpace ℂ β → EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ ι}
    {u : EuclideanSpace ℂ β} {z : EuclideanSpace ℂ ι} :
    z ∈ rangeU Au u ↔ ∃ w, Au u w = z := LinearMap.mem_range

/-- Every slice subspace `rangeW` is contained in `bilinearConstraintSet`, which is closed under
complex scalar multiplication. -/
theorem rangeW_subset_and_cone_bilinearConstraintSet
    (A : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ ι)
    (Aw : EuclideanSpace ℂ α → EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (hAw : ∀ w u, Aw w u = A w u) (w : EuclideanSpace ℂ α) :
    (rangeW Aw w : Set (EuclideanSpace ℂ ι)) ⊆ bilinearConstraintSet (fun w' u' ↦ A w' u') ∧
      ∀ (c : ℂ) {z}, z ∈ bilinearConstraintSet (fun w' u' ↦ A w' u') →
        c • z ∈ bilinearConstraintSet (fun w' u' ↦ A w' u') := by
  refine ⟨fun z hz ↦ ?_, fun c z hz ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_rangeW_iff] at hz; rcases hz with ⟨u, rfl⟩
    rw [mem_bilinearConstraintSet_iff]; exact ⟨w, u, (hAw w u).symm⟩
  · rw [mem_bilinearConstraintSet_iff] at hz ⊢; rcases hz with ⟨w', u', rfl⟩
    exact ⟨c • w', u', by rw [map_smul, LinearMap.smul_apply]⟩

/-- Every fixed-sample slice subspace `rangeU` is contained in `bilinearConstraintSet`, which is
closed under complex scalar multiplication. -/
theorem rangeU_subset_and_cone_bilinearConstraintSet
    (A : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ ι)
    (Au : EuclideanSpace ℂ β → EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ ι)
    (hAu : ∀ w u, Au u w = A w u) (u : EuclideanSpace ℂ β) :
    (rangeU Au u : Set (EuclideanSpace ℂ ι)) ⊆ bilinearConstraintSet (fun w' u' ↦ A w' u') ∧
      ∀ (c : ℂ) {z}, z ∈ bilinearConstraintSet (fun w' u' ↦ A w' u') →
        c • z ∈ bilinearConstraintSet (fun w' u' ↦ A w' u') := by
  refine ⟨fun z hz ↦ ?_, fun c z hz ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_rangeU_iff] at hz; rcases hz with ⟨w, rfl⟩
    rw [mem_bilinearConstraintSet_iff]; exact ⟨w, u, (hAu w u).symm⟩
  · rw [mem_bilinearConstraintSet_iff] at hz ⊢; rcases hz with ⟨w', u', rfl⟩
    exact ⟨c • w', u', by rw [map_smul, LinearMap.smul_apply]⟩

end SliceSubspaces

section FixedPointADMMLS
variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Exact normal-equation characterization for the fixed-point ADMM variant least-squares updates
`\label{eq:LS}` (lines 784–788). -/
theorem fixedPointADMM_ls_normal_iff (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ ι)
    (z : EuclideanSpace ℂ ι) (xStar : EuclideanSpace ℂ α) :
    L.adjoint (L xStar) = L.adjoint z ↔ IsMinOn (fun x ↦ ‖z - L x‖ ^ 2) Set.univ xStar := by
  refine ⟨fun h x _ ↦ ?_, fun hmin ↦ ?_⟩
  · change ‖z - L xStar‖ ^ 2 ≤ ‖z - L x‖ ^ 2
    have hnorm : tikhonovNormalCLM L 0 xStar = L.adjoint z := by simp [h]
    have hdiff := tikhonovLSObj_sub_of_normal_eq L 0 z hnorm x
    simp only [tikhonovLSObj_def, zero_div, zero_mul, add_zero] at hdiff
    linarith [sq_nonneg ‖L (x - xStar)‖]
  · refine ext_inner_right ℂ fun d ↦ ?_
    have hd_re : ∀ v : EuclideanSpace ℂ α, (⟪L.adjoint (L xStar - z), v⟫_ℂ).re = 0 := fun v ↦ by
      have hf := hasFDerivAt_half_norm_map_sub_sq L z xStar
      have hmin' : IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖z - L x‖ ^ 2) Set.univ xStar := fun x hx ↦
        mul_le_mul_of_nonneg_left (hmin hx) (by positivity)
      let _ : InnerProductSpace ℝ (EuclideanSpace ℂ α) := InnerProductSpace.rclikeToReal ℂ _
      have h0 := (hmin'.isLocalMin Filter.univ_mem).fderiv_eq_zero
      have hl :
          @innerSL ℝ _ _ _ (InnerProductSpace.rclikeToReal ℂ _) (L.adjoint (L xStar - z)) = 0 :=
        hf.fderiv.symm.trans h0
      have hcongr := DFunLike.congr_fun hl v
      simp only [innerSL_apply_apply, zero_apply] at hcongr
      exact hcongr
    have h1 := hd_re d
    have h2 := hd_re (Complex.I • d)
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    have hzero : ⟪L.adjoint (L xStar - z), d⟫_ℂ = 0 :=
      Complex.ext (by simpa using h1) (by simp only [Complex.zero_im]; linarith)
    rw [map_sub, inner_sub_left, sub_eq_zero] at hzero
    exact hzero

end FixedPointADMMLS

section FixedPointADMMConstr
variable {ι : Type*}

/-- Exact splitting equivalence between the fixed-point ADMM constrained formulation
`\label{model: ADMM-variant-constr}` (`zBar ∈ X`, `z - zBar = 0`) and `\label{model: ADMM-variant}`
(`z ∈ X`) over `EuclideanSpace ℂ ι`. -/
theorem admmVariant_constr_iff (M : EuclideanSpace ℂ ι → EReal)
    (X : Set (EuclideanSpace ℂ ι)) (zStar : EuclideanSpace ℂ ι) :
    (zStar ∈ X ∧ IsMinOn M X zStar) ↔
      ((zStar, zStar) ∈ {p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι | p.2 ∈ X ∧ p.1 - p.2 = 0} ∧
        IsMinOn (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι ↦ M p.1)
          {p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι | p.2 ∈ X ∧ p.1 - p.2 = 0}
          (zStar, zStar)) := by
  constructor
  · rintro ⟨hzX, hmin⟩
    refine ⟨⟨hzX, sub_self zStar⟩, fun p hp ↦ ?_⟩
    have heq : p.1 = p.2 := sub_eq_zero.mp hp.2
    change M zStar ≤ M p.1
    rw [heq]
    exact hmin hp.1
  · rintro ⟨⟨hzX, _⟩, hmin⟩
    refine ⟨hzX, fun z hz ↦ ?_⟩
    exact hmin (a := (z, z))
      (show (z, z) ∈ {p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι | p.2 ∈ X ∧ p.1 - p.2 = 0} from
        ⟨hz, sub_self z⟩)

end FixedPointADMMConstr

/-! ### 2. Concrete 3-Frame Overlapping Ptychography Witness -/

section ConcreteAlgorithmicWitness

private lemma diag_lip_pos {ι : Type*} [Fintype ι] {q : ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hgrad : ∀ d, ‖realMulVec q d‖ ≤ L * ‖d‖) (i₀ : ι) (hq : 0 < q i₀) :
    0 < L := by
  classical
  by_contra hle; push Not at hle
  let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1
  have h := hgrad e₀
  rw [le_antisymm hle hL, zero_mul, norm_le_zero_iff] at h
  have ht := congrFun (congrArg WithLp.ofLp h) i₀
  rw [realMulVec_apply, PiLp.zero_apply, show e₀ i₀ = 1 from by simp [e₀], mul_one,
    Complex.ofReal_eq_zero] at ht
  linarith

/-- Non-degenerate 3-frame overlapping ptychography witness on `ZMod 2` / `ZMod 4` (`witnessPatch`,
`probeWitness` + nonvanishing sample): verifies strictly positive PHeBIE Lipschitz constants and
verifies that ADMM Steps 1 & 2 satisfy `\label{eqM1-Cond}` and attain global
optimality even with zero proximal weights `M₁ = 0, M₂ = 0`. -/
theorem witness_phebie_and_admm_wellPosed :
    let w₀ : EuclideanSpace ℂ (ZMod 2) :=
      WithLp.toLp 2 fun t : ZMod 2 ↦ if t = 0 then 1 else 1 + Complex.I
    let u₀ : EuclideanSpace ℂ (ZMod 4) :=
      WithLp.toLp 2 fun k : ZMod 4 ↦
        if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 3
    0 < phebieLipW witnessPatch u₀ ∧
      0 < phebieLipU witnessPatch w₀ ∧
      (∀ t : ZMod 2, 0 < ∑ j : Fin 3, vecNormSq u₀ (witnessPatch j t)) ∧
      (∀ k : ZMod 4, 0 < ∑ j : Fin 3, realPatchAdj (witnessPatch j) (vecNormSq w₀) k) ∧
      IsMinOn
        (fun w ↦ augLagBPR (agmObj (fun _ ↦ 1)) (ptychoOp (ZMod.unitaryDFT 2) witnessPatch)
          1 w u₀ 0 0)
        (infBallSet 2)
        (admmStep1W (ZMod.unitaryDFT 2) witnessPatch 2 1 1 (fun _ ↦ 0) 1 w₀ u₀ 0 0) ∧
      IsMinOn
        (fun u ↦ augLagBPR (agmObj (fun _ ↦ 1)) (ptychoOp (ZMod.unitaryDFT 2) witnessPatch)
          1 w₀ u 0 0)
        (infBallSet 4)
        (admmStep2U (ZMod.unitaryDFT 2) witnessPatch 4 1 1 (fun _ ↦ 0) 1 w₀ u₀ 0 0) := by
  intro w₀ u₀
  have hZ2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hZ4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hu_pos : ∀ k : ZMod 4, 0 < vecNormSq u₀ k := fun k ↦ by
    rw [vecNormSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases hZ4 k with rfl | rfl | rfl | rfl <;> dsimp only [u₀, PiLp.toLp_apply] <;>
      [rw [ite_eq_left rfl]; rw [ite_eq_right (by decide), ite_eq_left rfl];
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl];
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]] <;>
      norm_num
  have hprobe_cond : ∀ t : ZMod 2, 0 < ∑ j : Fin 3, vecNormSq u₀ (witnessPatch j t) :=
    fun t ↦ Finset.sum_pos (fun j _ ↦ hu_pos (witnessPatch j t)) Finset.univ_nonempty
  have hw_pos : ∀ t : ZMod 2, 0 < vecNormSq w₀ t := fun t ↦ by
    rw [vecNormSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases hZ2 t with rfl | rfl <;> dsimp only [w₀, PiLp.toLp_apply] <;>
      [rw [ite_eq_left rfl]; rw [ite_eq_right (by decide)]] <;> norm_num
  have hsample_cond : ∀ k : ZMod 4,
      0 < ∑ j : Fin 3, realPatchAdj (witnessPatch j) (vecNormSq w₀) k := fun k ↦ by
    have hnonneg : ∀ j : Fin 3, 0 ≤ realPatchAdj (witnessPatch j) (vecNormSq w₀) k := fun j ↦ by
      rw [realPatchAdj_apply]; exact Finset.sum_nonneg fun t _ ↦ vecNormSq_nonneg _ t
    have hex : ∃ j : Fin 3, ∃ t : ZMod 2, witnessPatch j t = k := by
      rcases hZ4 k with rfl | rfl | rfl | rfl <;>
        [exact ⟨0, 0, by rw [witnessPatch_def]; decide⟩;
          exact ⟨0, 1, by rw [witnessPatch_def]; decide⟩;
          exact ⟨1, 1, by rw [witnessPatch_def]; decide⟩;
          exact ⟨2, 1, by rw [witnessPatch_def]; decide⟩]
    rcases hex with ⟨j₀, t₀, rfl⟩
    have hj₀ : 0 < realPatchAdj (witnessPatch j₀) (vecNormSq w₀) (witnessPatch j₀ t₀) := by
      rw [← vecNormSq_patchAdjCLM_of_injective (witnessPatch_injective j₀), vecNormSq_apply,
        patchAdjCLM_apply_of_injective (witnessPatch_injective j₀), ← vecNormSq_apply]
      exact hw_pos t₀
    exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
  have hLipW : 0 < phebieLipW witnessPatch u₀ :=
    diag_lip_pos (by rw [phebieLipW_def]; exact sq_nonneg _)
      (fun d : EuclideanSpace ℂ (ZMod 2) ↦ by
        simpa only [ptychoGradW_def, ← ptychoAu_apply, map_zero, sub_zero, ptychoAu_normal] using
          lipschitz_ptychoGradW (ZMod.unitaryDFT 2) witnessPatch u₀ 0 d 0)
      (0 : ZMod 2) (hprobe_cond 0)
  have hLipU : 0 < phebieLipU witnessPatch w₀ :=
    diag_lip_pos (by rw [phebieLipU_def]; exact sq_nonneg _)
      (fun d : EuclideanSpace ℂ (ZMod 4) ↦ by
        simpa only [ptychoGradU_def, ← ptychoAw_apply, map_zero, sub_zero, ptychoAw_normal] using
          lipschitz_ptychoGradU (ZMod.unitaryDFT 2) witnessPatch w₀ 0 d 0)
      (0 : ZMod 4) (hsample_cond 0)
  have hadmm1 := (isMinOn_admmStep1W (agmObj (fun _ ↦ 1)) (ZMod.unitaryDFT 2) witnessPatch
    (Cw := 2) (βParam := 1) (α₁ := 1) (M₁ := fun _ ↦ 0) (c := 1) (uk := u₀)
    (by norm_num) one_pos norm_one
    (fun t ↦ by simpa only [mul_zero, add_zero] using hprobe_cond t) w₀ 0 0).2.1
  have hadmm2 := (isMinOn_admmStep2U (agmObj (fun _ ↦ 1)) (ZMod.unitaryDFT 2) witnessPatch
    (Cu := 4) (βParam := 1) (α₂ := 1) (M₂ := fun _ ↦ 0) (c := 1) (wNext := w₀)
    (by norm_num) one_pos norm_one
    (fun k ↦ by simpa only [mul_zero, add_zero] using hsample_cond k) u₀ 0 0).2.1
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at hadmm1 hadmm2
  exact ⟨hLipW, hLipU, hprobe_cond, hsample_cond, hadmm1, hadmm2⟩

end ConcreteAlgorithmicWitness

end Papers.arxiv_2211_06619

end

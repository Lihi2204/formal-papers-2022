/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.LocalPart
public import Papers.arxiv_2208_11864.GlobalNegInner
public import Papers.arxiv_2208_11864.GlobalPosInner

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorem: Boundedness of Gaussian Riesz Potentials on $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$

Assembles the local part `local_potential_bounded`, the global negative-inner-product part
`global_neg_inner_potential_bounded`, and the global positive-inner-product part
`global_pos_inner_potential_bounded` to prove the main result (Theorem 1.2,
`\label{boundLpvarRieszPot}`) and its constant-exponent $L^p(\gamma_d)$ corollary (Section 1,
line 222) from Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».global_potential_bounded`: a.e. well-definedness and
  $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$-boundedness of the global part `gaussianRieszGlobal d β`.
- `Papers.«arxiv-2208.11864».gaussianRieszPotential_ae_integrable_and_decomp`: a.e. kernel
  integrability and splitting $I_\beta f(x) = I_{\beta, L} f(x) + I_{\beta, G} f(x)$.
- `Papers.«arxiv-2208.11864».theorem_gaussianRieszPotential_bounded`: Theorem 1.2
  (`\label{boundLpvarRieszPot}`): for $d \ge 1$, $\beta \ge 1$, and
  $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap LH_0(\mathbb{R}^d)$ with
  $1 < p_{\min} \le p(x) \le p_{\max} < \infty$, $I_\beta$ is bounded on
  $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$.
- `Papers.«arxiv-2208.11864».corollary_gaussianRieszPotential_const_Lp_bounded`: constant-exponent
  corollary (`main.tex:222`) on $L^{p_0}(\mathbb{R}^d, \gamma_d)$ for $1 < p_0 < \infty$.
- `Papers.«arxiv-2208.11864».theorem_gaussianRieszPotential_bounded_nonvacuous`: unconditional
  non-degenerate joint-hypothesis witness with non-constant variable exponent
  $p(x) = 2 + (1 + \|x\|^2)^{-1}$ on $\mathbb{R}^1$ and $f = 1$.

## Source correspondence

- `main.tex`:
  - Section 1, lines 214–220 (`\label{boundLpvarRieszPot}`):
    `theorem_gaussianRieszPotential_bounded`.
  - Section 1, line 222: `corollary_gaussianRieszPotential_const_Lp_bounded`.
  - Section 2, lines 294–310 and 1066–1075: `global_potential_bounded` and
    `gaussianRieszPotential_ae_integrable_and_decomp`.
-/

public section

namespace Papers.arxiv_2208_11864

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal

section MainTheorem

private lemma continuous_of_isLocalLogHolder_univ {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hloc : IsLocalLogHolder Set.univ p) : Continuous p := by
  obtain ⟨C₁, hC₁, hloc_bd⟩ := isLocalLogHolder_iff.mp hloc
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨(Real.exp (C₁ / ε + 1))⁻¹, inv_pos.mpr (Real.exp_pos _), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  by_cases hyx : y = x
  · subst hyx; simpa using hε
  · have hdist_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
    have hinv_gt : Real.exp (C₁ / ε + 1) < 1 / ‖y - x‖ := by
      rw [lt_div_iff₀ hdist_pos]
      have hy' : ‖y - x‖ < (Real.exp (C₁ / ε + 1))⁻¹ := by simpa [dist_eq_norm] using hy
      have hmul := mul_lt_mul_of_pos_right hy' (Real.exp_pos (C₁ / ε + 1))
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne', mul_comm] at hmul
      exact hmul
    have hsum_gt : Real.exp (C₁ / ε + 1) < Real.exp 1 + 1 / ‖y - x‖ :=
      lt_trans hinv_gt (lt_add_of_pos_left _ (Real.exp_pos 1))
    have hlog_gt : C₁ / ε + 1 < Real.log (Real.exp 1 + 1 / ‖y - x‖) := by
      rw [← Real.log_exp (C₁ / ε + 1)]
      exact Real.log_lt_log (Real.exp_pos _) hsum_gt
    have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / ‖y - x‖) :=
      lt_trans (by positivity) hlog_gt
    have hdiv_lt : C₁ / Real.log (Real.exp 1 + 1 / ‖y - x‖) < ε := by
      rw [div_lt_iff₀ hlog_pos, mul_comm, ← div_lt_iff₀ hε]
      linarith
    exact (hloc_bd y (Set.mem_univ y) x (Set.mem_univ x)).trans_lt hdiv_lt

private lemma measurableSet_hyperbolicBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (hyperbolicBall d x) := by
  rw [hyperbolicBall_def]
  exact Metric.isOpen_ball.measurableSet

private lemma measurableSet_globalNegInnerSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (globalNegInnerSet d x) := by
  rw [globalNegInnerSet_def]
  exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

private lemma measurableSet_globalPosInnerSet {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (globalPosInnerSet d x) := by
  rw [globalPosInnerSet_eq_compl_globalNegInnerSet]
  exact (measurableSet_globalNegInnerSet x).compl

private lemma gaussianRieszLocal_eq_setIntegral {d : ℕ} (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRieszLocal d β f x =
      ∫ y in hyperbolicBall d x, gaussianRieszKernel d β x y * f y := by
  rw [gaussianRieszLocal_def, gaussianRieszPotential_def]
  have hmul : (fun y ↦ gaussianRieszKernel d β x y * (hyperbolicBall d x).indicator f y) =
      (hyperbolicBall d x).indicator (fun y ↦ gaussianRieszKernel d β x y * f y) := by
    ext y
    by_cases hy : y ∈ hyperbolicBall d x <;> simp [hy]
  rw [hmul, integral_indicator (measurableSet_hyperbolicBall x)]

private lemma gaussianRieszGlobal_eq_setIntegral {d : ℕ} (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRieszGlobal d β f x =
      ∫ y in (hyperbolicBall d x)ᶜ, gaussianRieszKernel d β x y * f y := by
  rw [gaussianRieszGlobal_def, gaussianRieszPotential_def]
  have hmul : (fun y ↦ gaussianRieszKernel d β x y * (hyperbolicBall d x)ᶜ.indicator f y) =
      (hyperbolicBall d x)ᶜ.indicator (fun y ↦ gaussianRieszKernel d β x y * f y) := by
    ext y
    by_cases hy : y ∈ (hyperbolicBall d x)ᶜ <;> simp [hy]
  rw [hmul, integral_indicator (measurableSet_hyperbolicBall x).compl]

/-- **Global part $I_{\beta, G}$ boundedness on $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$**
(Section 2, lines 600–1075): for $d \ge 1$, $\beta \ge 1$, and
$p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap LH_0(\mathbb{R}^d)$ with
$1 < p_{\min} \le p(x) \le p_{\max} < \infty$, the global operator `gaussianRieszGlobal d β`
is a.e. well-defined, splits as `globalNegInnerOp + globalPosInnerOp`, and is bounded on
`MeasureTheory.MemVarLp p · (gaussianMeasure d)`. -/
theorem global_potential_bounded (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hpγ : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
          (volume.restrict (hyperbolicBall d x)ᶜ) ∧
        gaussianRieszGlobal d β f x =
          globalNegInnerOp d β f x + globalPosInnerOp d β f x) ∧
      MeasureTheory.MemVarLp p (gaussianRieszGlobal d β f) (gaussianMeasure d) ∧
      MeasureTheory.varLpNorm p (gaussianRieszGlobal d β f) (gaussianMeasure d) ≤
        C * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
  have hp_meas : Measurable p := (continuous_of_isLocalLogHolder_univ hloc).measurable
  have hp_gm : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax :=
    isBoundedExponent_gaussianMeasure hpMin.le hpMax hp_meas.aemeasurable hbd
  obtain ⟨C_N, hC_N, hneg_bd⟩ :=
    global_neg_inner_potential_bounded d hβ hpMin hpMax hp_meas.aemeasurable hbd
  obtain ⟨C_P, hC_P, hpos_bd⟩ :=
    global_pos_inner_potential_bounded d hβ hpMin hpMax hpγ hloc hbd
  refine ⟨C_N + C_P, add_pos hC_N hC_P, fun f hf ↦ ?_⟩
  obtain ⟨hN_int, hN_mem, hN_norm⟩ := hneg_bd f hf
  obtain ⟨hP_int, hP_mem, hP_norm⟩ := hpos_bd f hf
  have hsplit : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict (hyperbolicBall d x)ᶜ) ∧
      gaussianRieszGlobal d β f x =
        globalNegInnerOp d β f x + globalPosInnerOp d β f x := by
    refine (hN_int.and hP_int).mono fun x ⟨hxN, hxP⟩ ↦ ?_
    have hunion : ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x) ∪
        ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x) = (hyperbolicBall d x)ᶜ := by
      rw [globalPosInnerSet_eq_compl_globalNegInnerSet]
      exact Set.inter_union_compl _ _
    have hdisj : Disjoint ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x)
        ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x) := by
      refine Set.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_
      rw [globalPosInnerSet_eq_compl_globalNegInnerSet] at h₂
      exact h₂.2 h₁.2
    have hS₂_meas : MeasurableSet ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x) :=
      (measurableSet_hyperbolicBall x).compl.inter (measurableSet_globalPosInnerSet x)
    have hxN_on : IntegrableOn (fun y ↦ gaussianRieszKernel d β x y * f y)
        ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x) volume := hxN
    have hxP_on : IntegrableOn (fun y ↦ gaussianRieszKernel d β x y * f y)
        ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x) volume := hxP
    have hint_c : Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict (hyperbolicBall d x)ᶜ) := by
      change IntegrableOn _ _ _
      rw [← hunion]
      exact hxN_on.union hxP_on
    have heq : gaussianRieszGlobal d β f x =
        globalNegInnerOp d β f x + globalPosInnerOp d β f x := by
      rw [gaussianRieszGlobal_eq_setIntegral, globalNegInnerOp_def, globalPosInnerOp_def,
        ← setIntegral_union hdisj hS₂_meas hxN hxP, hunion]
    exact ⟨hint_c, heq⟩
  have hae_eq : (globalNegInnerOp d β f + globalPosInnerOp d β f) =ᵐ[gaussianMeasure d]
      gaussianRieszGlobal d β f :=
    ae_gaussianMeasure_iff.mpr (hsplit.mono fun _ hx ↦ hx.2.symm)
  have hsum_mem : MeasureTheory.MemVarLp p
      (globalNegInnerOp d β f + globalPosInnerOp d β f) (gaussianMeasure d) :=
    hN_mem.add hp_gm hP_mem
  have hG_mem : MeasureTheory.MemVarLp p (gaussianRieszGlobal d β f) (gaussianMeasure d) :=
    hsum_mem.congr_ae hae_eq
  have hG_norm : MeasureTheory.varLpNorm p (gaussianRieszGlobal d β f) (gaussianMeasure d) ≤
      (C_N + C_P) * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
    calc MeasureTheory.varLpNorm p (gaussianRieszGlobal d β f) (gaussianMeasure d)
        = MeasureTheory.varLpNorm p
            (globalNegInnerOp d β f + globalPosInnerOp d β f) (gaussianMeasure d) :=
          MeasureTheory.varLpNorm_congr_ae hae_eq.symm
      _ ≤ MeasureTheory.varLpNorm p (globalNegInnerOp d β f) (gaussianMeasure d) +
            MeasureTheory.varLpNorm p (globalPosInnerOp d β f) (gaussianMeasure d) :=
          MeasureTheory.varLpNorm_add_le hp_gm hN_mem hP_mem
      _ ≤ C_N * MeasureTheory.varLpNorm p f (gaussianMeasure d) +
            C_P * MeasureTheory.varLpNorm p f (gaussianMeasure d) := add_le_add hN_norm hP_norm
      _ = (C_N + C_P) * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by ring
  exact ⟨hsplit, hG_mem, hG_norm⟩

/-- **A.e. integrability and local/global splitting of $I_\beta f$** (Section 2, lines 296–310):
for $d \ge 1$, $\beta \ge 1$,
$p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap LH_0(\mathbb{R}^d)$ with
$1 < p_{\min} \le p(x) \le p_{\max} < \infty$, and $f \in L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$,
for Lebesgue-a.e. $x \in \mathbb{R}^d$ the kernel integral $I_\beta f(x)$ is absolutely integrable
and satisfies $I_\beta f(x) = I_{\beta, L} f(x) + I_{\beta, G} f(x)$. -/
theorem gaussianRieszPotential_ae_integrable_and_decomp (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hpγ : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : MeasureTheory.MemVarLp p f (gaussianMeasure d)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y) volume ∧
      gaussianRieszPotential d β f x =
        gaussianRieszLocal d β f x + gaussianRieszGlobal d β f x := by
  obtain ⟨_, _, hloc_bd⟩ :=
    local_potential_bounded d (zero_lt_one.trans_le hβ) hpMin hpMax hpγ hloc hbd
  obtain ⟨_, _, hglob_bd⟩ := global_potential_bounded d hβ hpMin hpMax hpγ hloc hbd
  have hL := (hloc_bd f hf).1
  have hG := (hglob_bd f hf).1
  refine (hL.and hG).mono fun x ⟨hxL, hxG⟩ ↦ ?_
  have huniv : hyperbolicBall d x ∪ (hyperbolicBall d x)ᶜ = Set.univ :=
    Set.union_compl_self _
  have hdisj : Disjoint (hyperbolicBall d x) (hyperbolicBall d x)ᶜ := disjoint_compl_right
  have hxL_on : IntegrableOn (fun y ↦ gaussianRieszKernel d β x y * f y)
      (hyperbolicBall d x) volume := hxL
  have hxG_on : IntegrableOn (fun y ↦ gaussianRieszKernel d β x y * f y)
      (hyperbolicBall d x)ᶜ volume := hxG.1
  have hint_univ : Integrable (fun y ↦ gaussianRieszKernel d β x y * f y) volume := by
    rw [← Measure.restrict_univ (μ := volume)]
    change IntegrableOn _ _ _
    rw [← huniv]
    exact hxL_on.union hxG_on
  have hdecomp : gaussianRieszPotential d β f x =
      gaussianRieszLocal d β f x + gaussianRieszGlobal d β f x := by
    rw [gaussianRieszPotential_def, ← setIntegral_univ, ← huniv,
      setIntegral_union hdisj (measurableSet_hyperbolicBall x).compl hxL hxG.1,
      gaussianRieszLocal_eq_setIntegral, gaussianRieszGlobal_eq_setIntegral]
  exact ⟨hint_univ, hdecomp⟩

/-- **Theorem 1.2** (`\label{boundLpvarRieszPot}`, Navas–Pineda–Urbina `arXiv:2208.11864`,
Section 1, lines 214–220): Let $p(\cdot) \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap
LH_0(\mathbb{R}^d)$ with $1 < p_- \le p_+ < \infty$, and let $\beta \ge 1$. Then there exists a
constant $C > 0$ depending only on $p$, $\beta$, and $d$ such that for all
$f \in L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$, $I_\beta f$ is a.e. well-defined, belongs to
$L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$, and satisfies
$$\|I_\beta f\|_{p(\cdot), \gamma_d} \le C \|f\|_{p(\cdot), \gamma_d}.$$ -/
theorem theorem_gaussianRieszPotential_bounded (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hpγ : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y) volume) ∧
      MeasureTheory.MemVarLp p (gaussianRieszPotential d β f) (gaussianMeasure d) ∧
      MeasureTheory.varLpNorm p (gaussianRieszPotential d β f) (gaussianMeasure d) ≤
        C * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
  have hp_meas : Measurable p := (continuous_of_isLocalLogHolder_univ hloc).measurable
  have hp_gm : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax :=
    isBoundedExponent_gaussianMeasure hpMin.le hpMax hp_meas.aemeasurable hbd
  obtain ⟨C_L, hC_L, hloc_bd⟩ :=
    local_potential_bounded d (zero_lt_one.trans_le hβ) hpMin hpMax hpγ hloc hbd
  obtain ⟨C_G, hC_G, hglob_bd⟩ :=
    global_potential_bounded d hβ hpMin hpMax hpγ hloc hbd
  refine ⟨C_L + C_G, add_pos hC_L hC_G, fun f hf ↦ ?_⟩
  obtain ⟨_, hL_mem, hL_norm⟩ := hloc_bd f hf
  obtain ⟨_, hG_mem, hG_norm⟩ := hglob_bd f hf
  have hsplit := gaussianRieszPotential_ae_integrable_and_decomp d hβ hpMin hpMax hpγ hloc hbd f hf
  have hae_eq : (gaussianRieszLocal d β f + gaussianRieszGlobal d β f) =ᵐ[gaussianMeasure d]
      gaussianRieszPotential d β f :=
    ae_gaussianMeasure_iff.mpr (hsplit.mono fun _ hx ↦ hx.2.symm)
  have hsum_mem : MeasureTheory.MemVarLp p
      (gaussianRieszLocal d β f + gaussianRieszGlobal d β f) (gaussianMeasure d) :=
    hL_mem.add hp_gm hG_mem
  have hu_mem : MeasureTheory.MemVarLp p (gaussianRieszPotential d β f) (gaussianMeasure d) :=
    hsum_mem.congr_ae hae_eq
  have hu_norm : MeasureTheory.varLpNorm p (gaussianRieszPotential d β f) (gaussianMeasure d) ≤
      (C_L + C_G) * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
    calc MeasureTheory.varLpNorm p (gaussianRieszPotential d β f) (gaussianMeasure d)
        = MeasureTheory.varLpNorm p
            (gaussianRieszLocal d β f + gaussianRieszGlobal d β f) (gaussianMeasure d) :=
          MeasureTheory.varLpNorm_congr_ae hae_eq.symm
      _ ≤ MeasureTheory.varLpNorm p (gaussianRieszLocal d β f) (gaussianMeasure d) +
            MeasureTheory.varLpNorm p (gaussianRieszGlobal d β f) (gaussianMeasure d) :=
          MeasureTheory.varLpNorm_add_le hp_gm hL_mem hG_mem
      _ ≤ C_L * MeasureTheory.varLpNorm p f (gaussianMeasure d) +
            C_G * MeasureTheory.varLpNorm p f (gaussianMeasure d) := add_le_add hL_norm hG_norm
      _ = (C_L + C_G) * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by ring
  exact ⟨hsplit.mono fun _ hx ↦ hx.1, hu_mem, hu_norm⟩

/-- **Constant-exponent $L^{p_0}(\gamma_d)$ corollary** (Section 1, line 222): taking the
exponent function $p(\cdot) \equiv p_0 \in (1, \infty)$ constant in
`theorem_gaussianRieszPotential_bounded` yields boundedness of $I_\beta$ on the classical
Gaussian Lebesgue space $L^{p_0}(\mathbb{R}^d, \gamma_d)$ for all $\beta \ge 1$. -/
theorem corollary_gaussianRieszPotential_const_Lp_bounded (d : ℕ) [NeZero d] {β p₀ : ℝ}
    (hβ : 1 ≤ β) (hp₀ : 1 < p₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemLp f (ENNReal.ofReal p₀) (gaussianMeasure d) →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y) volume) ∧
      MeasureTheory.MemLp (gaussianRieszPotential d β f) (ENNReal.ofReal p₀) (gaussianMeasure d) ∧
      MeasureTheory.eLpNorm (gaussianRieszPotential d β f) (ENNReal.ofReal p₀) (gaussianMeasure d) ≤
        ENNReal.ofReal C * MeasureTheory.eLpNorm f (ENNReal.ofReal p₀) (gaussianMeasure d) := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ p₀
  have hpγ : MemPGammaInf p := memPGammaInf_const hp₀.le
  have hloc : IsLocalLogHolder Set.univ p := isLocalLogHolder_const Set.univ p₀
  have hbd : ∀ x, p x ∈ Set.Icc p₀ p₀ := fun _ ↦ Set.left_mem_Icc.mpr le_rfl
  obtain ⟨C, hC, hmain⟩ :=
    theorem_gaussianRieszPotential_bounded d hβ hp₀ le_rfl hpγ hloc hbd
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hf_var : MeasureTheory.MemVarLp p f (gaussianMeasure d) :=
    (MeasureTheory.memVarLp_const_iff_memLp hp₀.le).mpr hf
  obtain ⟨hint, hu_var, hu_norm⟩ := hmain f hf_var
  have hu_memLp :
      MeasureTheory.MemLp (gaussianRieszPotential d β f) (ENNReal.ofReal p₀) (gaussianMeasure d) :=
    (MeasureTheory.memVarLp_const_iff_memLp hp₀.le).mp hu_var
  have he_eq_u : MeasureTheory.eLpNorm (gaussianRieszPotential d β f)
      (ENNReal.ofReal p₀) (gaussianMeasure d) =
      ENNReal.ofReal (MeasureTheory.varLpNorm p (gaussianRieszPotential d β f)
        (gaussianMeasure d)) := by
    rw [MeasureTheory.varLpNorm_def,
      MeasureTheory.eVarLpNorm_const hp₀.le hu_memLp.aestronglyMeasurable,
      ENNReal.ofReal_toReal hu_memLp.eLpNorm_lt_top.ne]
  have he_eq_f : MeasureTheory.eLpNorm f (ENNReal.ofReal p₀) (gaussianMeasure d) =
      ENNReal.ofReal (MeasureTheory.varLpNorm p f (gaussianMeasure d)) := by
    rw [MeasureTheory.varLpNorm_def, MeasureTheory.eVarLpNorm_const hp₀.le hf.aestronglyMeasurable,
      ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
  have he_le : MeasureTheory.eLpNorm (gaussianRieszPotential d β f)
      (ENNReal.ofReal p₀) (gaussianMeasure d) ≤
      ENNReal.ofReal C * MeasureTheory.eLpNorm f (ENNReal.ofReal p₀) (gaussianMeasure d) := by
    rw [he_eq_u, he_eq_f, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hu_norm
  exact ⟨hint, hu_memLp, he_le⟩

/-- **Unconditional non-vacuity witness** for `theorem_gaussianRieszPotential_bounded`: for
$d = 1$, $\beta = 1$, non-constant exponent $p(x) = 2 + (1 + \|x\|^2)^{-1} \in [2, 3]$, and
$f \equiv 1$, all hypotheses hold (with $p$ genuinely variable and $\|f\|_{p(\cdot), \gamma_1} = 1$)
and the boundedness conclusion is realized. -/
theorem theorem_gaussianRieszPotential_bounded_nonvacuous :
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    MemPGammaInf p ∧ IsLocalLogHolder Set.univ p ∧
    (∀ x, p x ∈ Set.Icc (2 : ℝ) 3) ∧ (∃ x y, p x ≠ p y) ∧
    MeasureTheory.MemVarLp p f (gaussianMeasure 1) ∧
    MeasureTheory.varLpNorm p f (gaussianMeasure 1) = 1 ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel 1 1 x y * f y) volume) ∧
      MeasureTheory.MemVarLp p (gaussianRieszPotential 1 1 f) (gaussianMeasure 1) ∧
      MeasureTheory.varLpNorm p (gaussianRieszPotential 1 1 f) (gaussianMeasure 1) ≤
        C * MeasureTheory.varLpNorm p f (gaussianMeasure 1) := by
  intro p f
  have hbd : ∀ x : EuclideanSpace ℝ (Fin 1), p x ∈ Set.Icc (2 : ℝ) 3 := by
    intro x
    have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hinv_pos : 0 < (1 + ‖x‖ ^ 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hpγ : MemPGammaInf p := by
    refine memPGammaInf_iff.mpr ⟨2, by norm_num, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h1 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one
    have hdiff : p x - 2 = (1 + ‖x‖ ^ 2)⁻¹ := by dsimp [p]; ring
    rw [hdiff, abs_of_pos (inv_pos.mpr (by linarith)), one_div]
    exact inv_anti₀ hx_pos h1
  have hloc : IsLocalLogHolder Set.univ p := by
    refine isLocalLogHolder_iff.mpr ⟨4, by norm_num, fun x _ y _ ↦ ?_⟩
    have hdx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hdy_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hdiff : p x - p y = (‖y‖ ^ 2 - ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
      dsimp [p]; field_simp [hdx_pos.ne', hdy_pos.ne']; ring
    have htwo_x : 2 * ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have htwo_y : 2 * ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have hsum_le : ‖y‖ + ‖x‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
      have h1x : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have h1y : 1 ≤ 1 + ‖y‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hx_bd : 2 * ‖x‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) :=
        htwo_x.trans (le_mul_of_one_le_right hdx_pos.le h1y)
      have hy_bd : 2 * ‖y‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) :=
        htwo_y.trans (le_mul_of_one_le_left hdy_pos.le h1x)
      linarith
    have hlip : |p x - p y| ≤ ‖x - y‖ := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos hdx_pos hdy_pos)]
      have hsq : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ ‖x - y‖ * (‖y‖ + ‖x‖) := by
        rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
        exact mul_le_mul_of_nonneg_right (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x)
          (add_nonneg (norm_nonneg y) (norm_nonneg x))
      calc |‖y‖ ^ 2 - ‖x‖ ^ 2| / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2))
          ≤ (‖x - y‖ * (‖y‖ + ‖x‖)) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :=
            div_le_div_of_nonneg_right hsq (mul_pos hdx_pos hdy_pos).le
        _ ≤ (‖x - y‖ * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2))) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _))
              (mul_pos hdx_pos hdy_pos).le
        _ = ‖x - y‖ := mul_div_cancel_right₀ _ (mul_pos hdx_pos hdy_pos).ne'
    have hbdd1 : |p x - p y| ≤ 1 := by
      have hpx := hbd x
      have hpy := hbd y
      exact abs_le.mpr ⟨by linarith [hpx.1, hpy.2], by linarith [hpx.2, hpy.1]⟩
    have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / ‖x - y‖) :=
      Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one)
        (le_add_of_nonneg_right (by positivity)))
    rcases le_or_gt 1 ‖x - y‖ with hge | hlt
    · have hexp_lt : Real.exp 1 + 1 / ‖x - y‖ < Real.exp 2 := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        have hdiv : 1 / ‖x - y‖ ≤ 1 := div_le_one_of_le₀ hge (by positivity)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hlog_le2 : Real.log (Real.exp 1 + 1 / ‖x - y‖) ≤ 2 := by
        rw [← Real.log_exp 2]
        exact (Real.log_lt_log (by positivity) hexp_lt).le
      calc |p x - p y| ≤ 1 := hbdd1
        _ ≤ 4 / 2 := by norm_num
        _ ≤ 4 / Real.log (Real.exp 1 + 1 / ‖x - y‖) :=
            div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le2
    · by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, abs_zero]
        rw [sub_self] at hlog_pos
        exact div_nonneg zero_le_four hlog_pos.le
      · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have hinv_gt1 : 1 < 1 / ‖x - y‖ := one_lt_one_div hpos hlt
        have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlog_le : Real.log (Real.exp 1 + 1 / ‖x - y‖) ≤ 4 / ‖x - y‖ := by
          have harg_pos : 0 < Real.exp 1 + 1 / ‖x - y‖ := by
            have := Real.exp_pos 1
            have := one_div_pos.mpr hpos
            linarith
          have h1 := Real.log_le_sub_one_of_pos harg_pos
          have hdiv_ge : 3 ≤ 3 / ‖x - y‖ := by
            rw [le_div_iff₀ hpos]; nlinarith
          have hadd_div : 1 / ‖x - y‖ + 3 / ‖x - y‖ = 4 / ‖x - y‖ := by ring
          linarith
        calc |p x - p y| ≤ ‖x - y‖ := hlip
          _ ≤ 4 / Real.log (Real.exp 1 + 1 / ‖x - y‖) := by
              rw [le_div_iff₀ hlog_pos]
              have h2 := mul_le_mul_of_nonneg_left hlog_le hpos.le
              rwa [mul_div_cancel₀ _ hpos.ne'] at h2
  have hnonconst : ∃ x y, p x ≠ p y := by
    refine ⟨0, WithLp.toLp 2 (fun _ ↦ 1), ?_⟩
    have h0 : p 0 = 3 := by dsimp [p]; norm_num
    have h1_norm : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    have h1 : p (WithLp.toLp 2 (fun _ ↦ 1)) = 2 + 2⁻¹ := by
      dsimp [p]; rw [h1_norm]; norm_num
    linarith
  have hp_meas : Measurable p := (continuous_of_isLocalLogHolder_univ hloc).measurable
  have hp_gm : MeasureTheory.IsBoundedExponent p (gaussianMeasure 1) 2 3 :=
    isBoundedExponent_gaussianMeasure (by norm_num) (by norm_num) hp_meas.aemeasurable hbd
  have hf_mem : MeasureTheory.MemVarLp p f (gaussianMeasure 1) := by
    rw [MeasureTheory.memVarLp_iff_integrable_rpow hp_gm]
    refine ⟨aestronglyMeasurable_const, ?_⟩
    simp [f]
  have hf_mod : MeasureTheory.varLpModular p f (gaussianMeasure 1) = 1 := by
    rw [MeasureTheory.varLpModular_def]
    simp [f]
  have hf_norm : MeasureTheory.varLpNorm p f (gaussianMeasure 1) = 1 :=
    (MeasureTheory.varLpNorm_eq_one_iff_modular_eq_one hp_gm hf_mem).mpr hf_mod
  obtain ⟨C, hC, hmain⟩ :=
    theorem_gaussianRieszPotential_bounded 1 le_rfl (by norm_num) (by norm_num) hpγ hloc hbd
  exact ⟨hpγ, hloc, hbd, hnonconst, hf_mem, hf_norm, C, hC, hmain f hf_mem⟩

end MainTheorem

end Papers.arxiv_2208_11864

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith, "The
   Existence and Uniqueness of Solutions for Kernel-Based System Identification",
   arXiv:2204.08092 (v1), https://arxiv.org/abs/2204.08092. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08092.Defs
public import Papers.arxiv_2204_08092.KernelIntegration
public import Papers.arxiv_2204_08092.StabilityAndRepresenter
public import Papers.arxiv_2204_08092.StepApproximation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuity of Convolution Operators and Existence and Uniqueness of Identification Solutions

Formalization of Theorem 7 (`thm:Lu_bounded`, Continuity of Convolution Operators) and
Corollary 8 (`thm:KRI_existence_uniquenes_solution`, Existence and Uniqueness of Kernel-Based
Impulse Response Identification Solutions) from Section 4 of `arXiv:2204.08092v1`, in both
continuous time ($\mathbb{R}_+$) and discrete time ($\mathbb{Z}_+$), entirely under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2204.08092».contStepKernelVec`,
  `Papers.«arxiv-2204.08092».contStepKernelVec_apply`,
  `Papers.«arxiv-2204.08092».inner_contStepKernelVec`,
  `Papers.«arxiv-2204.08092».inner_contStepKernelVec_inner`: finite step-function kernel
  integral vectors in continuous time (`eqn:f_n`--`eqn:int_gs_vns_inner_fn_g`).
* `Papers.«arxiv-2204.08092».contConvRepresenter`,
  `Papers.«arxiv-2204.08092».continuous_contConvApply`,
  `Papers.«arxiv-2204.08092».contConvIntegrableCLM`,
  `Papers.«arxiv-2204.08092».contConvRepresenter_inner`,
  `Papers.«arxiv-2204.08092».contConvRepresenter_apply`,
  `Papers.«arxiv-2204.08092».contConv_continuous_and_representer`: Theorem 7 (`thm:Lu_bounded`),
  continuous-time case (Case I).
* `Papers.«arxiv-2204.08092».discPartialConvVec`,
  `Papers.«arxiv-2204.08092».discConvRepresenter`,
  `Papers.«arxiv-2204.08092».continuous_discConvApply`,
  `Papers.«arxiv-2204.08092».discConvIntegrableCLM`,
  `Papers.«arxiv-2204.08092».discConvRepresenter_inner`,
  `Papers.«arxiv-2204.08092».discConvRepresenter_apply`,
  `Papers.«arxiv-2204.08092».discConv_continuous_and_representer`: Theorem 7 (`thm:Lu_bounded`),
  discrete-time case (Case II).
* `Papers.«arxiv-2204.08092».existsUnique_discIdentObjective_minimizer`,
  `Papers.«arxiv-2204.08092».existsUnique_discIdentObjective_minimizer_discMercerRKHS`,
  `Papers.«arxiv-2204.08092».existsUnique_contIdentObjective_minimizer`,
  `Papers.«arxiv-2204.08092».existsUnique_contIdentObjective_minimizer_contMercerRKHS`:
  Corollary 8 (`thm:KRI_existence_uniquenes_solution`), strong convexity, existence, uniqueness,
  and closed-form representer characterization of the system-identification minimizer.

## Source correspondence

* `sec_04_ConvolutionContinuity.tex` `\label{thm:Lu_bounded}`: Theorem 7, Case I (`\mathbb{R}_+`)
  and Case II (`\mathbb{Z}_+`) proved at full time-index generality (`\tau \in \mathbb{R}` and
  `\tau \in \mathbb{Z}`), with specializations to `\mathbb{R}_+` and `\mathbb{Z}_+`.
* `sec_04_ConvolutionContinuity.tex` `\label{thm:KRI_existence_uniquenes_solution}`: Corollary 8
  for discrete-time and continuous-time integrable Mercer kernels on general `IsRKHSWithKernel`
  Hilbert spaces and on the canonical spaces `DiscMercerRKHS` and `ContMercerRKHS`.
-/

public section

namespace Papers.arxiv_2204_08092

open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Continuous-time step-function kernel vectors (`eqn:f_n`--`eqn:int_gs_vns_inner_fn_g`) -/

section ContStepKernelVecDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H TimeCont ℝ]

/-- Linear combination of continuous-time kernel interval vectors associated with a finite step
function $S(s) = \sum_{i=1}^M a_i \mathbf{1}_{[\underline{\tau}_i, \bar{\tau}_i]}(s)$. -/
noncomputable def contStepKernelVec (S : ContStepFun) : H :=
  ∑ i : Fin S.numPieces,
    S.coeff i • contKernelIntervalVec H (S.lower i : EReal) (S.upper i : EReal)

end ContStepKernelVecDef

section ContStepKernelVec

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

/-- Unapplied definitional equation for `contStepKernelVec`. -/
theorem contStepKernelVec_def (S : ContStepFun) :
    contStepKernelVec H S =
      ∑ i : Fin S.numPieces,
        S.coeff i • contKernelIntervalVec H (S.lower i : EReal) (S.upper i : EReal) := by
  rfl

/-- Pointwise evaluation of `contStepKernelVec`:
`(contStepKernelVec H S) t = ∫ s : TimeCont, S s * k t s ∂timeContMeasure`. -/
theorem contStepKernelVec_apply (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (S : ContStepFun) (t : TimeCont) :
    (contStepKernelVec H S) t = ∫ s : TimeCont, S s * k t s ∂timeContMeasure := by
  classical
  have hkt : Integrable (fun s : TimeCont ↦ k t s) timeContMeasure :=
    (integrable_kernelSection_of_isContIntegrableKernel hk t).congr
      (Filter.Eventually.of_forall fun s ↦ kernelSection_apply k t s)
  have hterm_int : ∀ i : Fin S.numPieces,
      Integrable (fun s : TimeCont ↦
        (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun _ ↦ S.coeff i) s * k t s) timeContMeasure := fun i ↦ by
    have heq : (fun s : TimeCont ↦
        (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun _ ↦ S.coeff i) s * k t s) =
        (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun s ↦ S.coeff i * k t s) := by
      ext s
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp
    rw [heq]
    exact (hkt.const_mul (S.coeff i)).indicator (measurableSet_contInterval _ _)
  have hterm_eq : ∀ i : Fin S.numPieces,
      S.coeff i * (contKernelIntervalVec H (S.lower i : EReal) (S.upper i : EReal)) t =
        ∫ s : TimeCont,
          (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
            (fun _ ↦ S.coeff i) s * k t s ∂timeContMeasure := fun i ↦ by
    rw [contKernelIntervalVec_apply hH hk,
      ← integral_indicator (measurableSet_contInterval (S.lower i : EReal) (S.upper i : EReal)),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  calc (contStepKernelVec H S) t
      = (RKHS.eval H t) (contStepKernelVec H S) := (RKHS.eval_apply t _).symm
    _ = ∑ i : Fin S.numPieces,
          S.coeff i *
            (contKernelIntervalVec H (S.lower i : EReal) (S.upper i : EReal)) t := by
        rw [contStepKernelVec_def, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, RKHS.eval_apply, smul_eq_mul]
    _ = ∑ i : Fin S.numPieces,
          ∫ s : TimeCont,
            (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
              (fun _ ↦ S.coeff i) s * k t s ∂timeContMeasure :=
        Finset.sum_congr rfl fun i _ ↦ hterm_eq i
    _ = ∫ s : TimeCont,
          ∑ i : Fin S.numPieces,
            (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
              (fun _ ↦ S.coeff i) s * k t s ∂timeContMeasure :=
        (integral_finsetSum Finset.univ fun i _ ↦ hterm_int i).symm
    _ = ∫ s : TimeCont, S s * k t s ∂timeContMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [← Finset.sum_mul, ← ContStepFun.coe_apply]

/-- Commuted pointwise evaluation of `contStepKernelVec`:
`(contStepKernelVec H S) t = ∫ s : TimeCont, k t s * S s ∂timeContMeasure`. -/
theorem contStepKernelVec_apply_comm (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (S : ContStepFun) (t : TimeCont) :
    (contStepKernelVec H S) t = ∫ s : TimeCont, k t s * S s ∂timeContMeasure := by
  rw [contStepKernelVec_apply hH hk]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)

/-- Inner-product integral identity for `contStepKernelVec` against any `g : H`
(`eqn:int_gs_vns_inner_fn_g`):
`⟪contStepKernelVec H S, g⟫_ℝ = ∫ s : TimeCont, g s * S s ∂timeContMeasure`. -/
theorem inner_contStepKernelVec (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (S : ContStepFun) (g : H) :
    ⟪contStepKernelVec H S, g⟫_ℝ = ∫ s : TimeCont, g s * S s ∂timeContMeasure := by
  classical
  have hg : Integrable (g : TimeCont → ℝ) timeContMeasure :=
    integrable_of_mem_rkhs_of_isContIntegrableKernel hH hk g
  have hterm_int : ∀ i : Fin S.numPieces,
      Integrable (fun s : TimeCont ↦
        g s * (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun _ ↦ S.coeff i) s) timeContMeasure := fun i ↦ by
    have heq : (fun s : TimeCont ↦
        g s * (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun _ ↦ S.coeff i) s) =
        (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
          (fun s ↦ S.coeff i * g s) := by
      ext s
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp [mul_comm]
    rw [heq]
    exact (hg.const_mul (S.coeff i)).indicator (measurableSet_contInterval _ _)
  have hterm_eq : ∀ i : Fin S.numPieces,
      S.coeff i * ⟪contKernelIntervalVec H (S.lower i : EReal) (S.upper i : EReal), g⟫_ℝ =
        ∫ s : TimeCont,
          g s * (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
            (fun _ ↦ S.coeff i) s ∂timeContMeasure := fun i ↦ by
    rw [inner_contKernelIntervalVec hH hk,
      ← integral_indicator (measurableSet_contInterval (S.lower i : EReal) (S.upper i : EReal)),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [mul_comm]
  calc ⟪contStepKernelVec H S, g⟫_ℝ
      = ∑ i : Fin S.numPieces,
          S.coeff i *
            ⟪contKernelIntervalVec H (S.lower i : EReal) (S.upper i : EReal), g⟫_ℝ := by
        rw [contStepKernelVec_def, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
    _ = ∑ i : Fin S.numPieces,
          ∫ s : TimeCont,
            g s * (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
              (fun _ ↦ S.coeff i) s ∂timeContMeasure :=
        Finset.sum_congr rfl fun i _ ↦ hterm_eq i
    _ = ∫ s : TimeCont,
          ∑ i : Fin S.numPieces,
            g s * (contInterval (S.lower i : EReal) (S.upper i : EReal)).indicator
              (fun _ ↦ S.coeff i) s ∂timeContMeasure :=
        (integral_finsetSum Finset.univ fun i _ ↦ hterm_int i).symm
    _ = ∫ s : TimeCont, g s * S s ∂timeContMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, ← ContStepFun.coe_apply]

/-- Mutual inner product of two `contStepKernelVec` elements as a product integral over
$\mathbb{R}_+ \times \mathbb{R}_+$. -/
theorem inner_contStepKernelVec_inner (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (S₁ S₂ : ContStepFun) :
    ⟪contStepKernelVec H S₁, contStepKernelVec H S₂⟫_ℝ =
      ∫ p : TimeCont × TimeCont, S₁ p.1 * k p.1 p.2 * S₂ p.2
        ∂(timeContMeasure.prod timeContMeasure) := by
  classical
  have hk_int : Integrable (Function.uncurry k) (timeContMeasure.prod timeContMeasure) :=
    (isContIntegrableKernel_iff.mp hk).2
  let I₁ : Fin S₁.numPieces → Set TimeCont := fun i ↦
    contInterval (S₁.lower i : EReal) (S₁.upper i : EReal)
  let I₂ : Fin S₂.numPieces → Set TimeCont := fun j ↦
    contInterval (S₂.lower j : EReal) (S₂.upper j : EReal)
  let term : Fin S₁.numPieces → Fin S₂.numPieces → TimeCont × TimeCont → ℝ := fun i j p ↦
    (I₁ i).indicator (fun _ ↦ S₁.coeff i) p.1 * k p.1 p.2 *
      (I₂ j).indicator (fun _ ↦ S₂.coeff j) p.2
  have hterm_int : ∀ i j, Integrable (term i j) (timeContMeasure.prod timeContMeasure) := by
    intro i j
    have heq : term i j = (I₁ i ×ˢ I₂ j).indicator
        (fun p : TimeCont × TimeCont ↦ (S₁.coeff i * S₂.coeff j) * Function.uncurry k p) := by
      ext ⟨p1, p2⟩
      dsimp only [term]
      by_cases h1 : p1 ∈ I₁ i <;> by_cases h2 : p2 ∈ I₂ j
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (Set.mk_mem_prod h1 h2), Function.uncurry_apply_pair]
        ring
      · have hp : (p1, p2) ∉ I₁ i ×ˢ I₂ j := fun hp ↦ h2 hp.2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hp]
        simp
      · have hp : (p1, p2) ∉ I₁ i ×ˢ I₂ j := fun hp ↦ h1 hp.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem hp]
        simp
      · have hp : (p1, p2) ∉ I₁ i ×ˢ I₂ j := fun hp ↦ h1 hp.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hp]
        simp
    rw [heq]
    exact (hk_int.const_mul (S₁.coeff i * S₂.coeff j)).indicator
      ((measurableSet_contInterval _ _).prod (measurableSet_contInterval _ _))
  have hterm_eq : ∀ i j,
      S₁.coeff i * (S₂.coeff j *
        ⟪contKernelIntervalVec H (S₁.lower i : EReal) (S₁.upper i : EReal),
          contKernelIntervalVec H (S₂.lower j : EReal) (S₂.upper j : EReal)⟫_ℝ) =
        ∫ p : TimeCont × TimeCont, term i j p ∂(timeContMeasure.prod timeContMeasure) := by
    intro i j
    rw [inner_contKernelIntervalVec_inner_eq_prod hH hk,
      ← integral_indicator
        ((measurableSet_contInterval _ _).prod (measurableSet_contInterval _ _)),
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [term]
    by_cases h1 : p.1 ∈ I₁ i <;> by_cases h2 : p.2 ∈ I₂ j
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem (Set.mk_mem_prod h1 h2)]
      ring
    · have hp : p ∉ I₁ i ×ˢ I₂ j := fun hp ↦ h2 hp.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hp]
      simp
    · have hp : p ∉ I₁ i ×ˢ I₂ j := fun hp ↦ h1 hp.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem hp]
      simp
    · have hp : p ∉ I₁ i ×ˢ I₂ j := fun hp ↦ h1 hp.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hp]
      simp
  calc ⟪contStepKernelVec H S₁, contStepKernelVec H S₂⟫_ℝ
      = ∑ i : Fin S₁.numPieces, ∑ j : Fin S₂.numPieces,
          S₁.coeff i * (S₂.coeff j *
            ⟪contKernelIntervalVec H (S₁.lower i : EReal) (S₁.upper i : EReal),
              contKernelIntervalVec H (S₂.lower j : EReal) (S₂.upper j : EReal)⟫_ℝ) := by
        rw [contStepKernelVec_def, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [contStepKernelVec_def, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
    _ = ∑ i : Fin S₁.numPieces, ∑ j : Fin S₂.numPieces,
          ∫ p : TimeCont × TimeCont, term i j p ∂(timeContMeasure.prod timeContMeasure) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm_eq i j
    _ = ∑ i : Fin S₁.numPieces,
          ∫ p : TimeCont × TimeCont, ∑ j : Fin S₂.numPieces, term i j p
            ∂(timeContMeasure.prod timeContMeasure) :=
        Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j).symm
    _ = ∫ p : TimeCont × TimeCont,
          ∑ i : Fin S₁.numPieces, ∑ j : Fin S₂.numPieces, term i j p
            ∂(timeContMeasure.prod timeContMeasure) :=
        (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j).symm
    _ = ∫ p : TimeCont × TimeCont, S₁ p.1 * k p.1 p.2 * S₂ p.2
          ∂(timeContMeasure.prod timeContMeasure) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only [term]
        have hsum_j : ∀ i : Fin S₁.numPieces,
            (∑ j : Fin S₂.numPieces,
              (I₁ i).indicator (fun _ ↦ S₁.coeff i) p.1 * k p.1 p.2 *
                (I₂ j).indicator (fun _ ↦ S₂.coeff j) p.2) =
              (I₁ i).indicator (fun _ ↦ S₁.coeff i) p.1 * k p.1 p.2 * S₂ p.2 := fun i ↦ by
          rw [← Finset.mul_sum, ← ContStepFun.coe_apply]
        simp_rw [hsum_j]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← ContStepFun.coe_apply]

end ContStepKernelVec

/-! ### Theorem 7 (`thm:Lu_bounded`), Case I: Continuous-time ($\mathbb{R}_+$) -/

section ContConvolutionContinuity

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

private theorem abs_lp_top_apply_le' {ι : Type*} (u : lp (fun _ : ι ↦ ℝ) ⊤) (j : ι) :
    |u j| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) u j

/-- **Continuous-Time Existential Riesz Representer (`thm:Lu_bounded`, Case I)**:
for an integrable continuous-time Mercer kernel `k`, complete RKHS `H` with kernel `k`,
input `u ∈ L^∞(ℝ)`, and evaluation time `tau : ℝ`, there exists `φ ∈ H` representing
`contConvApply u tau` via `contConvApply u tau g = ⟪φ, g⟫_ℝ` and satisfying the section
formula `φ t = ∫ s : TimeCont, k t s * u (tau - s.1) ∂timeContMeasure`. -/
theorem exists_contConvRepresenter (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    ∃ φ : H,
      (∀ g : H, contConvApply u tau g = ⟪φ, g⟫_ℝ) ∧
        ∀ t : TimeCont,
          φ t = contConvApply u tau (kernelSection k t) ∧
            φ t = ∫ s : TimeCont, k t s * u (tau - s.1) ∂timeContMeasure := by
  have hk_int : Integrable (Function.uncurry k) (timeContMeasure.prod timeContMeasure) :=
    (isContIntegrableKernel_iff.mp hk).2
  have hk_abs : Integrable (fun p : TimeCont × TimeCont ↦ |k p.1 p.2|)
      (timeContMeasure.prod timeContMeasure) :=
    hk_int.norm.congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only
      rw [Real.norm_eq_abs]
      rfl)
  let μ₂ : Measure (TimeCont × TimeCont) := timeContMeasure.prod timeContMeasure
  let v : TimeCont → ℝ := fun s ↦ u (tau - s.1)
  have hv_meas : AEStronglyMeasurable v timeContMeasure :=
    (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_timeCont tau)
  have hv_bd : ∀ᵐ s : TimeCont ∂timeContMeasure, |v s| ≤ ‖u‖ :=
    ae_abs_lp_top_sub_le u tau
  obtain ⟨vn, hvn_bd, hvn_ae⟩ := exists_contStepFun_seq_shift u tau
  let f : ℕ → H := fun n ↦ contStepKernelVec H (vn n)
  have hv1_meas : AEStronglyMeasurable (fun p : TimeCont × TimeCont ↦ v p.1) μ₂ :=
    hv_meas.comp_fst
  have hv2_meas : AEStronglyMeasurable (fun p : TimeCont × TimeCont ↦ v p.2) μ₂ :=
    hv_meas.comp_snd
  have hk_meas : AEStronglyMeasurable (fun p : TimeCont × TimeCont ↦ k p.1 p.2) μ₂ :=
    hk_int.aestronglyMeasurable
  have hvn1_meas : ∀ n : ℕ, AEStronglyMeasurable (fun p : TimeCont × TimeCont ↦ vn n p.1) μ₂ :=
    fun n ↦ (vn n).measurable.aestronglyMeasurable.comp_fst
  have hvn2_meas : ∀ n : ℕ, AEStronglyMeasurable (fun p : TimeCont × TimeCont ↦ vn n p.2) μ₂ :=
    fun n ↦ (vn n).measurable.aestronglyMeasurable.comp_snd
  have hv1_bd : ∀ᵐ p : TimeCont × TimeCont ∂μ₂, |v p.1| ≤ ‖u‖ :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hv_bd
  have hv2_bd : ∀ᵐ p : TimeCont × TimeCont ∂μ₂, |v p.2| ≤ ‖u‖ :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hv_bd
  have hvn1_ae : ∀ᵐ p : TimeCont × TimeCont ∂μ₂,
      Tendsto (fun n : ℕ ↦ vn n p.1) atTop (𝓝 (v p.1)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hvn_ae
  have hvn2_ae : ∀ᵐ p : TimeCont × TimeCont ∂μ₂,
      Tendsto (fun m : ℕ ↦ vn m p.2) atTop (𝓝 (v p.2)) :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hvn_ae
  let l : ℝ := ∫ p : TimeCont × TimeCont, v p.1 * k p.1 p.2 * v p.2 ∂μ₂
  let l_n : ℕ → ℝ := fun n ↦ ∫ p : TimeCont × TimeCont, vn n p.1 * k p.1 p.2 * v p.2 ∂μ₂
  have hln_int : ∀ n : ℕ,
      Integrable (fun p : TimeCont × TimeCont ↦ vn n p.1 * k p.1 p.2 * v p.2) μ₂ := by
    intro n
    refine (hk_abs.const_mul (‖u‖ ^ 2)).mono' (((hvn1_meas n).mul hk_meas).mul hv2_meas) ?_
    filter_upwards [hv2_bd] with p hp2
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |vn n p.1| * |k p.1 p.2| * |v p.2|
        ≤ ‖u‖ * |k p.1 p.2| * ‖u‖ := by
          gcongr
          exact hvn_bd n p.1
      _ = ‖u‖ ^ 2 * |k p.1 p.2| := by ring
  have hln_tend : Tendsto l_n atTop (𝓝 l) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p : TimeCont × TimeCont ↦ ‖u‖ ^ 2 * |k p.1 p.2|)
      (fun n ↦ (hln_int n).aestronglyMeasurable) (hk_abs.const_mul (‖u‖ ^ 2))
      (fun n ↦ ?_) ?_
    · filter_upwards [hv2_bd] with p hp2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |vn n p.1| * |k p.1 p.2| * |v p.2|
          ≤ ‖u‖ * |k p.1 p.2| * ‖u‖ := by
            gcongr
            exact hvn_bd n p.1
        _ = ‖u‖ ^ 2 * |k p.1 p.2| := by ring
    · filter_upwards [hvn1_ae] with p hp1
      exact (hp1.mul_const (k p.1 p.2)).mul_const (v p.2)
  let tailErr : ℕ → ℝ := fun m ↦
    ‖u‖ * ∫ p : TimeCont × TimeCont, |k p.1 p.2 * (vn m p.2 - v p.2)| ∂μ₂
  have htail_int : ∀ m : ℕ,
      Integrable (fun p : TimeCont × TimeCont ↦ |k p.1 p.2 * (vn m p.2 - v p.2)|) μ₂ := by
    intro m
    refine (hk_abs.const_mul (2 * ‖u‖)).mono'
      ((hk_meas.mul ((hvn2_meas m).sub hv2_meas)).norm) ?_
    filter_upwards [hv2_bd] with p hp2
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    calc |k p.1 p.2| * |vn m p.2 - v p.2|
        ≤ |k p.1 p.2| * (|vn m p.2| + |v p.2|) := by
          gcongr
          exact abs_sub _ _
      _ ≤ |k p.1 p.2| * (‖u‖ + ‖u‖) := by
          gcongr
          exact hvn_bd m p.2
      _ = 2 * ‖u‖ * |k p.1 p.2| := by ring
  have htail_tend : Tendsto tailErr atTop (𝓝 0) := by
    have hzero : (‖u‖ * ∫ p : TimeCont × TimeCont, (0 : ℝ) ∂μ₂) = 0 := by simp
    rw [← hzero]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun p : TimeCont × TimeCont ↦ 2 * ‖u‖ * |k p.1 p.2|)
      (fun m ↦ (htail_int m).aestronglyMeasurable) (hk_abs.const_mul (2 * ‖u‖))
      (fun m ↦ ?_) ?_
    · filter_upwards [hv2_bd] with p hp2
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      calc |k p.1 p.2| * |vn m p.2 - v p.2|
          ≤ |k p.1 p.2| * (|vn m p.2| + |v p.2|) := by
            gcongr
            exact abs_sub _ _
        _ ≤ |k p.1 p.2| * (‖u‖ + ‖u‖) := by
            gcongr
            exact hvn_bd m p.2
        _ = 2 * ‖u‖ * |k p.1 p.2| := by ring
    · filter_upwards [hvn2_ae] with p hp2
      have h0 : Tendsto (fun m : ℕ ↦ |k p.1 p.2 * (vn m p.2 - v p.2)|) atTop
          (𝓝 |k p.1 p.2 * (v p.2 - v p.2)|) :=
        ((tendsto_const_nhds.mul (hp2.sub tendsto_const_nhds)).abs)
      simpa only [sub_self, mul_zero, abs_zero] using h0
  have hlnm_int : ∀ n m : ℕ,
      Integrable (fun p : TimeCont × TimeCont ↦ vn n p.1 * k p.1 p.2 * vn m p.2) μ₂ := by
    intro n m
    refine (hk_abs.const_mul (‖u‖ ^ 2)).mono' (((hvn1_meas n).mul hk_meas).mul (hvn2_meas m)) ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |vn n p.1| * |k p.1 p.2| * |vn m p.2|
        ≤ ‖u‖ * |k p.1 p.2| * ‖u‖ := by
          gcongr
          · exact hvn_bd n p.1
          · exact hvn_bd m p.2
      _ = ‖u‖ ^ 2 * |k p.1 p.2| := by ring
  have hdiff_bound : ∀ n m : ℕ, |⟪f n, f m⟫_ℝ - l_n n| ≤ tailErr m := by
    intro n m
    have hinner_eq : ⟪f n, f m⟫_ℝ =
        ∫ p : TimeCont × TimeCont, vn n p.1 * k p.1 p.2 * vn m p.2 ∂μ₂ :=
      inner_contStepKernelVec_inner hH hk (vn n) (vn m)
    have hsub_eq : ⟪f n, f m⟫_ℝ - l_n n =
        ∫ p : TimeCont × TimeCont, vn n p.1 * k p.1 p.2 * (vn m p.2 - v p.2) ∂μ₂ := by
      rw [hinner_eq, ← integral_sub (hlnm_int n m) (hln_int n)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      ring
    have habs_int :
        Integrable (fun p : TimeCont × TimeCont ↦
          |vn n p.1 * k p.1 p.2 * (vn m p.2 - v p.2)|) μ₂ := by
      refine ((hlnm_int n m).sub (hln_int n)).norm.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [Pi.sub_apply, Real.norm_eq_abs]
      congr 1
      ring
    rw [hsub_eq]
    calc |∫ p : TimeCont × TimeCont, vn n p.1 * k p.1 p.2 * (vn m p.2 - v p.2) ∂μ₂|
        ≤ ∫ p : TimeCont × TimeCont, |vn n p.1 * k p.1 p.2 * (vn m p.2 - v p.2)| ∂μ₂ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun p : TimeCont × TimeCont ↦ vn n p.1 * k p.1 p.2 * (vn m p.2 - v p.2))
      _ ≤ ∫ p : TimeCont × TimeCont, ‖u‖ * |k p.1 p.2 * (vn m p.2 - v p.2)| ∂μ₂ := by
          refine integral_mono habs_int ((htail_int m).const_mul ‖u‖) fun p ↦ ?_
          rw [mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_right (hvn_bd n p.1) (abs_nonneg _)
      _ = tailErr m := integral_const_mul _ _
  have hf_cauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε8 : 0 < ε ^ 2 / 8 := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hln_tend) (ε ^ 2 / 8) hε8
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε ^ 2 / 8) hε8
    refine ⟨max N₁ M₁, fun m hm n hn ↦ ?_⟩
    have hquad : ∀ a b : ℕ, max N₁ M₁ ≤ a → max N₁ M₁ ≤ b → |⟪f a, f b⟫_ℝ - l| < ε ^ 2 / 4 := by
      intro a b ha hb
      have ha1 : |l_n a - l| < ε ^ 2 / 8 := by
        simpa only [Real.dist_eq] using hN₁ a ((le_max_left N₁ M₁).trans ha)
      have hb1 : tailErr b < ε ^ 2 / 8 := by
        have hlt := hM₁ b ((le_max_right N₁ M₁).trans hb)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (mul_nonneg (norm_nonneg u) (integral_nonneg fun _ ↦ abs_nonneg _))] at hlt
        exact hlt
      calc |⟪f a, f b⟫_ℝ - l|
          = |(⟪f a, f b⟫_ℝ - l_n a) + (l_n a - l)| := by ring_nf
        _ ≤ |⟪f a, f b⟫_ℝ - l_n a| + |l_n a - l| := abs_add_le _ _
        _ ≤ tailErr b + |l_n a - l| := add_le_add (hdiff_bound a b) le_rfl
        _ < ε ^ 2 / 8 + ε ^ 2 / 8 := add_lt_add hb1 ha1
        _ = ε ^ 2 / 4 := by ring
    have hnn := abs_lt.mp (hquad n n hn hn)
    have hmn := abs_lt.mp (hquad m n hm hn)
    have hmm := abs_lt.mp (hquad m m hm hm)
    rw [real_inner_self_eq_norm_sq] at hnn hmm
    have hnorm_sq : ‖f m - f n‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_sq_real]
      linarith
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hnorm_sq
  obtain ⟨φ, hf_tend⟩ := cauchySeq_tendsto_of_complete hf_cauchy
  have hinner_rep : ∀ g : H, contConvApply u tau g = ⟪φ, g⟫_ℝ := by
    intro g
    have hg : Integrable (g : TimeCont → ℝ) timeContMeasure :=
      integrable_of_mem_rkhs_of_isContIntegrableKernel hH hk g
    have h1 : Tendsto (fun n : ℕ ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 ⟪φ, g⟫_ℝ) :=
      ((Continuous.inner continuous_id continuous_const).continuousAt.tendsto).comp hf_tend
    have h2 : Tendsto (fun n : ℕ ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 (contConvApply u tau g)) := by
      have hEq : (fun n : ℕ ↦ ⟪f n, g⟫_ℝ) =
          fun n : ℕ ↦ ∫ s : TimeCont, g s * vn n s ∂timeContMeasure := by
        ext n
        exact inner_contStepKernelVec hH hk (vn n) g
      rw [hEq, contConvApply_def]
      refine tendsto_integral_of_dominated_convergence (fun s : TimeCont ↦ ‖u‖ * |g s|)
        (fun n ↦ ?_) (hg.abs.const_mul ‖u‖) (fun n ↦ ?_) ?_
      · exact hg.aestronglyMeasurable.mul (vn n).measurable.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm ‖u‖]
        exact mul_le_mul_of_nonneg_left (hvn_bd n s) (abs_nonneg _)
      · filter_upwards [hvn_ae] with s hs
        exact tendsto_const_nhds.mul hs
    exact (tendsto_nhds_unique h1 h2).symm
  refine ⟨φ, hinner_rep, fun t ↦ ?_⟩
  have hkt_eq : φ t = contConvApply u tau (kernelSection k t) := by
    have hrep : φ t = ⟪φ, RKHS.kerFun H t 1⟫_ℝ := by simp
    rw [hrep, ← hinner_rep (RKHS.kerFun H t 1)]
    change contConvApply u tau (RKHS.kerFun H t 1 : TimeCont → ℝ) =
      contConvApply u tau (kernelSection k t)
    rw [hH.kerFun_one_coe t]
  refine ⟨hkt_eq, ?_⟩
  rw [hkt_eq, contConvApply_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [kernelSection_apply]

/-- Canonical Riesz representer $\varphi_\tau^{(u)} \in H$ of the continuous-time convolution
functional $\mathrm{L}_\tau^u : H \to \mathbb{R}$. -/
noncomputable def contConvRepresenter (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) : H :=
  (exists_contConvRepresenter hH hk u tau).choose

/-- Riesz representation identity (`eqn:int_gs_vs_inner_fg`):
`contConvApply u tau g = ⟪contConvRepresenter hH hk u tau, g⟫_ℝ` for every `g : H`. -/
theorem contConvRepresenter_inner (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) (g : H) :
    contConvApply u tau g = ⟪contConvRepresenter hH hk u tau, g⟫_ℝ :=
  (exists_contConvRepresenter hH hk u tau).choose_spec.1 g

/-- Uniqueness of the continuous-time convolution representer $\varphi_\tau^{(u)}$. -/
theorem eq_contConvRepresenter_of_forall_inner (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) {φ : H}
    (hφ : ∀ g : H, contConvApply u tau g = ⟪φ, g⟫_ℝ) :
    φ = contConvRepresenter hH hk u tau := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [← hφ g, contConvRepresenter_inner hH hk u tau g]

/-- Continuity (boundedness) of the continuous-time convolution operator $\mathrm{L}_\tau^u$ on
any complete RKHS with an integrable continuous-time Mercer kernel (`thm:Lu_bounded`, Case I). -/
theorem continuous_contConvApply (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    Continuous (fun g : H ↦ contConvApply u tau g) := by
  have hEq : (fun g : H ↦ contConvApply u tau g) =
      fun g : H ↦ ⟪contConvRepresenter hH hk u tau, g⟫_ℝ :=
    funext (contConvRepresenter_inner hH hk u tau)
  rw [hEq]
  exact Continuous.inner continuous_const continuous_id

/-- Bundled continuous linear functional $\mathrm{L}_\tau^u : H \to_L \mathbb{R}$ for an
integrable continuous-time Mercer kernel. -/
noncomputable def contConvIntegrableCLM (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    H →L[ℝ] ℝ :=
  contConvRKHSCLM hk.isContStableKernel hH u tau (continuous_contConvApply hH hk u tau)

/-- Evaluation of `contConvIntegrableCLM` at `g : H`. -/
@[simp]
theorem contConvIntegrableCLM_apply (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) (g : H) :
    contConvIntegrableCLM hH hk u tau g = contConvApply u tau g :=
  contConvRKHSCLM_apply hk.isContStableKernel hH u tau
    (continuous_contConvApply hH hk u tau) g

/-- Equality between `contConvIntegrableCLM` and `innerSL ℝ` applied to
`contConvRepresenter`. -/
theorem contConvIntegrableCLM_eq_innerSL (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    contConvIntegrableCLM hH hk u tau = innerSL ℝ (contConvRepresenter hH hk u tau) := by
  ext g
  rw [contConvIntegrableCLM_apply, innerSL_apply_apply, contConvRepresenter_inner]

/-- Pointwise section identity (`eqn:phiu_tau_t`, first equality, continuous time):
`contConvRepresenter hH hk u tau t = contConvApply u tau (kernelSection k t)`. -/
theorem contConvRepresenter_apply_eq_conv (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ)
    (t : TimeCont) :
    contConvRepresenter hH hk u tau t = contConvApply u tau (kernelSection k t) :=
  ((exists_contConvRepresenter hH hk u tau).choose_spec.2 t).1

/-- Pointwise integral identity (`eqn:phiu_tau_t`, second equality, continuous time):
`contConvRepresenter hH hk u tau t = ∫ s : TimeCont, k t s * u (tau - s.1) ∂timeContMeasure`. -/
@[simp]
theorem contConvRepresenter_apply (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) (t : TimeCont) :
    contConvRepresenter hH hk u tau t =
      ∫ s : TimeCont, k t s * u (tau - s.1) ∂timeContMeasure :=
  ((exists_contConvRepresenter hH hk u tau).choose_spec.2 t).2

/-- **Continuity and Riesz Representation of Continuous-Time Convolution (`thm:Lu_bounded`,
Case I: $\mathbb{R}_+$)** for arbitrary evaluation instant $\tau \in \mathbb{R}$. -/
theorem contConv_continuous_and_representer (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    Continuous (fun g : H ↦ contConvApply u tau g) ∧
      ∃! φ : H,
        (∀ g : H, contConvApply u tau g = ⟪φ, g⟫_ℝ) ∧
          ∀ t : TimeCont,
            φ t = contConvApply u tau (kernelSection k t) ∧
              φ t = ∫ s : TimeCont, k t s * u (tau - s.1) ∂timeContMeasure := by
  refine ⟨continuous_contConvApply hH hk u tau, contConvRepresenter hH hk u tau,
    ⟨contConvRepresenter_inner hH hk u tau, fun t ↦
      ⟨contConvRepresenter_apply_eq_conv hH hk u tau t,
        contConvRepresenter_apply hH hk u tau t⟩⟩,
    fun φ ⟨hinner, _⟩ ↦ eq_contConvRepresenter_of_forall_inner hH hk u tau hinner⟩

/-- Specialization of continuous-time convolution continuity and Riesz representation to
$\tau \in \mathbb{R}_+$. -/
theorem contConv_continuous_and_representer_timeCont (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : TimeCont) :
    Continuous (fun g : H ↦ contConvApply u tau.1 g) ∧
      ∃! φ : H,
        (∀ g : H, contConvApply u tau.1 g = ⟪φ, g⟫_ℝ) ∧
          ∀ t : TimeCont,
            φ t = contConvApply u tau.1 (kernelSection k t) ∧
              φ t = ∫ s : TimeCont, k t s * u (tau.1 - s.1) ∂timeContMeasure :=
  contConv_continuous_and_representer hH hk u tau.1

end ContConvolutionContinuity

/-- Specialization of continuous-time convolution continuity and Riesz representation to
`ContMercerRKHS`. -/
theorem contConv_continuous_and_representer_contMercerRKHS {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) (u : Lp ℝ ⊤ (volume : Measure ℝ)) (tau : ℝ) :
    let hkM := (isContIntegrableKernel_iff.mp hk).1
    let : RKHS ℝ (ContMercerRKHS hkM) TimeCont ℝ := hkM.matrixPosSemidef.rkhs
    Continuous (fun g : ContMercerRKHS hkM ↦ contConvApply u tau g) ∧
      ∃! φ : ContMercerRKHS hkM,
        (∀ g : ContMercerRKHS hkM, contConvApply u tau g = ⟪φ, g⟫_ℝ) ∧
          ∀ t : TimeCont,
            φ t = contConvApply u tau (kernelSection k t) ∧
              φ t = ∫ s : TimeCont, k t s * u (tau - s.1) ∂timeContMeasure := by
  intro hkM _
  exact contConv_continuous_and_representer
    (isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef) hk u tau

/-! ### Theorem 7 (`thm:Lu_bounded`), Case II: Discrete-time ($\mathbb{Z}_+$) -/

section DiscPartialConvVec

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ℕ ℝ]

/-- Finite partial sum $f_n = \sum_{s=0}^n u_{\tau - s} \mathbb{k}(\cdot, s) \in H$ used for
discrete-time convolution continuity (`thm:Lu_bounded`, Case II). -/
noncomputable def discPartialConvVec (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (n : ℕ) : H :=
  ∑ s ∈ Finset.range (n + 1), u (tau - (s : ℤ)) • RKHS.kerFun H s 1

/-- Unapplied definitional equation for `discPartialConvVec`. -/
theorem discPartialConvVec_def (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (n : ℕ) :
    discPartialConvVec H u tau n =
      ∑ s ∈ Finset.range (n + 1), u (tau - (s : ℤ)) • RKHS.kerFun H s 1 := by
  rfl

end DiscPartialConvVec

section DiscConvolutionContinuity

variable {k : ℕ → ℕ → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]

/-- Pointwise evaluation of `discPartialConvVec`:
`(discPartialConvVec H u tau n) t = ∑ s ∈ Finset.range (n + 1), k t s * u (tau - (s : ℤ))`. -/
theorem discPartialConvVec_apply (hH : IsRKHSWithKernel H k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (n t : ℕ) :
    (discPartialConvVec H u tau n) t =
      ∑ s ∈ Finset.range (n + 1), k t s * u (tau - (s : ℤ)) := by
  calc (discPartialConvVec H u tau n) t
      = (RKHS.eval H t) (discPartialConvVec H u tau n) := (RKHS.eval_apply t _).symm
    _ = ∑ s ∈ Finset.range (n + 1), u (tau - (s : ℤ)) * k t s := by
        rw [discPartialConvVec_def, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_smul, RKHS.eval_apply, smul_eq_mul, hH.kerFun_one_apply s t, hH.symm s t]
    _ = ∑ s ∈ Finset.range (n + 1), k t s * u (tau - (s : ℤ)) :=
        Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Inner-product identity for `discPartialConvVec` against any `g : H`:
`⟪discPartialConvVec H u tau n, g⟫_ℝ = ∑ s ∈ Finset.range (n + 1), g s * u (tau - (s : ℤ))`. -/
theorem inner_discPartialConvVec (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (n : ℕ) (g : H) :
    ⟪discPartialConvVec H u tau n, g⟫_ℝ =
      ∑ s ∈ Finset.range (n + 1), g s * u (tau - (s : ℤ)) := by
  rw [discPartialConvVec_def, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm]
  simp [mul_comm]

/-- **Discrete-Time Existential Riesz Representer (`thm:Lu_bounded`, Case II)**:
for an integrable discrete-time Mercer kernel `k`, complete RKHS `H` with kernel `k`,
input `u ∈ ℓ^∞(ℤ)`, and evaluation time `tau : ℤ`, there exists `φ ∈ H` representing
`discConvApply u tau` via `discConvApply u tau g = ⟪φ, g⟫_ℝ` and satisfying the section
formula `φ t = ∑' s : ℕ, k t s * u (tau - (s : ℤ))`. -/
theorem exists_discConvRepresenter (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) :
    ∃ φ : H,
      (∀ g : H, discConvApply u tau g = ⟪φ, g⟫_ℝ) ∧
        ∀ t : ℕ,
          φ t = discConvApply u tau (kernelSection k t) ∧
            φ t = ∑' s : ℕ, k t s * u (tau - (s : ℤ)) := by
  have hk_sum : Summable (Function.uncurry k) := (isDiscIntegrableKernel_iff.mp hk).2
  have hk_abs : Summable (fun p : ℕ × ℕ ↦ |k p.1 p.2|) := hk_sum.abs
  let f : ℕ → H := fun n ↦ discPartialConvVec H u tau n
  have hf_cauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε ^ 2 / (‖u‖ ^ 2 + 1) := by positivity
    obtain ⟨F₀, hF₀⟩ := (summable_iff_vanishing_norm.mp hk_abs) (ε ^ 2 / (‖u‖ ^ 2 + 1)) hδ
    let N : ℕ := F₀.sup (fun p ↦ max p.1 p.2) + 1
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    let I : Finset ℕ := Finset.Ico (m + 1) (n + 1)
    have hdiff : f n - f m =
        ∑ s ∈ I, u (tau - (s : ℤ)) • RKHS.kerFun H s 1 := by
      dsimp only [f, I]
      simp only [discPartialConvVec_def]
      exact (Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hmn)).symm
    have hdisj : Disjoint (I ×ˢ I) F₀ := by
      rw [Finset.disjoint_left]
      intro ⟨s, t⟩ hst hp0
      have hsI : s ∈ I := (Finset.mem_product.mp hst).1
      have hs_ge : N + 1 ≤ s := by
        have := (Finset.mem_Ico.mp hsI).1
        omega
      have hs_le : s ≤ F₀.sup (fun p : ℕ × ℕ ↦ max p.1 p.2) :=
        (le_max_left s t).trans (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hp0)
      omega
    have hnorm_sq : ‖f n - f m‖ ^ 2 < ε ^ 2 := by
      rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hH.inner_kerFun_one]
      calc ∑ s ∈ I, ∑ t ∈ I, u (tau - (s : ℤ)) * (u (tau - (t : ℤ)) * k s t)
          ≤ ∑ s ∈ I, ∑ t ∈ I, ‖u‖ ^ 2 * |k s t| := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
            calc u (tau - (s : ℤ)) * (u (tau - (t : ℤ)) * k s t)
                ≤ |u (tau - (s : ℤ)) * (u (tau - (t : ℤ)) * k s t)| := le_abs_self _
              _ = |u (tau - (s : ℤ))| * |u (tau - (t : ℤ))| * |k s t| := by
                  rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ ‖u‖ * ‖u‖ * |k s t| := by
                  gcongr
                  · exact abs_lp_top_apply_le' u _
                  · exact abs_lp_top_apply_le' u _
              _ = ‖u‖ ^ 2 * |k s t| := by ring
        _ = ‖u‖ ^ 2 * ∑ p ∈ I ×ˢ I, |k p.1 p.2| := by
            simp_rw [← Finset.mul_sum]
            rw [(Finset.sum_product' I I (fun s t ↦ |k s t|)).symm]
        _ ≤ ‖u‖ ^ 2 * ‖∑ p ∈ I ×ˢ I, |k p.1 p.2|‖ :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ ‖u‖ ^ 2 * (ε ^ 2 / (‖u‖ ^ 2 + 1)) := by
            gcongr
            exact (hF₀ (I ×ˢ I) hdisj).le
        _ < (‖u‖ ^ 2 + 1) * (ε ^ 2 / (‖u‖ ^ 2 + 1)) := by
            gcongr
            linarith
        _ = ε ^ 2 := by
            have hne : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
            field_simp
    rw [dist_eq_norm, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hnorm_sq
  obtain ⟨φ, hf_tend⟩ := cauchySeq_tendsto_of_complete hf_cauchy
  have hinner_rep : ∀ g : H, discConvApply u tau g = ⟪φ, g⟫_ℝ := by
    intro g
    have hg : Summable (g : ℕ → ℝ) :=
      summable_of_mem_rkhs_of_isDiscIntegrableKernel hH hk g
    have hmul : Summable (fun s : ℕ ↦ g s * u (tau - (s : ℤ))) :=
      summable_mul_shift_of_summable u tau hg
    have h1 : Tendsto (fun n : ℕ ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 ⟪φ, g⟫_ℝ) :=
      ((Continuous.inner continuous_id continuous_const).continuousAt.tendsto).comp hf_tend
    have h2 : Tendsto (fun n : ℕ ↦ ⟪f n, g⟫_ℝ) atTop (𝓝 (discConvApply u tau g)) := by
      have hEq : (fun n : ℕ ↦ ⟪f n, g⟫_ℝ) =
          fun n : ℕ ↦ ∑ s ∈ Finset.range (n + 1), g s * u (tau - (s : ℤ)) := by
        ext n
        exact inner_discPartialConvVec u tau n g
      rw [hEq, discConvApply_def]
      exact (tendsto_add_atTop_iff_nat 1).mpr hmul.hasSum.tendsto_sum_nat
    exact (tendsto_nhds_unique h1 h2).symm
  refine ⟨φ, hinner_rep, fun t ↦ ?_⟩
  have hkt_eq : φ t = discConvApply u tau (kernelSection k t) := by
    have hrep : φ t = ⟪φ, RKHS.kerFun H t 1⟫_ℝ := by simp
    rw [hrep, ← hinner_rep (RKHS.kerFun H t 1)]
    change discConvApply u tau (RKHS.kerFun H t 1 : ℕ → ℝ) =
      discConvApply u tau (kernelSection k t)
    rw [hH.kerFun_one_coe t]
  refine ⟨hkt_eq, ?_⟩
  rw [hkt_eq, discConvApply_def]
  exact tsum_congr fun s ↦ by rw [kernelSection_apply]

/-- Canonical Riesz representer $\varphi_\tau^{(u)} \in H$ of the discrete-time convolution
functional $\mathrm{L}_\tau^u : H \to \mathbb{R}$. -/
noncomputable def discConvRepresenter (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) : H :=
  (exists_discConvRepresenter hH hk u tau).choose

/-- Riesz representation identity in discrete time:
`discConvApply u tau g = ⟪discConvRepresenter hH hk u tau, g⟫_ℝ` for every `g : H`. -/
theorem discConvRepresenter_inner (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (g : H) :
    discConvApply u tau g = ⟪discConvRepresenter hH hk u tau, g⟫_ℝ :=
  (exists_discConvRepresenter hH hk u tau).choose_spec.1 g

/-- Uniqueness of the discrete-time convolution representer $\varphi_\tau^{(u)}$. -/
theorem eq_discConvRepresenter_of_forall_inner (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) {φ : H}
    (hφ : ∀ g : H, discConvApply u tau g = ⟪φ, g⟫_ℝ) :
    φ = discConvRepresenter hH hk u tau := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [← hφ g, discConvRepresenter_inner hH hk u tau g]

/-- Continuity (boundedness) of the discrete-time convolution operator $\mathrm{L}_\tau^u$ on
any complete RKHS with an integrable discrete-time Mercer kernel (`thm:Lu_bounded`, Case II). -/
theorem continuous_discConvApply (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) :
    Continuous (fun g : H ↦ discConvApply u tau g) := by
  have hEq : (fun g : H ↦ discConvApply u tau g) =
      fun g : H ↦ ⟪discConvRepresenter hH hk u tau, g⟫_ℝ :=
    funext (discConvRepresenter_inner hH hk u tau)
  rw [hEq]
  exact Continuous.inner continuous_const continuous_id

/-- Bundled continuous linear functional $\mathrm{L}_\tau^u : H \to_L \mathbb{R}$ for an
integrable discrete-time Mercer kernel. -/
noncomputable def discConvIntegrableCLM (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) : H →L[ℝ] ℝ :=
  discConvRKHSCLM hk.isDiscStableKernel hH u tau (continuous_discConvApply hH hk u tau)

/-- Evaluation of `discConvIntegrableCLM` at `g : H`. -/
@[simp]
theorem discConvIntegrableCLM_apply (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (g : H) :
    discConvIntegrableCLM hH hk u tau g = discConvApply u tau g :=
  discConvRKHSCLM_apply hk.isDiscStableKernel hH u tau
    (continuous_discConvApply hH hk u tau) g

/-- Equality between `discConvIntegrableCLM` and `innerSL ℝ` applied to
`discConvRepresenter`. -/
theorem discConvIntegrableCLM_eq_innerSL (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) :
    discConvIntegrableCLM hH hk u tau = innerSL ℝ (discConvRepresenter hH hk u tau) := by
  ext g
  rw [discConvIntegrableCLM_apply, innerSL_apply_apply, discConvRepresenter_inner]

/-- Pointwise section identity (`eqn:phiu_tau_t`, first equality, discrete time):
`discConvRepresenter hH hk u tau t = discConvApply u tau (kernelSection k t)`. -/
theorem discConvRepresenter_apply_eq_conv (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (t : ℕ) :
    discConvRepresenter hH hk u tau t = discConvApply u tau (kernelSection k t) :=
  ((exists_discConvRepresenter hH hk u tau).choose_spec.2 t).1

/-- Pointwise series identity (`eqn:phiu_tau_t`, second equality, discrete time):
`discConvRepresenter hH hk u tau t = ∑' s : ℕ, k t s * u (tau - (s : ℤ))`. -/
@[simp]
theorem discConvRepresenter_apply (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) (t : ℕ) :
    discConvRepresenter hH hk u tau t = ∑' s : ℕ, k t s * u (tau - (s : ℤ)) :=
  ((exists_discConvRepresenter hH hk u tau).choose_spec.2 t).2

/-- **Continuity and Riesz Representation of Discrete-Time Convolution (`thm:Lu_bounded`,
Case II: $\mathbb{Z}_+$)** for arbitrary evaluation instant $\tau \in \mathbb{Z}$. -/
theorem discConv_continuous_and_representer (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) :
    Continuous (fun g : H ↦ discConvApply u tau g) ∧
      ∃! φ : H,
        (∀ g : H, discConvApply u tau g = ⟪φ, g⟫_ℝ) ∧
          ∀ t : ℕ,
            φ t = discConvApply u tau (kernelSection k t) ∧
              φ t = ∑' s : ℕ, k t s * u (tau - (s : ℤ)) := by
  refine ⟨continuous_discConvApply hH hk u tau, discConvRepresenter hH hk u tau,
    ⟨discConvRepresenter_inner hH hk u tau, fun t ↦
      ⟨discConvRepresenter_apply_eq_conv hH hk u tau t,
        discConvRepresenter_apply hH hk u tau t⟩⟩,
    fun φ ⟨hinner, _⟩ ↦ eq_discConvRepresenter_of_forall_inner hH hk u tau hinner⟩

/-- Specialization of discrete-time convolution continuity and Riesz representation to
$\tau \in \mathbb{Z}_+$. -/
theorem discConv_continuous_and_representer_nat (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℕ) :
    Continuous (fun g : H ↦ discConvApply u (tau : ℤ) g) ∧
      ∃! φ : H,
        (∀ g : H, discConvApply u (tau : ℤ) g = ⟪φ, g⟫_ℝ) ∧
          ∀ t : ℕ,
            φ t = discConvApply u (tau : ℤ) (kernelSection k t) ∧
              φ t = ∑' s : ℕ, k t s * u ((tau : ℤ) - (s : ℤ)) :=
  discConv_continuous_and_representer hH hk u (tau : ℤ)

end DiscConvolutionContinuity

/-- Specialization of discrete-time convolution continuity and Riesz representation to
`DiscMercerRKHS`. -/
theorem discConv_continuous_and_representer_discMercerRKHS {k : ℕ → ℕ → ℝ}
    (hk : IsDiscIntegrableKernel k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (tau : ℤ) :
    let hkM := (isDiscIntegrableKernel_iff.mp hk).1
    let : RKHS ℝ (DiscMercerRKHS hkM) ℕ ℝ := hkM.matrixPosSemidef.rkhs
    Continuous (fun g : DiscMercerRKHS hkM ↦ discConvApply u tau g) ∧
      ∃! φ : DiscMercerRKHS hkM,
        (∀ g : DiscMercerRKHS hkM, discConvApply u tau g = ⟪φ, g⟫_ℝ) ∧
          ∀ t : ℕ,
            φ t = discConvApply u tau (kernelSection k t) ∧
              φ t = ∑' s : ℕ, k t s * u (tau - (s : ℤ)) := by
  intro hkM _
  exact discConv_continuous_and_representer
    (isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef) hk u tau

/-! ### Corollary 8 (`thm:KRI_existence_uniquenes_solution`): Existence and Uniqueness -/

section Corollary8Discrete

variable {k : ℕ → ℕ → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]

/-- For an integrable discrete-time Mercer kernel `k`, the identification objective
`discIdentObjective u t y lam` is `(2 * lam)`-strongly convex on `H` without external continuity
hypotheses. -/
theorem strongConvexOn_discIdentObjective_of_isDiscIntegrableKernel
    (hk : IsDiscIntegrableKernel k) (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) (lam : ℝ) :
    StrongConvexOn Set.univ (2 * lam) (discIdentObjective u t y lam : H → ℝ) :=
  strongConvexOn_discIdentObjective hk.isDiscStableKernel hH u t y lam
    fun i ↦ continuous_discConvApply hH hk u (t i)

/-- For an integrable discrete-time Mercer kernel `k` and `0 < lam`,
`discIdentObjective u t y lam` is strictly convex on `H`. -/
theorem strictConvexOn_discIdentObjective_of_isDiscIntegrableKernel
    (hk : IsDiscIntegrableKernel k) (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (discIdentObjective u t y lam : H → ℝ) :=
  strictConvexOn_discIdentObjective hk.isDiscStableKernel hH u t y hlam
    fun i ↦ continuous_discConvApply hH hk u (t i)

/-- Continuity of the discrete-time objective $\mathcal{J}$ on `H` for an integrable kernel. -/
theorem continuous_discIdentObjective_of_isDiscIntegrableKernel
    (hk : IsDiscIntegrableKernel k) (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) (lam : ℝ) :
    Continuous (discIdentObjective u t y lam : H → ℝ) := by
  have heq : (discIdentObjective u t y lam : H → ℝ) =
      fun g : H ↦ (∑ i : Fin nD, (discConvApply u (t i) g - y i) ^ 2) + lam * ‖g‖ ^ 2 := by
    ext g
    exact discIdentObjective_apply u t y lam g
  rw [heq]
  refine Continuous.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    (continuous_const.mul (continuous_norm.pow 2))
  exact ((continuous_discConvApply hH hk u (t i)).sub continuous_const).pow 2

/-- **Discrete-Time Existence and Uniqueness (`thm:KRI_existence_uniquenes_solution`)**:
for an integrable discrete-time Mercer kernel `k`, complete RKHS `H` with kernel `k`,
input `u ∈ ℓ^∞(ℤ)`, sample times `t : Fin nD → ℤ`, outputs `y : Fin nD → ℝ`, and `0 < lam`,
the regularized identification problem admits a unique global minimizer `gStar ∈ H`, which is
strictly optimal over `H` and satisfies `⇑gStar = discRepresenterFun k u t y lam`. -/
theorem existsUnique_discIdentObjective_minimizer (hk : IsDiscIntegrableKernel k)
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∃! gStar : H,
      ∀ g : H, discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) ∧
      ∀ gStar : H,
        (∀ g : H, discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) →
        ⇑gStar = discRepresenterFun k u t y lam ∧
          ∀ g : H, g ≠ gStar →
            discIdentObjective u t y lam gStar < discIdentObjective u t y lam g := by
  have hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g) :=
    fun i ↦ continuous_discConvApply hH hk u (t i)
  obtain ⟨g₀, hg₀_coe, hg₀_min, hg₀_uniq⟩ :=
    discRepresenter_thm hk.isDiscStableKernel hH u t y hlam hL
  refine ⟨⟨g₀, hg₀_min, fun g hg ↦ hg₀_uniq g (hg g₀)⟩, fun gStar hgStar ↦ ?_⟩
  have hEq : gStar = g₀ := hg₀_uniq gStar (hgStar g₀)
  subst hEq
  refine ⟨hg₀_coe, fun g hne ↦ ?_⟩
  exact lt_of_le_of_ne (hg₀_min g) fun heq ↦ hne (hg₀_uniq g heq.ge)

end Corollary8Discrete

/-- Value of the discrete-time identification objective at `0 : H`:
`discIdentObjective u t y lam (0 : H) = ∑ i : Fin nD, (y i) ^ 2`. -/
theorem discIdentObjective_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ)
    (lam : ℝ) :
    discIdentObjective u t y lam (0 : H) = ∑ i : Fin nD, (y i) ^ 2 := by
  simp [discIdentObjective_apply, discConvApply_def]

/-- Specialization of discrete-time identification existence and uniqueness to `DiscMercerRKHS`. -/
theorem existsUnique_discIdentObjective_minimizer_discMercerRKHS {k : ℕ → ℕ → ℝ}
    (hk : IsDiscIntegrableKernel k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hkM := (isDiscIntegrableKernel_iff.mp hk).1
    let : RKHS ℝ (DiscMercerRKHS hkM) ℕ ℝ := hkM.matrixPosSemidef.rkhs
    StrongConvexOn Set.univ (2 * lam)
        (discIdentObjective u t y lam : DiscMercerRKHS hkM → ℝ) ∧
      (∃! gStar : DiscMercerRKHS hkM,
        ∀ g : DiscMercerRKHS hkM,
          discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) ∧
      ∀ gStar : DiscMercerRKHS hkM,
        (∀ g : DiscMercerRKHS hkM,
          discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) →
        ⇑gStar = discRepresenterFun k u t y lam ∧
          ∀ g : DiscMercerRKHS hkM,
            g ≠ gStar →
            discIdentObjective u t y lam gStar < discIdentObjective u t y lam g := by
  intro hkM _
  have hH := isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef
  exact ⟨strongConvexOn_discIdentObjective_of_isDiscIntegrableKernel hk hH u t y lam,
    existsUnique_discIdentObjective_minimizer hk hH u t y hlam⟩

section Corollary8Continuous

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

/-- For an integrable continuous-time Mercer kernel `k`, the identification objective
`contIdentObjective u t y lam` is `(2 * lam)`-strongly convex on `H` without external continuity
hypotheses. -/
theorem strongConvexOn_contIdentObjective_of_isContIntegrableKernel
    (hk : IsContIntegrableKernel k) (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ) :
    StrongConvexOn Set.univ (2 * lam) (contIdentObjective u t y lam : H → ℝ) :=
  strongConvexOn_contIdentObjective hk.isContStableKernel hH u t y lam
    fun i ↦ continuous_contConvApply hH hk u (t i)

/-- For an integrable continuous-time Mercer kernel `k` and `0 < lam`,
`contIdentObjective u t y lam` is strictly convex on `H`. -/
theorem strictConvexOn_contIdentObjective_of_isContIntegrableKernel
    (hk : IsContIntegrableKernel k) (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (contIdentObjective u t y lam : H → ℝ) :=
  strictConvexOn_contIdentObjective hk.isContStableKernel hH u t y hlam
    fun i ↦ continuous_contConvApply hH hk u (t i)

/-- Continuity of the continuous-time objective $\mathcal{J}$ on `H` for an integrable kernel. -/
theorem continuous_contIdentObjective_of_isContIntegrableKernel
    (hk : IsContIntegrableKernel k) (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ) :
    Continuous (contIdentObjective u t y lam : H → ℝ) := by
  have heq : (contIdentObjective u t y lam : H → ℝ) =
      fun g : H ↦ (∑ i : Fin nD, (contConvApply u (t i) g - y i) ^ 2) + lam * ‖g‖ ^ 2 := by
    ext g
    exact contIdentObjective_apply u t y lam g
  rw [heq]
  refine Continuous.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    (continuous_const.mul (continuous_norm.pow 2))
  exact ((continuous_contConvApply hH hk u (t i)).sub continuous_const).pow 2

/-- **Continuous-Time Existence and Uniqueness (`thm:KRI_existence_uniquenes_solution`)**:
for an integrable continuous-time Mercer kernel `k`, complete RKHS `H` with kernel `k`,
input `u ∈ L^∞(ℝ)`, sample times `t : Fin nD → ℝ`, outputs `y : Fin nD → ℝ`, and `0 < lam`,
the regularized identification problem admits a unique global minimizer `gStar ∈ H`, which is
strictly optimal over `H` and satisfies `⇑gStar = contRepresenterFun k u t y lam`. -/
theorem existsUnique_contIdentObjective_minimizer (hk : IsContIntegrableKernel k)
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∃! gStar : H,
      ∀ g : H, contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) ∧
      ∀ gStar : H,
        (∀ g : H, contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) →
        ⇑gStar = contRepresenterFun k u t y lam ∧
          ∀ g : H, g ≠ gStar →
            contIdentObjective u t y lam gStar < contIdentObjective u t y lam g := by
  have hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g) :=
    fun i ↦ continuous_contConvApply hH hk u (t i)
  obtain ⟨g₀, hg₀_coe, hg₀_min, hg₀_uniq⟩ :=
    contRepresenter_thm hk.isContStableKernel hH u t y hlam hL
  refine ⟨⟨g₀, hg₀_min, fun g hg ↦ hg₀_uniq g (hg g₀)⟩, fun gStar hgStar ↦ ?_⟩
  have hEq : gStar = g₀ := hg₀_uniq gStar (hgStar g₀)
  subst hEq
  refine ⟨hg₀_coe, fun g hne ↦ ?_⟩
  exact lt_of_le_of_ne (hg₀_min g) fun heq ↦ hne (hg₀_uniq g heq.ge)

end Corollary8Continuous

/-- Value of the continuous-time identification objective at `0 : H`:
`contIdentObjective u t y lam (0 : H) = ∑ i : Fin nD, (y i) ^ 2`. -/
theorem contIdentObjective_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H TimeCont ℝ] {nD : ℕ} (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (y : Fin nD → ℝ) (lam : ℝ) :
    contIdentObjective u t y lam (0 : H) = ∑ i : Fin nD, (y i) ^ 2 := by
  simp [contIdentObjective_apply, contConvApply_def]

/-- Specialization of continuous-time identification existence and uniqueness to
`ContMercerRKHS`. -/
theorem existsUnique_contIdentObjective_minimizer_contMercerRKHS {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) {nD : ℕ} (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hkM := (isContIntegrableKernel_iff.mp hk).1
    let : RKHS ℝ (ContMercerRKHS hkM) TimeCont ℝ := hkM.matrixPosSemidef.rkhs
    StrongConvexOn Set.univ (2 * lam)
        (contIdentObjective u t y lam : ContMercerRKHS hkM → ℝ) ∧
      (∃! gStar : ContMercerRKHS hkM,
        ∀ g : ContMercerRKHS hkM,
          contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) ∧
      ∀ gStar : ContMercerRKHS hkM,
        (∀ g : ContMercerRKHS hkM,
          contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) →
        ⇑gStar = contRepresenterFun k u t y lam ∧
          ∀ g : ContMercerRKHS hkM,
            g ≠ gStar →
            contIdentObjective u t y lam gStar < contIdentObjective u t y lam g := by
  intro hkM _
  have hH := isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef
  exact ⟨strongConvexOn_contIdentObjective_of_isContIntegrableKernel hk hH u t y lam,
    existsUnique_contIdentObjective_minimizer hk hH u t y hlam⟩

end Papers.arxiv_2204_08092

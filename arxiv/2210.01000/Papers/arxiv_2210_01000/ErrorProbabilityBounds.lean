module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
   Training Deep Learning Classification Systems", arXiv:2210.01000 (v1),
   https://arxiv.org/abs/2210.01000. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Probability.Independence.Conditional

/-!
# Error Probability Lower Bounds via Mutual Information

Formalization of Section 5 (`\label{Sec:ErrorProbLBound}`) and Appendix A4 of
Yi, Zhang, Chen, Liu, and Shao (2022), *Mutual Information Learned Classifiers: an
Information-theoretic Viewpoint of Training Deep Learning Classification Systems*
(`arXiv:2210.01000v1`), proved under standard Lean axioms.

## Main declarations

* `errorProb`, `errorProb_def`, `errorProb_nonneg`, `errorProb_le_one`, `errorProb_mem_Icc`:
  classification error probability $P_{\mathrm{error}} = P(Y \neq \hat{Y})$ and its basic
  $[0, 1]$ bounds.
* `binEntropy_le_log_two_sub_sq`, `binEntropy_le_one_sub_sq`: quadratic upper bounds on the binary
  entropy function on $[0, 1]$.
* `mutualInfoRV_comp_classifier_le`, `mutualInfoRV_le_of_markov`: data processing inequalities for
  deterministic classifiers $\hat{Y} = f(X)$ and general stochastic Markov chains
  $Y \to X \to \hat{Y}$.
* `errorProb_ge_of_markov_binary`, `errorProb_ge_of_classifier_binary`,
  `errorProb_ge_of_markov_of_card_le_two`, `errorProb_ge_of_classifier_of_card_le_two`: the paper's
  exact mutual-information lower bound on error probability for binary classification ($|Y| = 2$,
  and trivially $|Y| \le 2$).
* `errorProb_ge_of_markov_multiclass`, `errorProb_ge_of_classifier_multiclass`: Fano-repaired
  mutual-information lower bounds on error probability for arbitrary finite label alphabets
  ($|Y| \ge 2$).

## Source correspondence

* `\label{Eq:ErrorProbability}` in `00_MIC.tex`:
  `errorProb`, `errorProb_def`, `errorProb_nonneg`, `errorProb_le_one`, `errorProb_mem_Icc`.
* `\label{Lem:ErrorEntropyUB}` in `00_MIC.tex`:
  `binEntropy_le_log_two_sub_sq`, `binEntropy_le_one_sub_sq`.
* `\label{Eq:DataProcessingIneq}` in `00_MIC.tex` (Appendix A4):
  `mutualInfoRV_comp_classifier_le`, `mutualInfoRV_le_of_markov`.
* `\label{Thm:ErrorProbabilityMI_Bounds}` / `\label{Thm:ErrorProbabilityMI_BoundsApp}` in
  `00_MIC.tex` (Section 5 & Appendix A4):
  `errorProb_ge_of_markov_binary`, `errorProb_ge_of_classifier_binary`,
  `errorProb_ge_of_markov_of_card_le_two`, `errorProb_ge_of_classifier_of_card_le_two`,
  `errorProb_ge_of_markov_multiclass`, `errorProb_ge_of_classifier_multiclass`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2210_01000

/-! ### Error Probability -/

/-- Classification error probability $P_{\mathrm{error}} = P(Y \neq \hat{Y})$ of a predictor
$\hat{Y}$ with respect to ground-truth labels $Y$ under a measure $P$. -/
def errorProb {Ω α : Type*} [MeasurableSpace Ω] (Y Yhat : Ω → α) (P : Measure Ω) : ℝ :=
  P.real {ω | Y ω ≠ Yhat ω}

/-- Definitional unfolding of `errorProb`. -/
lemma errorProb_def {Ω α : Type*} [MeasurableSpace Ω] (Y Yhat : Ω → α) (P : Measure Ω) :
    errorProb Y Yhat P = P.real {ω | Y ω ≠ Yhat ω} :=
  rfl

/-- Classification error probability is nonnegative. -/
theorem errorProb_nonneg {Ω α : Type*} [MeasurableSpace Ω] (Y Yhat : Ω → α) (P : Measure Ω) :
    0 ≤ errorProb Y Yhat P :=
  measureReal_nonneg

/-- Under a probability measure, classification error probability is at most `1`. -/
theorem errorProb_le_one {Ω α : Type*} [MeasurableSpace Ω] (Y Yhat : Ω → α) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    errorProb Y Yhat P ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Under a probability measure, classification error probability lies in `[0, 1]`. -/
theorem errorProb_mem_Icc {Ω α : Type*} [MeasurableSpace Ω] (Y Yhat : Ω → α) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    errorProb Y Yhat P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨errorProb_nonneg Y Yhat P, errorProb_le_one Y Yhat P⟩

/-! ### Quadratic Upper Bound on Binary Entropy -/

/-- Sharp quadratic upper bound on natural-logarithm binary entropy over `[0, 1]`:
$h_{\mathrm{bin}}(x) \le \log 2 - 2 (x - 1/2)^2$. -/
theorem binEntropy_le_log_two_sub_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy x ≤ Real.log 2 - 2 * (x - 2⁻¹) ^ 2 := by
  let g : ℝ → ℝ := fun y ↦ Real.binEntropy y - (Real.log 2 - 2 * (y - 2⁻¹) ^ 2)
  let f' : ℝ → ℝ := fun y ↦ Real.log (1 - y) - Real.log y + 4 * (y - 2⁻¹)
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_half : g 2⁻¹ = 0 := by
    simp [g]
  have hf'_cont : ContinuousOn f' (Set.Ioo (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun y : ℝ ↦ Real.log (1 - y)) (Set.Ioo 0 1) :=
      ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun y hy ↦ sub_ne_zero.mpr hy.2.ne'
    have hc2 : ContinuousOn Real.log (Set.Ioo (0 : ℝ) 1) :=
      ContinuousOn.log continuousOn_id fun y hy ↦ hy.1.ne'
    have hc3 : ContinuousOn (fun y : ℝ ↦ 4 * (y - 2⁻¹)) (Set.Ioo 0 1) := by fun_prop
    exact (hc1.sub hc2).add hc3
  have hf'_deriv : ∀ y ∈ interior (Set.Ioo (0 : ℝ) 1),
      HasDerivAt f' (-1 / (1 - y) - 1 / y + 4) y := by
    intro y hy
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := (interior_Ioo (a := (0 : ℝ)) (b := 1)) ▸ hy
    have hy0 : y ≠ 0 := hy'.1.ne'
    have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy'.2.ne'
    have hlog1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) (-1 / (1 - y)) y := by
      simpa [neg_div] using ((hasDerivAt_id y).const_sub (1 : ℝ)).log hy1
    have hlog2 : HasDerivAt Real.log (1 / y) y := by
      simpa [one_div] using Real.hasDerivAt_log hy0
    have hlin : HasDerivAt (fun z : ℝ ↦ 4 * (z - 2⁻¹)) 4 y := by
      simpa using ((hasDerivAt_id y).sub_const (2⁻¹ : ℝ)).const_mul 4
    exact (hlog1.sub hlog2).add hlin
  have hf'_diff : DifferentiableOn ℝ f' (interior (Set.Ioo (0 : ℝ) 1)) := fun y hy ↦
    (hf'_deriv y hy).differentiableAt.differentiableWithinAt
  have hf'_anti : AntitoneOn f' (Set.Ioo (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) hf'_cont hf'_diff fun y hy ↦ ?_
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := (interior_Ioo (a := (0 : ℝ)) (b := 1)) ▸ hy
    rw [(hf'_deriv y hy).deriv]
    have hpos : 0 < y * (1 - y) := mul_pos hy'.1 (sub_pos.mpr hy'.2)
    have hEq : -1 / (1 - y) - 1 / y + 4 = -((2 * y - 1) ^ 2) / (y * (1 - y)) := by
      have hy0 : y ≠ 0 := hy'.1.ne'
      have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy'.2.ne'
      field_simp
      ring
    rw [hEq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hpos.le
  have hf'_half : f' 2⁻¹ = 0 := by
    norm_num [f']
  have hhalf_mem : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (f' y) y := by
    intro y hy
    have hquad : HasDerivAt (fun z : ℝ ↦ Real.log 2 - 2 * (z - 2⁻¹) ^ 2)
        (-(4 * (y - 2⁻¹))) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ (z - 2⁻¹) ^ 2) (2 * (y - 2⁻¹) ^ 1 * 1) y :=
        ((hasDerivAt_id y).sub_const (2⁻¹ : ℝ)).pow 2
      have h2 := (hasDerivAt_const y (Real.log 2)).sub (h1.const_mul 2)
      convert h2 using 1
      ring
    convert (Real.hasDerivAt_binEntropy hy.1.ne' hy.2.ne).sub hquad using 1
    dsimp [f']
    ring
  have hg_left : ∀ y ∈ Set.Icc (0 : ℝ) 2⁻¹, g y ≤ 0 := by
    intro y hy
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) 2⁻¹) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2⁻¹) hg_cont.continuousOn
        (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · rw [interior_Icc] at hz
        exact (hg_deriv z ⟨hz.1, hz.2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hz
        have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.trans (by norm_num)⟩
        rw [(hg_deriv z hz_mem).deriv, ← hf'_half]
        exact hf'_anti hz_mem hhalf_mem hz.2.le
    calc g y ≤ g 2⁻¹ := hmono hy ⟨by norm_num, le_rfl⟩ hy.2
      _ = 0 := hg_half
  have hg_right : ∀ y ∈ Set.Icc (2⁻¹ : ℝ) 1, g y ≤ 0 := by
    intro y hy
    have hanti : AntitoneOn g (Set.Icc (2⁻¹ : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 2⁻¹ 1) hg_cont.continuousOn
        (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · rw [interior_Icc] at hz
        exact (hg_deriv z ⟨(by norm_num : (0 : ℝ) < 2⁻¹).trans hz.1,
          hz.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hz
        have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2⁻¹).trans hz.1, hz.2⟩
        rw [(hg_deriv z hz_mem).deriv, ← hf'_half]
        exact hf'_anti hhalf_mem hz_mem hz.1.le
    calc g y ≤ g 2⁻¹ := hanti ⟨le_rfl, by norm_num⟩ hy hy.1
      _ = 0 := hg_half
  have hx_le : g x ≤ 0 := by
    rcases le_total x 2⁻¹ with hx_half | hx_half
    · exact hg_left x ⟨hx.1, hx_half⟩
    · exact hg_right x ⟨hx_half, hx.2⟩
  dsimp [g] at hx_le
  linarith

/-- Unfolding of `Real.binEntropy` in terms of `Real.log (1 / x)` and `Real.log (1 / (1 - x))`. -/
private lemma binEntropy_eq_mul_log_one_div (x : ℝ) :
    Real.binEntropy x = x * Real.log (1 / x) + (1 - x) * Real.log (1 / (1 - x)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    one_div, one_div, Real.log_inv, Real.log_inv]
  ring

/-- Quadratic upper bound on binary entropy in nats over `[0, 1]`:
$x \log(1/x) + (1 - x) \log(1/(1 - x)) \le 1 - 2 (x - 0.5)^2$. -/
theorem binEntropy_le_one_sub_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * Real.log (1 / x) + (1 - x) * Real.log (1 / (1 - x)) ≤ 1 - 2 * (x - 0.5) ^ 2 := by
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hbin := binEntropy_le_log_two_sub_sq hx
  rw [binEntropy_eq_mul_log_one_div] at hbin
  have hhalf : (0.5 : ℝ) = 2⁻¹ := by norm_num
  rw [hhalf]
  linarith

/-! ### Data Processing Inequality for Markov Chains -/

/-- Deterministic data processing inequality: post-processing `X` by a measurable classifier
`f : α → γ` does not increase mutual information with `Y`. -/
theorem mutualInfoRV_comp_classifier_le {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {f : α → γ}
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hf : Measurable f) :
    InformationTheory.mutualInfoRV Y (f ∘ X) P ≤ InformationTheory.mutualInfoRV X Y P := by
  rw [InformationTheory.mutualInfoRV_comm hX hY]
  exact InformationTheory.mutualInfoRV_comp_le hY hX measurable_id hf

/-- Stochastic data processing inequality: if `Y` and `Yhat` are conditionally independent given
`X` under `P` (forming a Markov chain $Y \to X \to \hat{Y}$), then $I(Y; \hat{Y}) \le I(X; Y)$. -/
theorem mutualInfoRV_le_of_markov {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {Yhat : Ω → γ}
    (hY : Measurable Y) (hX : Measurable X) (hYhat : Measurable Yhat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P) :
    InformationTheory.mutualInfoRV Y Yhat P ≤ InformationTheory.mutualInfoRV X Y P := by
  have hneΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hneΩ
  have : Nonempty γ := ⟨Yhat ω₀⟩
  let κ : Kernel α γ := ProbabilityTheory.condDistrib Yhat X P
  have hjoint :
      (Kernel.id ∥ₖ κ) ∘ₘ (P.map fun ω ↦ (Y ω, X ω)) = P.map fun ω ↦ (Y ω, Yhat ω) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) (hY.prodMk hX)]
    let proj : (α × β) × γ → β × γ := fun p ↦ (p.1.2, p.2)
    have hproj : Measurable proj := measurable_fst.snd.prodMk measurable_snd
    have hmap_eq : P.map (fun ω ↦ (Y ω, Yhat ω)) =
        (P.map (fun ω ↦ ((X ω, Y ω), Yhat ω))).map proj := by
      rw [Measure.map_map hproj ((hX.prodMk hY).prodMk hYhat)]
      rfl
    rw [hmap_eq, hmarkov.map_prod_eq_compProd_prodMkRight hYhat hY hX,
      Measure.map_apply hproj hs, Measure.compProd_apply (hproj hs),
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hproj hs)) (hX.prodMk hY)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Kernel.parallelComp_apply' hs, Kernel.id_apply,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs), Kernel.prodMkRight_apply]
    rfl
  have hprod :
      (Kernel.id ∥ₖ κ) ∘ₘ ((P.map Y).prod (P.map X)) = (P.map Y).prod (P.map Yhat) := by
    rw [← Measure.prod_comp_right, condDistrib_comp_map hX.aemeasurable hYhat.aemeasurable]
  rw [InformationTheory.mutualInfoRV_comm hX.aemeasurable hY.aemeasurable,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
    Measure.fst_map_prodMk hY hX, Measure.snd_map_prodMk hY hX,
    Measure.fst_map_prodMk hY hYhat, Measure.snd_map_prodMk hY hYhat,
    ← hjoint, ← hprod]
  exact InformationTheory.klDiv_comp_right_le _ _ (Kernel.id ∥ₖ κ)

/-! ### Error Probability Lower Bounds via Mutual Information -/

/-- Conditional-kernel bound showing $I(X; Y) \le I(Y; Y) = H(Y)$ for any measurable space `α`
and finite discrete label space `β`. -/
private lemma mutualInfoRV_le_mutualInfoRV_self {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV X Y P ≤ InformationTheory.mutualInfoRV Y Y P := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let ν : Measure β := P.map Y
  let μ : Measure α := P.map X
  let κfun : β → Measure α := fun y ↦
    if ν {y} = 0 then μ else (ν {y})⁻¹ • (P.restrict (Y ⁻¹' {y})).map X
  let κ : Kernel β α := ⟨κfun, Measurable.of_discrete⟩
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun y ↦ ⟨?_⟩⟩
    change κfun y Set.univ = 1
    dsimp [κfun]
    split_ifs with hy
    · exact measure_univ
    · rw [smul_apply, smul_eq_mul,
        Measure.map_apply_of_aemeasurable hX.restrict MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ,
        ← Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y),
        ENNReal.inv_mul_cancel hy (measure_ne_top ν _)]
  have hcompProd : ν ⊗ₘ κ = P.map fun ω ↦ (Y ω, X ω) := by
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_fintype,
      Measure.map_apply_of_aemeasurable (hY.prodMk hX) hs]
    have hterm : ∀ y : β, κ y (Prod.mk y ⁻¹' s) * ν {y} =
        P ((fun ω ↦ (Y ω, X ω)) ⁻¹' s ∩ Y ⁻¹' {y}) := fun y ↦ by
      rw [mul_comm]
      change ν {y} * κfun y (Prod.mk y ⁻¹' s) = _
      dsimp [κfun]
      split_ifs with hy
      · rw [hy, zero_mul]
        have hyP : P (Y ⁻¹' {y}) = 0 := by
          rwa [← Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y)]
        exact (measure_mono_null Set.inter_subset_right hyP).symm
      · rw [smul_apply, smul_eq_mul,
          Measure.map_apply_of_aemeasurable hX.restrict (measurable_prodMk_left hs),
          Measure.restrict_apply₀' (hY.nullMeasurable (measurableSet_singleton y)),
          ← mul_assoc, ENNReal.mul_inv_cancel hy (measure_ne_top ν _), one_mul]
        congr 1
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact and_congr_left fun h ↦ by rw [h]
    simp_rw [hterm]
    have hdisj : Set.Pairwise (↑(Finset.univ : Finset β))
        (Function.onFun (AEDisjoint P) fun y : β ↦
          (fun ω ↦ (Y ω, X ω)) ⁻¹' s ∩ Y ⁻¹' {y}) := by
      intro y₁ _ y₂ _ hne
      refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hnull : ∀ y ∈ (Finset.univ : Finset β),
        NullMeasurableSet ((fun ω ↦ (Y ω, X ω)) ⁻¹' s ∩ Y ⁻¹' {y}) P := fun y _ ↦
      ((hY.prodMk hX).nullMeasurable hs).inter (hY.nullMeasurable (measurableSet_singleton y))
    have hunion :
        (⋃ y ∈ (Finset.univ : Finset β), (fun ω ↦ (Y ω, X ω)) ⁻¹' s ∩ Y ⁻¹' {y}) =
          (fun ω ↦ (Y ω, X ω)) ⁻¹' s := by
      ext ω
      simp
    exact (measure_biUnion_finset₀ hdisj hnull).symm.trans (by rw [hunion])
  have hjoint :
      (Kernel.id ∥ₖ κ) ∘ₘ (P.map fun ω ↦ (Y ω, Y ω)) = P.map fun ω ↦ (Y ω, X ω) := by
    have hcopy : P.map (fun ω ↦ (Y ω, Y ω)) = Kernel.copy β ∘ₘ ν :=
      (Measure.copy_comp_map hY).symm
    rw [hcopy, ← Measure.compProd_eq_parallelComp_comp_copy_comp, hcompProd]
  have hprod :
      (Kernel.id ∥ₖ κ) ∘ₘ (ν.prod ν) = ν.prod μ := by
    have hsnd : κ ∘ₘ ν = μ := by
      rw [← Measure.snd_compProd, hcompProd, Measure.snd_map_prodMk₀ hY hX]
    rw [← Measure.prod_comp_right, hsnd]
  rw [InformationTheory.mutualInfoRV_comm hX hY, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
    InformationTheory.mutualInfo_def, Measure.fst_map_prodMk₀ hY hX,
    Measure.snd_map_prodMk₀ hY hX, Measure.fst_map_prodMk₀ hY hY,
    Measure.snd_map_prodMk₀ hY hY, ← hjoint, ← hprod]
  exact InformationTheory.klDiv_comp_right_le _ _ (Kernel.id ∥ₖ κ)

/-- Upper bound `(mutualInfoRV X Y P).toReal ≤ shannonEntropyRVReal Y P` and finiteness of
`mutualInfoRV X Y P` for finite discrete label space `β`. -/
private lemma toReal_mutualInfoRV_le_shannonEntropyRVReal {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV X Y P ≠ ⊤ ∧
      (InformationTheory.mutualInfoRV X Y P).toReal ≤
        InformationTheory.shannonEntropyRVReal Y P := by
  have hle := mutualInfoRV_le_mutualInfoRV_self hX hY
  have hne_top : InformationTheory.mutualInfoRV Y Y P ≠ ⊤ :=
    InformationTheory.mutualInfoRV_ne_top_of_fintype Y Y P
  have hfin : InformationTheory.mutualInfoRV X Y P ≠ ⊤ :=
    ne_top_of_le_ne_top hne_top hle
  have hself : (InformationTheory.mutualInfoRV Y Y P).toReal =
      InformationTheory.shannonEntropyRVReal Y P := by
    rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hY]
    change InformationTheory.shannonEntropyRVReal Y P -
      InformationTheory.condEntropyRVReal (id ∘ Y) Y P = _
    rw [InformationTheory.condEntropyRVReal_comp_self measurable_id hY, sub_zero]
  refine ⟨hfin, ?_⟩
  rw [← hself]
  exact ENNReal.toReal_mono hne_top hle

/-- Completing-the-square algebraic step for the binary error probability lower bound: if
$(1 - p) u \le 1 - 2 (p - 0.5)^2$, then $\max(0, (2 + u - \sqrt{(u - 2)^2 + 4})/4) \le p$. -/
private lemma binary_quad_root_le {p u : ℝ} (hp : 0 ≤ p)
    (hquad : (1 - p) * u ≤ 1 - 2 * (p - 0.5) ^ 2) :
    max 0 ((2 + u - Real.sqrt ((u - 2) ^ 2 + 4)) / 4) ≤ p := by
  refine max_le hp ?_
  have hsq : (4 * p - (2 + u)) ^ 2 ≤ (u - 2) ^ 2 + 4 := by
    have hid : (4 * p - (2 + u)) ^ 2 - ((u - 2) ^ 2 + 4) =
        8 * ((1 - p) * u - (1 - 2 * (p - 0.5) ^ 2)) := by
      ring
    linarith
  have hdisc : 0 ≤ (u - 2) ^ 2 + 4 := by positivity
  have habs : |4 * p - (2 + u)| ≤ Real.sqrt ((u - 2) ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hneg : -(4 * p - (2 + u)) ≤ Real.sqrt ((u - 2) ^ 2 + 4) :=
    (neg_le_abs _).trans habs
  linarith

/-- Completing-the-square algebraic step for the Fano-repaired multi-class error bound: if
$u \le 1 - 2 (p - 0.5)^2 + p L$, then
$\max(0, (2 + L - \sqrt{(2 + L)^2 - 8 (u - 2^{-1})}) / 4) \le p$. -/
private lemma multiclass_quad_root_le {p u L : ℝ} (hp : 0 ≤ p)
    (hquad : u ≤ 1 - 2 * (p - 0.5) ^ 2 + p * L) :
    max 0 ((2 + L - Real.sqrt ((2 + L) ^ 2 - 8 * (u - 2⁻¹))) / 4) ≤ p := by
  refine max_le hp ?_
  have hsq : (4 * p - (2 + L)) ^ 2 ≤ (2 + L) ^ 2 - 8 * (u - 2⁻¹) := by
    have hid : (4 * p - (2 + L)) ^ 2 - ((2 + L) ^ 2 - 8 * (u - 2⁻¹)) =
        8 * (u - (1 - 2 * (p - 0.5) ^ 2 + p * L)) := by
      ring
    linarith
  have habs : |4 * p - (2 + L)| ≤ Real.sqrt ((2 + L) ^ 2 - 8 * (u - 2⁻¹)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hneg : -(4 * p - (2 + L)) ≤ Real.sqrt ((2 + L) ^ 2 - 8 * (u - 2⁻¹)) :=
    (neg_le_abs _).trans habs
  linarith

/-- Core binary error probability lower bound from a mutual-information inequality
$I(Y; \hat{Y}) \le I(X; Y)$ when $|Y| \le 2$. -/
private lemma errorProb_ge_of_mutualInfoRV_le_of_card_le_two {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : Fintype.card β ≤ 2)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {Yhat : Ω → β}
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hYhat : AEMeasurable Yhat P)
    (hmi : InformationTheory.mutualInfoRV Y Yhat P ≤ InformationTheory.mutualInfoRV X Y P) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      (InformationTheory.mutualInfoRV X Y P).toReal -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P := by
  have hneΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hneΩ
  have hcard_pos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨Y ω₀⟩
  rcases Nat.lt_trichotomy (Fintype.card β) 2 with hlt | heq | hgt
  · have hcard1 : Fintype.card β ≤ 1 := by omega
    have hsub : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have herr0 : errorProb Y Yhat P = 0 := by
      rw [errorProb_def, show ({ω | Y ω ≠ Yhat ω} : Set Ω) = ∅ by
        ext ω
        simp [Subsingleton.elim (Y ω) (Yhat ω)]]
      simp
    have huniq : Unique β := uniqueOfSubsingleton (Y ω₀)
    have hHY0 : InformationTheory.shannonEntropyRVReal Y P = 0 := by
      rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
        Finset.univ_unique, Finset.sum_singleton]
      have huniv : ({default} : Set β) = Set.univ := by
        ext y
        simp [Unique.eq_default y]
      rw [huniv, probReal_univ, Real.negMulLog_one]
    have hIXY0 : (InformationTheory.mutualInfoRV X Y P).toReal = 0 := by
      have ⟨_, hle⟩ := toReal_mutualInfoRV_le_shannonEntropyRVReal hX hY
      rw [hHY0] at hle
      exact le_antisymm hle ENNReal.toReal_nonneg
    rw [herr0, hHY0, hIXY0]
    refine max_le le_rfl ?_
    set s := Real.sqrt ((0 - 0 - 2) ^ 2 + 4)
    have hs : 2 ≤ s := Real.le_sqrt_of_sq_le (by norm_num [s])
    linarith
  · obtain ⟨hfin, hMI_le_H⟩ := toReal_mutualInfoRV_le_shannonEntropyRVReal hX hY
    have hMI_toReal :
        (InformationTheory.mutualInfoRV Y Yhat P).toReal ≤
          (InformationTheory.mutualInfoRV X Y P).toReal :=
      ENNReal.toReal_mono hfin hmi
    have hMI_eq :
        (InformationTheory.mutualInfoRV Y Yhat P).toReal =
          InformationTheory.shannonEntropyRVReal Y P -
            InformationTheory.condEntropyRVReal Y Yhat P :=
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hYhat
    have hfano :
        InformationTheory.condEntropyRVReal Y Yhat P ≤
          Real.binEntropy (errorProb Y Yhat P) := by
      have h := InformationTheory.condEntropyRVReal_le_binEntropy_of_card_two
        heq hY hYhat measurable_id
      simpa [errorProb_def, ne_comm] using h
    have hbin :
        Real.binEntropy (errorProb Y Yhat P) ≤ 1 - 2 * (errorProb Y Yhat P - 0.5) ^ 2 := by
      rw [binEntropy_eq_mul_log_one_div]
      exact binEntropy_le_one_sub_sq (errorProb_mem_Icc Y Yhat P)
    set p := errorProb Y Yhat P
    set u := InformationTheory.shannonEntropyRVReal Y P -
      (InformationTheory.mutualInfoRV X Y P).toReal
    have hu_nn : 0 ≤ u := sub_nonneg.mpr hMI_le_H
    have hp_nn : 0 ≤ p := errorProb_nonneg Y Yhat P
    have hu_le_bin : u ≤ Real.binEntropy p := by linarith
    have hquad : (1 - p) * u ≤ 1 - 2 * (p - 0.5) ^ 2 := by
      have h1 : (1 - p) * u ≤ 1 * u :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 hp_nn) hu_nn
      linarith
    rw [add_sub_assoc]
    exact binary_quad_root_le hp_nn hquad
  · omega

/-- Core Fano-repaired multi-class error probability lower bound from a mutual-information
inequality $I(Y; \hat{Y}) \le I(X; Y)$ when $|Y| \ge 2$. -/
private lemma errorProb_ge_of_mutualInfoRV_le_multiclass {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : 2 ≤ Fintype.card β)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {Yhat : Ω → β}
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hYhat : AEMeasurable Yhat P)
    (hmi : InformationTheory.mutualInfoRV Y Yhat P ≤ InformationTheory.mutualInfoRV X Y P) :
    max 0 ((2 + Real.log ((Fintype.card β : ℝ) - 1) -
      Real.sqrt ((2 + Real.log ((Fintype.card β : ℝ) - 1)) ^ 2 -
        8 * (InformationTheory.shannonEntropyRVReal Y P -
          (InformationTheory.mutualInfoRV X Y P).toReal - 2⁻¹))) / 4) ≤
      errorProb Y Yhat P := by
  obtain ⟨hfin, _⟩ := toReal_mutualInfoRV_le_shannonEntropyRVReal hX hY
  have hMI_toReal :
      (InformationTheory.mutualInfoRV Y Yhat P).toReal ≤
        (InformationTheory.mutualInfoRV X Y P).toReal :=
    ENNReal.toReal_mono hfin hmi
  have hMI_eq :
      (InformationTheory.mutualInfoRV Y Yhat P).toReal =
        InformationTheory.shannonEntropyRVReal Y P -
          InformationTheory.condEntropyRVReal Y Yhat P :=
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hYhat
  have hfano :
      InformationTheory.condEntropyRVReal Y Yhat P ≤
        Real.binEntropy (errorProb Y Yhat P) +
          errorProb Y Yhat P * Real.log ((Fintype.card β : ℝ) - 1) := by
    have h := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log
      hcard hY hYhat measurable_id
    simpa [errorProb_def, ne_comm] using h
  have hbin :
      Real.binEntropy (errorProb Y Yhat P) ≤ 1 - 2 * (errorProb Y Yhat P - 0.5) ^ 2 := by
    rw [binEntropy_eq_mul_log_one_div]
    exact binEntropy_le_one_sub_sq (errorProb_mem_Icc Y Yhat P)
  set p := errorProb Y Yhat P
  set u := InformationTheory.shannonEntropyRVReal Y P -
    (InformationTheory.mutualInfoRV X Y P).toReal
  set L := Real.log ((Fintype.card β : ℝ) - 1)
  have hp_nn : 0 ≤ p := errorProb_nonneg Y Yhat P
  have hquad : u ≤ 1 - 2 * (p - 0.5) ^ 2 + p * L := by linarith
  exact multiclass_quad_root_le hp_nn hquad

/-- Mutual-information lower bound on error probability for binary classification (`|β| = 2`)
under a general stochastic Markov chain $Y \to X \to \hat{Y}$. -/
theorem errorProb_ge_of_markov_binary {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : Fintype.card β = 2)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {Yhat : Ω → β}
    (hY : Measurable Y) (hX : Measurable X) (hYhat : Measurable Yhat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      (InformationTheory.mutualInfoRV X Y P).toReal -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P :=
  errorProb_ge_of_mutualInfoRV_le_of_card_le_two hcard.le
    hY.aemeasurable hX.aemeasurable hYhat.aemeasurable
    (mutualInfoRV_le_of_markov hY hX hYhat hmarkov)

/-- Mutual-information lower bound on error probability for binary classification (`|β| = 2`)
and any measurable deterministic classifier $\hat{Y} = f \circ X$. -/
theorem errorProb_ge_of_classifier_binary {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : Fintype.card β = 2)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {f : α → β}
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hf : Measurable f) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      (InformationTheory.mutualInfoRV X Y P).toReal -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y (f ∘ X) P :=
  errorProb_ge_of_mutualInfoRV_le_of_card_le_two hcard.le
    hY hX (hf.comp_aemeasurable hX)
    (mutualInfoRV_comp_classifier_le hY hX hf)

/-- Mutual-information lower bound on error probability when $|β| \le 2$ under a general
stochastic Markov chain $Y \to X \to \hat{Y}$. -/
theorem errorProb_ge_of_markov_of_card_le_two {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : Fintype.card β ≤ 2)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {Yhat : Ω → β}
    (hY : Measurable Y) (hX : Measurable X) (hYhat : Measurable Yhat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      (InformationTheory.mutualInfoRV X Y P).toReal -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P :=
  errorProb_ge_of_mutualInfoRV_le_of_card_le_two hcard
    hY.aemeasurable hX.aemeasurable hYhat.aemeasurable
    (mutualInfoRV_le_of_markov hY hX hYhat hmarkov)

/-- Mutual-information lower bound on error probability when $|β| \le 2$ for any measurable
deterministic classifier $\hat{Y} = f \circ X$. -/
theorem errorProb_ge_of_classifier_of_card_le_two {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : Fintype.card β ≤ 2)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {f : α → β}
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hf : Measurable f) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      (InformationTheory.mutualInfoRV X Y P).toReal -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y (f ∘ X) P :=
  errorProb_ge_of_mutualInfoRV_le_of_card_le_two hcard
    hY hX (hf.comp_aemeasurable hX)
    (mutualInfoRV_comp_classifier_le hY hX hf)

/-- Fano-repaired multi-class mutual-information lower bound on error probability (`|β| ≥ 2`)
under a general stochastic Markov chain $Y \to X \to \hat{Y}$. -/
theorem errorProb_ge_of_markov_multiclass {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : 2 ≤ Fintype.card β)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {Yhat : Ω → β}
    (hY : Measurable Y) (hX : Measurable X) (hYhat : Measurable Yhat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P) :
    max 0 ((2 + Real.log ((Fintype.card β : ℝ) - 1) -
      Real.sqrt ((2 + Real.log ((Fintype.card β : ℝ) - 1)) ^ 2 -
        8 * (InformationTheory.shannonEntropyRVReal Y P -
          (InformationTheory.mutualInfoRV X Y P).toReal - 2⁻¹))) / 4) ≤
      errorProb Y Yhat P :=
  errorProb_ge_of_mutualInfoRV_le_multiclass hcard
    hY.aemeasurable hX.aemeasurable hYhat.aemeasurable
    (mutualInfoRV_le_of_markov hY hX hYhat hmarkov)

/-- Fano-repaired multi-class mutual-information lower bound on error probability (`|β| ≥ 2`)
for any measurable deterministic classifier $\hat{Y} = f \circ X$. -/
theorem errorProb_ge_of_classifier_multiclass {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hcard : 2 ≤ Fintype.card β)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {X : Ω → α} {f : α → β}
    (hY : AEMeasurable Y P) (hX : AEMeasurable X P) (hf : Measurable f) :
    max 0 ((2 + Real.log ((Fintype.card β : ℝ) - 1) -
      Real.sqrt ((2 + Real.log ((Fintype.card β : ℝ) - 1)) ^ 2 -
        8 * (InformationTheory.shannonEntropyRVReal Y P -
          (InformationTheory.mutualInfoRV X Y P).toReal - 2⁻¹))) / 4) ≤
      errorProb Y (f ∘ X) P :=
  errorProb_ge_of_mutualInfoRV_le_multiclass hcard
    hY hX (hf.comp_aemeasurable hX)
    (mutualInfoRV_comp_classifier_le hY hX hf)

end Papers.arxiv_2210_01000

end

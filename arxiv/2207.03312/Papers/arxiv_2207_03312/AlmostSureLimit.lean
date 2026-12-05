module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.CesaroStrongLaw.KolmogorovSLLN
public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2207_03312.GridDensity
public import Papers.arxiv_2207_03312.SpecificRelativeEntropy

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi

/-!
# Fourth-Moment BDG Estimates and Almost-Sure Convergence to Specific Relative Entropy

This module establishes the fourth-moment Burkholder–Davis–Gundy increment estimates for bounded
$C^2$ martingale diffusions, summability of the fourth-power-weighted log-joint-density second
moments, and the almost-sure Cesàro convergence of independent grid log-likelihood ratios to the
specific relative entropy under standard Lean axioms:

1. **Fourth-moment Burkholder–Davis–Gundy bounds on diffusion increments**:
   - `Papers.«arxiv-2207.03312».integral_pow_four_sub_canonicalDiffProcess_le`,
     `Papers.«arxiv-2207.03312».integral_pow_four_sub_canonicalDiffLaw_le`,
     `Papers.«arxiv-2207.03312».integral_pow_four_sub_solvesMartingaleDiffSDE_le`, and
     `Papers.«arxiv-2207.03312».sum_integral_pow_four_grid_canonicalDiffLaw_le`: fourth-moment
     control by `bdgConst 4` times the squared quadratic-variation increment and by
     `(bdgConst 4 / δ ^ 4) * (t - s) ^ 2`.
2. **Squared log-joint-density bounds and series summability**:
   - `Papers.«arxiv-2207.03312».log_le_rpow_div`,
     `Papers.«arxiv-2207.03312».sq_log_jointGridDensity_droppedGridEval_le`,
     `Papers.«arxiv-2207.03312».memLp_log_jointGridDensity_droppedGridEval`,
     `Papers.«arxiv-2207.03312».summable_inv_pow_four_integral_sq_log_jointGridDensity`, and
     `Papers.«arxiv-2207.03312».summable_inv_sq_integral_sq_scaled_log_density_ratio`.
3. **Almost-sure Cesàro limit of grid log-likelihood ratios and non-Gaussian i.i.d. witness**:
   - `Papers.«arxiv-2207.03312».llr_map_gridEval_ae_eq`,
     `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_log_jointGridDensity_ratio`,
     `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_llr_trim_gridSigmaAlg`,
     `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_llr_map_gridEval`,
     `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_llr_of_solvesMartingaleDiffSDE`, and
     `Papers.«arxiv-2207.03312».exists_nonconstant_iid_almostSureLimit_witness`.

## Main declarations

* `Papers.«arxiv-2207.03312».integrable_pow_four_sub_canonicalDiffLaw`,
  `Papers.«arxiv-2207.03312».integral_pow_four_sub_canonicalDiffLaw_le`,
  `Papers.«arxiv-2207.03312».integral_pow_four_sub_solvesMartingaleDiffSDE_le`,
  `Papers.«arxiv-2207.03312».sum_integral_pow_four_grid_canonicalDiffLaw_le`.
* `Papers.«arxiv-2207.03312».sq_log_jointGridDensity_droppedGridEval_le`,
  `Papers.«arxiv-2207.03312».memLp_log_jointGridDensity_droppedGridEval`,
  `Papers.«arxiv-2207.03312».summable_inv_pow_four_integral_sq_log_jointGridDensity`,
  `Papers.«arxiv-2207.03312».summable_inv_sq_integral_sq_scaled_log_density_ratio`.
* `Papers.«arxiv-2207.03312».llr_map_gridEval_ae_eq`,
  `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_log_jointGridDensity_ratio`,
  `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_llr_trim_gridSigmaAlg`,
  `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_llr_map_gridEval`,
  `Papers.«arxiv-2207.03312».ae_tendsto_cesaro_llr_of_solvesMartingaleDiffSDE`,
  `Papers.«arxiv-2207.03312».exists_nonconstant_iid_almostSureLimit_witness`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Corollary 1 and Equation (2) (ll. 145–150):
    `ae_tendsto_cesaro_llr_trim_gridSigmaAlg`, `ae_tendsto_cesaro_llr_map_gridEval`,
    `ae_tendsto_cesaro_llr_of_solvesMartingaleDiffSDE`,
    `exists_nonconstant_iid_almostSureLimit_witness`.
  * Section 3 proof of Corollary 1 (Equation (10) ll. 415–417, Equation (11) ll. 425–428,
    Equation (12) ll. 430–433, and BDG fourth-moment bounds ll. 438–443):
    `log_le_rpow_div`, `sq_log_jointGridDensity_droppedGridEval_le`,
    `integral_pow_four_sub_solvesMartingaleDiffSDE_le`,
    `sum_integral_pow_four_grid_canonicalDiffLaw_le`,
    `summable_inv_pow_four_integral_sq_log_jointGridDensity`,
    `summable_inv_sq_integral_sq_scaled_log_density_ratio`,
    `ae_tendsto_cesaro_log_jointGridDensity_ratio`.
-/

public section

namespace Papers.arxiv_2207_03312

open InformationTheory ProbabilityTheory Filter Finset MeasureTheory Set Real
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Fourth-moment Burkholder–Davis–Gundy bounds for martingale diffusion increments -/

section FourthMomentBDG

private lemma map_coe_nnvolume_Ioc_zero' (T : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext s; simp [NNReal.coe_le_coe]
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

private lemma integrableOn_Ioc_nnvolume_of_cont {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hint : IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (hf.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero'] at hint
  exact (he.integrable_map_iff.mp hint).congr (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma integral_Ioc_nnvolume_eq_intervalIntegral_zero {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    (∫ s in Ioc 0 T, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 T)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [map_coe_nnvolume_Ioc_zero'] at hmap
  have hcongr : (∫ s : ℝ≥0 in Ioc 0 T, f (s : ℝ).toNNReal ∂nnvolume) =
      ∫ s in Ioc 0 T, f s ∂nnvolume :=
    integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])
  rw [intervalIntegral.integral_of_le T.coe_nonneg, hmap, hcongr]

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y : X ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Fourth-moment integrability and Burkholder–Davis–Gundy upper bound for increments of
`canonicalDiffProcess σ x` on `[0, 1]` under `IsBoundedC2Coeff δ L σ`. -/
theorem integral_pow_four_sub_canonicalDiffProcess_le {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {s t : unitInterval} (hst : s ≤ t) :
    let s₀ := unitInterval.toNNReal s
    let t₀ := unitInterval.toNNReal t
    let M₀ := canonicalDiffProcess σ x
    Integrable (fun ω ↦ (M₀ s₀ ω - M₀ t₀ ω) ^ 4) stdWienerInfinitePi ∧
      ∫ ω, (M₀ s₀ ω - M₀ t₀ ω) ^ 4 ∂stdWienerInfinitePi ≤
        bdgConst 4 * ∫ ω,
          (∫ u in (s : ℝ)..(t : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2) ^ 2 ∂stdWienerInfinitePi ∧
      bdgConst 4 * (∫ ω,
          (∫ u in (s : ℝ)..(t : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2) ^ 2 ∂stdWienerInfinitePi) ≤
        (bdgConst 4 / δ ^ 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  intro s₀ t₀ M₀
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let hm : ∀ u : ℝ≥0, StronglyMeasurable (gluedWienerProcess u) :=
    fun u ↦ (measurable_gluedWienerProcess u).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess P₀ :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcB : ∀ᵐ ω ∂P₀, Continuous (fun u ↦ gluedWienerProcess u ω) :=
    .of_forall continuous_gluedWienerProcess
  have hsol : SolvesMartingaleDiffSDE ℱ gluedWienerProcess P₀ hB σ x M₀ :=
    solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  have hst_nn : s₀ ≤ t₀ := NNReal.coe_le_coe.mp hst
  have hs1 : s₀ ≤ 1 := NNReal.coe_le_coe.mp s.2.2
  have ht1 : t₀ ≤ 1 := NNReal.coe_le_coe.mp t.2.2
  let 𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    { seq := fun r ↦ ℱ (s₀ + r)
      mono' := fun _ _ hr ↦ ℱ.mono (by gcongr)
      le' := fun r ↦ ℱ.le (s₀ + r) }
  let H₁ : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ if u ≤ 1 then σ (M₀ u ω) else 0
  let H₂ : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ if u ≤ s₀ then σ (M₀ u ω) else 0
  let H₀ : ℝ≥0 → Ω₀ → ℝ := H₁ - H₂
  have hH₁ : BrownianIntegrable ℱ P₀ H₁ := hsol.brownianIntegrable.ite_le_const 1
  have hH₂ : BrownianIntegrable ℱ P₀ H₂ := hsol.brownianIntegrable.ite_le_const s₀
  have hH₀ : BrownianIntegrable ℱ P₀ H₀ := hH₁.sub hH₂
  let N : ℝ≥0 → Ω₀ → ℝ := fun r ω ↦ M₀ (min (s₀ + r) 1) ω - M₀ s₀ ω
  let A : ℝ≥0 → Ω₀ → ℝ := fun r ω ↦ itoQuadVar H₀ (s₀ + r) ω
  have hN_sa : StronglyAdapted 𝒢 N := fun r ↦
    ((hsol.stronglyAdapted (min (s₀ + r) 1)).mono
      (ℱ.mono (min_le_left (s₀ + r) 1))).sub
      ((hsol.stronglyAdapted s₀).mono (ℱ.mono (le_add_of_nonneg_right r.2)))
  have hN_cont : ∀ ω : Ω₀, Continuous (fun r ↦ N r ω) := fun ω ↦
    ((continuous_canonicalDiffProcess hσ x ω).comp
      ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
  have hN0 : ∀ ω : Ω₀, N 0 ω = 0 := fun ω ↦ by
    dsimp only [N]; rw [add_zero, min_eq_left hs1, sub_self]
  have hN_ae_eq (r : ℝ≥0) : N r =ᵐ[P₀] hB.itoIntegral H₀ (s₀ + r) := by
    have hm1 : min (s₀ + r) 1 ≤ 1 := min_le_right _ _
    have hms : min (s₀ + r) s₀ = s₀ := min_eq_right (le_add_of_nonneg_right r.2)
    filter_upwards [hsol.ae_eq_itoIntegral hm1, hsol.ae_eq_itoIntegral hs1,
      (hB.itoIntegral_indicator_Iic_indist hcB hsol.brownianIntegrable 1).ae_eq_eval (s₀ + r),
      (hB.itoIntegral_indicator_Iic_indist hcB hsol.brownianIntegrable s₀).ae_eq_eval (s₀ + r),
      (hB.itoIntegral_sub_indist hcB hH₁ hH₂).ae_eq_eval (s₀ + r)] with ω heq1 heqs hi1 his hsub
    dsimp only [N, H₁, H₂, H₀, Pi.sub_apply] at hi1 his hsub ⊢
    rw [heq1, heqs, hsub, hi1, his, hms]; ring
  have hI_mart := hB.martingale_itoIntegral hcB hH₀
  have hN_mart : Martingale N 𝒢 P₀ :=
    ⟨hN_sa, fun r₁ r₂ hr ↦ (condExp_congr_ae (hN_ae_eq r₂)).trans
      ((hI_mart.condExp_ae_eq (show s₀ + r₁ ≤ s₀ + r₂ by gcongr)).trans (hN_ae_eq r₁).symm)⟩
  have hA_sa : StronglyAdapted 𝒢 A := fun r ↦
    (isStronglyPredictable_itoQuadVar hH₀.isStronglyPredictable).stronglyAdapted (s₀ + r)
  have hA_eq (r : ℝ≥0) (ω : Ω₀) : A r ω =
      ∫ u in (s₀ : ℝ)..((min (s₀ + r) 1 : ℝ≥0) : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2 := by
    let q : ℝ≥0 → ℝ := fun u ↦ (σ (M₀ u ω)) ^ 2
    have hqc : Continuous q := (hσ.continuous.pow 2).comp (continuous_canonicalDiffProcess hσ x ω)
    let b₁ : ℝ≥0 := min (s₀ + r) 1
    have hb₁_le : b₁ ≤ s₀ + r := min_le_left _ _
    have hs_le : s₀ ≤ s₀ + r := le_add_of_nonneg_right r.2
    have hind_congr : ∀ u ∈ Ioc 0 (s₀ + r),
        (H₀ u ω) ^ 2 = (Ioc 0 b₁).indicator q u - (Ioc 0 s₀).indicator q u := fun u hu ↦ by
      have hu0 : 0 < u := hu.1
      have hub₁ : u ∈ Ioc 0 b₁ ↔ u ≤ 1 :=
        ⟨fun h ↦ h.2.trans (min_le_right _ _), fun h ↦ ⟨hu0, le_min hu.2 h⟩⟩
      have hus : u ∈ Ioc 0 s₀ ↔ u ≤ s₀ := ⟨fun h ↦ h.2, fun h ↦ ⟨hu0, h⟩⟩
      by_cases hs' : u ≤ s₀
      · have h1' : u ≤ 1 := hs'.trans hs1
        simp [H₀, H₁, H₂, q, hs', h1', hub₁.mpr h1', hus.mpr hs']
      · by_cases h1' : u ≤ 1
        · simp [H₀, H₁, H₂, q, hs', h1', hub₁.mpr h1', mt hus.mp hs']
        · simp [H₀, H₁, H₂, q, hs', h1', mt hub₁.mp h1', mt hus.mp hs']
    have hint_b₁ : IntegrableOn ((Ioc 0 b₁).indicator q) (Ioc 0 (s₀ + r)) nnvolume :=
      (integrableOn_Ioc_nnvolume_of_cont hqc (s₀ + r)).indicator measurableSet_Ioc
    have hint_s₀ : IntegrableOn ((Ioc 0 s₀).indicator q) (Ioc 0 (s₀ + r)) nnvolume :=
      (integrableOn_Ioc_nnvolume_of_cont hqc (s₀ + r)).indicator measurableSet_Ioc
    have heval (b : ℝ≥0) (hb : b ≤ s₀ + r) :
        (∫ u in Ioc 0 (s₀ + r), (Ioc 0 b).indicator q u ∂nnvolume) =
          ∫ u in (0 : ℝ)..(b : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2 := by
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc_right hb),
        integral_Ioc_nnvolume_eq_intervalIntegral_zero]
    have hg_int (a c : ℝ) : IntervalIntegrable (fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2)
        volume a c := (hqc.comp continuous_real_toNNReal).intervalIntegrable a c
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 s₀) (hg_int s₀ b₁)
    dsimp only [A]
    rw [itoQuadVar_apply, setIntegral_congr_fun measurableSet_Ioc hind_congr,
      integral_sub hint_b₁ hint_s₀, heval b₁ hb₁_le, heval s₀ hs_le]
    linarith [hadj]
  have hA_cont : ∀ ω : Ω₀, Continuous (fun r ↦ A r ω) := fun ω ↦ by
    have hgc : Continuous (fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2) :=
      (hσ.continuous.pow 2).comp ((continuous_canonicalDiffProcess hσ x ω).comp
        continuous_real_toNNReal)
    have hprim : Continuous (fun b : ℝ ↦ ∫ u in (s₀ : ℝ)..b, (σ (M₀ u.toNNReal ω)) ^ 2) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hgc.intervalIntegrable a b) (s₀ : ℝ)
    have hmin_c : Continuous (fun r : ℝ≥0 ↦ ((min (s₀ + r) 1 : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp ((continuous_const.add continuous_id).min continuous_const)
    have hcomp := hprim.comp hmin_c
    rwa [show (fun b : ℝ ↦ ∫ u in (s₀ : ℝ)..b, (σ (M₀ u.toNNReal ω)) ^ 2) ∘
        (fun r : ℝ≥0 ↦ ((min (s₀ + r) 1 : ℝ≥0) : ℝ)) = fun r ↦ A r ω from
        funext fun r ↦ (hA_eq r ω).symm] at hcomp
  have hA_mono : ∀ ω : Ω₀, Monotone (fun r ↦ A r ω) := fun ω r₁ r₂ hr ↦ by
    have hMc : Continuous (fun u : ℝ≥0 ↦ σ (M₀ u ω)) :=
      hσ.continuous.comp (continuous_canonicalDiffProcess hσ x ω)
    have hqc : Continuous (fun u : ℝ≥0 ↦ (σ (M₀ u ω)) ^ 2) := hMc.pow 2
    have hH₀_meas : Measurable (fun u : ℝ≥0 ↦ (H₀ u ω) ^ 2) :=
      ((Measurable.ite measurableSet_Iic hMc.measurable measurable_const).sub
        (Measurable.ite measurableSet_Iic hMc.measurable measurable_const)).pow_const 2
    have hH₀_int : IntegrableOn (fun u ↦ (H₀ u ω) ^ 2) (Ioc 0 (s₀ + r₂)) nnvolume := by
      refine (integrableOn_Ioc_nnvolume_of_cont hqc (s₀ + r₂)).mono'
        hH₀_meas.aestronglyMeasurable (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      dsimp only [H₀, H₁, H₂, Pi.sub_apply]
      by_cases h1 : u ≤ 1 <;> by_cases hs' : u ≤ s₀ <;> simp [h1, hs', sq_nonneg]
    dsimp only [A]
    rw [itoQuadVar_apply, itoQuadVar_apply]
    exact setIntegral_mono_set hH₀_int (.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (show s₀ + r₁ ≤ s₀ + r₂ by gcongr)))
  have hA0 : ∀ ω : Ω₀, A 0 ω = 0 := fun ω ↦ by
    rw [hA_eq 0 ω, add_zero, min_eq_left hs1, intervalIntegral.integral_same]
  have hQV_ito := hB.martingale_sq_itoIntegral_sub_itoQuadVar hcB hH₀
  have hQV : Martingale (fun r ω ↦ (N r ω) ^ 2 - A r ω) 𝒢 P₀ := by
    have hsa : StronglyAdapted 𝒢 (fun r ω ↦ (N r ω) ^ 2 - A r ω) :=
      fun r ↦ ((hN_sa r).pow 2).sub (hA_sa r)
    have hae (r : ℝ≥0) : (fun ω ↦ (N r ω) ^ 2 - A r ω) =ᵐ[P₀]
        fun ω ↦ (hB.itoIntegral H₀ (s₀ + r) ω) ^ 2 - itoQuadVar H₀ (s₀ + r) ω :=
      (hN_ae_eq r).mono fun ω hω ↦ by dsimp only [A]; rw [hω]
    exact ⟨hsa, fun r₁ r₂ hr ↦ (condExp_congr_ae (hae r₂)).trans
      ((hQV_ito.condExp_ae_eq (show s₀ + r₁ ≤ s₀ + r₂ by gcongr)).trans (hae r₁).symm)⟩
  let T : ℝ≥0 := t₀ - s₀
  let Δ : ℝ := (t : ℝ) - (s : ℝ)
  have hsT : s₀ + T = t₀ := add_tsub_cancel_of_le hst_nn
  have hbdg := lintegral_enorm_rpow_le_of_martingale_quadVar hN_mart hN_cont hN0 hA_sa hA_cont
    hA_mono hA0 hQV T (by norm_num : (0 : ℝ) < 4)
  have hNT (ω : Ω₀) : (N T ω) ^ 4 = (M₀ s₀ ω - M₀ t₀ ω) ^ 4 := by
    dsimp only [N]; rw [hsT, min_eq_left ht1]; ring
  have hAT (ω : Ω₀) : A T ω = ∫ u in (s : ℝ)..(t : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2 := by
    rw [hA_eq T ω, hsT, min_eq_left ht1]; rfl
  have hAT_nn (ω : Ω₀) : 0 ≤ A T ω := by rw [← hA0 ω]; exact hA_mono ω bot_le
  have hAT_bdd (ω : Ω₀) : A T ω ≤ Δ / δ ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
      (C := (δ ^ 2)⁻¹) (f := fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2) fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← inv_pow]
        exact pow_le_pow_left₀ (hσ.pos _).le (hσ.lt_delta_inv _).le 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)), ← hAT ω,
      abs_of_nonneg (hAT_nn ω)] at h
    exact h.trans_eq (by dsimp only [Δ]; ring)
  have hAT2_int : Integrable (fun ω ↦ (A T ω) ^ 2) P₀ :=
    Integrable.of_bound (((hA_sa T).mono (𝒢.le T)).pow 2).aestronglyMeasurable
      ((Δ / δ ^ 2) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact pow_le_pow_left₀ (hAT_nn ω) (hAT_bdd ω) 2)
  have hlhs_eq : (∫⁻ ω, ‖N T ω‖ₑ ^ (4 : ℝ) ∂P₀) =
      ∫⁻ ω, ENNReal.ofReal ((M₀ s₀ ω - M₀ t₀ ω) ^ 4) ∂P₀ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_ofNat, Even.pow_abs (by decide), hNT ω]
  have hrhs_eq : (∫⁻ ω, ENNReal.ofReal (A T ω) ^ ((4 : ℝ) / 2) ∂P₀) =
      ENNReal.ofReal (∫ ω, (A T ω) ^ 2 ∂P₀) := by
    refine (lintegral_congr fun ω ↦ ?_).trans
      (ofReal_integral_eq_lintegral_ofReal hAT2_int (.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [show (4 : ℝ) / 2 = 2 by norm_num, ENNReal.ofReal_rpow_of_nonneg (hAT_nn ω) zero_le_two,
      Real.rpow_two]
  rw [hlhs_eq, hrhs_eq, ← ENNReal.ofReal_mul (bdgConst_nonneg 4)] at hbdg
  have hM_sub_aesm : AEStronglyMeasurable (fun ω ↦ (M₀ s₀ ω - M₀ t₀ ω) ^ 4) P₀ :=
    (((hsol.stronglyAdapted s₀).mono (ℱ.le s₀)).sub
      ((hsol.stronglyAdapted t₀).mono (ℱ.le t₀)) |>.pow 4).aestronglyMeasurable
  have hint4 : Integrable (fun ω ↦ (M₀ s₀ ω - M₀ t₀ ω) ^ 4) P₀ :=
    ⟨hM_sub_aesm, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mpr
      (hbdg.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint4 (.of_forall fun _ ↦ by positivity)] at hbdg
  have hreal_bdg : (∫ ω, (M₀ s₀ ω - M₀ t₀ ω) ^ 4 ∂P₀) ≤ bdgConst 4 * ∫ ω, (A T ω) ^ 2 ∂P₀ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbdg
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (bdgConst_nonneg 4)
        (integral_nonneg fun _ ↦ sq_nonneg _))] at h
  have hAT2_le : bdgConst 4 * (∫ ω, (A T ω) ^ 2 ∂P₀) ≤
      (bdgConst 4 / δ ^ 4) * Δ ^ 2 := by
    have hmono : (∫ ω, (A T ω) ^ 2 ∂P₀) ≤ (Δ / δ ^ 2) ^ 2 :=
      (integral_mono hAT2_int (integrable_const _) fun ω ↦
        pow_le_pow_left₀ (hAT_nn ω) (hAT_bdd ω) 2).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hmono (bdgConst_nonneg 4)).trans_eq
      (by field_simp [hσ.delta_pos.ne'])
  simp_rw [hAT] at hreal_bdg hAT2_le
  exact ⟨hint4, hreal_bdg, hAT2_le⟩

private lemma aestronglyMeasurable_sq_intervalIntegral_unitPathExtend {σ : ℝ → ℝ}
    (hσc : Continuous σ) (s t : unitInterval) (μ : Measure C(unitInterval, ℝ)) :
    AEStronglyMeasurable (fun γ : C(unitInterval, ℝ) ↦
      (∫ u in (s : ℝ)..(t : ℝ), (σ (unitPathExtend γ u.toNNReal)) ^ 2) ^ 2) μ := by
  let a (n : ℕ) (k : ℕ) : ℝ := (s : ℝ) + ((k : ℝ) / (n : ℝ)) * ((t : ℝ) - (s : ℝ))
  let R (n : ℕ) (γ : C(unitInterval, ℝ)) : ℝ :=
    (((t : ℝ) - (s : ℝ)) / (n : ℝ)) *
      ∑ k : Fin n, (σ (unitPathExtend γ (a n (k.1 + 1)).toNNReal)) ^ 2
  have hR_c (n : ℕ) : Continuous (R n) := by
    refine continuous_const.mul (continuous_finset_sum_real _ fun k _ ↦ ?_)
    have hpt : Continuous (fun γ : C(unitInterval, ℝ) ↦
        unitPathExtend γ (a n (k.1 + 1)).toNNReal) := by
      simp_rw [unitPathExtend_apply]
      exact continuous_eval_const _
    exact (hσc.pow 2).comp hpt
  have hlim (γ : C(unitInterval, ℝ)) :
      Tendsto (fun n ↦ R n γ) atTop
        (𝓝 (∫ u in (s : ℝ)..(t : ℝ), (σ (unitPathExtend γ u.toNNReal)) ^ 2)) := by
    let F (u : ℝ) : ℝ := (σ (unitPathExtend γ u.toNNReal)) ^ 2
    have hFc : Continuous F :=
      (hσc.pow 2).comp ((continuous_unitPathExtend γ).comp continuous_real_toNNReal)
    by_cases hst_eq : (t : ℝ) = (s : ℝ)
    · simp only [R, hst_eq, sub_self, zero_div, zero_mul, intervalIntegral.integral_same]
      exact tendsto_const_nhds
    · rw [Metric.tendsto_atTop]; intro ε hε
      let K : Set ℝ := Set.uIcc (s : ℝ) (t : ℝ)
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_uIcc.uniformContinuousOn_of_continuous hFc.continuousOn)
        (ε / (2 * |(t : ℝ) - (s : ℝ)|))
        (div_pos hε (mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hst_eq))))
      obtain ⟨N, hN⟩ := exists_nat_gt (|(t : ℝ) - (s : ℝ)| / δ₀)
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := (Nat.zero_lt_succ N).trans_le hn
      have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
        (a := a n) (n := n) fun k _ ↦ hFc.intervalIntegrable _ _
      have ha0 : a n 0 = (s : ℝ) := by simp [a]
      have han : a n n = (t : ℝ) := by dsimp only [a]; rw [div_self hnr_pos.ne']; ring
      rw [ha0, han] at hadj
      rw [Real.dist_eq, ← hadj, ← Fin.sum_univ_eq_sum_range]
      dsimp only [R]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hstep_lt : |(t : ℝ) - (s : ℝ)| / (n : ℝ) < δ₀ := by
        rw [div_lt_iff₀ hnr_pos, ← div_lt_iff₀' hδ₀_pos]
        exact hN.trans_le (by exact_mod_cast le_trans (Nat.le_succ N) hn)
      have ha_in_K (j : ℕ) (hj : j ≤ n) : a n j ∈ K := by
        dsimp only [K, a]; rw [Set.uIcc_eq_union]
        have hj0 : 0 ≤ (j : ℝ) / (n : ℝ) := div_nonneg j.cast_nonneg hnr_pos.le
        have hj1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one₀ hnr_pos).mpr (by exact_mod_cast hj)
        rcases le_total (s : ℝ) (t : ℝ) with hle | hle
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        (g := fun _ : Fin n ↦ (ε / (2 * |(t : ℝ) - (s : ℝ)|)) *
          (|(t : ℝ) - (s : ℝ)| / (n : ℝ))) fun k _ ↦ ?_)).trans_lt ?_
      · have hlen : a n (k.1 + 1) - a n k.1 = ((t : ℝ) - (s : ℝ)) / (n : ℝ) := by
          dsimp only [a]; push_cast; field_simp [hnr_pos.ne']; ring
        rw [show (((t : ℝ) - (s : ℝ)) / (n : ℝ)) * F (a n (k.1 + 1)) =
            ∫ _ in a n k.1..a n (k.1 + 1), F (a n (k.1 + 1)) by
              rw [intervalIntegral.integral_const, hlen, smul_eq_mul],
          ← intervalIntegral.integral_sub intervalIntegrable_const (hFc.intervalIntegrable _ _),
          ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := ε / (2 * |(t : ℝ) - (s : ℝ)|)) fun u hu ↦ ?_).trans_eq
          (by rw [hlen, abs_div, abs_of_pos hnr_pos])
        have hu_mem : u ∈ K := uIcc_subset_uIcc (ha_in_K k.1 k.2.le) (ha_in_K (k.1 + 1) k.2)
          (uIoc_subset_uIcc hu)
        have hdist : dist (a n (k.1 + 1)) u < δ₀ := by
          have hu' := uIoc_subset_uIcc hu
          rw [Real.dist_eq]
          have habs : |a n (k.1 + 1) - u| ≤ |a n (k.1 + 1) - a n k.1| := by
            rcases le_total (a n k.1) (a n (k.1 + 1)) with hle | hle
            · rw [Set.uIcc_of_le hle, Set.mem_Icc] at hu'
              rw [abs_le, abs_of_nonneg (sub_nonneg.mpr hle)]
              constructor <;> linarith [hu'.1, hu'.2]
            · rw [Set.uIcc_of_ge hle, Set.mem_Icc] at hu'
              rw [abs_le, abs_of_nonpos (sub_nonpos.mpr hle)]
              constructor <;> linarith [hu'.1, hu'.2]
          rw [hlen, abs_div, abs_of_pos hnr_pos] at habs
          exact habs.trans_lt hstep_lt
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ₀ (a n (k.1 + 1)) (ha_in_K (k.1 + 1) k.2) u hu_mem hdist).le
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have habs_ne : |(t : ℝ) - (s : ℝ)| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hst_eq)
        have hsimpl : (n : ℝ) * ((ε / (2 * |(t : ℝ) - (s : ℝ)|)) *
            (|(t : ℝ) - (s : ℝ)| / (n : ℝ))) = ε / 2 := by
          field_simp [hnr_pos.ne', habs_ne]
        rw [hsimpl]; exact half_lt_self hε
  exact (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hR_c n).aestronglyMeasurable)
    (.of_forall hlim)).pow 2

/-- Fourth-moment integrability of `(γ s - γ t) ^ 4` under `canonicalDiffLaw σ x` for
`IsBoundedC2Coeff δ L σ`. -/
theorem integrable_pow_four_sub_canonicalDiffLaw {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) (s t : unitInterval) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦ (γ s - γ t) ^ 4) (canonicalDiffLaw σ x) := by
  have hsol := solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  have hc : Continuous (fun γ : C(unitInterval, ℝ) ↦ (γ s - γ t) ^ 4) :=
    ((continuous_coordProc s).sub (continuous_coordProc t)).pow 4
  rw [← processUnitLaw_canonicalDiffProcess hσ x, processUnitLaw_def,
    integrable_map_measure hc.aestronglyMeasurable
      (aemeasurable_aeUnitIntervalRestrict
        (ae_of_all stdWienerInfinitePi (continuous_canonicalDiffProcess hσ x))
        fun r ↦ ((hsol.adapted r).mono ((Filtration.natural _ _).le r) le_rfl).aemeasurable)]
  rcases le_total s t with hst | hts
  · exact (integral_pow_four_sub_canonicalDiffProcess_le hσ x hst).1.congr (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
        aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)])
  · exact (integral_pow_four_sub_canonicalDiffProcess_le hσ x hts).1.congr (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
        aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)]; ring)

/-- Fourth-moment Burkholder–Davis–Gundy upper bound on `canonicalDiffLaw σ x` (`s ≤ t`). -/
theorem integral_pow_four_sub_canonicalDiffLaw_le {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {s t : unitInterval} (hst : s ≤ t) :
    ∫ γ, (γ s - γ t) ^ 4 ∂(canonicalDiffLaw σ x) ≤
        bdgConst 4 * ∫ γ,
          (∫ u in (s : ℝ)..(t : ℝ), (σ (unitPathExtend γ u.toNNReal)) ^ 2) ^ 2
          ∂(canonicalDiffLaw σ x) ∧
      bdgConst 4 * (∫ γ,
          (∫ u in (s : ℝ)..(t : ℝ), (σ (unitPathExtend γ u.toNNReal)) ^ 2) ^ 2
          ∂(canonicalDiffLaw σ x)) ≤
        (bdgConst 4 / δ ^ 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have hsol := solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  obtain ⟨_, hbdg1, hbdg2⟩ := integral_pow_four_sub_canonicalDiffProcess_le hσ x hst
  have hc4 : Continuous (fun γ : C(unitInterval, ℝ) ↦ (γ s - γ t) ^ 4) :=
    ((continuous_coordProc s).sub (continuous_coordProc t)).pow 4
  have hlhs : (∫ γ, (γ s - γ t) ^ 4 ∂(canonicalDiffLaw σ x)) =
      ∫ ω, (canonicalDiffProcess σ x (unitInterval.toNNReal s) ω -
        canonicalDiffProcess σ x (unitInterval.toNNReal t) ω) ^ 4 ∂stdWienerInfinitePi := by
    rw [← processUnitLaw_canonicalDiffProcess hσ x, integral_processUnitLaw stdWienerInfinitePi
      (ae_of_all stdWienerInfinitePi (continuous_canonicalDiffProcess hσ x))
      (fun r ↦ ((hsol.adapted r).mono ((Filtration.natural _ _).le r) le_rfl).aemeasurable)
      hc4.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
      aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)]
  have hmid : (∫ γ, (∫ u in (s : ℝ)..(t : ℝ), (σ (unitPathExtend γ u.toNNReal)) ^ 2) ^ 2
        ∂(canonicalDiffLaw σ x)) =
      ∫ ω, (∫ u in (s : ℝ)..(t : ℝ), (σ (canonicalDiffProcess σ x u.toNNReal ω)) ^ 2) ^ 2
        ∂stdWienerInfinitePi := by
    rw [← processUnitLaw_canonicalDiffProcess hσ x, integral_processUnitLaw stdWienerInfinitePi
      (ae_of_all stdWienerInfinitePi (continuous_canonicalDiffProcess hσ x))
      (fun r ↦ ((hsol.adapted r).mono ((Filtration.natural _ _).le r) le_rfl).aemeasurable)
      (aestronglyMeasurable_sq_intervalIntegral_unitPathExtend hσ.continuous s t _)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (Subtype.coe_le_coe.mpr hst)] at hu
    have hu1 : u.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr (hu.2.trans t.2.2)
    rw [unitPathExtend_of_le_one _ hu1,
      aeUnitIntervalRestrict_apply_of_continuous (continuous_canonicalDiffProcess hσ x ω)]; rfl
  rw [hlhs, hmid]
  exact ⟨hbdg1, hbdg2⟩

/-- Fourth-moment Burkholder–Davis–Gundy upper bound along any filtered solution
`SolvesMartingaleDiffSDE ℱ B S hB σ x M` (`s ≤ t` in `unitInterval`). -/
theorem integral_pow_four_sub_solvesMartingaleDiffSDE_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
    {δ L : ℝ} {σ : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    {s t : unitInterval} (hst : s ≤ t) :
    ∫ ω, (M (unitInterval.toNNReal s) ω - M (unitInterval.toNNReal t) ω) ^ 4 ∂S ≤
        bdgConst 4 * ∫ ω, (∫ u in (s : ℝ)..(t : ℝ), (σ (M u.toNNReal ω)) ^ 2) ^ 2 ∂S ∧
      bdgConst 4 * (∫ ω, (∫ u in (s : ℝ)..(t : ℝ), (σ (M u.toNNReal ω)) ^ 2) ^ 2 ∂S) ≤
        (bdgConst 4 / δ ^ 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  obtain ⟨h1, h2⟩ := integral_pow_four_sub_canonicalDiffLaw_le hσ x hst
  have hc4 : Continuous (fun γ : C(unitInterval, ℝ) ↦ (γ s - γ t) ^ 4) :=
    ((continuous_coordProc s).sub (continuous_coordProc t)).pow 4
  have hlhs : (∫ γ, (γ s - γ t) ^ 4 ∂(canonicalDiffLaw σ x)) =
      ∫ ω, (M (unitInterval.toNNReal s) ω - M (unitInterval.toNNReal t) ω) ^ 4 ∂S := by
    rw [← hM.processUnitLaw_eq_canonicalDiffLaw hσ, integral_processUnitLaw S hM.ae_continuous
      (fun r ↦ ((hM.adapted r).mono (ℱ.le r) le_rfl).aemeasurable) hc4.aestronglyMeasurable]
    refine integral_congr_ae (hM.ae_continuous.mono fun ω hcω ↦ ?_)
    dsimp only
    rw [aeUnitIntervalRestrict_apply_toNNReal hcω, aeUnitIntervalRestrict_apply_toNNReal hcω]
  have hmid : (∫ γ, (∫ u in (s : ℝ)..(t : ℝ), (σ (unitPathExtend γ u.toNNReal)) ^ 2) ^ 2
        ∂(canonicalDiffLaw σ x)) =
      ∫ ω, (∫ u in (s : ℝ)..(t : ℝ), (σ (M u.toNNReal ω)) ^ 2) ^ 2 ∂S := by
    rw [← hM.processUnitLaw_eq_canonicalDiffLaw hσ, integral_processUnitLaw S hM.ae_continuous
      (fun r ↦ ((hM.adapted r).mono (ℱ.le r) le_rfl).aemeasurable)
      (aestronglyMeasurable_sq_intervalIntegral_unitPathExtend hσ.continuous s t _)]
    refine integral_congr_ae (hM.ae_continuous.mono fun ω hcω ↦ ?_)
    dsimp only; congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (Subtype.coe_le_coe.mpr hst)] at hu
    have hu1 : u.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr (hu.2.trans t.2.2)
    rw [unitPathExtend_of_le_one _ hu1, aeUnitIntervalRestrict_apply_of_continuous hcω]; rfl
  rw [hlhs, hmid] at h1
  rw [hmid] at h2
  exact ⟨h1, h2⟩

/-- Uniform grid sum bound $\sum_{i < k} \mathbb{E}[(X_{i/k} - X_{(i+1)/k})^4] \le
\mathrm{bdgConst}(4) / (\delta^4 k)$ under `canonicalDiffLaw σ x` (`1 ≤ k`). -/
theorem sum_integral_pow_four_grid_canonicalDiffLaw_le {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : Fin k, ∫ γ, (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4
        ∂(canonicalDiffLaw σ x) ≤
      bdgConst 4 / (δ ^ 4 * (k : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine (Finset.sum_le_sum (g := fun _ : Fin k ↦ (bdgConst 4 / δ ^ 4) * ((k : ℝ)⁻¹) ^ 2)
    fun i _ ↦ ?_).trans_eq ?_
  · obtain ⟨h1, h2⟩ := integral_pow_four_sub_canonicalDiffLaw_le hσ x
      (monotone_gridTime k i.castSucc_le_succ)
    have hlen : (gridTime k i.succ : ℝ) - (gridTime k i.castSucc : ℝ) = (k : ℝ)⁻¹ := by
      rw [gridTime_coe_of_ne_zero hk0, gridTime_coe_of_ne_zero hk0, Fin.val_succ, Fin.val_castSucc]
      push_cast; field_simp [hkr.ne']; ring
    exact h1.trans (h2.trans_eq (by rw [hlen]))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hσ.delta_pos.ne', hkr.ne']

end FourthMomentBDG

/-! ### 2. Squared log-joint-density bounds and fourth-power series summability -/

section LogGridDensityMoments

/-- Elementary logarithm growth bound $\log u \le u^r / r$ for all $u > 0$ and $r > 0$. -/
theorem log_le_rpow_div {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log u ≤ u ^ r / r := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu r)
  rw [Real.log_rpow hu r] at h1
  rw [le_div_iff₀ hr, mul_comm]
  linarith

private lemma sq_sum_fin_le (k : ℕ) (f : Fin k → ℝ) :
    (∑ i : Fin k, f i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (f i) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    let m : ℝ := (∑ i : Fin k, f i) / (k : ℝ)
    have h0 : 0 ≤ ∑ i : Fin k, (f i - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin k, (f i - m) ^ 2 =
        (∑ i : Fin k, (f i) ^ 2) - (∑ i : Fin k, f i) ^ 2 / (k : ℝ) := by
      have hterm : ∀ i : Fin k, (f i - m) ^ 2 = ((f i) ^ 2 - 2 * m * f i) + m ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [m]; field_simp [hkr]; ring
    rw [hexp, sub_nonneg, div_le_iff₀ (Nat.cast_pos.mpr hk)] at h0
    linarith

/-- Pointwise upper bound on $(\log \ell_k(\gamma_{(k)}))^2$ via Euclidean transition density
estimates (`densityLowerConst δ L`) for `1 ≤ k` and `γ 0 = x`. -/
theorem sq_log_jointGridDensity_droppedGridEval_le {δ L : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : IsBoundedC2Coeff δ L ℓ) {x : ℝ} {k : ℕ} (hk : 1 ≤ k) {γ : C(unitInterval, ℝ)}
    (hγ0 : γ 0 = x) :
    (Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))) ^ 2 ≤
      4 * (densityLowerConst δ L) ^ 2 + 4 * (k : ℝ) ^ 2 * (Real.log (δ ^ 2)) ^ 2 +
        (k : ℝ) ^ 2 * (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2 +
        ((k : ℝ) ^ 3 / δ ^ 4) *
          ∑ i : Fin k, (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4 := by
  let C := densityLowerConst δ L
  let d4 : Fin k → ℝ := fun i ↦ (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht_mem : (k : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hkr, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)⟩
  have hδ := hℓ.delta_pos
  have hterm_sq (i : Fin k) :
      (Real.log (martingaleTransitionDensity ℓ (k : ℝ)⁻¹
          (γ (gridTime k i.castSucc)) (γ (gridTime k i.succ)))) ^ 2 ≤
        (4 * C ^ 2 / (k : ℝ) ^ 2 + 4 * (Real.log (δ ^ 2)) ^ 2 +
          (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2) +
          ((k : ℝ) ^ 2 / δ ^ 4) * d4 i := by
    let a := γ (gridTime k i.castSucc)
    let b := γ (gridTime k i.succ)
    obtain ⟨hlo, hhi⟩ := martingaleTransitionDensity_euclidean_bounds hℓ ht_mem a b
    have hrt : 0 < Real.sqrt (2 * Real.pi * (k : ℝ)⁻¹) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht_mem.1)
    have hlog_rt : -Real.log (Real.sqrt (2 * Real.pi * (k : ℝ)⁻¹)) =
        (1 / 2 : ℝ) * Real.log ((k : ℝ) / (2 * Real.pi)) := by
      rw [Real.log_sqrt (mul_pos (mul_pos two_pos Real.pi_pos) ht_mem.1).le,
        show 2 * Real.pi * (k : ℝ)⁻¹ = ((k : ℝ) / (2 * Real.pi))⁻¹ by
          field_simp [hkr.ne', Real.pi_pos.ne'],
        Real.log_inv]; ring
    have hlo_log : -(C / (k : ℝ)) + Real.log (δ ^ 2) +
        (1 / 2 : ℝ) * Real.log ((k : ℝ) / (2 * Real.pi)) -
        ((k : ℝ) / (2 * δ ^ 2)) * (a - b) ^ 2 ≤
          Real.log (martingaleTransitionDensity ℓ (k : ℝ)⁻¹ a b) := by
      refine le_trans ?_ (Real.log_le_log (by positivity) hlo)
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (Real.exp_pos _).ne' (div_pos (pow_pos hδ 2) hrt).ne',
        Real.log_exp, Real.log_div (pow_pos hδ 2).ne' hrt.ne', Real.log_exp]
      have h1 : -(a - b) ^ 2 / (2 * (k : ℝ)⁻¹ * δ ^ 2) =
          -((k : ℝ) / (2 * δ ^ 2)) * (a - b) ^ 2 := by field_simp [hkr.ne', hδ.ne']
      have h2 : -C * (k : ℝ)⁻¹ = -(C / (k : ℝ)) := by ring
      dsimp only [C] at h2 ⊢
      linarith [hlog_rt]
    have hhi_log : Real.log (martingaleTransitionDensity ℓ (k : ℝ)⁻¹ a b) ≤
        C / (k : ℝ) - Real.log (δ ^ 2) +
          (1 / 2 : ℝ) * Real.log ((k : ℝ) / (2 * Real.pi)) := by
      have hexp_le : Real.exp (-δ ^ 2 * (a - b) ^ 2 / (2 * (k : ℝ)⁻¹)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg δ, sq_nonneg (a - b)]) (by positivity))
      have hhi' : martingaleTransitionDensity ℓ (k : ℝ)⁻¹ a b ≤
          Real.exp (C * (k : ℝ)⁻¹) * (1 / (δ ^ 2 * Real.sqrt (2 * Real.pi * (k : ℝ)⁻¹))) :=
        hhi.trans ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _))
      refine (Real.log_le_log (martingaleTransitionDensity_pos hℓ ht_mem a b) hhi').trans_eq ?_
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, one_div,
        Real.log_inv, Real.log_mul (pow_pos hδ 2).ne' hrt.ne']
      have h2 : C * (k : ℝ)⁻¹ = C / (k : ℝ) := by ring
      dsimp only [C] at h2 ⊢
      linarith [hlog_rt]
    let u₁ : ℝ := C / (k : ℝ)
    let u₂ : ℝ := |Real.log (δ ^ 2)|
    let u₃ : ℝ := (1 / 2 : ℝ) * |Real.log ((k : ℝ) / (2 * Real.pi))|
    let u₄ : ℝ := ((k : ℝ) / (2 * δ ^ 2)) * (a - b) ^ 2
    have hu₄ : 0 ≤ u₄ := mul_nonneg (div_nonneg hkr.le (by positivity)) (sq_nonneg _)
    have habs_log : |Real.log (martingaleTransitionDensity ℓ (k : ℝ)⁻¹ a b)| ≤
        u₁ + u₂ + u₃ + u₄ := by
      rw [abs_le]; dsimp only [u₁, u₂, u₃]; constructor <;>
        linarith [hlo_log, hhi_log, le_abs_self (Real.log (δ ^ 2)),
          neg_abs_le (Real.log (δ ^ 2)),
          le_abs_self (Real.log ((k : ℝ) / (2 * Real.pi))),
          neg_abs_le (Real.log ((k : ℝ) / (2 * Real.pi))), hu₄]
    have hsq_le : (Real.log (martingaleTransitionDensity ℓ (k : ℝ)⁻¹ a b)) ^ 2 ≤
        (u₁ + u₂ + u₃ + u₄) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_log 2
    have h4 : (u₁ + u₂ + u₃ + u₄) ^ 2 ≤ 4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
      nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₁ - u₄),
        sq_nonneg (u₂ - u₃), sq_nonneg (u₂ - u₄), sq_nonneg (u₃ - u₄)]
    refine hsq_le.trans (h4.trans_eq ?_)
    dsimp only [u₁, u₂, u₃, u₄, d4, a, b]
    rw [sq_abs, mul_pow, sq_abs]
    have hpow4 : ((γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 2) ^ 2 =
        (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4 := by ring
    rw [div_pow, mul_pow, hpow4]
    set X4 := (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4
    set Lpi := Real.log ((k : ℝ) / (2 * Real.pi))
    field_simp [hkr.ne', hδ.ne']; ring
  rw [log_jointGridDensity_droppedGridEval_of_eval_zero hℓ hk hγ0]
  refine (sq_sum_fin_le k _).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hterm_sq i) hkr.le).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  set S4 := ∑ i : Fin k, d4 i
  set Lpi := Real.log ((k : ℝ) / (2 * Real.pi))
  dsimp only [C]
  field_simp [hkr.ne', hδ.ne']

/-- Square-integrability of `γ ↦ Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))` under
`canonicalDiffLaw σ x` (`1 ≤ k`). -/
theorem memLp_log_jointGridDensity_droppedGridEval {δ₁ L₁ δ₂ L₂ : ℝ} {σ ℓ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ₁ L₁ σ) (hℓ : IsBoundedC2Coeff δ₂ L₂ ℓ) (x : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    MemLp (fun γ ↦ Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))) 2
      (canonicalDiffLaw σ x) := by
  let f : C(unitInterval, ℝ) → ℝ := fun γ ↦
    Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))
  have hf_c : Continuous f :=
    ((continuous_jointGridDensity ℓ x k).comp (continuous_droppedGridEval k)).log fun γ ↦
      (jointGridDensity_pos hℓ x hk (droppedGridEval k γ)).ne'
  let maj : C(unitInterval, ℝ) → ℝ := fun γ ↦
    (4 * (densityLowerConst δ₂ L₂) ^ 2 + 4 * (k : ℝ) ^ 2 * (Real.log (δ₂ ^ 2)) ^ 2 +
      (k : ℝ) ^ 2 * (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2) +
      ((k : ℝ) ^ 3 / δ₂ ^ 4) *
        ∑ i : Fin k, (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4
  have hmaj_int : Integrable maj (canonicalDiffLaw σ x) :=
    (integrable_const _).add ((integrable_finset_sum_real _ fun i _ ↦
      integrable_pow_four_sub_canonicalDiffLaw hσ x (gridTime k i.castSucc)
        (gridTime k i.succ)).const_mul _)
  have hf2_int : Integrable (fun γ ↦ (f γ) ^ 2) (canonicalDiffLaw σ x) :=
    hmaj_int.mono' (hf_c.pow 2).aestronglyMeasurable
      ((ae_coordProc_zero_canonicalDiffLaw hσ x).mono fun γ hγ0 ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact (sq_log_jointGridDensity_droppedGridEval_le hℓ hk hγ0).trans_eq (by dsimp [maj]))
  exact (memLp_two_iff_integrable_sq hf_c.aestronglyMeasurable).mpr hf2_int

private lemma summable_sq_log_div_two_pi_div_sq :
    Summable (fun k : ℕ ↦ (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2 / (k : ℝ) ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi)
  let N : ℕ := N₀ + 1
  have hsum_base : Summable (fun m : ℕ ↦
      (16 / (2 * Real.pi) ^ (1 / 2 : ℝ)) * (((m + N : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((summable_nat_add_iff N).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))).mul_left _
  rw [← summable_nat_add_iff N]
  refine hsum_base.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun m ↦ ?_
  let k : ℕ := m + N
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hk_gt : 2 * Real.pi < (k : ℝ) := hN₀.trans_le (by
    dsimp only [k, N]; exact_mod_cast le_trans (Nat.le_succ N₀) (Nat.le_add_left _ _))
  have hk_pos : (0 : ℝ) < (k : ℝ) := h2pi_pos.trans hk_gt
  have h1_le : 1 ≤ (k : ℝ) / (2 * Real.pi) := (one_le_div h2pi_pos).mpr hk_gt.le
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) / (2 * Real.pi)) := Real.log_nonneg h1_le
  have hlog_le : Real.log ((k : ℝ) / (2 * Real.pi)) ≤
      4 * ((k : ℝ) / (2 * Real.pi)) ^ (1 / 4 : ℝ) :=
    (log_le_rpow_div (div_pos hk_pos h2pi_pos) (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by ring)
  have hsq_le : (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2 ≤
      (16 / (2 * Real.pi) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) := by
    refine (pow_le_pow_left₀ hlog_nn hlog_le 2).trans_eq ?_
    rw [mul_pow, Real.div_rpow hk_pos.le h2pi_pos.le, div_pow,
      ← Real.rpow_natCast ((k : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul h2pi_pos.le]
    norm_num; ring
  refine (div_le_div_of_nonneg_right hsq_le (sq_nonneg (k : ℝ))).trans_eq ?_
  dsimp only [k]
  rw [mul_div_assoc, ← Real.rpow_natCast ((m + N : ℕ) : ℝ) 2,
    ← Real.rpow_sub hk_pos, show (1 / 2 : ℝ) - (2 : ℕ) = -(3 / 2 : ℝ) by norm_num,
    Real.rpow_neg hk_pos.le]

/-- Fourth-power-weighted second-moment summability
$\sum_{k \in \mathbb{N}} k^{-4} \mathbb{E}_{\mathbb{Q}^x}[(\log \ell_k(X_{(k)}))^2] < \infty$
under `IsBoundedC2Coeff` on both `σ` and `ℓ`. -/
theorem summable_inv_pow_four_integral_sq_log_jointGridDensity {δ₁ L₁ δ₂ L₂ : ℝ} {σ ℓ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ₁ L₁ σ) (hℓ : IsBoundedC2Coeff δ₂ L₂ ℓ) (x : ℝ) :
    Summable (fun k : ℕ ↦
      (∫ γ, (Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))) ^ 2
        ∂(canonicalDiffLaw σ x)) / (k : ℝ) ^ 4) := by
  let C := densityLowerConst δ₂ L₂
  have hs4 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hs2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let majSeq : ℕ → ℝ := fun k ↦
    (4 * C ^ 2) * ((k : ℝ) ^ (4 : ℝ))⁻¹ +
      (4 * (Real.log (δ₂ ^ 2)) ^ 2 + bdgConst 4 / (δ₂ ^ 4 * δ₁ ^ 4)) * ((k : ℝ) ^ (2 : ℝ))⁻¹ +
      (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2 / (k : ℝ) ^ 2
  have hmaj_sum : Summable majSeq :=
    ((hs4.mul_left _).add (hs2.mul_left _)).add summable_sq_log_div_two_pi_div_sq
  refine hmaj_sum.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [majSeq]
  · have hk1 : 1 ≤ k := hk
    have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let c₀ : ℝ := 4 * C ^ 2 + 4 * (k : ℝ) ^ 2 * (Real.log (δ₂ ^ 2)) ^ 2 +
      (k : ℝ) ^ 2 * (Real.log ((k : ℝ) / (2 * Real.pi))) ^ 2
    have hsum_int : Integrable (fun γ : C(unitInterval, ℝ) ↦
        ∑ i : Fin k, (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4)
        (canonicalDiffLaw σ x) :=
      integrable_finset_sum_real _ fun i _ ↦
        integrable_pow_four_sub_canonicalDiffLaw hσ x (gridTime k i.castSucc) (gridTime k i.succ)
    have hint_le : (∫ γ, (Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))) ^ 2
          ∂(canonicalDiffLaw σ x)) ≤
        c₀ + ((k : ℝ) ^ 3 / δ₂ ^ 4) * (bdgConst 4 / (δ₁ ^ 4 * (k : ℝ))) := by
      have h1 := integral_mono_ae
        (memLp_log_jointGridDensity_droppedGridEval hσ hℓ x hk1).integrable_sq
        (f := fun γ ↦ (Real.log (jointGridDensity ℓ x k (droppedGridEval k γ))) ^ 2)
        (g := fun γ ↦ c₀ + ((k : ℝ) ^ 3 / δ₂ ^ 4) *
          ∑ i : Fin k, (γ (gridTime k i.castSucc) - γ (gridTime k i.succ)) ^ 4)
        ((integrable_const c₀).add (hsum_int.const_mul ((k : ℝ) ^ 3 / δ₂ ^ 4)))
        ((ae_coordProc_zero_canonicalDiffLaw hσ x).mono fun γ hγ0 ↦
          sq_log_jointGridDensity_droppedGridEval_le hℓ hk1 hγ0)
      rw [integral_add (integrable_const c₀) (hsum_int.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul,
        integral_finset_sum_real _ fun i _ ↦
          integrable_pow_four_sub_canonicalDiffLaw hσ x _ _] at h1
      exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (sum_integral_pow_four_grid_canonicalDiffLaw_le hσ x hk1) (by positivity)) c₀)
    refine (div_le_div_of_nonneg_right hint_le (by positivity)).trans_eq ?_
    dsimp only [c₀, majSeq, C]
    rw [Real.rpow_ofNat, Real.rpow_ofNat]
    field_simp [hkr.ne', hσ.delta_pos.ne', hℓ.delta_pos.ne']; ring

/-- Summability
$\sum_{k \in \mathbb{N}} k^{-2} \mathbb{E}_{\mathbb{Q}^x}[(k^{-1} \log(q_k / p_k))^2] < \infty$
under `IsRegDiffCoeffPair δ L σ η`. -/
theorem summable_inv_sq_integral_sq_scaled_log_density_ratio {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) :
    Summable (fun k : ℕ ↦
      (∫ γ, ((k : ℝ)⁻¹ * Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ))) ^ 2
        ∂(canonicalDiffLaw σ x)) / (k : ℝ) ^ 2) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hs_σ := summable_inv_pow_four_integral_sq_log_jointGridDensity hσ hσ x
  have hs_η := summable_inv_pow_four_integral_sq_log_jointGridDensity hσ hη x
  refine ((hs_σ.add hs_η).mul_left 2).of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : 1 ≤ k := hk
    have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlp_σ := memLp_log_jointGridDensity_droppedGridEval hσ hσ x hk1
    have hlp_η := memLp_log_jointGridDensity_droppedGridEval hσ hη x hk1
    have hratio_lp : MemLp (fun γ ↦ (k : ℝ)⁻¹ * Real.log
        (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ))) 2 (canonicalDiffLaw σ x) := by
      refine MemLp.ae_eq (.of_forall fun γ ↦ ?_) ((hlp_σ.sub hlp_η).const_mul (k : ℝ)⁻¹)
      dsimp only [Pi.sub_apply]
      rw [Real.log_div (jointGridDensity_pos hσ x hk1 _).ne'
        (jointGridDensity_pos hη x hk1 _).ne']
    have hint_le : (∫ γ, ((k : ℝ)⁻¹ * Real.log
          (jointGridDensity σ x k (droppedGridEval k γ) /
            jointGridDensity η x k (droppedGridEval k γ))) ^ 2 ∂(canonicalDiffLaw σ x)) ≤
        (2 / (k : ℝ) ^ 2) * ((∫ γ, (Real.log (jointGridDensity σ x k (droppedGridEval k γ))) ^ 2
            ∂(canonicalDiffLaw σ x)) +
          ∫ γ, (Real.log (jointGridDensity η x k (droppedGridEval k γ))) ^ 2
            ∂(canonicalDiffLaw σ x)) := by
      rw [← integral_add hlp_σ.integrable_sq hlp_η.integrable_sq, ← integral_const_mul]
      refine integral_mono hratio_lp.integrable_sq
        ((hlp_σ.integrable_sq.add hlp_η.integrable_sq).const_mul _) fun γ ↦ ?_
      dsimp only [Pi.add_apply]
      rw [Real.log_div (jointGridDensity_pos hσ x hk1 _).ne' (jointGridDensity_pos hη x hk1 _).ne',
        mul_pow, inv_pow]
      have h2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
        nlinarith [sq_nonneg (a + b)]
      exact (mul_le_mul_of_nonneg_left (h2 _ _) (by positivity)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hint_le (sq_nonneg _)).trans_eq
      (by field_simp [hkr.ne'])

end LogGridDensityMoments

/-! ### 3. Almost-sure Cesàro convergence to specific relative entropy and i.i.d. witness -/

section AlmostSureConvergence

/-- Exact `withDensity` representation of the full `(k + 1)`-tuple pushforward
`(canonicalDiffLaw σ x).map (gridEval k)` with respect to `(canonicalDiffLaw η x).map (gridEval k)`
(`1 ≤ k`) via `Fin.tail`. -/
theorem canonicalDiffLaw_map_gridEval_eq_withDensity {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (canonicalDiffLaw σ x).map (gridEval k) =
      ((canonicalDiffLaw η x).map (gridEval k)).withDensity
        (fun w : Fin (k + 1) → ℝ ↦ ENNReal.ofReal
          (jointGridDensity σ x k (Fin.tail w) / jointGridDensity η x k (Fin.tail w))) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have htail : Measurable (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
  have hcons : Measurable (fun v : Fin k → ℝ ↦ (Fin.cons x v : Fin (k + 1) → ℝ)) := by
    refine (continuous_pi fun j ↦ ?_).measurable
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [Fin.cons_zero] using (continuous_const : Continuous fun _ : Fin k → ℝ ↦ x)
    · simpa only [Fin.cons_succ] using (continuous_apply i : Continuous fun v : Fin k → ℝ ↦ v i)
  let r : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (jointGridDensity σ x k (Fin.tail w) / jointGridDensity η x k (Fin.tail w))
  have hr_m : Measurable r :=
    (((measurable_jointGridDensity σ x k).comp htail).div
      ((measurable_jointGridDensity η x k).comp htail)).ennreal_ofReal
  refine Measure.ext fun B hB ↦ ?_
  let A : Set (Fin k → ℝ) := (fun v : Fin k → ℝ ↦ (Fin.cons x v : Fin (k + 1) → ℝ)) ⁻¹' B
  have hA : MeasurableSet A := hcons hB
  rw [canonicalDiffLaw_map_gridEval_eq_map_finCons hσ x k,
    canonicalDiffLaw_map_gridEval_eq_map_finCons hη x k,
    Measure.map_apply hcons hB, canonicalDiffLaw_map_droppedGridEval_eq_withDensity hσ x hk,
    withDensity_apply _ hA, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_map (hr_m.indicator hB) hcons,
    canonicalDiffLaw_map_droppedGridEval_eq_withDensity hη x hk]
  have hind_eq : (fun v : Fin k → ℝ ↦ (B.indicator r) (Fin.cons x v)) =
      A.indicator fun v ↦ ENNReal.ofReal
        (jointGridDensity σ x k v / jointGridDensity η x k v) := by
    ext v
    by_cases hv : v ∈ A
    · have hvB : Fin.cons x v ∈ B := hv
      simp [A, r, hv, hvB]
    · have hvB : Fin.cons x v ∉ B := hv
      simp [A, r, hv, hvB]
  rw [hind_eq, lintegral_indicator hA,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (f := fun v ↦ ENNReal.ofReal (jointGridDensity η x k v))
      (g := fun v ↦ ENNReal.ofReal (jointGridDensity σ x k v / jointGridDensity η x k v))
      (measurable_jointGridDensity η x k).ennreal_ofReal
      ((measurable_jointGridDensity σ x k).div (measurable_jointGridDensity η x k)).ennreal_ofReal
      hA]
  refine setLIntegral_congr_fun hA fun v _ ↦ ?_
  have hη_pos := jointGridDensity_pos hη x hk v
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hη_pos.le, mul_div_cancel₀ _ hη_pos.ne']

/-- Almost-everywhere formula for `llr` of the `(k + 1)`-tuple pushforwards
`(canonicalDiffLaw σ x).map (gridEval k)` and `(canonicalDiffLaw η x).map (gridEval k)`
(`1 ≤ k`). -/
theorem llr_map_gridEval_ae_eq {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ w ∂((canonicalDiffLaw σ x).map (gridEval k)),
      llr ((canonicalDiffLaw σ x).map (gridEval k)) ((canonicalDiffLaw η x).map (gridEval k)) w =
        Real.log (jointGridDensity σ x k (Fin.tail w) / jointGridDensity η x k (Fin.tail w)) := by
  have htail : Measurable (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
  have hr_m : Measurable (fun w : Fin (k + 1) → ℝ ↦ ENNReal.ofReal
      (jointGridDensity σ x k (Fin.tail w) / jointGridDensity η x k (Fin.tail w))) :=
    (((measurable_jointGridDensity σ x k).comp htail).div
      ((measurable_jointGridDensity η x k).comp htail)).ennreal_ofReal
  have hwd := canonicalDiffLaw_map_gridEval_eq_withDensity h x hk
  have hac : (canonicalDiffLaw σ x).map (gridEval k) ≪ (canonicalDiffLaw η x).map (gridEval k) := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : ((canonicalDiffLaw σ x).map (gridEval k)).rnDeriv
      ((canonicalDiffLaw η x).map (gridEval k)) =ᵐ[(canonicalDiffLaw η x).map (gridEval k)]
        fun w ↦ ENNReal.ofReal
          (jointGridDensity σ x k (Fin.tail w) / jointGridDensity η x k (Fin.tail w)) := by
    conv_lhs => rw [hwd]
    exact Measure.rnDeriv_withDensity _ hr_m
  filter_upwards [hac.ae_le hrn] with w hw
  rw [llr_def]; dsimp only
  rw [hw, ENNReal.toReal_ofReal
    (div_nonneg (jointGridDensity_nonneg σ x k _) (jointGridDensity_nonneg η x k _))]

/-- Almost-sure Cesàro convergence of the dropped-initial joint Lebesgue density log-ratios
$\frac{1}{n}\sum_{k=1}^n \frac{1}{k}\log(q^x_k / p^x_k)(M^{x,k}_{(k)})$ to
`specificRelEntr (canonicalDiffLaw σ x) (canonicalDiffLaw η x)` for any i.i.d. sequence `ξ`
sampled from `canonicalDiffLaw σ x`. -/
theorem ae_tendsto_cesaro_log_jointGridDensity_ratio {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} {δ L : ℝ} {σ η : ℝ → ℝ} (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ)
    {ξ : ℕ → Ω₀ → C(unitInterval, ℝ)} (hind : iIndepFun ξ P)
    (hlaw : ∀ n : ℕ, HasLaw (ξ n) (canonicalDiffLaw σ x) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (k : ℝ)⁻¹ * Real.log (jointGridDensity σ x k (droppedGridEval k (ξ k ω)) /
        jointGridDensity η x k (droppedGridEval k (ξ k ω))))
      atTop (𝓝 (specificRelEntr (canonicalDiffLaw σ x) (canonicalDiffLaw η x))) := by
  have := (hlaw 0).isProbabilityMeasure
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  let Qx := canonicalDiffLaw σ x
  let Px := canonicalDiffLaw η x
  let g : ℕ → C(unitInterval, ℝ) → ℝ := fun k γ ↦
    if k = 0 then 0
    else (k : ℝ)⁻¹ * Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
      jointGridDensity η x k (droppedGridEval k γ))
  have hg_m (k : ℕ) : Measurable (g k) := by
    by_cases hk0 : k = 0
    · simp [g, hk0, measurable_const]
    · simp only [g, hk0, ↓reduceIte]
      exact measurable_const.mul (Real.measurable_log.comp
        (((measurable_jointGridDensity σ x k).comp (measurable_droppedGridEval k)).div
          ((measurable_jointGridDensity η x k).comp (measurable_droppedGridEval k))))
  let Y : ℕ → Ω₀ → ℝ := fun k ω ↦ g k (ξ k ω)
  have hindY : iIndepFun Y P := hind.comp g hg_m
  have hg_lp (k : ℕ) (hk : 1 ≤ k) : MemLp (g k) 2 Qx := by
    have hk0 : k ≠ 0 := by omega
    refine MemLp.ae_eq (.of_forall fun γ ↦ ?_)
      (((memLp_log_jointGridDensity_droppedGridEval hσ hσ x hk).sub
        (memLp_log_jointGridDensity_droppedGridEval hσ hη x hk)).const_mul (k : ℝ)⁻¹)
    dsimp only [g, Pi.sub_apply]
    simp only [hk0, ↓reduceIte, Real.log_div (jointGridDensity_pos hσ x hk _).ne'
      (jointGridDensity_pos hη x hk _).ne']
  have hLpY (k : ℕ) (hk : 1 ≤ k) : MemLp (Y k) 2 P := by
    have hmap : MemLp (g k) 2 (P.map (ξ k)) := by rw [(hlaw k).map_eq]; exact hg_lp k hk
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable (hlaw k).aemeasurable).mp hmap
  have hsqY_eq (k : ℕ) : (∫ ω, (Y k ω) ^ 2 ∂P) = ∫ γ, (g k γ) ^ 2 ∂Qx := by
    dsimp only [Y, Qx]
    rw [← (hlaw k).map_eq, integral_map (hlaw k).aemeasurable]
    rw [(hlaw k).map_eq]
    exact ((hg_m k).pow_const 2).aestronglyMeasurable
  have hsumY : Summable (fun k : ℕ ↦ (∫ ω, (Y k ω) ^ 2 ∂P) / (k : ℝ) ^ 2) := by
    refine (summable_inv_sq_integral_sq_scaled_log_density_ratio h x).congr fun k ↦ ?_
    rw [hsqY_eq k]; dsimp only [Qx]
    by_cases hk0 : k = 0 <;> simp [g, hk0]
  have hmeanY_eq (k : ℕ) (hk : 1 ≤ k) :
      (∫ ω, Y k ω ∂P) = (k : ℝ)⁻¹ * (gridRelEntr k Qx Px).toReal := by
    have hk0 : k ≠ 0 := by omega
    have hLHS : (∫ ω, Y k ω ∂P) = ∫ γ, g k γ ∂Qx := by
      dsimp only [Y, Qx]
      rw [← (hlaw k).map_eq, integral_map (hlaw k).aemeasurable]
      rw [(hlaw k).map_eq]
      exact (hg_m k).aestronglyMeasurable
    rw [hLHS]
    dsimp only [Qx, Px]
    simp only [g, hk0, ↓reduceIte]
    rw [integral_const_mul, ← integral_llr_trim_gridSigmaAlg_eq_log_jointGridDensity h x hk,
      ← toReal_gridRelEntr_of_ne_top (gridRelEntr_canonicalDiffLaw_ne_top h x hk)]
  have hmean_tend : Tendsto (fun k : ℕ ↦ ∫ ω, Y k ω ∂P) atTop (𝓝 (specificRelEntr Qx Px)) :=
    (tendsto_inv_mul_toReal_gridRelEntr_canonicalDiffLaw h x).congr'
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hmeanY_eq k hk).symm⟩)
  have hcesaro_mean :
      Tendsto (fun n : ℕ ↦ PaperLib.ProbabilityTheory.cesaroMean (fun l ↦ ∫ ω, Y l ω ∂P) n)
        atTop (𝓝 (specificRelEntr Qx Px)) :=
    PaperLib.ProbabilityTheory.tendsto_cesaroMean_of_tendsto hmean_tend
  filter_upwards
    [PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_sq_div
      hindY hLpY hsumY hcesaro_mean] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [PaperLib.ProbabilityTheory.cesaroMean_real_eq]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
  simp [Y, g, hk0]

/-- Almost-sure Cesàro convergence of the trimmed sub-σ-algebra log-likelihood ratios
`llr (Qx.trim (gridSigmaAlg_le k)) (Px.trim (gridSigmaAlg_le k))` to `specificRelEntr Qx Px`
for i.i.d. samples from `Qx = canonicalDiffLaw σ x` (`Px = canonicalDiffLaw η x`). -/
theorem ae_tendsto_cesaro_llr_trim_gridSigmaAlg {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} {δ L : ℝ} {σ η : ℝ → ℝ} (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ)
    {ξ : ℕ → Ω₀ → C(unitInterval, ℝ)} (hind : iIndepFun ξ P)
    (hlaw : ∀ n : ℕ, HasLaw (ξ n) (canonicalDiffLaw σ x) P) :
    let Qx := canonicalDiffLaw σ x
    let Px := canonicalDiffLaw η x
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (k : ℝ)⁻¹ * llr (Qx.trim (gridSigmaAlg_le k)) (Px.trim (gridSigmaAlg_le k)) (ξ k ω))
      atTop (𝓝 (specificRelEntr Qx Px)) := by
  intro Qx Px
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k →
      llr (Qx.trim (gridSigmaAlg_le k)) (Px.trim (gridSigmaAlg_le k)) (ξ k ω) =
        Real.log (jointGridDensity σ x k (droppedGridEval k (ξ k ω)) /
          jointGridDensity η x k (droppedGridEval k (ξ k ω))) := by
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · have hmeas_eq : MeasurableSet {γ : C(unitInterval, ℝ) |
          llr (Qx.trim (gridSigmaAlg_le k)) (Px.trim (gridSigmaAlg_le k)) γ =
            Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
              jointGridDensity η x k (droppedGridEval k γ))} :=
        measurableSet_eq_fun
          ((measurable_llr _ _).mono (gridSigmaAlg_le k) le_rfl)
          (Real.measurable_log.comp
            (((measurable_jointGridDensity σ x k).comp (measurable_droppedGridEval k)).div
              ((measurable_jointGridDensity η x k).comp (measurable_droppedGridEval k))))
      have hae_map : ∀ᵐ γ ∂(P.map (ξ k)),
          llr (Qx.trim (gridSigmaAlg_le k)) (Px.trim (gridSigmaAlg_le k)) γ =
            Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
              jointGridDensity η x k (droppedGridEval k γ)) := by
        rw [(hlaw k).map_eq]; exact llr_trim_gridSigmaAlg_ae_eq h x hk
      exact ((MeasureTheory.ae_map_iff (hlaw k).aemeasurable hmeas_eq).mp hae_map).mono
        fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ h1 ↦ absurd h1 hk
  filter_upwards [ae_tendsto_cesaro_log_jointGridDensity_ratio h x hind hlaw, hae_all]
    with ω hlim hω
  refine hlim.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [hω k (Finset.mem_Icc.mp hk).1]

/-- Almost-sure Cesàro convergence of the `(k + 1)`-tuple grid log-likelihood ratios
`llr (Qx.map (gridEval k)) (Px.map (gridEval k)) (gridEval k (ξ k ω))` to
`specificRelEntr Qx Px` for i.i.d. samples from `Qx = canonicalDiffLaw σ x`. -/
theorem ae_tendsto_cesaro_llr_map_gridEval {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} {δ L : ℝ} {σ η : ℝ → ℝ} (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ)
    {ξ : ℕ → Ω₀ → C(unitInterval, ℝ)} (hind : iIndepFun ξ P)
    (hlaw : ∀ n : ℕ, HasLaw (ξ n) (canonicalDiffLaw σ x) P) :
    let Qx := canonicalDiffLaw σ x
    let Px := canonicalDiffLaw η x
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (k : ℝ)⁻¹ * llr (Qx.map (gridEval k)) (Px.map (gridEval k)) (gridEval k (ξ k ω)))
      atTop (𝓝 (specificRelEntr Qx Px)) := by
  intro Qx Px
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k →
      llr (Qx.map (gridEval k)) (Px.map (gridEval k)) (gridEval k (ξ k ω)) =
        Real.log (jointGridDensity σ x k (droppedGridEval k (ξ k ω)) /
          jointGridDensity η x k (droppedGridEval k (ξ k ω))) := by
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · have htail : Measurable (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
      have hmeas_eq : MeasurableSet {w : Fin (k + 1) → ℝ |
          llr (Qx.map (gridEval k)) (Px.map (gridEval k)) w =
            Real.log (jointGridDensity σ x k (Fin.tail w) /
              jointGridDensity η x k (Fin.tail w))} :=
        measurableSet_eq_fun (measurable_llr _ _)
          (Real.measurable_log.comp (((measurable_jointGridDensity σ x k).comp htail).div
            ((measurable_jointGridDensity η x k).comp htail)))
      have hlaw_grid : HasLaw (gridEval k ∘ ξ k) (Qx.map (gridEval k)) P :=
        (hasLaw_map (measurable_gridEval k).aemeasurable).comp (hlaw k)
      have hae_map : ∀ᵐ w ∂(P.map (gridEval k ∘ ξ k)),
          llr (Qx.map (gridEval k)) (Px.map (gridEval k)) w =
            Real.log (jointGridDensity σ x k (Fin.tail w) /
              jointGridDensity η x k (Fin.tail w)) := by
        rw [hlaw_grid.map_eq]; exact llr_map_gridEval_ae_eq h x hk
      exact ((MeasureTheory.ae_map_iff hlaw_grid.aemeasurable hmeas_eq).mp hae_map).mono
        fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ h1 ↦ absurd h1 hk
  filter_upwards [ae_tendsto_cesaro_log_jointGridDensity_ratio h x hind hlaw, hae_all]
    with ω hlim hω
  refine hlim.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [hω k (Finset.mem_Icc.mp hk).1]

/-- Almost-sure convergence interpretation of the specific relative entropy between the path laws
`Qx = processUnitLaw S M` and `Px = processUnitLaw S' N` of martingale diffusions $M^x$ and $N^x$
for i.i.d. samples `{ξ_n}_{n ∈ ℕ}` from `Qx` (in both trimmed sub-σ-algebra and `(k + 1)`-grid
evaluation forms). -/
theorem ae_tendsto_cesaro_llr_of_solvesMartingaleDiffSDE
    {Ω Ω' Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {mΩ₀ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {S : Measure Ω} {S' : Measure Ω'} {P : Measure Ω₀}
    {hB : IsFilteredPreBrownianReal ℱ B S} {hB' : IsFilteredPreBrownianReal ℱ' B' S'}
    {δ L : ℝ} {σ η : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω' → ℝ}
    {ξ : ℕ → Ω₀ → C(unitInterval, ℝ)}
    (h : IsRegDiffCoeffPair δ L σ η)
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    (hN : SolvesMartingaleDiffSDE ℱ' B' S' hB' η x N)
    (hind : iIndepFun ξ P) (hlaw : ∀ n : ℕ, HasLaw (ξ n) (processUnitLaw S M) P) :
    let Qx := processUnitLaw S M
    let Px := processUnitLaw S' N
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ)⁻¹ * llr (Qx.trim (gridSigmaAlg_le k)) (Px.trim (gridSigmaAlg_le k)) (ξ k ω))
        atTop (𝓝 (specificRelEntr Qx Px))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ)⁻¹ * llr (Qx.map (gridEval k)) (Px.map (gridEval k)) (gridEval k (ξ k ω)))
        atTop (𝓝 (specificRelEntr Qx Px))) := by
  intro Qx Px
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hQ : Qx = canonicalDiffLaw σ x := hM.processUnitLaw_eq_canonicalDiffLaw hσ
  have hP : Px = canonicalDiffLaw η x := hN.processUnitLaw_eq_canonicalDiffLaw hη
  have hlaw' : ∀ n : ℕ, HasLaw (ξ n) (canonicalDiffLaw σ x) P := fun n ↦ hQ ▸ hlaw n
  dsimp only [Qx, Px] at hQ hP ⊢
  rw [hQ, hP]
  exact ⟨ae_tendsto_cesaro_llr_trim_gridSigmaAlg h x hind hlaw',
    ae_tendsto_cesaro_llr_map_gridEval h x hind hlaw'⟩

/-- Non-Gaussian intended-domain joint non-vacuity witness for the almost-sure Cesàro limit: on
`Ω₀ = ℕ → C(unitInterval, ℝ)` equipped with `Measure.infinitePi`, coordinate evaluations form an
i.i.d. sequence from `canonicalDiffLaw σ 0` for the non-constant volatility
`σ(u) = 2 + (1 / 2) * sin u` against `stdWienerMeasure`, with `0 < specificRelEntr` and almost-sure
Cesàro convergence. -/
theorem exists_nonconstant_iid_almostSureLimit_witness :
    let σ : ℝ → ℝ := fun u ↦ 2 + (1 / 2 : ℝ) * Real.sin u
    let η : ℝ → ℝ := fun _ ↦ 1
    let Q₀ := canonicalDiffLaw σ 0
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (P : @Measure Ω₀ mΩ₀)
      (_ : @IsProbabilityMeasure Ω₀ mΩ₀ P) (ξ : ℕ → Ω₀ → C(unitInterval, ℝ)),
      IsRegDiffCoeffPair (1 / 4) 2 σ η ∧ (¬ ∃ c : ℝ, σ = fun _ ↦ c) ∧
      0 < specificRelEntr Q₀ stdWienerMeasure ∧
      iIndepFun ξ P ∧ (∀ n : ℕ, HasLaw (ξ n) Q₀ P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ)⁻¹ * llr (Q₀.map (gridEval k)) (stdWienerMeasure.map (gridEval k))
          (gridEval k (ξ k ω)))
        atTop (𝓝 (specificRelEntr Q₀ stdWienerMeasure))) := by
  intro σ η Q₀
  obtain ⟨hpair, hnonconst, -, -, hpos⟩ := exists_nonconstant_pos_specificRelEntr_stdWienerMeasure
  let P : Measure (ℕ → C(unitInterval, ℝ)) := Measure.infinitePi fun _ : ℕ ↦ Q₀
  let ξ : ℕ → (ℕ → C(unitInterval, ℝ)) → C(unitInterval, ℝ) := fun n ω ↦ ω n
  have hind : iIndepFun ξ P := iIndepFun_infinitePi (X := fun _ γ ↦ γ) fun _ ↦ measurable_id
  have hlaw (n : ℕ) : HasLaw (ξ n) Q₀ P :=
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q₀) n⟩
  have hlim := ae_tendsto_cesaro_llr_map_gridEval hpair 0 hind hlaw
  rw [canonicalDiffLaw_const_one_zero] at hlim
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, P, inferInstance, ξ, hpair, hnonconst, hpos,
    hind, hlaw, hlim⟩

end AlmostSureConvergence

end

end Papers.arxiv_2207_03312

end

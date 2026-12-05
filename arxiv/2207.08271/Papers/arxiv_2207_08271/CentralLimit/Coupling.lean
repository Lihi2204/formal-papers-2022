module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08271.ExtendedChain

import PaperLib.Probability.CentralLimitTheorem.RandomIndexMartingale
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Augmented-Chain Preliminaries and Trajectory Replication Coupling for the IMC

Formalization of the Appendix A.3 path-level infrastructure of Charly Andral, Randal Douc,
Hugo Marival, and Christian P. Robert, *The Importance Markov Chain*
(`arxiv2_main.tex`, lines 744–748 and 1382–1602):
1. Constancy of bounded everywhere-harmonic observables and universal SLLN for the augmented
   instrumental-replica kernel `Papers.«arxiv-2207.08271».imcInstAugKernel`, together with
   cumulative
   replica counts `Papers.«arxiv-2207.08271».imcCumRep`, last completed block index
   `Papers.«arxiv-2207.08271».imcLastBlockIndex`, almost-sure and in-probability convergence of
   `imcLastBlockIndex ω n / n` to `κ⁻¹`, and `1 / √n` random-index vanishing in probability.
2. Extended-chain CLT initial distribution `Papers.«arxiv-2207.08271».imcCltInitMeasure`, trajectory
   replication operator `Papers.«arxiv-2207.08271».imcReplicatePath`, exact partial-sum block
   decomposition,
   and exact path-law coupling `Papers.«arxiv-2207.08271».map_imcReplicatePath_markovChainLaw`
   pushing
   `markovChainLaw (ξ.prod μ) (imcInstAugKernel Q R₀)` to
   `markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)` via the strong Markov property.

## Main declarations

* `Papers.«arxiv-2207.08271».hasConstBoundedHarmonic_imcInstAugKernel`,
  `Papers.«arxiv-2207.08271».hasUniversalSLLN_imcInstAugKernel`,
  `Papers.«arxiv-2207.08271».ae_tendsto_cesaro_imcInstAugKernel`.
* `Papers.«arxiv-2207.08271».imcCumRep`, `Papers.«arxiv-2207.08271».imcLastBlockIndex`,
  `Papers.«arxiv-2207.08271».imcCumRep_imcLastBlockIndex_le`,
  `Papers.«arxiv-2207.08271».lt_imcCumRep_imcLastBlockIndex_succ_iff`,
  `Papers.«arxiv-2207.08271».ae_tendsto_imcLastBlockIndex_div`,
  `Papers.«arxiv-2207.08271».tendstoInMeasure_imcLastBlockIndex_div`,
  `Papers.«arxiv-2207.08271».tendstoInMeasure_eval_randomIndex_div_sqrt_imcInstAugKernel`.
* `Papers.«arxiv-2207.08271».imcReplicatePath`,
  `Papers.«arxiv-2207.08271».sum_range_imcCumRep_imcReplicatePath`,
  `Papers.«arxiv-2207.08271».sum_range_imcReplicatePath_eq`,
  `Papers.«arxiv-2207.08271».measurable_imcReplicatePath`.
* `Papers.«arxiv-2207.08271».imcCltInitMeasure`,
  `Papers.«arxiv-2207.08271».imcCltInitMeasure_eq_compProd`,
  `Papers.«arxiv-2207.08271».lintegral_imcCltInitMeasure`,
  `Papers.«arxiv-2207.08271».integral_imcCltInitMeasure`,
  `Papers.«arxiv-2207.08271».map_imcReplicatePath_markovChainLaw`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{lemma:SLLN:Qbar}`: `hasConstBoundedHarmonic_imcInstAugKernel`,
    `hasUniversalSLLN_imcInstAugKernel`, `ae_tendsto_cesaro_imcInstAugKernel`.
  * `\label{lm:knn:convprob}`: `imcCumRep`, `imcLastBlockIndex`, `imcCumRep_imcLastBlockIndex_le`,
    `lt_imcCumRep_imcLastBlockIndex_succ_iff`, `ae_tendsto_imcLastBlockIndex_div`,
    `tendstoInMeasure_imcLastBlockIndex_div`.
  * `\label{lemma:convProba0:Qbar}`:
    `tendstoInMeasure_eval_randomIndex_div_sqrt_imcInstAugKernel`.
  * `\label{thm:CLT}` (initial distribution `χ` and trajectory coupling):
    `imcCltInitMeasure`, `lintegral_imcCltInitMeasure`, `integral_imcCltInitMeasure`,
    `imcReplicatePath`, `sum_range_imcReplicatePath_eq`, `map_imcReplicatePath_markovChainLaw`.

-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 1. Universal SLLN and Random Block Indices for `imcInstAugKernel` -/

section AugmentedChainPreliminaries

variable {X : Type*} [MeasurableSpace X]

/-- If every bounded everywhere-harmonic observable for `Q` is constant, then the same holds for
`imcInstAugKernel Q R₀`. -/
theorem hasConstBoundedHarmonic_imcInstAugKernel {Q : Kernel X X} [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] (hconst : Q.HasConstBoundedHarmonic) :
    (imcInstAugKernel Q R₀).HasConstBoundedHarmonic := by
  rw [Kernel.hasConstBoundedHarmonic_iff]
  intro hbar hbar_hrm
  have hdrop : ∀ (x : X) (n : ℕ), hbar (x, n) = hbar (x, 0) := fun x n ↦ by
    have hn := hbar_hrm.integral_eq (x, n)
    have h0 := hbar_hrm.integral_eq (x, 0)
    rw [imcInstAugKernel_apply Q R₀ (x, n)] at hn
    rw [imcInstAugKernel_apply Q R₀ (x, 0)] at h0
    exact hn.symm.trans h0
  obtain ⟨C, hC⟩ := hbar_hrm.bdd
  have hh₀_Q : Q.IsBoundedHarmonic (fun x ↦ hbar (x, 0)) := by
    rw [Kernel.isBoundedHarmonic_iff]
    refine ⟨hbar_hrm.measurable.comp (measurable_id.prodMk measurable_const),
      ⟨C, fun x ↦ hC (x, 0)⟩, fun x ↦ ?_⟩
    have h0 := hbar_hrm.integral_eq (x, 0)
    have hint : Integrable hbar ((Q x).compProd R₀) := by
      have := hbar_hrm.integrable (imcInstAugKernel Q R₀ (x, 0))
      rwa [imcInstAugKernel_apply Q R₀ (x, 0)] at this
    rw [imcInstAugKernel_apply Q R₀ (x, 0), Measure.integral_compProd hint] at h0
    have hinner : ∀ x', (∫ n', hbar (x', n') ∂R₀ x') = hbar (x', 0) := fun x' ↦ by
      simp_rw [hdrop x']; simp [probReal_univ]
    simpa only [hinner] using h0
  obtain ⟨c, hc⟩ := hconst.exists_eq_const hh₀_Q
  exact ⟨c, fun ⟨x, n⟩ ↦ (hdrop x n).trans (hc x)⟩

/-- Universal strong law of large numbers for `imcInstAugKernel Q R₀` with invariant measure
`imcInstAugMeasure π₀ R₀`. -/
theorem hasUniversalSLLN_imcInstAugKernel {Q : Kernel X X} [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] {π₀ : Measure X} [IsProbabilityMeasure π₀]
    (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀) :
    (imcInstAugKernel Q R₀).HasUniversalSLLN (imcInstAugMeasure π₀ R₀) :=
  (invariant_imcInstAugKernel R₀ hQ).hasUniversalSLLN_iff_hasConstBoundedHarmonic.mpr
    (hasConstBoundedHarmonic_imcInstAugKernel R₀ hlln.hasConstBoundedHarmonic)

/-- Almost-sure Cesàro convergence along trajectories of `imcInstAugKernel Q R₀` from any initial
probability measure `ζ` on `X × ℕ`. -/
theorem ae_tendsto_cesaro_imcInstAugKernel {Q : Kernel X X} [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] {π₀ : Measure X} [IsProbabilityMeasure π₀]
    (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀) (ζ : Measure (X × ℕ))
    [IsProbabilityMeasure ζ] {g : X × ℕ → ℝ} (hg : Measurable g)
    (hint : Integrable g (imcInstAugMeasure π₀ R₀)) :
    ∀ᵐ ω ∂markovChainLaw ζ (imcInstAugKernel Q R₀),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop
        (𝓝 (∫ p, g p ∂(imcInstAugMeasure π₀ R₀))) :=
  (hasUniversalSLLN_imcInstAugKernel R₀ hQ hlln).ae_tendsto_cesaro ζ hg hint

end AugmentedChainPreliminaries

section BlockIndices

variable {X : Type*}

/-- Cumulative replica count `S_k = ∑ i ∈ Finset.Icc 1 k, (ω i).2` through step `k`. -/
def imcCumRep (ω : ℕ → X × ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 k, (ω i).2

theorem imcCumRep_def (ω : ℕ → X × ℕ) (k : ℕ) :
    imcCumRep ω k = ∑ i ∈ Finset.Icc 1 k, (ω i).2 := by rfl

@[simp, grind =]
theorem imcCumRep_zero (ω : ℕ → X × ℕ) : imcCumRep ω 0 = 0 := by simp [imcCumRep]

@[simp, grind =]
theorem imcCumRep_succ (ω : ℕ → X × ℕ) (k : ℕ) :
    imcCumRep ω (k + 1) = imcCumRep ω k + (ω (k + 1)).2 := by
  have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [imcCumRep, imcCumRep, hins, Finset.sum_insert (by simp), add_comm]

theorem monotone_imcCumRep (ω : ℕ → X × ℕ) : Monotone (imcCumRep ω) :=
  monotone_nat_of_le_succ fun k ↦ by rw [imcCumRep_succ]; exact Nat.le_add_right _ _

/-- Last completed block index `k_n = sSup {k : ℕ | imcCumRep ω k ≤ n}` at output horizon `n`. -/
noncomputable def imcLastBlockIndex (ω : ℕ → X × ℕ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | imcCumRep ω k ≤ n}

theorem imcLastBlockIndex_def (ω : ℕ → X × ℕ) (n : ℕ) :
    imcLastBlockIndex ω n = sSup {k : ℕ | imcCumRep ω k ≤ n} := by rfl

/-- For every trajectory `ω` and horizon `n`, `imcCumRep ω (imcLastBlockIndex ω n) ≤ n`. -/
theorem imcCumRep_imcLastBlockIndex_le (ω : ℕ → X × ℕ) (n : ℕ) :
    imcCumRep ω (imcLastBlockIndex ω n) ≤ n := by
  let s : Set ℕ := {k : ℕ | imcCumRep ω k ≤ n}
  by_cases hbdd : BddAbove s
  · exact Nat.sSup_mem ⟨0, by simp [s]⟩ hbdd
  · rw [imcLastBlockIndex_def, csSup_of_not_bddAbove hbdd, csSup_empty]; simp

/-- `n < imcCumRep ω (imcLastBlockIndex ω n + 1)` holds iff some cumulative replica count exceeds
`n`. -/
theorem lt_imcCumRep_imcLastBlockIndex_succ_iff (ω : ℕ → X × ℕ) (n : ℕ) :
    n < imcCumRep ω (imcLastBlockIndex ω n + 1) ↔ ∃ m : ℕ, n < imcCumRep ω m := by
  refine ⟨fun h ↦ ⟨imcLastBlockIndex ω n + 1, h⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  have hbdd : BddAbove {k : ℕ | imcCumRep ω k ≤ n} :=
    ⟨m, fun k hk ↦ le_of_not_gt fun hmk ↦ not_le_of_gt hm ((monotone_imcCumRep ω hmk.le).trans hk)⟩
  by_contra! hle
  have hmem : imcLastBlockIndex ω n + 1 ≤ imcLastBlockIndex ω n := le_csSup hbdd hle
  omega

theorem lt_imcCumRep_imcLastBlockIndex_succ {ω : ℕ → X × ℕ} {n : ℕ}
    (hex : ∃ m : ℕ, n < imcCumRep ω m) : n < imcCumRep ω (imcLastBlockIndex ω n + 1) :=
  (lt_imcCumRep_imcLastBlockIndex_succ_iff ω n).mpr hex

theorem le_imcLastBlockIndex_of_le {ω : ℕ → X × ℕ} {k n : ℕ} (hkn : imcCumRep ω k ≤ n)
    (hex : ∃ m : ℕ, n < imcCumRep ω m) : k ≤ imcLastBlockIndex ω n := by
  obtain ⟨m, hm⟩ := hex
  exact le_csSup
    ⟨m, fun j hj ↦ le_of_not_gt fun hmj ↦ not_le_of_gt hm ((monotone_imcCumRep ω hmj.le).trans hj)⟩
    hkn

end BlockIndices

section BlockIndexConvergence

variable {X : Type*} [MeasurableSpace X]

theorem measurable_imcCumRep (k : ℕ) : Measurable (fun ω : ℕ → X × ℕ ↦ imcCumRep ω k) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_snd.comp (measurable_pi_apply i)

theorem measurable_imcLastBlockIndex (n : ℕ) :
    Measurable (fun ω : ℕ → X × ℕ ↦ imcLastBlockIndex ω n) := by
  have hge : ∀ k : ℕ, MeasurableSet {ω : ℕ → X × ℕ | k + 1 ≤ imcLastBlockIndex ω n} := fun k ↦ by
    have heq : {ω : ℕ → X × ℕ | k + 1 ≤ imcLastBlockIndex ω n} =
        {ω | imcCumRep ω (k + 1) ≤ n} ∩ ⋃ m : ℕ, {ω | n < imcCumRep ω m} := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      refine ⟨fun hle ↦ ⟨(monotone_imcCumRep ω hle).trans (imcCumRep_imcLastBlockIndex_le ω n), ?_⟩,
        fun ⟨hle, hex⟩ ↦ le_imcLastBlockIndex_of_le hle hex⟩
      by_contra hnot; push Not at hnot
      have hnb : ¬ BddAbove {j : ℕ | imcCumRep ω j ≤ n} := fun ⟨B, hB⟩ ↦
        Nat.not_succ_le_self B (hB (hnot (B + 1)))
      rw [imcLastBlockIndex_def, csSup_of_not_bddAbove hnb, csSup_empty] at hle; simp at hle
    rw [heq]
    exact (measurableSet_le (measurable_imcCumRep (k + 1)) measurable_const).inter
      (MeasurableSet.iUnion fun m ↦ measurableSet_lt measurable_const (measurable_imcCumRep m))
  refine measurable_to_countable' fun j ↦ ?_
  cases j with
  | zero =>
    rw [show (fun ω : ℕ → X × ℕ ↦ imcLastBlockIndex ω n) ⁻¹' {0} =
      {ω | 1 ≤ imcLastBlockIndex ω n}ᶜ by ext ω; simp]
    exact (hge 0).compl
  | succ j =>
    rw [show (fun ω : ℕ → X × ℕ ↦ imcLastBlockIndex ω n) ⁻¹' {j + 1} =
      {ω | j + 1 ≤ imcLastBlockIndex ω n} ∩ {ω | j + 2 ≤ imcLastBlockIndex ω n}ᶜ by
        ext ω; simp; omega]
    exact (hge j).inter (hge (j + 1)).compl

private lemma integrable_and_integral_snd_imcInstAugMeasure {π π₀ : Measure X}
    [IsProbabilityMeasure π] [SigmaFinite π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 ≤ κ)
    {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) :
    Integrable (fun p : X × ℕ ↦ (p.2 : ℝ)) (imcInstAugMeasure π₀ R₀) ∧
      ∫ p, (p.2 : ℝ) ∂(imcInstAugMeasure π₀ R₀) = κ := by
  have hm : Measurable fun p : X × ℕ ↦ (p.2 : ℝ) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp measurable_snd
  have hlin := lintegral_snd_mul_imcInstAugMeasure habs hκ hϱ hunb (f := fun _ ↦ 1) measurable_one
  simp only [mul_one, lintegral_const, measure_univ] at hlin
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_def]
    have heq : (fun p : X × ℕ ↦ ‖(p.2 : ℝ)‖ₑ) = fun p ↦ (p.2 : ℝ≥0∞) :=
      funext fun p ↦ by rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [heq, hlin]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p : X × ℕ ↦ Nat.cast_nonneg p.2)
      hm.aestronglyMeasurable, show (fun p : X × ℕ ↦ ENNReal.ofReal (p.2 : ℝ)) =
        fun p ↦ (p.2 : ℝ≥0∞) from funext fun p ↦ ENNReal.ofReal_natCast p.2,
      hlin, ENNReal.toReal_ofReal hκ]

omit [MeasurableSpace X] in
private lemma tendsto_imcLastBlockIndex_div_of_tendsto {ω : ℕ → X × ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hces : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * (imcCumRep ω k : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun k : ℕ ↦ imcCumRep ω k) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ imcLastBlockIndex ω n) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (imcLastBlockIndex ω n : ℝ) / (n : ℝ)) atTop (𝓝 κ⁻¹) := by
  have hS_top : Tendsto (fun k : ℕ ↦ imcCumRep ω k) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp
      ((tendsto_natCast_atTop_atTop.atTop_mul_pos hκ hces).congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  have hex : ∀ n : ℕ, ∃ m : ℕ, n < imcCumRep ω m := fun n ↦
    (hS_top.eventually (eventually_gt_atTop n)).exists
  have hk_top : Tendsto (fun n : ℕ ↦ imcLastBlockIndex ω n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦
      ⟨imcCumRep ω K, fun n hn ↦ le_imcLastBlockIndex_of_le hn (hex n)⟩
  refine ⟨hS_top, hk_top, ?_⟩
  have hlo : Tendsto (fun n : ℕ ↦ (imcCumRep ω (imcLastBlockIndex ω n) : ℝ) /
      (imcLastBlockIndex ω n : ℝ)) atTop (𝓝 κ) := by
    simpa only [Function.comp_def, div_eq_inv_mul] using hces.comp hk_top
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    refine h.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ↦ ?_)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
  have hhi : Tendsto (fun n : ℕ ↦ (imcCumRep ω (imcLastBlockIndex ω n + 1) : ℝ) /
      (imcLastBlockIndex ω n : ℝ)) atTop (𝓝 κ) := by
    have hprod := h1.mul ((tendsto_add_atTop_iff_nat 1).mpr hces)
    rw [one_mul] at hprod
    refine (hprod.comp hk_top).congr' ((hk_top.eventually (eventually_ge_atTop (1 : ℕ))).mono
      fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]
    have hk0 : (imcLastBlockIndex ω n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (imcLastBlockIndex ω n : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one]; field_simp [hk0, hk1]
  have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) / (imcLastBlockIndex ω n : ℝ)) atTop (𝓝 κ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      ((hk_top.eventually (eventually_ge_atTop (1 : ℕ))).mono fun n _ ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (imcCumRep_imcLastBlockIndex_le ω n))
          (Nat.cast_nonneg _))
      ((hk_top.eventually (eventually_ge_atTop (1 : ℕ))).mono fun n _ ↦
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (lt_imcCumRep_imcLastBlockIndex_succ (hex n)).le)
          (Nat.cast_nonneg _))
  exact (hnk.inv₀ hκ.ne').congr' ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by simp [inv_div])

/-- Almost-sure divergence of `imcCumRep` and `imcLastBlockIndex`, and almost-sure convergence
`(imcLastBlockIndex ω n : ℝ) / (n : ℝ) → κ⁻¹`, under `markovChainLaw ζ (imcInstAugKernel Q R₀)`. -/
theorem ae_tendsto_imcLastBlockIndex_div {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀)
    (ζ : Measure (X × ℕ)) [IsProbabilityMeasure ζ] :
    let _ : IsMarkovKernel R₀ := hunb.isMarkovKernel
    ∀ᵐ ω ∂markovChainLaw ζ (imcInstAugKernel Q R₀),
      Tendsto (fun k : ℕ ↦ imcCumRep ω k) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ imcLastBlockIndex ω n) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (imcLastBlockIndex ω n : ℝ) / (n : ℝ)) atTop (𝓝 κ⁻¹) := by
  intro
  obtain ⟨hint, hmean⟩ := integrable_and_integral_snd_imcInstAugMeasure habs hκ.le hϱ hunb
  filter_upwards [(hasUniversalSLLN_imcInstAugKernel R₀ hQ hlln).ae_tendsto_cesaro_Icc ζ
    (g := fun p : X × ℕ ↦ (p.2 : ℝ))
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp measurable_snd) hint] with ω hω
  rw [hmean] at hω
  exact tendsto_imcLastBlockIndex_div_of_tendsto hκ
    (hω.congr fun k ↦ by simp [imcCumRep, Nat.cast_sum])

/-- In-probability convergence `(imcLastBlockIndex ω n : ℝ) / (n : ℝ) → κ⁻¹` under
`markovChainLaw ζ (imcInstAugKernel Q R₀)` for every initial probability measure `ζ`. -/
theorem tendstoInMeasure_imcLastBlockIndex_div {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀)
    (ζ : Measure (X × ℕ)) [IsProbabilityMeasure ζ] :
    let _ : IsMarkovKernel R₀ := hunb.isMarkovKernel
    TendstoInMeasure (markovChainLaw ζ (imcInstAugKernel Q R₀))
      (fun n ω ↦ (imcLastBlockIndex ω n : ℝ) / (n : ℝ)) atTop (fun _ ↦ κ⁻¹) := by
  intro
  exact tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_imcLastBlockIndex n)).div_const (n : ℝ)).aestronglyMeasurable)
    ((ae_tendsto_imcLastBlockIndex_div habs hκ hϱ hunb hQ hlln ζ).mono fun _ h ↦ h.2.2)

/-- Random-index `1 / √n` vanishing in probability along `imcInstAugKernel Q R₀`: if
`f ∈ L²(imcInstAugMeasure π₀ R₀)` is measurable and `τ n ω / n → κ⁻¹` in probability (`0 < κ`),
then `f (ω (τ n ω)) / √n → 0` in `markovChainLaw ζ (imcInstAugKernel Q R₀)`-measure. -/
theorem tendstoInMeasure_eval_randomIndex_div_sqrt_imcInstAugKernel {Q : Kernel X X}
    [IsMarkovKernel Q] {R₀ : Kernel X ℕ} [IsMarkovKernel R₀] {π₀ : Measure X}
    [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀)
    {ζ : Measure (X × ℕ)} [IsProbabilityMeasure ζ] {κ : ℝ} (hκ : 0 < κ)
    {f : X × ℕ → ℝ} (hf : Measurable f) (hLp : MemLp f 2 (imcInstAugMeasure π₀ R₀))
    {τ : ℕ → (ℕ → X × ℕ) → ℕ}
    (hτ : ∀ n, AEMeasurable (τ n) (markovChainLaw ζ (imcInstAugKernel Q R₀)))
    (hτ_prob : TendstoInMeasure (markovChainLaw ζ (imcInstAugKernel Q R₀))
      (fun n ω ↦ (τ n ω : ℝ) / (n : ℝ)) atTop (fun _ ↦ κ⁻¹)) :
    TendstoInMeasure (markovChainLaw ζ (imcInstAugKernel Q R₀))
      (fun n ω ↦ f (ω (τ n ω)) / √(n : ℝ)) atTop 0 :=
  (hasUniversalSLLN_imcInstAugKernel R₀ hQ hlln).tendstoInMeasure_eval_randomIndex_div_sqrt
    hf hLp (inv_pos.mpr hκ) hτ hτ_prob

end BlockIndexConvergence

/-! ### 2. Trajectory Replication Operator and Path-Law Coupling -/

section TrajectoryReplication

variable {X : Type*}

/-- Trajectory replication operator converting an augmented instrumental-replica path
`ω : ℕ → X × ℕ` into an extended-chain path `ℕ → X × ℕ`: at output index `i`, if `k` is the first
step with `i < imcCumRep ω k`, outputs `((ω k).1, imcCumRep ω k - 1 - i)`, and falls back to
`((ω 0).1, 0)` otherwise. -/
noncomputable def imcReplicatePath (ω : ℕ → X × ℕ) (i : ℕ) : X × ℕ :=
  @dite _ (∃ k : ℕ, i < imcCumRep ω k) (Classical.propDecidable _)
    (fun h ↦ ((ω (Nat.find h)).1, imcCumRep ω (Nat.find h) - 1 - i)) (fun _ ↦ ((ω 0).1, 0))

theorem imcReplicatePath_def (ω : ℕ → X × ℕ) (i : ℕ) :
    imcReplicatePath ω i =
      @dite _ (∃ k : ℕ, i < imcCumRep ω k) (Classical.propDecidable _)
        (fun h ↦ ((ω (Nat.find h)).1, imcCumRep ω (Nat.find h) - 1 - i))
        (fun _ ↦ ((ω 0).1, 0)) := by rfl

private lemma imcReplicatePath_of_exists {ω : ℕ → X × ℕ} {i : ℕ} (hex : ∃ k, i < imcCumRep ω k) :
    imcReplicatePath ω i = ((ω (Nat.find hex)).1, imcCumRep ω (Nat.find hex) - 1 - i) := by
  rw [imcReplicatePath_def]
  cases Classical.propDecidable (∃ k : ℕ, i < imcCumRep ω k) with
  | isFalse hnot => exact absurd hex hnot
  | isTrue _ => rfl

private lemma imcReplicatePath_of_not_exists {ω : ℕ → X × ℕ} {i : ℕ}
    (hnot : ¬ ∃ k, i < imcCumRep ω k) : imcReplicatePath ω i = ((ω 0).1, 0) := by
  rw [imcReplicatePath_def]
  cases Classical.propDecidable (∃ k : ℕ, i < imcCumRep ω k) with
  | isFalse _ => rfl
  | isTrue hex => exact absurd hex hnot

theorem imcReplicatePath_eq_of_find {ω : ℕ → X × ℕ} {i k : ℕ} (hk : i < imcCumRep ω k)
    (hmin : ∀ m < k, imcCumRep ω m ≤ i) :
    imcReplicatePath ω i = ((ω k).1, imcCumRep ω k - 1 - i) := by
  let hex : ∃ m : ℕ, i < imcCumRep ω m := ⟨k, hk⟩
  have hfind : Nat.find hex = k := le_antisymm (Nat.find_min' hex hk)
    (le_of_not_gt fun hlt ↦ not_le_of_gt (Nat.find_spec hex) (hmin _ hlt))
  rw [imcReplicatePath_of_exists hex, hfind]

/-- Exact block-sum identity for `imcReplicatePath` over the first `imcCumRep ω K` outputs. -/
theorem sum_range_imcCumRep_imcReplicatePath (ω : ℕ → X × ℕ) (g : X → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range (imcCumRep ω K), g (imcReplicatePath ω i).1 =
      ∑ j ∈ Finset.Icc 1 K, ((ω j).2 : ℝ) * g (ω j).1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hins : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [imcCumRep_succ, Finset.sum_range_add, ih, hins, Finset.sum_insert (by simp), add_comm]
    congr 1
    have hconst : ∀ r ∈ Finset.range (ω (K + 1)).2,
        g (imcReplicatePath ω (imcCumRep ω K + r)).1 = g (ω (K + 1)).1 := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [imcReplicatePath_eq_of_find (k := K + 1) (by rw [imcCumRep_succ]; omega)
        (fun m hm ↦ (monotone_imcCumRep ω (Nat.lt_succ_iff.mp hm)).trans (Nat.le_add_right _ _))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact partial-sum decomposition of `imcReplicatePath` up to horizon `n`. -/
theorem sum_range_imcReplicatePath_eq {ω : ℕ → X × ℕ} {n : ℕ}
    (hex : ∃ m : ℕ, n < imcCumRep ω m) (g : X → ℝ) :
    ∑ i ∈ Finset.range n, g (imcReplicatePath ω i).1 =
      (∑ j ∈ Finset.Icc 1 (imcLastBlockIndex ω n), ((ω j).2 : ℝ) * g (ω j).1) +
        ((n - imcCumRep ω (imcLastBlockIndex ω n) : ℕ) : ℝ) *
          g (ω (imcLastBlockIndex ω n + 1)).1 := by
  let k := imcLastBlockIndex ω n
  have hle : imcCumRep ω k ≤ n := imcCumRep_imcLastBlockIndex_le ω n
  have hlt : n < imcCumRep ω (k + 1) := lt_imcCumRep_imcLastBlockIndex_succ hex
  conv_lhs => rw [show n = imcCumRep ω k + (n - imcCumRep ω k) by omega]
  rw [Finset.sum_range_add, sum_range_imcCumRep_imcReplicatePath]
  congr 1
  have hconst : ∀ r ∈ Finset.range (n - imcCumRep ω k),
      g (imcReplicatePath ω (imcCumRep ω k + r)).1 = g (ω (k + 1)).1 := fun r hr ↦ by
    rw [Finset.mem_range] at hr
    rw [imcReplicatePath_eq_of_find (k := k + 1) (by omega)
      (fun m hm ↦ (monotone_imcCumRep ω (Nat.lt_succ_iff.mp hm)).trans (Nat.le_add_right _ _))]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private noncomputable def imcBlockStop (i : ℕ) (ω : ℕ → X × ℕ) : WithTop ℕ :=
  @dite _ (∃ k : ℕ, i < imcCumRep ω k) (Classical.propDecidable _)
    (fun h ↦ WithTop.some (Nat.find h)) (fun _ ↦ ⊤)

private lemma imcBlockStop_eq_coe_iff {i k : ℕ} {ω : ℕ → X × ℕ} :
    imcBlockStop i ω = WithTop.some k ↔ ∃ hex : ∃ m, i < imcCumRep ω m, Nat.find hex = k := by
  dsimp only [imcBlockStop]
  cases Classical.propDecidable (∃ k : ℕ, i < imcCumRep ω k) with
  | isFalse hnot => simp [hnot]
  | isTrue hex => simp [hex]

private lemma imcBlockStop_ne_top_iff {i : ℕ} {ω : ℕ → X × ℕ} :
    imcBlockStop i ω ≠ ⊤ ↔ ∃ m : ℕ, i < imcCumRep ω m := by
  dsimp only [imcBlockStop]
  cases Classical.propDecidable (∃ k : ℕ, i < imcCumRep ω k) with
  | isFalse hnot => simp [hnot]
  | isTrue hex => simp [hex]

private lemma imcBlockStop_le_coe_iff (i m : ℕ) (ω : ℕ → X × ℕ) :
    imcBlockStop i ω ≤ (m : WithTop ℕ) ↔ i < imcCumRep ω m := by
  cases hτ : imcBlockStop i ω with
  | top =>
    have hnot : ¬ ∃ k, i < imcCumRep ω k := fun hex ↦ imcBlockStop_ne_top_iff.mpr hex hτ
    simp [show ¬ i < imcCumRep ω m from fun hm ↦ hnot ⟨m, hm⟩]
  | coe k =>
    obtain ⟨hex, rfl⟩ := imcBlockStop_eq_coe_iff.mp hτ
    exact ⟨fun hle ↦ (Nat.find_spec hex).trans_le (monotone_imcCumRep ω (Nat.cast_le.mp hle)),
      fun hm ↦ Nat.cast_le.mpr (Nat.find_min' hex hm)⟩

private lemma imcBlockStop_zero_eq_coe_succ_iff (ω : ℕ → X × ℕ) (k : ℕ) :
    imcBlockStop 0 ω = WithTop.some (k + 1) ↔
      (ω (k + 1)).2 ≠ 0 ∧ ∀ m ∈ Finset.Icc 1 k, (ω m).2 = 0 := by
  have hzero_iff : ∀ k : ℕ, imcCumRep ω k = 0 ↔ ∀ m ∈ Finset.Icc 1 k, (ω m).2 = 0 := fun _ ↦
    Finset.sum_eq_zero_iff
  rw [imcBlockStop_eq_coe_iff]
  constructor
  · rintro ⟨hex, hk⟩
    have hspec := Nat.find_spec hex
    have hprev : imcCumRep ω k = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt (Nat.find_min hex
      (by rw [hk]; exact Nat.lt_succ_self k)))
    rw [hk, imcCumRep_succ, hprev, zero_add] at hspec
    exact ⟨Nat.pos_iff_ne_zero.mp hspec, (hzero_iff k).mp hprev⟩
  · rintro ⟨hne, hall⟩
    have hprev : imcCumRep ω k = 0 := (hzero_iff k).mpr hall
    have hpos : 0 < imcCumRep ω (k + 1) := by
      rw [imcCumRep_succ, hprev, zero_add]; exact Nat.pos_of_ne_zero hne
    let hex : ∃ m : ℕ, 0 < imcCumRep ω m := ⟨k + 1, hpos⟩
    refine ⟨hex, le_antisymm (Nat.find_min' hex hpos) (le_of_not_gt fun hlt ↦ ?_)⟩
    have hle : imcCumRep ω (Nat.find hex) ≤ imcCumRep ω k :=
      monotone_imcCumRep ω (Nat.lt_succ_iff.mp hlt)
    rw [hprev] at hle; exact not_lt_of_ge hle (Nat.find_spec hex)

private def imcReplicateTrunc : ℕ → ℕ → (ℕ → X × ℕ) → X × ℕ
  | 0, _, ω => ((ω 0).1, 0)
  | m + 1, j, ω =>
    if j < imcCumRep ω m then imcReplicateTrunc m j ω
    else ((ω (m + 1)).1, imcCumRep ω (m + 1) - 1 - j)

private lemma imcReplicateTrunc_eq_of_lt {m j : ℕ} {ω : ℕ → X × ℕ} (hjm : j < imcCumRep ω m) :
    imcReplicateTrunc m j ω = imcReplicatePath ω j := by
  induction m with
  | zero => simp at hjm
  | succ m ih =>
    dsimp only [imcReplicateTrunc]; split_ifs with hlt
    · exact ih hlt
    · exact (imcReplicatePath_eq_of_find hjm fun r hr ↦
        (monotone_imcCumRep ω (Nat.lt_succ_iff.mp hr)).trans (not_lt.mp hlt)).symm

private lemma imcBlockStop_succ_of_snd_ne_zero {i k : ℕ} {ω : ℕ → X × ℕ}
    (hτ : imcBlockStop i ω = WithTop.some k) (hsnd : (imcReplicatePath ω i).2 ≠ 0) :
    imcBlockStop (i + 1) ω = WithTop.some k ∧
      imcReplicatePath ω (i + 1) = ((imcReplicatePath ω i).1, (imcReplicatePath ω i).2 - 1) := by
  obtain ⟨hex, hfk⟩ := imcBlockStop_eq_coe_iff.mp hτ
  have hrep_i : imcReplicatePath ω i = ((ω k).1, imcCumRep ω k - 1 - i) := by
    rw [imcReplicatePath_of_exists hex, hfk]
  have hi_lt : i + 1 < imcCumRep ω k := by rw [hrep_i] at hsnd; dsimp only at hsnd; omega
  have hmin : ∀ m < k, imcCumRep ω m ≤ i + 1 := fun m hm ↦
    (le_of_not_gt (Nat.find_min hex (hfk ▸ hm))).trans (Nat.le_succ i)
  let hex1 : ∃ m : ℕ, i + 1 < imcCumRep ω m := ⟨k, hi_lt⟩
  refine ⟨imcBlockStop_eq_coe_iff.mpr ⟨hex1, le_antisymm (Nat.find_min' hex1 hi_lt)
    (le_of_not_gt fun hlt ↦ not_le_of_gt (Nat.find_spec hex1) (hmin _ hlt))⟩, ?_⟩
  rw [imcReplicatePath_eq_of_find hi_lt hmin, hrep_i]; ext <;> [rfl; dsimp only]; omega

private lemma imcCumRep_shift_iterate (ω : ℕ → X × ℕ) (k m : ℕ) :
    imcCumRep ω (k + m) = imcCumRep ω k + imcCumRep ((shift (X × ℕ))^[k] ω) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, imcCumRep_succ, ih, imcCumRep_succ, shift_iterate_apply,
      show k + m + 1 = m + 1 + k by omega, Nat.add_assoc]

private lemma imcBlockStop_succ_of_snd_eq_zero {i k : ℕ} {ω : ℕ → X × ℕ}
    (hτ : imcBlockStop i ω = WithTop.some k) (hsnd : (imcReplicatePath ω i).2 = 0) :
    imcReplicatePath ω i = ((ω k).1, 0) ∧
      (imcBlockStop (i + 1) ω ≠ ⊤ ↔ imcBlockStop 0 ((shift (X × ℕ))^[k] ω) ≠ ⊤) ∧
      (imcBlockStop 0 ((shift (X × ℕ))^[k] ω) ≠ ⊤ →
        imcReplicatePath ω (i + 1) = imcReplicatePath ((shift (X × ℕ))^[k] ω) 0) := by
  obtain ⟨hex, hfk⟩ := imcBlockStop_eq_coe_iff.mp hτ
  have hk_gt : i < imcCumRep ω k := hfk ▸ Nat.find_spec hex
  have hrep_i : imcReplicatePath ω i = ((ω k).1, imcCumRep ω k - 1 - i) := by
    rw [imcReplicatePath_of_exists hex, hfk]
  have hcum_eq : imcCumRep ω k = i + 1 := by rw [hrep_i] at hsnd; dsimp only at hsnd; omega
  let ω' := (shift (X × ℕ))^[k] ω
  have hex_iff : (∃ m : ℕ, i + 1 < imcCumRep ω m) ↔ ∃ r : ℕ, 0 < imcCumRep ω' r :=
    ⟨fun ⟨m, hm⟩ ↦ by
      have hkm : k < m := lt_of_not_ge fun hmk ↦
        not_le_of_gt hm ((monotone_imcCumRep ω hmk).trans hcum_eq.le)
      have h1 := imcCumRep_shift_iterate ω k (m - k)
      rw [Nat.add_sub_of_le hkm.le, hcum_eq] at h1
      exact ⟨m - k, by change _ = _ + imcCumRep ω' (m - k) at h1; omega⟩,
     fun ⟨r, hr⟩ ↦ by
      have h1 : imcCumRep ω (k + r) = i + 1 + imcCumRep ω' r := by
        rw [imcCumRep_shift_iterate, hcum_eq]
      exact ⟨k + r, by omega⟩⟩
  refine ⟨by rw [hrep_i, hcum_eq]; simp,
    by rw [imcBlockStop_ne_top_iff, imcBlockStop_ne_top_iff]; exact hex_iff, fun h0_ne ↦ ?_⟩
  have hex0 : ∃ r : ℕ, 0 < imcCumRep ω' r := imcBlockStop_ne_top_iff.mp h0_ne
  let r := Nat.find hex0
  have hr_pos : 0 < imcCumRep ω' r := Nat.find_spec hex0
  have hadd_r : imcCumRep ω (k + r) = i + 1 + imcCumRep ω' r := by
    rw [imcCumRep_shift_iterate, hcum_eq]
  have hkr_min : ∀ m < k + r, imcCumRep ω m ≤ i + 1 := fun m hm ↦ by
    rcases le_or_gt m k with hmk | hkm
    · exact (monotone_imcCumRep ω hmk).trans hcum_eq.le
    · have h0_le := Nat.eq_zero_of_le_zero
        (le_of_not_gt (Nat.find_min hex0 (by omega : m - k < r)))
      have hadd := imcCumRep_shift_iterate ω k (m - k)
      change imcCumRep ω (k + (m - k)) = imcCumRep ω k + imcCumRep ω' (m - k) at hadd
      rw [Nat.add_sub_of_le hkm.le, hcum_eq, h0_le, add_zero] at hadd; exact hadd.le
  have hkr_gt : i + 1 < imcCumRep ω (k + r) := by omega
  rw [imcReplicatePath_eq_of_find hkr_gt hkr_min, imcReplicatePath_of_exists hex0]
  have hsh_r : ω' r = ω (k + r) := by simp [ω', add_comm r k]
  change ((ω (k + r)).1, imcCumRep ω (k + r) - 1 - (i + 1)) = ((ω' r).1, imcCumRep ω' r - 1 - 0)
  rw [hadd_r, hsh_r]; ext <;> [rfl; dsimp only]; omega

end TrajectoryReplication

section PathLawCoupling

variable {X : Type*} [MeasurableSpace X]

/-- Extended-chain initial distribution `χ = (ξ.prod (Measure.dirac 0)).bind (imcKernel Q R₀)`
for the Importance Markov Chain CLT. -/
noncomputable def imcCltInitMeasure (ξ : Measure X) (Q : Kernel X X) (R₀ : Kernel X ℕ) :
    Measure (X × ℕ) := (ξ.prod (Measure.dirac 0)).bind (imcKernel Q R₀)

theorem imcCltInitMeasure_def (ξ : Measure X) (Q : Kernel X X) (R₀ : Kernel X ℕ) :
    imcCltInitMeasure ξ Q R₀ = (ξ.prod (Measure.dirac 0)).bind (imcKernel Q R₀) := by rfl

instance instIsProbabilityMeasureImcCltInitMeasure (ξ : Measure X) [IsProbabilityMeasure ξ]
    (Q : Kernel X X) (R₀ : Kernel X ℕ) [IsMarkovKernel (imcKernel Q R₀)] :
    IsProbabilityMeasure (imcCltInitMeasure ξ Q R₀) := by
  rw [imcCltInitMeasure_def]; infer_instance

/-- Identification of `imcCltInitMeasure ξ Q R₀` with
`(ξ.bind (imcAcceptKernel Q R₀)).compProd (remRepKernel R₀)`. -/
theorem imcCltInitMeasure_eq_compProd (ξ : Measure X) [SFinite ξ] (Q : Kernel X X)
    [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ) :
    imcCltInitMeasure ξ Q R₀ =
      (ξ.bind (imcAcceptKernel Q R₀)).compProd (remRepKernel R₀) := by
  ext s hs
  rw [imcCltInitMeasure_def, Measure.bind_apply hs (imcKernel Q R₀).aemeasurable,
    MeasureTheory.lintegral_prod _ ((imcKernel Q R₀).measurable_coe hs).aemeasurable,
    Measure.compProd_apply hs,
    Measure.lintegral_bind (imcAcceptKernel Q R₀).aemeasurable
      (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hm_y : Measurable fun y : ℕ ↦ imcKernel Q R₀ (x, y) s :=
    ((imcKernel Q R₀).measurable_coe hs).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_dirac' 0 hm_y, imcKernel_zero, Measure.compProd_apply hs]

/-- Lebesgue integral formula for `imcCltInitMeasure`. -/
theorem lintegral_imcCltInitMeasure (ξ : Measure X) [SFinite ξ] (Q : Kernel X X)
    [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ) {f : X × ℕ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(imcCltInitMeasure ξ Q R₀) =
      ∫⁻ x, (∫⁻ x', (∫⁻ n', f (x', n') ∂(remRepKernel R₀ x')) ∂(imcAcceptKernel Q R₀ x)) ∂ξ := by
  have hm_R : Measurable fun x' : X ↦ ∫⁻ n', f (x', n') ∂(remRepKernel R₀ x') := by
    simp_rw [fun x' ↦ lintegral_countable' fun n' ↦ f (x', n')]
    exact Measurable.tsum fun n' ↦ (hf.comp (measurable_id.prodMk measurable_const)).mul
      ((remRepKernel R₀).measurable_coe (measurableSet_singleton n'))
  rw [imcCltInitMeasure_eq_compProd, Measure.lintegral_compProd hf,
    Measure.lintegral_bind (imcAcceptKernel Q R₀).aemeasurable hm_R.aemeasurable]

/-- Bochner integral formula for `imcCltInitMeasure`. -/
theorem integral_imcCltInitMeasure (ξ : Measure X) (Q : Kernel X X)
    [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ) {f : X × ℕ → ℝ}
    (hf : Integrable f (imcCltInitMeasure ξ Q R₀)) :
    ∫ p, f p ∂(imcCltInitMeasure ξ Q R₀) =
      ∫ x, (∫ x', (∫ n', f (x', n') ∂(remRepKernel R₀ x')) ∂(imcAcceptKernel Q R₀ x)) ∂ξ := by
  have hm_x0 : Measurable fun x : X ↦ imcKernel Q R₀ (x, 0) :=
    (imcKernel Q R₀).measurable.comp (measurable_id.prodMk measurable_const)
  have hbind_eq : imcCltInitMeasure ξ Q R₀ = ξ.bind (fun x ↦ imcKernel Q R₀ (x, 0)) := by
    ext s hs
    rw [imcCltInitMeasure_def, Measure.bind_apply hs (imcKernel Q R₀).aemeasurable,
      Measure.bind_apply hs hm_x0.aemeasurable,
      MeasureTheory.lintegral_prod _ ((imcKernel Q R₀).measurable_coe hs).aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_dirac' 0
      (((imcKernel Q R₀).measurable_coe hs).comp (measurable_const.prodMk measurable_id))
  rw [hbind_eq] at hf ⊢
  rw [Measure.integral_bind hm_x0.aemeasurable hf]
  refine integral_congr_ae (((Measure.integrable_bind_iff hm_x0 hf.1).mp hf).1.mono fun x hx ↦ ?_)
  dsimp only; rw [imcKernel_zero] at hx ⊢; exact Measure.integral_compProd hx

private lemma adapted_imcCumRep (m : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X × ℕ) m] (fun ω ↦ imcCumRep ω m) :=
  Finset.measurable_sum _ fun r hr ↦ measurable_snd.comp
    ((Filtration.adapted_piLE r).mono (Filtration.piLE.mono (Finset.mem_Icc.mp hr).2) le_rfl)

private lemma isStoppingTime_imcBlockStop (i : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ X × ℕ)) (imcBlockStop i) := fun m ↦ by
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ X × ℕ) m]
    {ω : ℕ → X × ℕ | imcBlockStop i ω ≤ (m : WithTop ℕ)}
  have heq : {ω : ℕ → X × ℕ | imcBlockStop i ω ≤ (m : WithTop ℕ)} = {ω | i < imcCumRep ω m} :=
    Set.ext (imcBlockStop_le_coe_iff i m)
  rw [heq]; exact (measurableSet_Ioi (a := i)).preimage (adapted_imcCumRep m)

private lemma adapted_imcReplicateTrunc (m j : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X × ℕ) m] (imcReplicateTrunc m j) := by
  induction m with
  | zero => exact (measurable_fst.comp (Filtration.adapted_piLE 0)).prodMk measurable_const
  | succ m ih =>
    let ℱ : Filtration ℕ _ := Filtration.piLE (X := fun _ : ℕ ↦ X × ℕ)
    have hm_le := ℱ.mono (Nat.le_succ m)
    exact Measurable.ite (hm_le _ ((measurableSet_Ioi (a := j)).preimage (adapted_imcCumRep m)))
      (ih.mono hm_le le_rfl) ((measurable_fst.comp (Filtration.adapted_piLE (m + 1))).prodMk
        ((measurable_of_countable (fun c : ℕ ↦ c - 1 - j)).comp (adapted_imcCumRep (m + 1))))

private lemma measurable_imcReplicatePath_stopped {i j : ℕ} (hji : j ≤ i) :
    Measurable[(isStoppingTime_imcBlockStop (X := X) i).measurableSpace]
      (fun ω : ℕ → X × ℕ ↦ imcReplicatePath ω j) := by
  let ℱ : Filtration ℕ _ := Filtration.piLE (X := fun _ : ℕ ↦ X × ℕ)
  intro B hB; rw [IsStoppingTime.measurableSet]; refine ⟨?_, fun m ↦ ?_⟩
  · have hdecomp : (fun ω : ℕ → X × ℕ ↦ imcReplicatePath ω j) ⁻¹' B =
        (⋃ m : ℕ, imcReplicateTrunc m j ⁻¹' B ∩ {ω | j < imcCumRep ω m}) ∪
          (imcReplicateTrunc 0 j ⁻¹' B ∩ ⋂ m : ℕ, {ω | j < imcCumRep ω m}ᶜ) := by
      ext ω; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, mem_compl_iff]
      by_cases hex : ∃ m : ℕ, j < imcCumRep ω m
      · obtain ⟨m₀, hm₀⟩ := hex
        exact ⟨fun hBω ↦ Or.inl ⟨m₀, by rwa [imcReplicateTrunc_eq_of_lt hm₀], hm₀⟩,
          fun h ↦ h.elim (fun ⟨m, hBm, hm⟩ ↦ by rwa [imcReplicateTrunc_eq_of_lt hm] at hBm)
            fun ⟨_, hnot⟩ ↦ absurd hm₀ (hnot m₀)⟩
      · have hrep0 : imcReplicatePath ω j = imcReplicateTrunc 0 j ω :=
          imcReplicatePath_of_not_exists hex
        exact ⟨fun hBω ↦ Or.inr ⟨hrep0 ▸ hBω, fun m hm ↦ hex ⟨m, hm⟩⟩,
          fun h ↦ h.elim (fun ⟨m, _, hm⟩ ↦ absurd ⟨m, hm⟩ hex) fun ⟨hB0, _⟩ ↦ hrep0.symm ▸ hB0⟩
    rw [hdecomp]
    have hm_lt (m : ℕ) : MeasurableSet[⨆ t, ℱ t] {ω : ℕ → X × ℕ | j < imcCumRep ω m} :=
      le_iSup ℱ m _ ((measurableSet_Ioi (a := j)).preimage (adapted_imcCumRep m))
    have hm_tr (m : ℕ) : MeasurableSet[⨆ t, ℱ t] (imcReplicateTrunc m j ⁻¹' B) :=
      le_iSup ℱ m _ (hB.preimage (adapted_imcReplicateTrunc m j))
    exact (MeasurableSet.iUnion fun m ↦ (hm_tr m).inter (hm_lt m)).union
      ((hm_tr 0).inter (MeasurableSet.iInter fun m ↦ (hm_lt m).compl))
  · change MeasurableSet[ℱ m] (((fun ω : ℕ → X × ℕ ↦ imcReplicatePath ω j) ⁻¹' B) ∩
      {ω | imcBlockStop i ω ≤ (m : WithTop ℕ)})
    rw [show ((fun ω : ℕ → X × ℕ ↦ imcReplicatePath ω j) ⁻¹' B) ∩
        {ω | imcBlockStop i ω ≤ (m : WithTop ℕ)} =
        (imcReplicateTrunc m j ⁻¹' B) ∩ {ω | imcBlockStop i ω ≤ (m : WithTop ℕ)} by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact and_congr_left fun hm ↦ by
        have hj_lt := lt_of_le_of_lt hji ((imcBlockStop_le_coe_iff i m ω).mp hm)
        rw [imcReplicateTrunc_eq_of_lt hj_lt]]
    exact (hB.preimage (adapted_imcReplicateTrunc m j)).inter (isStoppingTime_imcBlockStop i m)

/-- Measurability of the trajectory replication map `imcReplicatePath`. -/
theorem measurable_imcReplicatePath : Measurable (imcReplicatePath (X := X)) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_imcReplicatePath_stopped (X := X) (le_refl j)).mono
    (isStoppingTime_imcBlockStop j).measurableSpace_le le_rfl

private lemma lintegral_eval_succ_mul_prod_Icc_markovChainLaw'
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (k : ℕ) {ψ g : α → ℝ≥0∞} (hψ : Measurable ψ) (hg : Measurable g) :
    ∫⁻ ω, ψ (ω (k + 1)) * (∏ i ∈ Finset.Icc 1 k, g (ω i)) ∂markovChainLaw ν κ =
      ∫⁻ ω, (∫⁻ z, ψ z ∂κ (ω k)) * (∏ i ∈ Finset.Icc 1 k, g (ω i)) ∂markovChainLaw ν κ := by
  let Φ : (Fin (k + 1) → α) → ℝ≥0∞ := fun w ↦ ∏ j : Fin k, g (w j.succ)
  have hΦ : Measurable Φ := Finset.measurable_prod _ fun j _ ↦ hg.comp (measurable_pi_apply j.succ)
  have hpre : Measurable fun (ω : ℕ → α) (i : Fin (k + 1)) ↦ ω i.1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_pair : Measurable fun p : (Fin (k + 1) → α) × α ↦ ψ p.2 * Φ p.1 :=
    (hψ.comp measurable_snd).mul (hΦ.comp measurable_fst)
  have hprod_eq : ∀ ω : ℕ → α, (∏ i ∈ Finset.Icc 1 k, g (ω i)) = Φ (fun i ↦ ω i.1) := fun ω ↦ by
    dsimp only [Φ, Fin.val_succ]; rw [Fin.prod_univ_eq_prod_range (fun m ↦ g (ω (m + 1))) k]
    exact Finset.prod_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
      (fun _ hi₁ _ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega,
        by omega⟩) (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; congr 2; omega)
  simp_rw [hprod_eq]
  rw [← lintegral_map hm_pair (hpre.prodMk (measurable_pi_apply (k + 1))),
    markovChainLaw_map_prefix_succ_eq_compProd ν κ k, Measure.lintegral_compProd hm_pair,
    lintegral_congr fun w ↦ by rw [Kernel.comap_apply, lintegral_mul_const (Φ w) hψ]]
  simpa [Fin.val_last] using lintegral_map (((Measure.measurable_lintegral hψ).comp
    (κ.measurable.comp (measurable_pi_apply (Fin.last k)))).mul hΦ) hpre

private lemma lintegral_zero_rep_pow_imcInstAugKernel (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] (k : ℕ) {f : X → ℝ≥0∞} (hf : Measurable f)
    (p₀ : X × ℕ) :
    ∫⁻ ω, f (ω k).1 * (∏ i ∈ Finset.Icc 1 k, ({0} : Set ℕ).indicator 1 (ω i).2)
        ∂markovChainLaw (Measure.dirac p₀) (imcInstAugKernel Q R₀) =
      ∫⁻ ω_X, f (ω_X k) * (∏ i ∈ Finset.Icc 1 k, R₀ (ω_X i) {0})
        ∂markovChainLaw (Measure.dirac p₀.1) Q := by
  let g₀ : X × ℕ → ℝ≥0∞ := fun q ↦ ({0} : Set ℕ).indicator 1 q.2
  have hg₀ : Measurable g₀ := (measurable_one.indicator (measurableSet_singleton 0)).comp
    measurable_snd
  induction k generalizing f with
  | zero =>
    have h1 := lintegral_map (hf.comp measurable_fst) (measurable_pi_apply 0)
      (μ := markovChainLaw (Measure.dirac p₀) (imcInstAugKernel Q R₀))
    have h2 := lintegral_map hf (measurable_pi_apply 0) (μ := markovChainLaw (Measure.dirac p₀.1) Q)
    rw [markovChainLaw_map_eval_zero, lintegral_dirac' p₀ (hf.comp measurable_fst)] at h1
    rw [markovChainLaw_map_eval_zero, lintegral_dirac' p₀.1 hf] at h2
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, mul_one]
    exact h1.symm.trans h2
  | succ k ih =>
    have hm_psi : Measurable fun q : X × ℕ ↦ f q.1 * g₀ q := (hf.comp measurable_fst).mul hg₀
    have hslice (q : X × ℕ) : ∫⁻ r, f r.1 * g₀ r ∂imcInstAugKernel Q R₀ q =
        ∫⁻ z, f z * R₀ z {0} ∂Q q.1 := by
      rw [imcInstAugKernel_apply, Measure.lintegral_compProd hm_psi]
      exact lintegral_congr fun z ↦ by
        dsimp only [g₀]
        rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_singleton 0)),
          lintegral_indicator_one (measurableSet_singleton 0)]
    have hm_f0 : Measurable fun z : X ↦ f z * R₀ z {0} :=
      hf.mul (R₀.measurable_coe (measurableSet_singleton 0))
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hlhs_eq : (fun ω : ℕ → X × ℕ ↦
        f (ω (k + 1)).1 * ∏ i ∈ Finset.Icc 1 (k + 1), ({0} : Set ℕ).indicator 1 (ω i).2) =
        fun ω ↦ (f (ω (k + 1)).1 * g₀ (ω (k + 1))) * ∏ i ∈ Finset.Icc 1 k, g₀ (ω i) :=
      funext fun ω ↦ by dsimp only [g₀]; rw [hins, Finset.prod_insert (by simp)]; ring
    rw [lintegral_congr (congrFun hlhs_eq),
      lintegral_eval_succ_mul_prod_Icc_markovChainLaw' (Measure.dirac p₀)
        (imcInstAugKernel Q R₀) k hm_psi hg₀,
      lintegral_congr fun ω ↦ by rw [hslice],
      ih (f := fun y : X ↦ ∫⁻ z, f z * R₀ z {0} ∂Q y)
        ((Measure.measurable_lintegral hm_f0).comp Q.measurable),
      ← lintegral_eval_succ_mul_prod_Icc_markovChainLaw' (Measure.dirac p₀.1) Q k hm_f0
        (R₀.measurable_coe (measurableSet_singleton 0))]
    exact lintegral_congr fun ω_X ↦ by rw [hins, Finset.prod_insert (by simp)]; ring

private lemma lintegral_imcBlockStop_zero_eq_imcKernel_zero (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) (p₀ : X × ℕ) :
    ∫⁻ ω, {ω | imcBlockStop 0 ω ≠ ⊤}.indicator (fun ω ↦ h (imcReplicatePath ω 0)) ω
        ∂markovChainLaw (Measure.dirac p₀) (imcInstAugKernel Q R₀) =
      ∫⁻ p, h p ∂(imcKernel Q R₀ (p₀.1, 0)) := by
  let g₀ : X × ℕ → ℝ≥0∞ := fun q ↦ ({0} : Set ℕ).indicator 1 q.2
  have hg₀ : Measurable g₀ := (measurable_one.indicator (measurableSet_singleton 0)).comp
    measurable_snd
  let ψ : ℕ → X × ℕ → ℝ≥0∞ := fun ℓ q ↦ ({ℓ + 1} : Set ℕ).indicator (fun _ ↦ h (q.1, ℓ)) q.2
  have hψ (ℓ : ℕ) : Measurable (ψ ℓ) := by
    rw [show ψ ℓ = (Prod.snd ⁻¹' {ℓ + 1}).indicator (fun q : X × ℕ ↦ h (q.1, ℓ)) by
      ext q; by_cases hq : q.2 = ℓ + 1 <;> simp [ψ, hq]]
    exact (hh.comp (measurable_fst.prodMk measurable_const)).indicator
      ((measurableSet_singleton (ℓ + 1)).preimage measurable_snd)
  have hpt (ω : ℕ → X × ℕ) :
      {ω | imcBlockStop 0 ω ≠ ⊤}.indicator (fun ω ↦ h (imcReplicatePath ω 0)) ω =
        ∑' k : ℕ, ∑' ℓ : ℕ, ψ ℓ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, g₀ (ω i) := by
    by_cases hfin : imcBlockStop 0 ω ≠ ⊤
    · rw [indicator_of_mem hfin]
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hm1 : 1 ≤ m := by
        by_contra! hm0; obtain rfl : m = 0 := by omega
        have hle : imcBlockStop 0 ω ≤ (0 : ℕ) := hm.symm.le
        rw [imcBlockStop_le_coe_iff, imcCumRep_zero] at hle; omega
      obtain ⟨k₀, rfl⟩ : ∃ k₀, m = k₀ + 1 := ⟨m - 1, by omega⟩
      obtain ⟨hne0, hall0⟩ := (imcBlockStop_zero_eq_coe_succ_iff ω k₀).mp hm.symm
      obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, (ω (k₀ + 1)).2 = ℓ₀ + 1 := ⟨(ω (k₀ + 1)).2 - 1, by omega⟩
      have hk₀_0 : imcCumRep ω k₀ = 0 := by rw [imcCumRep_def]; exact Finset.sum_eq_zero hall0
      have hcum : imcCumRep ω (k₀ + 1) = ℓ₀ + 1 := by rw [imcCumRep_succ, hk₀_0, zero_add, hℓ₀]
      have hrep0 : imcReplicatePath ω 0 = ((ω (k₀ + 1)).1, ℓ₀) := by
        rw [imcReplicatePath_eq_of_find (k := k₀ + 1) (by omega) fun r hr ↦ by
          have := monotone_imcCumRep ω (Nat.lt_succ_iff.mp hr); omega, hcum]; simp
      rw [tsum_eq_single k₀, tsum_eq_single ℓ₀]
      · have hp1 : (∏ i ∈ Finset.Icc 1 k₀, g₀ (ω i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [g₀, hall0 i hi]
        simp [ψ, hℓ₀, hp1, hrep0]
      · intro ℓ hℓ; simp [ψ, hℓ₀, Ne.symm hℓ]
      · intro k hk
        have hz (ℓ : ℕ) : ψ ℓ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, g₀ (ω i) = 0 := by
          rcases lt_trichotomy k k₀ with hlt | rfl | hgt
          · simp [ψ, hall0 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
          · exact absurd rfl hk
          · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : k₀ + 1 ∈ _)
              (by simp [g₀, hne0]), mul_zero]
        simp [hz]
    · rw [indicator_of_notMem hfin]; push Not at hfin
      have hz (k ℓ : ℕ) : ψ ℓ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, g₀ (ω i) = 0 := by
        have hnot : ¬ ((ω (k + 1)).2 ≠ 0 ∧ ∀ m ∈ Finset.Icc 1 k, (ω m).2 = 0) := fun hc ↦
          WithTop.top_ne_coe (hfin ▸ (imcBlockStop_zero_eq_coe_succ_iff ω k).mpr hc)
        rcases not_and_or.mp hnot with h0 | hex_m
        · push Not at h0; simp [ψ, h0]
        · push Not at hex_m; obtain ⟨m, hm, hm_ne⟩ := hex_m
          rw [Finset.prod_eq_zero hm (by simp [g₀, hm_ne]), mul_zero]
      simp [hz]
  rw [lintegral_congr hpt, lintegral_imcKernel_zero_eq_tsum_markovChainLaw Q R₀ hh p₀.1]
  have hm_term (k ℓ : ℕ) : Measurable fun ω : ℕ → X × ℕ ↦
      ψ ℓ (ω (k + 1)) * ∏ i ∈ Finset.Icc 1 k, g₀ (ω i) :=
    ((hψ ℓ).comp (measurable_pi_apply (k + 1))).mul
      (Finset.measurable_prod _ fun i _ ↦ hg₀.comp (measurable_pi_apply i))
  rw [lintegral_tsum fun k ↦ (Measurable.tsum (hm_term k)).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_tsum fun ℓ ↦ (hm_term k ℓ).aemeasurable]
  refine tsum_congr fun ℓ ↦ ?_
  have hslice_ℓ (q : X × ℕ) : ∫⁻ r, ψ ℓ r ∂imcInstAugKernel Q R₀ q =
      ∫⁻ z, h (z, ℓ) * R₀ z {ℓ + 1} ∂Q q.1 := by
    rw [imcInstAugKernel_apply, Measure.lintegral_compProd (hψ ℓ)]
    exact lintegral_congr fun z ↦ by
      change (∫⁻ b, ({ℓ + 1} : Set ℕ).indicator (fun _ ↦ h (z, ℓ)) b ∂R₀ z) = _
      exact lintegral_indicator_const (measurableSet_singleton (ℓ + 1)) _
  have hm_z : Measurable fun z : X ↦ h (z, ℓ) * R₀ z {ℓ + 1} :=
    (hh.comp (measurable_id.prodMk measurable_const)).mul
      (R₀.measurable_coe (measurableSet_singleton (ℓ + 1)))
  rw [lintegral_eval_succ_mul_prod_Icc_markovChainLaw' (Measure.dirac p₀)
      (imcInstAugKernel Q R₀) k (hψ ℓ) hg₀, lintegral_congr fun ω ↦ by rw [hslice_ℓ],
    lintegral_zero_rep_pow_imcInstAugKernel Q R₀ k
      (f := fun y : X ↦ ∫⁻ z, h (z, ℓ) * R₀ z {ℓ + 1} ∂Q y)
      ((Measure.measurable_lintegral hm_z).comp Q.measurable) p₀,
    ← lintegral_eval_succ_mul_prod_Icc_markovChainLaw' (Measure.dirac p₀.1) Q k hm_z
      (R₀.measurable_coe (measurableSet_singleton 0))]

private lemma ae_imcBlockStop_zero_ne_top (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] [IsMarkovKernel (imcKernel Q R₀)]
    (ν : Measure (X × ℕ)) :
    ∀ᵐ ω ∂markovChainLaw ν (imcInstAugKernel Q R₀), imcBlockStop 0 ω ≠ ⊤ := by
  have hmeas_top := (isStoppingTime_imcBlockStop (X := X) 0).measurableSet_eq_top
  have hdirac (p₀ : X × ℕ) : markovChainLaw (Measure.dirac p₀) (imcInstAugKernel Q R₀)
      {ω | imcBlockStop 0 ω = ⊤} = 0 := by
    have h1 := lintegral_imcBlockStop_zero_eq_imcKernel_zero Q R₀ (h := fun _ ↦ 1) measurable_one p₀
    have hind_eq : (fun ω : ℕ → X × ℕ ↦
        {ω | imcBlockStop 0 ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
        {ω | imcBlockStop 0 ω = ⊤}ᶜ.indicator 1 := by
      ext ω; by_cases hω : imcBlockStop 0 ω = ⊤ <;> simp [hω]
    rw [lintegral_congr (congrFun hind_eq), lintegral_indicator_one hmeas_top.compl,
      lintegral_const, one_mul, measure_univ] at h1
    exact (prob_compl_eq_one_iff hmeas_top).mp h1
  rw [ae_iff, show {a : ℕ → X × ℕ | ¬ imcBlockStop 0 a ≠ ⊤} = {ω | imcBlockStop 0 ω = ⊤} by
      ext ω; simp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hmeas_top (Kernel.aemeasurable _)]
  simp_rw [Kernel.markovChainKernel_apply, hdirac]; simp

private lemma map_imcReplicatePath_zero_dirac (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] [IsMarkovKernel (imcKernel Q R₀)] (p₀ : X × ℕ) :
    (markovChainLaw (Measure.dirac p₀) (imcInstAugKernel Q R₀)).map
      (fun ω ↦ imcReplicatePath ω 0) = imcKernel Q R₀ (p₀.1, 0) := by
  ext C hC
  have hm0 : Measurable fun ω : ℕ → X × ℕ ↦ imcReplicatePath ω 0 :=
    (measurable_pi_apply 0).comp measurable_imcReplicatePath
  rw [Measure.map_apply hm0 hC, ← lintegral_indicator_one (hm0 hC)]
  have hae : ((fun ω : ℕ → X × ℕ ↦ imcReplicatePath ω 0) ⁻¹' C).indicator
      (1 : (ℕ → X × ℕ) → ℝ≥0∞) =ᵐ[markovChainLaw (Measure.dirac p₀) (imcInstAugKernel Q R₀)]
      {ω | imcBlockStop 0 ω ≠ ⊤}.indicator (fun ω ↦ C.indicator 1 (imcReplicatePath ω 0)) := by
    filter_upwards [ae_imcBlockStop_zero_ne_top Q R₀ (Measure.dirac p₀)] with ω hω
    symm; rw [indicator_of_mem hω]; by_cases hc : imcReplicatePath ω 0 ∈ C <;> simp [hc]
  rw [lintegral_congr_ae hae,
    lintegral_imcBlockStop_zero_eq_imcKernel_zero Q R₀ (measurable_one.indicator hC) p₀,
    lintegral_indicator_one hC]

private lemma ae_imcBlockStop_ne_top (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] [IsMarkovKernel (imcKernel Q R₀)]
    (ν : Measure (X × ℕ)) [IsFiniteMeasure ν] (i : ℕ) :
    ∀ᵐ ω ∂markovChainLaw ν (imcInstAugKernel Q R₀), imcBlockStop i ω ≠ ⊤ := by
  induction i with
  | zero => exact ae_imcBlockStop_zero_ne_top Q R₀ ν
  | succ i ih =>
    let Law := markovChainLaw ν (imcInstAugKernel Q R₀)
    have hτi := isStoppingTime_imcBlockStop (X := X) i
    let H₀ : Set (ℕ → X × ℕ) := {ω | (imcReplicatePath ω i).2 = 0}
    have hH₀ : MeasurableSet[hτi.measurableSpace] H₀ := (measurableSet_singleton 0).preimage
      (measurable_snd.comp (measurable_imcReplicatePath_stopped (le_refl i)))
    let B₀ : Set (ℕ → X × ℕ) := {ω' | imcBlockStop 0 ω' = ⊤}
    have hB₀ : MeasurableSet B₀ := (isStoppingTime_imcBlockStop 0).measurableSet_eq_top
    let E : Set (ℕ → X × ℕ) := H₀ ∩ {ω | imcBlockStop i ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (X × ℕ))^[n]) (imcBlockStop i) ⁻¹' B₀
    have hzero : Law E = 0 := by
      dsimp only [Law, E]
      rw [Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate ν
        (imcInstAugKernel Q R₀) hτi hH₀ hB₀]
      have h0 (ω : ℕ → X × ℕ) : markovChainLaw (Measure.dirac
          (stoppedValue (fun n x ↦ x n) (imcBlockStop i) ω)) (imcInstAugKernel Q R₀) B₀ = 0 := by
        simpa [B₀] using ae_iff.mp (ae_imcBlockStop_zero_ne_top Q R₀ _)
      simp [h0]
    filter_upwards [ih, ae_iff.mpr (show Law {ω | ¬ ω ∉ E} = 0 by simpa using hzero)]
      with ω hfin hωE
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hθk : stoppedValue (fun n ↦ (shift (X × ℕ))^[n]) (imcBlockStop i) ω =
        (shift (X × ℕ))^[k] ω := stoppedValue_of_eq hk.symm
    by_cases hsnd : (imcReplicatePath ω i).2 = 0
    · refine (imcBlockStop_succ_of_snd_eq_zero hk.symm hsnd).2.1.mpr fun htop0 ↦
        hωE ⟨⟨hsnd, hfin⟩, ?_⟩
      change imcBlockStop 0 (stoppedValue (fun n ↦ (shift (X × ℕ))^[n]) (imcBlockStop i) ω) = ⊤
      rwa [hθk]
    · rw [(imcBlockStop_succ_of_snd_ne_zero hk.symm hsnd).1]; exact WithTop.coe_ne_top

/-- **Exact Path-Law Coupling**: pushing `markovChainLaw (ξ.prod μ) (imcInstAugKernel Q R₀)`
forward along `imcReplicatePath` yields `markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)`
for every initial probability measure `ξ` on `X` and `μ` on `ℕ`. -/
theorem map_imcReplicatePath_markovChainLaw {ξ : Measure X} [IsProbabilityMeasure ξ]
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] [IsMarkovKernel (imcKernel Q R₀)] :
    (markovChainLaw (ξ.prod μ) (imcInstAugKernel Q R₀)).map imcReplicatePath =
      markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀) := by
  let ν := ξ.prod μ
  let Qbar := imcInstAugKernel Q R₀
  let P := imcKernel Q R₀
  let Law := markovChainLaw ν Qbar
  let Y : ℕ → (ℕ → X × ℕ) → X × ℕ := fun i ω ↦ imcReplicatePath ω i
  have hYm (i : ℕ) : Measurable (Y i) := (measurable_pi_apply i).comp measurable_imcReplicatePath
  refine ((hasLaw_markovChainLaw_iff (imcCltInitMeasure ξ Q R₀) P
    (fun i ↦ (hYm i).aemeasurable)).mpr ⟨?_, fun i ↦ ?_⟩).map_eq
  · ext C hC; rw [Measure.map_apply (hYm 0) hC]
    change (markovChainLaw ν Qbar) (Y 0 ⁻¹' C) = (imcCltInitMeasure ξ Q R₀) C
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply ((hYm 0) hC) (Kernel.aemeasurable _),
      imcCltInitMeasure_def, Measure.bind_apply hC P.aemeasurable,
      MeasureTheory.lintegral_prod _ (Kernel.measurable_coe _ ((hYm 0) hC)).aemeasurable,
      MeasureTheory.lintegral_prod _ (P.measurable_coe hC).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hconst (n₀ : ℕ) : Qbar.markovChainKernel (x, n₀) (Y 0 ⁻¹' C) = P (x, 0) C := by
      rw [Kernel.markovChainKernel_apply, ← Measure.map_apply (hYm 0) hC,
        map_imcReplicatePath_zero_dirac Q R₀ (x, n₀)]
    simp_rw [hconst]
    have hm_y : Measurable fun y : ℕ ↦ P (x, y) C :=
      (P.measurable_coe hC).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const, measure_univ, mul_one, lintegral_dirac' 0 hm_y]
  · refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    have hpre : Measurable fun (ω : ℕ → X × ℕ) (j : Fin (i + 1)) ↦ Y j.1 ω :=
      measurable_pi_iff.mpr fun j ↦ hYm j.1
    rw [Measure.map_apply (hpre.prodMk (hYm (i + 1))) (hA.prod hC),
      prefixLaw_compProd_apply_prod P hYm i hA hC]
    let H : Set (ℕ → X × ℕ) := (fun ω (j : Fin (i + 1)) ↦ Y j.1 ω) ⁻¹' A
    change Law (H ∩ Y (i + 1) ⁻¹' C) = ∫⁻ ω in H, P (Y i ω) C ∂Law
    have hτi := isStoppingTime_imcBlockStop (X := X) i
    have hH_stop : MeasurableSet[hτi.measurableSpace] H :=
      hA.preimage (@measurable_pi_iff _ _ _ hτi.measurableSpace _ |>.mpr fun j ↦
        measurable_imcReplicatePath_stopped (Nat.lt_succ_iff.mp j.2))
    let H₁ : Set (ℕ → X × ℕ) := H ∩ {ω | (Y i ω).2 ≠ 0}
    let H₀ : Set (ℕ → X × ℕ) := H ∩ {ω | (Y i ω).2 = 0}
    have hH₁_m : MeasurableSet H₁ := hτi.measurableSpace_le _ (hH_stop.inter
      ((measurableSet_singleton 0).compl.preimage
        (measurable_snd.comp (measurable_imcReplicatePath_stopped (le_refl i)))))
    have hH₀_stop : MeasurableSet[hτi.measurableSpace] H₀ := hH_stop.inter
      ((measurableSet_singleton 0).preimage
        (measurable_snd.comp (measurable_imcReplicatePath_stopped (le_refl i))))
    have hH₀_m : MeasurableSet H₀ := hτi.measurableSpace_le _ hH₀_stop
    have hfin_ae : ∀ᵐ ω ∂Law, imcBlockStop i ω ≠ ⊤ := ae_imcBlockStop_ne_top Q R₀ ν i
    have hfin_m : MeasurableSet {ω | imcBlockStop i ω ≠ ⊤} := hτi.measurableSet_eq_top.compl
    have hrest_eq (S : Set (ℕ → X × ℕ)) :
        Law.restrict S = Law.restrict (S ∩ {ω | imcBlockStop i ω ≠ ⊤}) :=
      (Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr hfin_ae))).symm
    have hpart1 : Law (H₁ ∩ Y (i + 1) ⁻¹' C) = ∫⁻ ω in H₁, P (Y i ω) C ∂Law := by
      have hlhs_ae : ((H₁ ∩ Y (i + 1) ⁻¹' C) : Set (ℕ → X × ℕ)) =ᵐ[Law]
          ((H₁ ∩ {ω | imcBlockStop i ω ≠ ⊤}) ∩ Y (i + 1) ⁻¹' C) :=
        hfin_ae.mono fun _ hfi ↦
          ⟨fun ⟨hh1, hc⟩ ↦ ⟨⟨hh1, hfi⟩, hc⟩, fun ⟨⟨hh1, _⟩, hc⟩ ↦ ⟨hh1, hc⟩⟩
      have hcongr : ∀ ω ∈ H₁ ∩ {ω | imcBlockStop i ω ≠ ⊤},
          (Y (i + 1) ⁻¹' C).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = P (Y i ω) C := by
        rintro ω ⟨⟨_, hsnd⟩, hfin⟩
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hstep := (imcBlockStop_succ_of_snd_ne_zero hk.symm hsnd).2
        have hsnd_pos : (imcReplicatePath ω i).2 ≠ 0 := hsnd
        obtain ⟨r, hr⟩ : ∃ r, (imcReplicatePath ω i).2 = r + 1 :=
          ⟨(imcReplicatePath ω i).2 - 1, by omega⟩
        have hy_eq : imcReplicatePath ω i = ((imcReplicatePath ω i).1, r + 1) := Prod.ext rfl hr
        change ((fun ω' ↦ imcReplicatePath ω' (i + 1)) ⁻¹' C).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω = imcKernel Q R₀ (imcReplicatePath ω i) C
        rw [hy_eq, imcKernel_succ, Measure.dirac_apply' _ hC]
        by_cases hc : ((imcReplicatePath ω i).1, r) ∈ C <;> simp [hstep, hr, hc]
      rw [measure_congr hlhs_ae, hrest_eq H₁, ← setLIntegral_congr_fun (hH₁_m.inter hfin_m) hcongr,
        setLIntegral_indicator ((hYm (i + 1)) hC), setLIntegral_one, inter_comm (Y (i + 1) ⁻¹' C)]
    have hpart0 : Law (H₀ ∩ Y (i + 1) ⁻¹' C) = ∫⁻ ω in H₀, P (Y i ω) C ∂Law := by
      let θ := stoppedValue (fun n ↦ (shift (X × ℕ))^[n]) (imcBlockStop i)
      have hlhs_ae : ((H₀ ∩ Y (i + 1) ⁻¹' C) : Set (ℕ → X × ℕ)) =ᵐ[Law]
          (H₀ ∩ {ω | imcBlockStop i ω ≠ ⊤} ∩ θ ⁻¹' (Y 0 ⁻¹' C)) := by
        filter_upwards [hfin_ae, ae_imcBlockStop_ne_top Q R₀ ν (i + 1)] with ω hfi hfi1
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfi
        have hθk : θ ω = (shift (X × ℕ))^[k] ω := stoppedValue_of_eq hk.symm
        refine ⟨fun ⟨⟨hHω, hsnd⟩, hY1⟩ ↦ ?_, fun ⟨⟨⟨hHω, hsnd⟩, _⟩, hθC⟩ ↦ ?_⟩
        · obtain ⟨_, hiff, heq⟩ := imcBlockStop_succ_of_snd_eq_zero hk.symm hsnd
          exact ⟨⟨⟨hHω, hsnd⟩, hfi⟩, by
            change imcReplicatePath (θ ω) 0 ∈ C; rwa [hθk, ← heq (hiff.mp hfi1)]⟩
        · obtain ⟨_, hiff, heq⟩ := imcBlockStop_succ_of_snd_eq_zero hk.symm hsnd
          exact ⟨⟨hHω, hsnd⟩, by
            change imcReplicatePath ω (i + 1) ∈ C; rwa [heq (hiff.mp hfi1), ← hθk]⟩
      rw [measure_congr hlhs_ae, Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
        ν Qbar hτi hH₀_stop ((hYm 0) hC), hrest_eq H₀]
      refine setLIntegral_congr_fun (hH₀_m.inter hfin_m) fun ω ⟨⟨_, hsnd⟩, hfi⟩ ↦ ?_
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfi
      obtain ⟨hYi, _, _⟩ := imcBlockStop_succ_of_snd_eq_zero hk.symm hsnd
      rw [stoppedValue_of_eq hk.symm, ← Measure.map_apply (hYm 0) hC,
        map_imcReplicatePath_zero_dirac Q R₀ (ω k)]
      dsimp only [Y, P]; rw [hYi]
    have hdisj : Disjoint H₁ H₀ := disjoint_left.mpr fun _ h1 h0 ↦ h1.2 h0.2
    have hunion : H = H₁ ∪ H₀ := by
      ext ω; simp only [H₁, H₀, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto
    have hdisj_C : Disjoint (H₁ ∩ Y (i + 1) ⁻¹' C) (H₀ ∩ Y (i + 1) ⁻¹' C) :=
      disjoint_left.mpr fun _ h1 h0 ↦ h1.1.2 h0.1.2
    rw [show H ∩ Y (i + 1) ⁻¹' C = (H₁ ∩ Y (i + 1) ⁻¹' C) ∪ (H₀ ∩ Y (i + 1) ⁻¹' C) by
        rw [hunion, union_inter_distrib_right],
      measure_union hdisj_C (hH₀_m.inter ((hYm (i + 1)) hC)), hpart1, hpart0,
      hunion, lintegral_union hH₀_m hdisj]

end PathLawCoupling

end Papers.arxiv_2207_08271

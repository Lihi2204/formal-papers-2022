module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, "A note on the
   probabilistic stability of randomized Taylor schemes", arXiv:2205.10908,
   https://arxiv.org/abs/2205.10908, DOI: https://doi.org/10.1553/etna_vol58s101. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10908.LogIntegrability

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Stability Regions for Randomized Taylor Schemes

Formalizes Section 3 (`\label{sec:main}`) of Tomasz Bochacik, *A note on the probabilistic
stability of randomized Taylor schemes* (`arXiv:2205.10908`): the characterizations
`\eqref{eq:MS}`, `\eqref{eq:RAS-SP}`, `\eqref{eq:ref}` of the stability regions
$\mathcal{R}^r_{MS}$, $\mathcal{R}^r_{AS}$, $\mathcal{R}^r_{SP}$, $\mathcal{R}^r_{ref}$, together
with Theorems `\label{theorem_MS_1}` and `\label{theorem_MS_2}`.

## Main declarations

- `mem_msRegion_iff`, `tendsto_L2_randTaylorTestIterate_iff`, `memLp_two_randTaylorTestIterate`,
  `tendsto_eLpNorm_randTaylorTestIterate_iff`, `mem_msRegion_iff_tendsto_eLpNorm`,
  `mem_msRegion_prob_ge_lt`: $\mathcal{R}^r_{MS} = \{z \mid F_r(z) < 1\}$ (`\eqref{eq:regMS}`,
  `\eqref{eq:MS}`), together with the general i.i.d. $U([0, 1])$ / $\eta \neq 0$ $L^2(\Omega)$
  `eLpNorm` bridge and Remark 1 probability threshold bound.
- `mem_asRegion_iff`, `mem_spRegion_iff`, `asRegion_eq_spRegion`,
  `tendsto_ae_randTaylorTestIterate_iff`, `tendstoInMeasure_randTaylorTestIterate_iff`:
  $\mathcal{R}^r_{AS} = \mathcal{R}^r_{SP} = \{z \mid G_r(z) < 0\}$ (`\eqref{eq:RAS-SP}`).
- `mem_refRegion_iff`, `tendsto_exp_randTaylorTestIterate_iff`: $\mathcal{R}^r_{ref} = \{z \mid
  \hat F_r(z) < 1\}$ (`\eqref{eq:ref}`).
- `isOpen_msRegion`, `isOpen_asRegion`, `isOpen_spRegion`, `isOpen_refRegion`,
  `star_mem_msRegion_iff`, `star_mem_asRegion_iff`, `star_mem_spRegion_iff`,
  `star_mem_refRegion_iff`: openness and conjugation symmetry of all stability regions (Theorem 1).
- `msRegion_subset_refRegion_inter_asRegion`, `exists_bound_stabilityRegions`,
  `not_aStable_msRegion`, `not_aStable_asRegion`, `not_aStable_spRegion`,
  `not_aStable_refRegion`, `leftHalfPlane_subset_iUnion_msRegion`,
  `leftHalfPlane_subset_iUnion_asRegion`, `leftHalfPlane_subset_iUnion_spRegion`: inclusions,
  boundedness, non-$A$-stability, and left-half-plane covering (Theorem 2).

## Source correspondence

- `AAM.tex` (`\label{sec:main}`):
  - `\eqref{eq:regMS}`, `\eqref{eq:MS}`: `mem_msRegion_iff`,
    `tendsto_L2_randTaylorTestIterate_iff`, `memLp_two_randTaylorTestIterate`,
    `tendsto_eLpNorm_randTaylorTestIterate_iff`, `mem_msRegion_iff_tendsto_eLpNorm`.
  - Remark 1: `mem_msRegion_prob_ge_lt`.
  - `\eqref{eq:RAS-SP}`: `mem_asRegion_iff`, `mem_spRegion_iff`, `asRegion_eq_spRegion`,
    `tendsto_ae_randTaylorTestIterate_iff`, `tendstoInMeasure_randTaylorTestIterate_iff`.
  - `\eqref{eq:ref}`: `mem_refRegion_iff`, `tendsto_exp_randTaylorTestIterate_iff`.
  - `\label{theorem_MS_1}`: `isOpen_*Region`, `star_mem_*Region_iff`.
  - `\label{theorem_MS_2}`, `\eqref{eq:MSbound}`, `\eqref{eq:C-}`:
    `msRegion_subset_refRegion_inter_asRegion`, `exists_bound_stabilityRegions`,
    `not_aStable_*Region`, `leftHalfPlane_subset_iUnion_*Region`.

## Formalization notes

None in the statements of Theorems 1 and 2 (formal witnesses for the missing-square typographical
slip in `\eqref{eq:F}` and `\eqref{eq:MS}` are in `Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10908

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology ENNReal NNReal Function

/-! ### 1. Mean-Square and Reference Stability Region Characterizations -/

section MeanSquareAndRef

/-- Under i.i.d. `U([0, 1])` steps `(τ l)` and initial value `η`, the expected squared modulus
`∫ ω, ‖v^r_k(ω)‖^2 ∂P` equals `‖η‖^2 * (F r z)^k`. -/
theorem integral_norm_sq_randTaylorTestIterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z η : ℂ) (k : ℕ) :
    ∫ ω, ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 ∂P = ‖η‖ ^ 2 * F r z ^ k := by
  have hrew (ω : Ω) : ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 =
      ‖η‖ ^ 2 * ∏ l ∈ Finset.range k, ‖ampFactor r z (τ l ω)‖ ^ 2 := by
    rw [randTaylorTestIterate_def, norm_mul, mul_pow, norm_prod, Finset.prod_pow]
  simp_rw [hrew, integral_const_mul]
  congr 1
  have hind_fin : iIndepFun (fun l : Fin k ↦ τ l.1) P :=
    hind.precomp Fin.val_injective
  have hident_prod :
      (∏ l : Fin k, ∫ ω, ‖ampFactor r z (τ l.1 ω)‖ ^ 2 ∂P) =
        ∫ ω, ∏ l : Fin k, ‖ampFactor r z (τ l.1 ω)‖ ^ 2 ∂P := by
    refine (iIndepFun.integral_fun_prod_comp hind_fin (f := fun _ t ↦ ‖ampFactor r z t‖ ^ 2)
      (fun l ↦ (hτ l.1).aemeasurable) (fun l ↦ ?_)).symm
    rw [(hτ l.1).map_eq]
    exact ((continuous_ampFactor r z).norm.pow 2).aestronglyMeasurable
  have hprod_eq :
      (fun ω : Ω ↦ ∏ l ∈ Finset.range k, ‖ampFactor r z (τ l ω)‖ ^ 2) =
        fun ω : Ω ↦ ∏ l : Fin k, ‖ampFactor r z (τ l.1 ω)‖ ^ 2 := by
    ext ω
    exact Finset.prod_range (n := k) (fun l ↦ ‖ampFactor r z (τ l ω)‖ ^ 2)
  rw [hprod_eq, ← hident_prod]
  simp_rw [integral_norm_sq_ampFactor_eq_F (hτ _)]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- General mean-square stability equivalence for i.i.d. `U([0, 1])` steps and `η ≠ 0`:
`E[|v^r_k|^2] → 0` iff `F r z < 1` (`\eqref{eq:MS}`). -/
theorem tendsto_L2_randTaylorTestIterate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ)
    {η : ℂ} (hη : η ≠ 0) :
    Tendsto (fun k ↦ ∫ ω, ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 ∂P) atTop (𝓝 0) ↔
      F r z < 1 := by
  simp_rw [integral_norm_sq_randTaylorTestIterate hind hτ r z η]
  have hη_pos : 0 < ‖η‖ ^ 2 := pow_pos (norm_pos_iff.mpr hη) 2
  constructor
  · intro ht
    have hpow : Tendsto (fun k : ℕ ↦ F r z ^ k) atTop (𝓝 0) := by
      have hm := ht.const_mul (‖η‖ ^ 2)⁻¹
      simpa [hη_pos.ne'] using hm
    by_contra hge
    push Not at hge
    have h1 : ∀ k : ℕ, 1 ≤ F r z ^ k := fun k ↦ one_le_pow₀ hge
    have hlim : 1 ≤ (0 : ℝ) := ge_of_tendsto hpow (eventually_atTop.mpr ⟨0, fun k _ ↦ h1 k⟩)
    linarith
  · intro hlt
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (F_nonneg r z) hlt).const_mul (‖η‖ ^ 2)

/-- Characterization `\eqref{eq:MS}`: `z ∈ \mathcal{R}^r_{MS}` iff `F_r(z) < 1`. -/
theorem mem_msRegion_iff (r : ℕ) (z : ℂ) : z ∈ msRegion r ↔ F r z < 1 := by
  rw [mem_msRegion_def]
  exact tendsto_L2_randTaylorTestIterate_iff iIndepFun_canonicalTau isUniform_canonicalTau r z
    one_ne_zero

/-- For any sequence of `U([0, 1])` random variables `τ`, `randTaylorTestIterate r z η τ k`
belongs to `L^2(P)`. -/
lemma memLp_two_randTaylorTestIterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P)
    (r : ℕ) (z η : ℂ) (k : ℕ) :
    MemLp (randTaylorTestIterate r z η τ k) 2 P := by
  have haesm : AEStronglyMeasurable (randTaylorTestIterate r z η τ k) P := by
    have hprod : AEMeasurable
        (fun ω ↦ η * ∏ l ∈ Finset.range k, ampFactor r z (τ l ω)) P :=
      (Finset.aemeasurable_fun_prod _ fun l _ ↦
        (measurable_ampFactor r z).comp_aemeasurable (hτ l).aemeasurable).const_mul η
    exact hprod.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  have hP_univ : P Set.univ = 1 := by
    have h1 : (P.map (τ 0)) Set.univ = P Set.univ := by
      rw [Measure.map_apply_of_aemeasurable (hτ 0).aemeasurable MeasurableSet.univ,
        Set.preimage_univ]
    have hmap0 : P.map (τ 0) = unitUniformMeasure :=
      (hτ 0).map_eq.trans unitUniformMeasure_def.symm
    rw [← h1, hmap0, measure_univ]
  have hfin : IsFiniteMeasure P := ⟨by rw [hP_univ]; exact ENNReal.one_lt_top⟩
  let B : ℝ := (∑ j ∈ Finset.range (r + 2), ‖z‖ ^ j / (j.factorial : ℝ)) +
    ‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ)
  have hae_tau (l : ℕ) : ∀ᵐ ω ∂P, τ l ω ∈ Set.Icc (0 : ℝ) 1 := by
    have hunit : ∀ᵐ t : ℝ ∂unitUniformMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [unitUniformMeasure_eq_restrict]
      exact ae_restrict_mem measurableSet_Icc
    have hmapl : P.map (τ l) = unitUniformMeasure :=
      (hτ l).map_eq.trans unitUniformMeasure_def.symm
    rw [← hmapl] at hunit
    exact ae_of_ae_map (hτ l).aemeasurable hunit
  have hae_all : ∀ᵐ ω ∂P, ∀ l : ℕ, τ l ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr hae_tau
  refine Integrable.of_bound
    (haesm.aemeasurable.norm.pow_const 2).aestronglyMeasurable
    (‖η‖ ^ 2 * B ^ (2 * k)) ?_
  filter_upwards [hae_all] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), randTaylorTestIterate_def, norm_mul, mul_pow,
    norm_prod, ← Finset.prod_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc ∏ l ∈ Finset.range k, ‖ampFactor r z (τ l ω)‖ ^ 2
      ≤ ∏ _ ∈ Finset.range k, B ^ 2 := by
        gcongr with l _
        exact norm_ampFactor_le r z (hω l).1 (hω l).2
    _ = B ^ (2 * k) := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℂ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P)) := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [htoReal]
  have hint_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ‖‖f ω‖ ^ 2‖ₑ := by
      ext ω
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, ENNReal.rpow_natCast, eNorm_eq_nnNorm, ← ENNReal.coe_pow,
        Real.eNorm_eq_ofReal (sq_nonneg _), ← coe_nnNorm, ← NNReal.coe_pow,
        ENNReal.ofReal_coe_nnreal]
    rw [heq, ← ofReal_integral_norm_eq_lintegral_eNorm hint_sq]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [hlint,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- General $L^2(\Omega)$ mean-square stability equivalence (`\eqref{eq:regMS}`) for i.i.d.
`U([0, 1])` steps and `η ≠ 0`: `‖v^r_k‖_{L^2(P)} → 0` iff `F r z < 1`. -/
theorem tendsto_eLpNorm_randTaylorTestIterate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ)
    {η : ℂ} (hη : η ≠ 0) :
    Tendsto (fun k ↦ eLpNorm (randTaylorTestIterate r z η τ k) 2 P) atTop (𝓝 0) ↔ F r z < 1 := by
  have heq (k : ℕ) :
      eLpNorm (randTaylorTestIterate r z η τ k) 2 P =
        ENNReal.ofReal (Real.sqrt (∫ ω, ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 ∂P)) :=
    eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_two_randTaylorTestIterate hτ r z η k)
  simp_rw [heq]
  rw [← tendsto_L2_randTaylorTestIterate_iff hind hτ r z hη]
  constructor
  · intro ht
    have hsqrt :
        Tendsto (fun k ↦ Real.sqrt (∫ ω, ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 ∂P))
          atTop (𝓝 0) := by
      have ht_real := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
      simpa [Function.comp_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using ht_real
    have hsq :
        Tendsto (fun k ↦ (Real.sqrt (∫ ω, ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 ∂P)) ^ 2)
          atTop (𝓝 0) := by
      simpa using hsqrt.pow 2
    refine hsq.congr fun k ↦ ?_
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  · intro ht
    have hsqrt :
        Tendsto (fun k ↦ Real.sqrt (∫ ω, ‖randTaylorTestIterate r z η τ k ω‖ ^ 2 ∂P))
          atTop (𝓝 0) := by
      simpa using ht.sqrt
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt

/-- Direct `eLpNorm` characterization of `\eqref{eq:regMS}`: `z ∈ \mathcal{R}^r_{MS}` iff
`‖v^r_k‖_{L^2(\Omega)} → 0` as `k → ∞`. -/
theorem mem_msRegion_iff_tendsto_eLpNorm (r : ℕ) (z : ℂ) :
    z ∈ msRegion r ↔
      Tendsto (fun k ↦ eLpNorm (randTaylorTestIterate r z 1 canonicalTau k) 2 canonicalMeasure)
        atTop (𝓝 0) := by
  rw [mem_msRegion_iff]
  exact (tendsto_eLpNorm_randTaylorTestIterate_iff iIndepFun_canonicalTau
    isUniform_canonicalTau r z one_ne_zero).symm

/-- Remark 1 (`AAM.tex` lines 271–272): for `z ∈ \mathcal{R}^r_{MS}` and any threshold `ε > 0`
and probability level `δ > 0`, eventually `‖v^r_k‖_{L^2(\Omega)} < √δ * ε` and
`P(|v^r_k| ≥ ε) < δ`. -/
theorem mem_msRegion_prob_ge_lt {r : ℕ} {z : ℂ} (hz : z ∈ msRegion r)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Real.sqrt (∫ ω, ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2 ∂canonicalMeasure) <
        Real.sqrt δ * ε ∧
      canonicalMeasure.real {ω | ε ≤ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖} < δ := by
  rw [mem_msRegion_def] at hz
  have hde_pos : 0 < δ * ε ^ 2 := mul_pos hδ (sq_pos_of_pos hε)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp hz).2 (δ * ε ^ 2) hde_pos)
  refine ⟨k₀, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have hlt : ∫ ω, ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2 ∂canonicalMeasure <
        δ * ε ^ 2 := hk₀ k hk
    have hsqrt_lt :
        Real.sqrt (∫ ω, ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2 ∂canonicalMeasure) <
          Real.sqrt (δ * ε ^ 2) :=
      Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hlt
    rwa [Real.sqrt_mul hδ.le, Real.sqrt_sq hε.le] at hsqrt_lt
  · have hmemLp := memLp_two_randTaylorTestIterate isUniform_canonicalTau r z 1 k
    have hv_int :
        Integrable (fun ω ↦ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2)
          canonicalMeasure :=
      (memLp_two_iff_integrable_sq_norm hmemLp.aestronglyMeasurable).mp hmemLp
    have hmarkov :
        ε ^ 2 * canonicalMeasure.real
            {ω | ε ^ 2 ≤ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2} ≤
          ∫ ω, ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2 ∂canonicalMeasure :=
      mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hv_int (ε ^ 2)
    have hset :
        {ω | ε ≤ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖} =
          {ω | ε ^ 2 ≤ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
        fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h⟩
    rw [hset]
    have hmul_lt :
        ε ^ 2 * canonicalMeasure.real
            {ω | ε ^ 2 ≤ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2} <
          ε ^ 2 * δ := by
      linarith [hk₀ k hk]
    exact lt_of_mul_lt_mul_left hmul_lt (sq_nonneg ε)

/-- General reference stability equivalence for i.i.d. `U([0, 1])` steps and `η ≠ 0`:
`η ∏_{l < k} E[f_{r,z}(τ_l)] → 0` iff `hatF r z < 1` (`\eqref{eq:ref}`). -/
theorem tendsto_exp_randTaylorTestIterate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P)
    (r : ℕ) (z : ℂ) {η : ℂ} (hη : η ≠ 0) :
    Tendsto (fun k ↦ η * ∏ l ∈ Finset.range k, ∫ ω, ampFactor r z (τ l ω) ∂P) atTop (𝓝 0) ↔
      hatF r z < 1 := by
  have hprod (k : ℕ) :
      η * ∏ l ∈ Finset.range k, ∫ ω, ampFactor r z (τ l ω) ∂P =
        η * (Dahlquist.expTaylorPoly (r + 2) z) ^ k := by
    simp_rw [integral_ampFactor_eq_expTaylorPoly (hτ _), Finset.prod_const, Finset.card_range]
  simp_rw [hprod]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_mul, norm_pow, ← hatF_def]
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  constructor
  · intro ht
    have hpow : Tendsto (fun k : ℕ ↦ hatF r z ^ k) atTop (𝓝 0) := by
      have hm := ht.const_mul ‖η‖⁻¹
      simpa [hη_pos.ne'] using hm
    by_contra hge
    push Not at hge
    have h1 : ∀ k : ℕ, 1 ≤ hatF r z ^ k := fun k ↦ one_le_pow₀ hge
    have hlim : 1 ≤ (0 : ℝ) := ge_of_tendsto hpow (eventually_atTop.mpr ⟨0, fun k _ ↦ h1 k⟩)
    linarith
  · intro hlt
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hatF_nonneg r z) hlt).const_mul ‖η‖

/-- Characterization `\eqref{eq:ref}`: `z ∈ \mathcal{R}^r_{ref}` iff `hatF r z < 1`. -/
theorem mem_refRegion_iff (r : ℕ) (z : ℂ) : z ∈ refRegion r ↔ hatF r z < 1 := by
  rw [mem_refRegion_def]
  simpa using tendsto_exp_randTaylorTestIterate_iff isUniform_canonicalTau r z one_ne_zero

end MeanSquareAndRef

/-! ### 2. Asymptotic Stability and Stability in Probability (`\eqref{eq:RAS-SP}`) -/

section AsymptoticAndInProb

private lemma ampFactor_ae_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) :
    ∀ᵐ ω ∂P, ampFactor r z (τ ω) ≠ 0 := by
  by_cases hz : z = 0
  · subst hz
    exact Eventually.of_forall fun ω ↦ by simp [ampFactor_zero]
  · let q : ℂ := -(Dahlquist.expTaylorPoly (r + 1) z / (z ^ (r + 2) / ((r + 1).factorial : ℂ)))
    let α : ℝ := ‖q‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hsub : {t : ℝ | ampFactor r z t = 0} ⊆ {α, -α} := by
      intro t ht
      rw [Set.mem_ofPred_eq, ampFactor_def] at ht
      have hc₁ : z ^ (r + 2) / ((r + 1).factorial : ℂ) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hz) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have h1 : (t : ℂ) ^ (r + 1) * (z ^ (r + 2) / ((r + 1).factorial : ℂ)) =
          -Dahlquist.expTaylorPoly (r + 1) z := by
        linear_combination ht
      have hqt : (t : ℂ) ^ (r + 1) = q := by
        dsimp [q]
        rw [← neg_div]
        exact (eq_div_iff hc₁).mpr h1
      have hnorm : |t| ^ (r + 1) = ‖q‖ := by
        have := congrArg norm hqt
        simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs] using this
      have habs : |t| = α := by
        dsimp [α]
        calc |t| = (|t| ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t),
                mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
          _ = ‖q‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by rw [hnorm]
      exact (abs_eq (abs_nonneg t |>.trans_eq habs)).mp habs
    have hnull_vol : volume {t : ℝ | ampFactor r z t = 0} = 0 :=
      measure_mono_null hsub ((Set.toFinite ({α, -α} : Set ℝ)).measure_zero volume)
    have hnull_u : unitUniformMeasure {t : ℝ | ampFactor r z t = 0} = 0 := by
      rw [unitUniformMeasure_eq_restrict, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null Set.inter_subset_left hnull_vol
    have hmap : P.map τ = unitUniformMeasure := hτ.map_eq
    have hmeas_set : MeasurableSet {t : ℝ | ampFactor r z t = 0} :=
      measurableSet_eq_fun (measurable_ampFactor r z) measurable_const
    have hmeas_null : P {ω | ampFactor r z (τ ω) = 0} = 0 := by
      have hp : P (τ ⁻¹' {t : ℝ | ampFactor r z t = 0}) =
          (P.map τ) {t : ℝ | ampFactor r z t = 0} :=
        (Measure.map_apply_of_aemeasurable hτ.aemeasurable hmeas_set).symm
      simpa [hmap, hnull_u] using hp
    exact ae_iff.mpr (by simpa using hmeas_null)

private lemma log_norm_prod_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P)
    (r : ℕ) (z : ℂ) {η : ℂ} (hη : η ≠ 0) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      Real.log ‖randTaylorTestIterate r z η τ k ω‖ =
        Real.log ‖η‖ + ∑ l ∈ Finset.range k, Real.log ‖ampFactor r z (τ l ω)‖ := by
  have hall : ∀ᵐ ω ∂P, ∀ l : ℕ, ampFactor r z (τ l ω) ≠ 0 :=
    ae_all_iff.mpr fun l ↦ ampFactor_ae_ne_zero (hτ l) r z
  filter_upwards [hall] with ω hω k
  rw [randTaylorTestIterate_def, norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr hη)]
  · congr 1
    exact Real.log_prod fun l _ ↦ norm_ne_zero_iff.mpr (hω l)
  · exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ norm_ne_zero_iff.mpr (hω l)

private lemma tendsto_sum_atBot_of_div {S : ℕ → ℝ} {c : ℝ} (hc : c < 0)
    (hlim : Tendsto (fun k : ℕ ↦ S k / (k : ℝ)) atTop (𝓝 c)) :
    Tendsto S atTop atBot := by
  have hev : ∀ᶠ k : ℕ in atTop, S k ≤ c / 2 * (k : ℝ) := by
    have hk_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (k : ℝ) :=
      eventually_atTop.mpr ⟨1, fun k hk ↦ by exact_mod_cast hk⟩
    have hlt : ∀ᶠ k : ℕ in atTop, S k / (k : ℝ) < c / 2 :=
      (tendsto_order.mp hlim).2 (c / 2) (by linarith)
    filter_upwards [hk_pos, hlt] with k hk hSk
    exact (div_lt_iff₀ hk).mp hSk |>.le
  refine tendsto_atBot_mono' atTop hev ?_
  exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop

private lemma tendsto_sum_atTop_of_div {S : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun k : ℕ ↦ S k / (k : ℝ)) atTop (𝓝 c)) :
    Tendsto S atTop atTop := by
  have hev : ∀ᶠ k : ℕ in atTop, c / 2 * (k : ℝ) ≤ S k := by
    have hk_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (k : ℝ) :=
      eventually_atTop.mpr ⟨1, fun k hk ↦ by exact_mod_cast hk⟩
    have hgt : ∀ᶠ k : ℕ in atTop, c / 2 < S k / (k : ℝ) :=
      (tendsto_order.mp hlim).1 (c / 2) (half_lt_self hc)
    filter_upwards [hk_pos, hgt] with k hk hSk
    exact (lt_div_iff₀ hk).mp hSk |>.le
  refine tendsto_atTop_mono' atTop hev ?_
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)

private lemma strong_law_log_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ (∑ l ∈ Finset.range k, Real.log ‖ampFactor r z (τ l ω)‖) / k)
        atTop (𝓝 (G r z)) := by
  have hlog_meas : Measurable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) :=
    (continuous_ampFactor r z).norm.measurable.log
  let X : ℕ → Ω → ℝ := fun l ω ↦ Real.log ‖ampFactor r z (τ l ω)‖
  have hint : Integrable (X 0) P := integrable_log_norm_ampFactor (hτ 0) r z
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun _ _ hij ↦
    (hind.comp (fun _ t ↦ Real.log ‖ampFactor r z t‖) (fun _ ↦ hlog_meas)).indepFun hij
  have hident (l : ℕ) : IdentDistrib (X l) (X 0) P P :=
    (⟨(hτ l).aemeasurable, (hτ 0).aemeasurable, (hτ l).map_eq.trans (hτ 0).map_eq.symm⟩ :
      IdentDistrib (τ l) (τ 0) P P).comp hlog_meas
  have hsl := strong_law_ae_real X hint hpair hident
  have hexp : P[X 0] = G r z := integral_log_norm_ampFactor_eq_G (hτ 0) r z
  simpa [X, hexp] using hsl

private lemma tendsto_ae_zero_of_G_lt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) (η : ℂ)
    (hG : G r z < 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ randTaylorTestIterate r z η τ k ω) atTop (𝓝 0) := by
  by_cases hη : η = 0
  · subst hη
    exact Eventually.of_forall fun ω ↦ by simp [randTaylorTestIterate_def]
  · have hall : ∀ᵐ ω ∂P, ∀ l : ℕ, ampFactor r z (τ l ω) ≠ 0 :=
      ae_all_iff.mpr fun l ↦ ampFactor_ae_ne_zero (hτ l) r z
    filter_upwards [log_norm_prod_eq_sum hτ r z hη, strong_law_log_norm hind hτ r z, hall] with
      ω hlog hsl hne
    have hS_bot :
        Tendsto (fun k : ℕ ↦ ∑ l ∈ Finset.range k, Real.log ‖ampFactor r z (τ l ω)‖)
          atTop atBot :=
      tendsto_sum_atBot_of_div hG hsl
    have hexp_bot :
        Tendsto (fun k : ℕ ↦
            Real.log ‖η‖ + ∑ l ∈ Finset.range k, Real.log ‖ampFactor r z (τ l ω)‖)
          atTop atBot :=
      tendsto_const_nhds.add_atBot hS_bot
    have hnorm_zero : Tendsto (fun k ↦ ‖randTaylorTestIterate r z η τ k ω‖) atTop (𝓝 0) := by
      have h_eq (k : ℕ) :
          ‖randTaylorTestIterate r z η τ k ω‖ =
            Real.exp (Real.log ‖η‖ + ∑ l ∈ Finset.range k, Real.log ‖ampFactor r z (τ l ω)‖) := by
        have hpos : 0 < ‖randTaylorTestIterate r z η τ k ω‖ := by
          rw [randTaylorTestIterate_def, norm_mul, norm_prod]
          exact mul_pos (norm_pos_iff.mpr hη)
            (Finset.prod_pos fun l _ ↦ norm_pos_iff.mpr (hne l))
        rw [← hlog k, Real.exp_log hpos]
      simp_rw [h_eq]
      exact Real.tendsto_exp_atBot.comp hexp_bot
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

private lemma aemeasurable_randTaylorTestIterate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P)
    (r : ℕ) (z η : ℂ) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ randTaylorTestIterate r z η τ k ω) P := by
  have hprod : AEMeasurable
      (fun ω ↦ η * ∏ l ∈ Finset.range k, ampFactor r z (τ l ω)) P :=
    (Finset.aemeasurable_fun_prod _ fun l _ ↦
      (measurable_ampFactor r z).comp_aemeasurable (hτ l).aemeasurable).const_mul η
  exact hprod.aestronglyMeasurable

private lemma not_tendstoInMeasure_of_G_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ) {η : ℂ} (hη : η ≠ 0)
    (hG : 0 < G r z) :
    ¬ TendstoInMeasure P (fun k ↦ randTaylorTestIterate r z η τ k) atTop 0 := by
  intro ht
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hae_norm : ∀ᵐ ω ∂P, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ‖η‖ ≤ ‖randTaylorTestIterate r z η τ k ω‖ := by
    have hall : ∀ᵐ ω ∂P, ∀ l : ℕ, ampFactor r z (τ l ω) ≠ 0 :=
      ae_all_iff.mpr fun l ↦ ampFactor_ae_ne_zero (hτ l) r z
    filter_upwards [log_norm_prod_eq_sum hτ r z hη, strong_law_log_norm hind hτ r z, hall] with
      ω hlog hsl hne
    have hS_top := tendsto_sum_atTop_of_div hG hsl
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hS_top (Ici_mem_atTop (0 : ℝ)))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hpos : 0 < ‖randTaylorTestIterate r z η τ k ω‖ := by
      rw [randTaylorTestIterate_def, norm_mul, norm_prod]
      exact mul_pos (norm_pos_iff.mpr hη) (Finset.prod_pos fun l _ ↦ norm_pos_iff.mpr (hne l))
    rw [← Real.log_le_log_iff (norm_pos_iff.mpr hη) hpos, hlog k]
    linarith [Set.mem_Ici.mp (hk₀ k hk)]
  obtain ⟨ns, hns_mono, hns_lim⟩ := ht.exists_seq_tendsto_ae
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hae_norm, hns_lim] with ω ⟨k₀, hk₀⟩ hlim
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
      ((tendsto_zero_iff_norm_tendsto_zero.mp hlim) (Iio_mem_nhds (norm_pos_iff.mpr hη)))
    let m : ℕ := max k₀ m₀
    have hm_ge : k₀ ≤ ns m := (le_max_left k₀ m₀).trans (hns_mono.id_le m)
    have h1 := hk₀ (ns m) hm_ge
    have h2 := hm₀ m (le_max_right k₀ m₀)
    simp only [Set.mem_Iio] at h2
    linarith
  exact absurd (ae_iff.mp hfalse) (by simp)

private lemma measureReal_gaussianReal_Ici_zero (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal (0 : ℝ) v).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
  have hsym : (gaussianReal (0 : ℝ) v).map (fun x : ℝ ↦ -x) = gaussianReal (0 : ℝ) v := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  have hmeas_ici : MeasurableSet (Set.Ici (0 : ℝ)) := measurableSet_Ici
  have hneg_pre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
    ext x; simp
  have heq_neg :
      (gaussianReal (0 : ℝ) v) (Set.Ici (0 : ℝ)) =
        (gaussianReal (0 : ℝ) v) (Set.Iic (0 : ℝ)) := by
    conv_lhs => rw [← hsym, Measure.map_apply measurable_neg hmeas_ici, hneg_pre]
  have hnull0 : (gaussianReal (0 : ℝ) v) {0} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
    exact measure_singleton (0 : ℝ)
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Set.Iic_union_Ici
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici (0 : ℝ) = {0} :=
    Set.Iic_inter_Ici.trans (Set.Icc_self 0)
  have hadd := measure_union_add_inter (μ := gaussianReal (0 : ℝ) v) (Set.Iic (0 : ℝ)) hmeas_ici
  rw [hunion, hinter, hnull0, add_zero, measure_univ, ← heq_neg] at hadd
  have hreal : (gaussianReal (0 : ℝ) v).real (Set.Ici (0 : ℝ)) +
      (gaussianReal (0 : ℝ) v).real (Set.Ici (0 : ℝ)) = 1 := by
    have hfin : (gaussianReal (0 : ℝ) v) (Set.Ici (0 : ℝ)) ≠ ⊤ := measure_ne_top _ _
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at hto
    simpa [measureReal_def] using hto.symm
  linarith

private lemma not_tendstoInMeasure_of_G_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ)
    (hG0 : G r z = 0) {η : ℂ} (hη : η ≠ 0) :
    ¬ TendstoInMeasure P (fun k ↦ randTaylorTestIterate r z η τ k) atTop 0 := by
  intro ht
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun l ω ↦ Real.log ‖ampFactor r z (τ l ω)‖
  have hlog_meas : Measurable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) :=
    (continuous_ampFactor r z).norm.measurable.log
  have hX_memLp : MemLp (X 0) 2 P := memLp_two_log_norm_ampFactor (hτ 0) r z
  have hX_hind : iIndepFun X P :=
    hind.comp (fun _ t ↦ Real.log ‖ampFactor r z t‖) (fun _ ↦ hlog_meas)
  have hX_ident (l : ℕ) : IdentDistrib (X l) (X 0) P P :=
    (⟨(hτ l).aemeasurable, (hτ 0).aemeasurable, (hτ l).map_eq.trans (hτ 0).map_eq.symm⟩ :
      IdentDistrib (τ l) (τ 0) P P).comp hlog_meas
  have hmean : P[X 0] = 0 := by
    simpa [X, integral_log_norm_ampFactor_eq_G (hτ 0)] using hG0
  have hall : ∀ᵐ ω ∂P, ∀ l : ℕ, ampFactor r z (τ l ω) ≠ 0 :=
    ae_all_iff.mpr fun l ↦ ampFactor_ae_ne_zero (hτ l) r z
  have hae_eq := log_norm_prod_eq_sum hτ r z hη
  have hle_sum : ∀ k : ℕ, P {ω | ‖η‖ ≤ ‖randTaylorTestIterate r z η τ k ω‖} =
      P {ω | 0 ≤ ∑ l ∈ Finset.range k, X l ω} := by
    intro k
    refine measure_congr ?_
    filter_upwards [hae_eq, hall] with ω hlog hne
    have hpos_v : 0 < ‖randTaylorTestIterate r z η τ k ω‖ := by
      rw [randTaylorTestIterate_def, norm_mul, norm_prod]
      exact mul_pos (norm_pos_iff.mpr hη) (Finset.prod_pos fun l _ ↦ norm_pos_iff.mpr (hne l))
    have hlog_iff :
        ‖η‖ ≤ ‖randTaylorTestIterate r z η τ k ω‖ ↔
          Real.log ‖η‖ ≤ Real.log ‖randTaylorTestIterate r z η τ k ω‖ :=
      (Real.log_le_log_iff (norm_pos_iff.mpr hη) hpos_v).symm
    refine hlog_iff.trans ?_
    rw [hlog k]
    exact le_add_iff_nonneg_right _
  have ht_eta : Tendsto (fun k ↦ P {ω | ‖η‖ ≤ ‖randTaylorTestIterate r z η τ k ω‖})
      atTop (𝓝 0) := by
    have ht_norm := (tendstoInMeasure_iff_norm.mp ht) ‖η‖ (norm_pos_iff.mpr hη)
    simpa only [Pi.zero_apply, sub_zero] using ht_norm
  have ht_sum_zero : Tendsto (fun k ↦ P {ω | 0 ≤ ∑ l ∈ Finset.range k, X l ω}) atTop (𝓝 0) := by
    simpa only [hle_sum] using ht_eta
  by_cases hvar : Var[X 0; P] = 0
  · have hae_zero : ∀ᵐ ω ∂P, ∀ l : ℕ, X l ω = 0 := by
      rw [ae_all_iff]
      intro l
      have hident_l := hX_ident l
      have hl_memLp : MemLp (X l) 2 P := hident_l.memLp_iff.mpr hX_memLp
      have hvar_l : Var[X l; P] = 0 := by rwa [hident_l.variance_eq]
      have hmean_l : P[X l] = 0 := by rw [hident_l.integral_eq, hmean]
      simpa [hmean_l] using ae_eq_integral_of_variance_eq_zero hl_memLp hvar_l
    have hprob_one (k : ℕ) : P {ω | 0 ≤ ∑ l ∈ Finset.range k, X l ω} = 1 := by
      have hae_mem : ∀ᵐ ω ∂P, ω ∈ {ω | 0 ≤ ∑ l ∈ Finset.range k, X l ω} := by
        filter_upwards [hae_zero] with ω hz
        simp [Finset.sum_eq_zero fun l _ ↦ hz l]
      have h_ae : {ω | 0 ≤ ∑ l ∈ Finset.range k, X l ω} =ᵐ[P] Set.univ :=
        eventuallyEqSet_univ.mpr hae_mem
      rw [measure_congr h_ae, measure_univ]
    simp_rw [hprob_one] at ht_sum_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht_sum_zero)
  · let v : ℝ≥0 := ⟨Var[X 0; P], variance_nonneg _ _⟩
    have hv_ne : v ≠ 0 := fun hv0 ↦ hvar (congrArg Subtype.val hv0)
    have hv_eq : Var[X 0; P].toNNReal = v := Real.toNNReal_of_nonneg (variance_nonneg _ _)
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
      (P' := gaussianReal (0 : ℝ) Var[X 0; P].toNNReal) (Y := id)
      ⟨aemeasurable_id, Measure.map_id⟩ hX_memLp hX_hind hX_ident
    rw [hv_eq] at hclt
    have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto
      (E := Set.Ici (0 : ℝ)) (by
        rw [ProbabilityMeasure.coe_mk, Measure.map_id, frontier_Ici]
        have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv_ne
        exact measure_singleton 0)
    have hmap_eq (n : ℕ) (hn : 1 ≤ n) :
        ((⟨P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ l ∈ Finset.range n, X l ω - n * P[X 0])),
            inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ici (0 : ℝ)) =
          P {ω | 0 ≤ ∑ l ∈ Finset.range n, X l ω} := by
      change (P.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ l ∈ Finset.range n, X l ω - n * P[X 0])))
        (Set.Ici (0 : ℝ)) = P {ω | 0 ≤ ∑ l ∈ Finset.range n, X l ω}
      have hmeas_sum : AEMeasurable
          (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ l ∈ Finset.range n, X l ω - n * P[X 0])) P :=
        .const_mul ((Finset.aemeasurable_fun_sum _ fun l _ ↦ (hX_ident l).aemeasurable_fst).sub
          aemeasurable_const) _
      rw [Measure.map_apply_of_aemeasurable hmeas_sum measurableSet_Ici]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ici, hmean, mul_zero, sub_zero]
      have hsqrt_pos : 0 < (√(n : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
      exact mul_nonneg_iff_of_pos_left hsqrt_pos
    have hlim_zero : Tendsto (fun n : ℕ ↦ ((⟨P.map (fun ω ↦ (√(n : ℝ))⁻¹ *
          (∑ l ∈ Finset.range n, X l ω - n * P[X 0])), inferInstance⟩ : ProbabilityMeasure ℝ) :
        Measure ℝ) (Set.Ici (0 : ℝ))) atTop (𝓝 0) := by
      refine Filter.Tendsto.congr' ?_ ht_sum_zero
      exact (eventually_atTop.mpr ⟨1, fun n hn ↦ (hmap_eq n hn).symm⟩)
    have hlim_gauss : (gaussianReal (0 : ℝ) v) (Set.Ici (0 : ℝ)) = 0 :=
      tendsto_nhds_unique (by simpa [ProbabilityMeasure.coe_mk, Measure.map_id] using hport)
        hlim_zero
    have hhalf := measureReal_gaussianReal_Ici_zero v hv_ne
    rw [measureReal_def, hlim_gauss, ENNReal.toReal_zero] at hhalf
    linarith

/-- General asymptotic (almost sure) stability equivalence for i.i.d. `U([0, 1])` steps and
`η ≠ 0`: `v^r_k → 0` a.s. iff `G r z < 0` (`\eqref{eq:RAS-SP}`). -/
theorem tendsto_ae_randTaylorTestIterate_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ)
    {η : ℂ} (hη : η ≠ 0) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ randTaylorTestIterate r z η τ k ω) atTop (𝓝 0)) ↔
      G r z < 0 := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  constructor
  · intro hae
    have hmeas : TendstoInMeasure P (fun k ↦ randTaylorTestIterate r z η τ k) atTop 0 :=
      tendstoInMeasure_of_tendsto_ae (fun k ↦ aemeasurable_randTaylorTestIterate hτ r z η k) hae
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hgt
    · exact not_tendstoInMeasure_of_G_eq_zero hind hτ r z h0.symm hη hmeas
    · exact not_tendstoInMeasure_of_G_gt_zero hind hτ r z hη hgt hmeas
  · exact fun hlt ↦ tendsto_ae_zero_of_G_lt_zero hind hτ r z η hlt

/-- General stability-in-probability equivalence for i.i.d. `U([0, 1])` steps and `η ≠ 0`:
`v^r_k → 0` in probability iff `G r z < 0` (`\eqref{eq:RAS-SP}`). -/
theorem tendstoInMeasure_randTaylorTestIterate_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : ℕ → Ω → ℝ} (hind : iIndepFun τ P)
    (hτ : ∀ l, pdf.IsUniform (τ l) (Set.Icc (0 : ℝ) 1) P) (r : ℕ) (z : ℂ)
    {η : ℂ} (hη : η ≠ 0) :
    TendstoInMeasure P (fun k ↦ randTaylorTestIterate r z η τ k) atTop 0 ↔ G r z < 0 := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  constructor
  · intro hmeas
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hgt
    · exact not_tendstoInMeasure_of_G_eq_zero hind hτ r z h0.symm hη hmeas
    · exact not_tendstoInMeasure_of_G_gt_zero hind hτ r z hη hgt hmeas
  · intro hlt
    exact tendstoInMeasure_of_tendsto_ae (fun k ↦ aemeasurable_randTaylorTestIterate hτ r z η k)
      (tendsto_ae_zero_of_G_lt_zero hind hτ r z η hlt)

/-- Characterization `\eqref{eq:RAS-SP}`: `z ∈ \mathcal{R}^r_{AS}` iff `G_r(z) < 0`. -/
theorem mem_asRegion_iff (r : ℕ) (z : ℂ) : z ∈ asRegion r ↔ G r z < 0 := by
  rw [mem_asRegion_def]
  exact tendsto_ae_randTaylorTestIterate_iff iIndepFun_canonicalTau isUniform_canonicalTau r z
    one_ne_zero

/-- Characterization `\eqref{eq:RAS-SP}`: `z ∈ \mathcal{R}^r_{SP}` iff `G_r(z) < 0`. -/
theorem mem_spRegion_iff (r : ℕ) (z : ℂ) : z ∈ spRegion r ↔ G r z < 0 := by
  rw [mem_spRegion_def]
  exact tendstoInMeasure_randTaylorTestIterate_iff iIndepFun_canonicalTau isUniform_canonicalTau
    r z one_ne_zero

/-- Equality `\eqref{eq:RAS-SP}`: the regions of asymptotic stability and stability in
probability coincide for every `r : ℕ`. -/
theorem asRegion_eq_spRegion (r : ℕ) : asRegion r = spRegion r := by
  ext z; rw [mem_asRegion_iff, mem_spRegion_iff]

end AsymptoticAndInProb

/-! ### 3. Main Structural Theorems (Theorems 1 and 2) -/

section MainTheorems

/-- Theorem 1 (`theorem_MS_1`): `msRegion r` is open in `ℂ`. -/
theorem isOpen_msRegion (r : ℕ) : IsOpen (msRegion r) := by
  have heq : msRegion r = F r ⁻¹' Set.Iio 1 := by ext z; exact mem_msRegion_iff r z
  rw [heq]
  exact isOpen_Iio.preimage (continuous_F r)

/-- Theorem 1 (`theorem_MS_1`): `asRegion r` is open in `ℂ`. -/
theorem isOpen_asRegion (r : ℕ) : IsOpen (asRegion r) := by
  have heq : asRegion r = G r ⁻¹' Set.Iio 0 := by ext z; exact mem_asRegion_iff r z
  rw [heq]
  exact isOpen_Iio.preimage (continuous_G r)

/-- Theorem 1 (`theorem_MS_1`): `spRegion r` is open in `ℂ`. -/
theorem isOpen_spRegion (r : ℕ) : IsOpen (spRegion r) := by
  rw [← asRegion_eq_spRegion]; exact isOpen_asRegion r

/-- Theorem 1 (`theorem_MS_1`): `refRegion r` is open in `ℂ`. -/
theorem isOpen_refRegion (r : ℕ) : IsOpen (refRegion r) := by
  have heq : refRegion r = hatF r ⁻¹' Set.Iio 1 := by ext z; exact mem_refRegion_iff r z
  rw [heq]
  exact isOpen_Iio.preimage (continuous_hatF r)

/-- Theorem 1 (`theorem_MS_1`): `msRegion r` is symmetric with respect to the real axis. -/
theorem star_mem_msRegion_iff (r : ℕ) (z : ℂ) : star z ∈ msRegion r ↔ z ∈ msRegion r := by
  rw [mem_msRegion_iff, mem_msRegion_iff, F_star]

/-- Theorem 1 (`theorem_MS_1`): `asRegion r` is symmetric with respect to the real axis. -/
theorem star_mem_asRegion_iff (r : ℕ) (z : ℂ) : star z ∈ asRegion r ↔ z ∈ asRegion r := by
  rw [mem_asRegion_iff, mem_asRegion_iff, G_star]

/-- Theorem 1 (`theorem_MS_1`): `spRegion r` is symmetric with respect to the real axis. -/
theorem star_mem_spRegion_iff (r : ℕ) (z : ℂ) : star z ∈ spRegion r ↔ z ∈ spRegion r := by
  rw [← asRegion_eq_spRegion]; exact star_mem_asRegion_iff r z

/-- Theorem 1 (`theorem_MS_1`): `refRegion r` is symmetric with respect to the real axis. -/
theorem star_mem_refRegion_iff (r : ℕ) (z : ℂ) : star z ∈ refRegion r ↔ z ∈ refRegion r := by
  rw [mem_refRegion_iff, mem_refRegion_iff, hatF_star]

/-- Jensen / second-moment inequality `hatF r z ^ 2 ≤ F r z`. -/
theorem hatF_sq_le_F (r : ℕ) (z : ℂ) : hatF r z ^ 2 ≤ F r z := by
  have htau := isUniform_canonicalTau 0
  have hmean : ∫ ω, ampFactor r z (canonicalTau 0 ω) ∂canonicalMeasure =
      Dahlquist.expTaylorPoly (r + 2) z :=
    integral_ampFactor_eq_expTaylorPoly htau r z
  have hF : ∫ ω, ‖ampFactor r z (canonicalTau 0 ω)‖ ^ 2 ∂canonicalMeasure = F r z :=
    integral_norm_sq_ampFactor_eq_F htau r z
  have hint_c : Integrable (fun ω ↦ ampFactor r z (canonicalTau 0 ω)) canonicalMeasure := by
    have hmeas : AEStronglyMeasurable (ampFactor r z) unitUniformMeasure :=
      (continuous_ampFactor r z).aestronglyMeasurable
    have hint_u : Integrable (ampFactor r z) unitUniformMeasure := by
      rw [unitUniformMeasure_eq_restrict]
      exact (continuous_ampFactor r z).continuousOn.integrableOn_Icc
    have hmap := htau.map_eq
    have hm : AEStronglyMeasurable (ampFactor r z) (canonicalMeasure.map (canonicalTau 0)) :=
      hmap ▸ hmeas
    have hi : Integrable (ampFactor r z) (canonicalMeasure.map (canonicalTau 0)) :=
      hmap ▸ hint_u
    exact (integrable_map_measure hm htau.aemeasurable).mp hi
  have hint_sq : Integrable (fun ω ↦ ‖ampFactor r z (canonicalTau 0 ω)‖ ^ 2) canonicalMeasure := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖ampFactor r z t‖ ^ 2) unitUniformMeasure :=
      ((continuous_ampFactor r z).norm.pow 2).aestronglyMeasurable
    have hint_u : Integrable (fun t : ℝ ↦ ‖ampFactor r z t‖ ^ 2) unitUniformMeasure := by
      rw [unitUniformMeasure_eq_restrict]
      exact ((continuous_ampFactor r z).norm.pow 2).continuousOn.integrableOn_Icc
    have hmap := htau.map_eq
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ ‖ampFactor r z t‖ ^ 2)
        (canonicalMeasure.map (canonicalTau 0)) := hmap ▸ hmeas
    have hi : Integrable (fun t : ℝ ↦ ‖ampFactor r z t‖ ^ 2)
        (canonicalMeasure.map (canonicalTau 0)) := hmap ▸ hint_u
    exact (integrable_map_measure hm htau.aemeasurable).mp hi
  have hnorm_le : ‖∫ ω, ampFactor r z (canonicalTau 0 ω) ∂canonicalMeasure‖ ≤
      ∫ ω, ‖ampFactor r z (canonicalTau 0 ω)‖ ∂canonicalMeasure :=
    norm_integral_le_integral_norm _
  have hint_norm : Integrable (fun ω ↦ ‖ampFactor r z (canonicalTau 0 ω)‖) canonicalMeasure :=
    hint_c.norm
  have hvar : 0 ≤ Var[fun ω ↦ ‖ampFactor r z (canonicalTau 0 ω)‖; canonicalMeasure] :=
    variance_nonneg _ _
  have hmemLp : MemLp (fun ω ↦ ‖ampFactor r z (canonicalTau 0 ω)‖) 2 canonicalMeasure := by
    refine (memLp_two_iff_integrable_sq_norm hint_norm.aestronglyMeasurable).mpr ?_
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hint_sq
  rw [variance_eq_sub hmemLp, sub_nonneg] at hvar
  have hsq : ‖∫ ω, ampFactor r z (canonicalTau 0 ω) ∂canonicalMeasure‖ ^ 2 ≤
      (∫ ω, ‖ampFactor r z (canonicalTau 0 ω)‖ ∂canonicalMeasure) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [hmean, ← hatF_def] at hsq
  calc hatF r z ^ 2
      ≤ (∫ ω, ‖ampFactor r z (canonicalTau 0 ω)‖ ∂canonicalMeasure) ^ 2 := hsq
    _ ≤ ∫ ω, ‖ampFactor r z (canonicalTau 0 ω)‖ ^ 2 ∂canonicalMeasure := hvar
    _ = F r z := hF

/-- Theorem 2 (`theorem_MS_2`, first inclusion of `\eqref{eq:MSbound}`):
`msRegion r ⊆ refRegion r ∩ asRegion r`. -/
theorem msRegion_subset_refRegion_inter_asRegion (r : ℕ) :
    msRegion r ⊆ refRegion r ∩ asRegion r := by
  intro z hz
  refine ⟨?_, ?_⟩
  · rw [mem_msRegion_iff] at hz
    rw [mem_refRegion_iff]
    have hle : hatF r z ^ 2 < 1 := (hatF_sq_le_F r z).trans_lt hz
    nlinarith [hatF_nonneg r z]
  · rw [asRegion_eq_spRegion, mem_spRegion_def]
    rw [mem_msRegion_def] at hz
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hv_int (k : ℕ) :
        Integrable (fun ω ↦ ‖randTaylorTestIterate r z 1 canonicalTau k ω‖ ^ 2)
          canonicalMeasure := by
      let B : ℝ := (∑ j ∈ Finset.range (r + 2), ‖z‖ ^ j / (j.factorial : ℝ)) +
        ‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ)
      have hB : 0 ≤ B := by positivity
      have hae_tau (l : ℕ) : ∀ᵐ ω ∂canonicalMeasure, canonicalTau l ω ∈ Set.Icc (0 : ℝ) 1 := by
        have hlu := isUniform_canonicalTau l
        have hmap : canonicalMeasure.map (canonicalTau l) = unitUniformMeasure := hlu.map_eq
        have hunit : ∀ᵐ t : ℝ ∂unitUniformMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
          rw [unitUniformMeasure_eq_restrict]
          exact ae_restrict_mem measurableSet_Icc
        rw [← hmap] at hunit
        exact ae_of_ae_map (measurable_canonicalTau l).aemeasurable hunit
      have hae_all : ∀ᵐ ω ∂canonicalMeasure, ∀ l : ℕ, canonicalTau l ω ∈ Set.Icc (0 : ℝ) 1 :=
        ae_all_iff.mpr hae_tau
      refine Integrable.of_bound
        ((measurable_randTaylorTestIterate r z 1 measurable_canonicalTau k).norm.pow_const
          2).aestronglyMeasurable (B ^ (2 * k)) ?_
      filter_upwards [hae_all] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), randTaylorTestIterate_def]
      dsimp only
      rw [one_mul, norm_prod, ← Finset.prod_pow]
      calc ∏ l ∈ Finset.range k, ‖ampFactor r z (canonicalTau l ω)‖ ^ 2
          ≤ ∏ _ ∈ Finset.range k, B ^ 2 := by
            gcongr with l hl
            exact norm_ampFactor_le r z (hω l).1 (hω l).2
        _ = B ^ (2 * k) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    obtain ⟨k₀, hk₀⟩ := tendsto_prob_ge_zero_of_tendsto_L2_sq hv_int hz hε hδ
    refine ⟨k₀, fun k hk ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg, Pi.zero_apply, dist_eq_norm,
      sub_zero] using hk₀ k hk

private lemma H_ge_zero_of_norm_gt_two (r : ℕ) {w : ℂ} (hw : 2 < ‖w‖) : 0 ≤ H r w := by
  rw [H_def]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - w‖) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
    have hpow : ‖(t : ℂ) ^ (r + 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact pow_le_one₀ ht.1 ht.2
    have htri := norm_add_le (w - (t : ℂ) ^ (r + 1)) ((t : ℂ) ^ (r + 1))
    have heq : (w - (t : ℂ) ^ (r + 1)) + (t : ℂ) ^ (r + 1) = w := by ring
    rw [heq, norm_sub_rev] at htri
    linarith
  refine intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun t ht ↦ ?_
  refine Real.log_nonneg ?_
  have hpow : ‖(t : ℂ) ^ (r + 1)‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact pow_le_one₀ ht.1 ht.2
  have htri := norm_add_le (w - (t : ℂ) ^ (r + 1)) ((t : ℂ) ^ (r + 1))
  have heq : (w - (t : ℂ) ^ (r + 1)) + (t : ℂ) ^ (r + 1) = w := by ring
  rw [heq, norm_sub_rev] at htri
  linarith

private lemma H_bddBelow (r : ℕ) : ∃ m : ℝ, ∀ w : ℂ, m ≤ H r w := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 2) := isCompact_closedBall (0 : ℂ) 2
  have hne : (Metric.closedBall (0 : ℂ) 2).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨w₀, _, hw₀⟩ := hcomp.exists_isMinOn hne (continuous_H r).continuousOn
  refine ⟨min 0 (H r w₀), fun w ↦ ?_⟩
  by_cases hw : ‖w‖ ≤ 2
  · exact (min_le_right _ _).trans
      (hw₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
  · exact (min_le_left _ _).trans (H_ge_zero_of_norm_gt_two r (lt_of_not_ge hw))

/-- Theorem 2 (`theorem_MS_2`, boundedness `\eqref{eq:MSbound}`): for every `r : ℕ`, there exists
`γ > 0` such that `msRegion r ⊆ refRegion r ∩ asRegion r ⊆ refRegion r ∪ asRegion r ⊆ B(0, γ)`. -/
theorem exists_bound_stabilityRegions (r : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧
      msRegion r ⊆ refRegion r ∩ asRegion r ∧
      refRegion r ∩ asRegion r ⊆ refRegion r ∪ asRegion r ∧
      refRegion r ∪ asRegion r ⊆ {z : ℂ | ‖z‖ < γ} := by
  have hbdd_ref := Dahlquist.isBounded_stabilityRegion_expTaylorPoly (K := r + 2) (by omega)
  obtain ⟨R₁, hR₁⟩ := hbdd_ref.subset_closedBall (0 : ℂ)
  obtain ⟨m, hm⟩ := H_bddBelow r
  let C : ℝ := Real.exp ((Real.log ((r + 1).factorial : ℝ) - m) / ((r : ℝ) + 2))
  let γ : ℝ := max (max R₁ 0) C + 1
  refine ⟨γ, by positivity, msRegion_subset_refRegion_inter_asRegion r,
    Set.inter_subset_left.trans Set.subset_union_left, fun z hz ↦ ?_⟩
  rcases hz with hz_ref | hz_as
  · rw [mem_refRegion_iff] at hz_ref
    have hz_stab : z ∈ Dahlquist.stabilityRegion (Dahlquist.expTaylorPoly (r + 2)) :=
      hz_ref.le
    have hz_ball : ‖z‖ ≤ R₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hz_stab
    exact hz_ball.trans_lt (by linarith [le_max_left R₁ 0, le_max_left (max R₁ 0) C])
  · rw [mem_asRegion_iff] at hz_as
    by_cases hz0 : z = 0
    · subst hz0; simp only [Set.mem_ofPred_eq, norm_zero]; positivity
    · have hz_ge : ‖z‖ < γ := by
        by_contra hle
        push Not at hle
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hC_lt : C < ‖z‖ :=
          lt_of_lt_of_le (by linarith [le_max_right (max R₁ 0) C]) hle
        have hlog_gt : (Real.log ((r + 1).factorial : ℝ) - m) / ((r : ℝ) + 2) <
            Real.log ‖z‖ := by
          rw [← Real.exp_lt_exp, Real.exp_log hpos]
          exact hC_lt
        have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hmul : Real.log ((r + 1).factorial : ℝ) - m < ((r : ℝ) + 2) * Real.log ‖z‖ := by
          rw [mul_comm]
          exact (div_lt_iff₀ hr2_pos).mp hlog_gt
        have hG_ge : 0 < G r z := by
          rw [G_eq_log_add_H r hz0,
            Real.log_div (pow_ne_zero _ hpos.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
            Real.log_pow]
          have hHr := hm (hMap r z)
          push_cast
          linarith
        linarith
      exact hz_ge

/-- Consequence of Theorem 2: none of `msRegion r`, `asRegion r`, or `refRegion r` contains the
left half-plane `{z : ℂ | z.re < 0}` (no randomized Taylor scheme is A-stable). -/
theorem not_aStable_msRegion (r : ℕ) : ¬ ({z : ℂ | z.re < 0} ⊆ msRegion r) := by
  intro hsub
  obtain ⟨γ, hγ, h1, h2, h3⟩ := exists_bound_stabilityRegions r
  let z : ℂ := ((-γ : ℝ) : ℂ)
  have hz_mem : z ∈ {z : ℂ | z.re < 0} := by simp [z, hγ]
  have hz_bound : ‖z‖ < γ := h3 (h2 (h1 (hsub hz_mem)))
  have hnorm : ‖z‖ = γ := by simp [z, abs_of_pos hγ]
  linarith

/-- Consequence of Theorem 2: `asRegion r` does not contain `{z : ℂ | z.re < 0}`. -/
theorem not_aStable_asRegion (r : ℕ) : ¬ ({z : ℂ | z.re < 0} ⊆ asRegion r) := by
  intro hsub
  obtain ⟨γ, hγ, _, _, h3⟩ := exists_bound_stabilityRegions r
  let z : ℂ := ((-γ : ℝ) : ℂ)
  have hz_mem : z ∈ {z : ℂ | z.re < 0} := by simp [z, hγ]
  have hz_bound : ‖z‖ < γ := h3 (Set.subset_union_right (hsub hz_mem))
  have hnorm : ‖z‖ = γ := by simp [z, abs_of_pos hγ]
  linarith

/-- Consequence of Theorem 2: `spRegion r` does not contain `{z : ℂ | z.re < 0}`. -/
theorem not_aStable_spRegion (r : ℕ) : ¬ ({z : ℂ | z.re < 0} ⊆ spRegion r) := by
  rw [← asRegion_eq_spRegion]
  exact not_aStable_asRegion r

/-- Consequence of Theorem 2: `refRegion r` does not contain `{z : ℂ | z.re < 0}`. -/
theorem not_aStable_refRegion (r : ℕ) : ¬ ({z : ℂ | z.re < 0} ⊆ refRegion r) := by
  intro hsub
  obtain ⟨γ, hγ, _, _, h3⟩ := exists_bound_stabilityRegions r
  let z : ℂ := ((-γ : ℝ) : ℂ)
  have hz_mem : z ∈ {z : ℂ | z.re < 0} := by simp [z, hγ]
  have hz_bound : ‖z‖ < γ := h3 (Set.subset_union_left (hsub hz_mem))
  have hnorm : ‖z‖ = γ := by simp [z, abs_of_pos hγ]
  linarith

private lemma tendsto_ampFactor_exp (z : ℂ) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ ampFactor r z t) atTop (𝓝 (Complex.exp z)) := by
  have hsum_tendsto : Tendsto (fun r : ℕ ↦ Dahlquist.expTaylorPoly (r + 1) z) atTop
      (𝓝 (Complex.exp z)) := by
    have hseries : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, z ^ j / (j.factorial : ℂ)) atTop
        (𝓝 (Complex.exp z)) := by
      have hexp := NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)
      have hs : Summable (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) := by
        refine Summable.of_norm ?_
        simpa [norm_div, norm_pow, Complex.norm_natCast] using
          Real.summable_pow_div_factorial ‖z‖
      have heq : Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, hexp]
      rw [heq]
      exact hs.hasSum.tendsto_sum_nat
    have hshift : Tendsto (fun r : ℕ ↦ r + 2) atTop atTop :=
      tendsto_add_atTop_nat 2
    refine (hseries.comp hshift).congr fun r ↦ ?_
    rfl
  have htail_tendsto :
      Tendsto (fun r : ℕ ↦ ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2))
        atTop (𝓝 0) := by
    have hs : Summable (fun n : ℕ ↦ (‖z‖ * (|t| + 1)) ^ n / (n.factorial : ℝ)) := by
      simpa using (Real.summable_pow_div_factorial (‖z‖ * (|t| + 1)))
    have ht0 : Tendsto (fun n : ℕ ↦ (‖z‖ * (|t| + 1)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
      hs.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun r ↦ norm_nonneg _) (fun r ↦ ?_)
      (((ht0.comp (tendsto_add_atTop_nat 1)).const_mul ‖z‖).trans (by simp))
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    have h1 : |t| ^ (r + 1) ≤ (|t| + 1) ^ (r + 1) :=
      pow_le_pow_left₀ (abs_nonneg t) (by linarith) (r + 1)
    have h2 : ‖z‖ ^ (r + 2) = ‖z‖ * ‖z‖ ^ (r + 1) := by rw [pow_succ', mul_comm]
    rw [h2, div_mul_eq_mul_div]
    calc |t| ^ (r + 1) * (‖z‖ * ‖z‖ ^ (r + 1)) / ((r + 1).factorial : ℝ)
        ≤ (|t| + 1) ^ (r + 1) * (‖z‖ * ‖z‖ ^ (r + 1)) / ((r + 1).factorial : ℝ) := by gcongr
      _ = ‖z‖ * ((‖z‖ * (|t| + 1)) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hadd := hsum_tendsto.add htail_tendsto
  simpa only [add_zero, ← ampFactor_def] using hadd

/-- Theorem 2 (`theorem_MS_2`, `\eqref{eq:C-}`): the union over `r : ℕ` of the mean-square
stability regions `msRegion r` contains the open left complex half-plane `{z : ℂ | z.re < 0}`. -/
theorem leftHalfPlane_subset_iUnion_msRegion :
    {z : ℂ | z.re < 0} ⊆ ⋃ r : ℕ, msRegion r := by
  intro z hz
  by_contra hnot
  have hge : ∀ r : ℕ, 1 ≤ F r z := by
    intro r
    by_contra hlt
    push Not at hlt
    exact hnot (Set.mem_iUnion.mpr ⟨r, (mem_msRegion_iff r z).mpr hlt⟩)
  have hF_tendsto : Tendsto (fun r : ℕ ↦ F r z) atTop (𝓝 (Real.exp (2 * z.re))) := by
    have hlim_pt : ∀ t : ℝ, Tendsto (fun r : ℕ ↦ ‖ampFactor r z t‖ ^ 2) atTop
        (𝓝 (Real.exp (2 * z.re))) := by
      intro t
      have ht := ((tendsto_ampFactor_exp z t).norm.pow 2)
      rw [Complex.norm_exp, ← Real.rpow_two, ← Real.exp_mul, mul_comm z.re 2] at ht
      simpa using ht
    let B : ℝ := ((1 + ‖z‖) * Real.exp ‖z‖) ^ 2
    have hbound : ∀ r : ℕ, ∀ᵐ t ∂unitUniformMeasure,
        ‖‖ampFactor r z t‖ ^ 2‖ ≤ B := by
      intro r
      rw [unitUniformMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := norm_ampFactor_le r z ht.1 ht.2
      have hsum_le : ∑ j ∈ Finset.range (r + 2), ‖z‖ ^ j / (j.factorial : ℝ) ≤ Real.exp ‖z‖ :=
        Real.sum_le_exp_of_nonneg (norm_nonneg z) (r + 2)
      have hterm_le : ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ Real.exp ‖z‖ := by
        have hsing := Finset.single_le_sum (f := fun j ↦ ‖z‖ ^ j / (j.factorial : ℝ))
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (r + 1)))
        exact hsing.trans hsum_le
      have htail_le : ‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ) ≤ ‖z‖ * Real.exp ‖z‖ := by
        have hpow : ‖z‖ ^ (r + 2) = ‖z‖ * ‖z‖ ^ (r + 1) := by rw [pow_succ', mul_comm]
        rw [hpow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hterm_le (norm_nonneg z)
      have hnorm_le : ‖ampFactor r z t‖ ≤ (1 + ‖z‖) * Real.exp ‖z‖ := by
        linarith
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hint_lim := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ B)
      (fun r ↦ ((continuous_ampFactor r z).norm.pow 2).aestronglyMeasurable)
      (integrable_const B) hbound (ae_of_all _ hlim_pt)
    have hF_eq (r : ℕ) : F r z = ∫ t, ‖ampFactor r z t‖ ^ 2 ∂unitUniformMeasure :=
      (integral_unitUniformMeasure _).symm
    have hint_lim' : Tendsto (fun r : ℕ ↦ F r z) atTop
        (𝓝 (∫ _ : ℝ, Real.exp (2 * z.re) ∂unitUniformMeasure)) := by
      refine hint_lim.congr fun r ↦ ?_
      exact (hF_eq r).symm
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] at hint_lim'
    exact hint_lim'
  have h1_le : 1 ≤ Real.exp (2 * z.re) :=
    ge_of_tendsto hF_tendsto (eventually_atTop.mpr ⟨0, fun r _ ↦ hge r⟩)
  have hz_re : z.re < 0 := hz
  have hexp_lt : Real.exp (2 * z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Corollary of Theorem 2: the union over `r : ℕ` of the asymptotic stability regions
`asRegion r` contains the open left complex half-plane `{z : ℂ | z.re < 0}`. -/
theorem leftHalfPlane_subset_iUnion_asRegion :
    {z : ℂ | z.re < 0} ⊆ ⋃ r : ℕ, asRegion r := by
  intro z hz
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (leftHalfPlane_subset_iUnion_msRegion hz)
  exact Set.mem_iUnion.mpr ⟨r, (msRegion_subset_refRegion_inter_asRegion r hr).2⟩

/-- Corollary of Theorem 2: the union over `r : ℕ` of the in-probability stability regions
`spRegion r` contains the open left complex half-plane `{z : ℂ | z.re < 0}`. -/
theorem leftHalfPlane_subset_iUnion_spRegion :
    {z : ℂ | z.re < 0} ⊆ ⋃ r : ℕ, spRegion r := by
  simp_rw [← asRegion_eq_spRegion]
  exact leftHalfPlane_subset_iUnion_asRegion

end MainTheorems

end Papers.arxiv_2205_10908


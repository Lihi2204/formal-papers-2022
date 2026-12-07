module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v3), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2201_11383.ChannelEntropy
public import Papers.arxiv_2201_11383.FAPChannel

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2201_11383.CauchyMaxEntropy
import Papers.arxiv_2201_11383.CauchyMoments
import Papers.arxiv_2201_11383.MultivariateCauchy
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MultivariateT.Basic

/-!
# Zero-Drift 2D and 3D FAP Channel Capacities, Achievable Distributions, and Gaussian Comparison

Formalization of the exact channel capacities of the zero-drift 2D and 3D First Arrival Position
(FAP) diffusive molecular communication channels, differential-entropy suprema over the feasible
Cauchy dispersion families, uniqueness of the capacity-achieving input and output Cauchy
distributions (including the zero-capacity boundary `A = λ`), comparison with the additive white
Gaussian noise (AWGN) channel, and intended-domain non-vacuity witnesses, from Yen-Chi Lee and
Min-Hsiu Hsieh, *On the Capacity of Zero-Drift First Arrival Position Channels in Diffusive
Molecular Communication* (`arXiv:2201.11383v3`, <https://arxiv.org/abs/2201.11383>).

## Main declarations

* Theorem 1 (`C_{2D,FAP}(A, λ) = log (A / λ)` for `A ≥ λ > 0` and unique Cauchy attainment):
  `Papers.arxiv_2201_11383.fapCapacity2D`, `Papers.arxiv_2201_11383.fapCapacity2D_def`,
  `Papers.arxiv_2201_11383.achievableRates2DFAP`,
  `Papers.arxiv_2201_11383.achievableRates2DFAP_def`,
  `Papers.arxiv_2201_11383.mem_achievableRates2DFAP_iff`,
  `Papers.arxiv_2201_11383.iSup_diffEntropy_feasibleSet1D`,
  `Papers.arxiv_2201_11383.iSup_diffEntropy_feasibleUnion1D`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy1D_le_of_mem_feasibleUnion1D`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy1D_optimal`,
  `Papers.arxiv_2201_11383.iSup_channelMutualInfo_2d_fap`,
  `Papers.arxiv_2201_11383.nonempty_achievableRates2DFAP`,
  `Papers.arxiv_2201_11383.bddAbove_achievableRates2DFAP`,
  `Papers.arxiv_2201_11383.capacity_2d_fap`,
  `Papers.arxiv_2201_11383.capacity_2d_fap_achieving_output_iff`,
  `Papers.arxiv_2201_11383.capacity_2d_fap_achieving_iff`.
* Theorem 2 (`C_{3D,FAP}(A, λ) = 2 log (A / λ)` for `A ≥ λ > 0` and unique Cauchy attainment):
  `Papers.arxiv_2201_11383.fapCapacity3D`, `Papers.arxiv_2201_11383.fapCapacity3D_def`,
  `Papers.arxiv_2201_11383.achievableRates3DFAP`,
  `Papers.arxiv_2201_11383.achievableRates3DFAP_def`,
  `Papers.arxiv_2201_11383.mem_achievableRates3DFAP_iff`,
  `Papers.arxiv_2201_11383.iSup_relDiffEntropy_feasibleSet2D`,
  `Papers.arxiv_2201_11383.iSup_relDiffEntropy_feasibleUnion2D`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy2D_le_of_mem_feasibleUnion2D`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy2D_optimal`,
  `Papers.arxiv_2201_11383.iSup_channelMutualInfo_3d_fap`,
  `Papers.arxiv_2201_11383.nonempty_achievableRates3DFAP`,
  `Papers.arxiv_2201_11383.bddAbove_achievableRates3DFAP`,
  `Papers.arxiv_2201_11383.capacity_3d_fap`,
  `Papers.arxiv_2201_11383.capacity_3d_fap_achieving_output_iff`,
  `Papers.arxiv_2201_11383.capacity_3d_fap_achieving_iff`.
* AWGN channel capacity `C_G(σ, P) = (1 / 2) log ((σ² + P) / σ²)` and Table I comparison:
  `Papers.arxiv_2201_11383.gaussianCapacity`,
  `Papers.arxiv_2201_11383.gaussianCapacity_def`,
  `Papers.arxiv_2201_11383.additiveGaussianKernel`,
  `Papers.arxiv_2201_11383.additiveGaussianKernel_def`,
  `Papers.arxiv_2201_11383.additiveGaussianKernel_apply`,
  `Papers.arxiv_2201_11383.isMarkovKernel_additiveGaussianKernel`,
  `Papers.arxiv_2201_11383.additiveGaussianKernel_comp_eq_conv`,
  `Papers.arxiv_2201_11383.achievableRatesGaussian`,
  `Papers.arxiv_2201_11383.achievableRatesGaussian_def`,
  `Papers.arxiv_2201_11383.mem_achievableRatesGaussian_iff`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveGaussian_le`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveGaussian_optimal`,
  `Papers.arxiv_2201_11383.nonempty_achievableRatesGaussian`,
  `Papers.arxiv_2201_11383.bddAbove_achievableRatesGaussian`,
  `Papers.arxiv_2201_11383.capacity_gaussian`,
  `Papers.arxiv_2201_11383.gaussianCapacity_eq_fapCapacity2D`,
  `Papers.arxiv_2201_11383.gaussianCapacity_eq_fapCapacity2D_sqrt`,
  `Papers.arxiv_2201_11383.fapCapacity3D_eq_two_mul_fapCapacity2D`.
* Intended-domain non-vacuity witnesses:
  `Papers.arxiv_2201_11383.nonvacuity_witness_2d_fap`,
  `Papers.arxiv_2201_11383.nonvacuity_witness_3d_fap`.

## Source correspondence

`arXiv:2201.11383v3`:

* Section II (`recap-A.tex`, AWGN capacity `C_G`, Eq. `(2)`): `gaussianCapacity`,
  `additiveGaussianKernel`, `achievableRatesGaussian`, `capacity_gaussian`,
  `gaussianCapacity_eq_fapCapacity2D`, `gaussianCapacity_eq_fapCapacity2D_sqrt`.
* Section IV-B (`section-MR-B.tex`, Theorem 1 ) and Appendix B
  (`Appendix-B.tex`, –, compiled Eqs. `(42)`–`(45)`):
  `fapCapacity2D`, `achievableRates2DFAP`, `iSup_diffEntropy_feasibleSet1D`,
  `iSup_diffEntropy_feasibleUnion1D`,
  `channelMutualInfo_additiveCauchy1D_le_of_mem_feasibleUnion1D`,
  `channelMutualInfo_additiveCauchy1D_optimal`, `iSup_channelMutualInfo_2d_fap`,
  `capacity_2d_fap`, `capacity_2d_fap_achieving_output_iff`, `capacity_2d_fap_achieving_iff`.
* Section IV-C (`section-MR-C.tex`, Theorem 2 , –,
  compiled Eqs. `(24)`–`(27)`, and Table I ): `fapCapacity3D`,
  `achievableRates3DFAP`, `iSup_relDiffEntropy_feasibleSet2D`,
  `iSup_relDiffEntropy_feasibleUnion2D`,
  `channelMutualInfo_additiveCauchy2D_le_of_mem_feasibleUnion2D`,
  `channelMutualInfo_additiveCauchy2D_optimal`, `iSup_channelMutualInfo_3d_fap`,
  `capacity_3d_fap`, `capacity_3d_fap_achieving_output_iff`, `capacity_3d_fap_achieving_iff`,
  `gaussianCapacity_eq_fapCapacity2D`, `fapCapacity3D_eq_two_mul_fapCapacity2D`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

private lemma ennreal_eq_of_add_left {a b c : ℝ≥0∞} (hc : c ≠ ∞) (h : c + a = c + b) : a = b :=
  le_antisymm ((ENNReal.add_le_add_iff_left hc).mp h.le)
    ((ENNReal.add_le_add_iff_left hc).mp h.ge)

/-! ### Part 1: Theorem 1 — Zero-Drift 2D FAP Channel Capacity -/

private lemma ereal_coe_ennreal_le_coe_iff {x : ℝ≥0∞} {y : ℝ} (hy : 0 ≤ y) :
    (x : EReal) ≤ (y : EReal) ↔ x ≤ ENNReal.ofReal y := by
  have hof : (ENNReal.ofReal y : EReal) = (y : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hy]
  rw [← hof, EReal.coe_ennreal_le_coe_ennreal_iff]

private lemma ereal_coe_ennreal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x : EReal) = (x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

private lemma ereal_sub_eq_coe_iff_of_ne_bot_top {a : EReal} {b c : ℝ} :
    a - (b : EReal) = (c : EReal) ↔ a = ((c + b : ℝ) : EReal) := by
  constructor
  · intro h
    calc
      a = a - (b : EReal) + (b : EReal) := EReal.sub_add_cancel.symm
      _ = (c : EReal) + (b : EReal) := by rw [h]
      _ = ((c + b : ℝ) : EReal) := (EReal.coe_add c b).symm
  · intro h
    rw [h, EReal.coe_add, EReal.add_sub_cancel_right]

/-- Closed-form capacity `C_{2D,FAP}(A, λ) = log (A / λ)` of the zero-drift 2D FAP channel. -/
def fapCapacity2D (A lam : ℝ) : ℝ := Real.log (A / lam)

/-- Definitional unfolding of `fapCapacity2D`. -/
theorem fapCapacity2D_def (A lam : ℝ) : fapCapacity2D A lam = Real.log (A / lam) := by
  unfold fapCapacity2D
  rfl

/-- Set of achievable mutual information rates `I(μ, κ_λ).toReal` over input probability
measures `μ` whose channel output lies in `feasibleUnion1D lam A`. -/
def achievableRates2DFAP (lam A : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
    additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A ∧
      r = (InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam)).toReal}

/-- Definitional unfolding of `achievableRates2DFAP`. -/
theorem achievableRates2DFAP_def (lam A : ℝ) :
    achievableRates2DFAP lam A =
      {r : ℝ | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A ∧
          r = (InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam)).toReal} := by
  unfold achievableRates2DFAP
  rfl

/-- Membership characterization for `achievableRates2DFAP`. -/
theorem mem_achievableRates2DFAP_iff {lam A r : ℝ} :
    r ∈ achievableRates2DFAP lam A ↔
      ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A ∧
          r = (InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam)).toReal := by
  rw [achievableRates2DFAP_def]
  rfl

/-- Maximum differential entropy over the dispersion shell `feasibleSet1D k` (`k > 0`):
`⨆ μ ∈ feasibleSet1D k, diffEntropy μ = log (4 π k)`. -/
theorem iSup_diffEntropy_feasibleSet1D {k : ℝ} (hk : 0 < k) :
    (⨆ μ ∈ feasibleSet1D k, InformationTheory.diffEntropy μ) =
      (Real.log (4 * Real.pi * k) : EReal) := by
  refine le_antisymm
    (iSup₂_le fun μ hμ ↦ ?_)
    (le_iSup₂_of_le (cauchyMeasure 0 (NNReal.mk k hk.le))
      (cauchyMeasure_mem_feasibleSet1D hk) (diffEntropy_cauchyMeasure 0 hk).ge)
  obtain ⟨_, hprob, h_mom⟩ := mem_feasibleSet1D_iff.mp hμ
  exact diffEntropy_le_of_integral_log_eq hk μ h_mom

/-- Maximum differential entropy over the feasible dispersion union `feasibleUnion1D lam A`
(`0 < λ ≤ A`): `⨆ μ ∈ feasibleUnion1D lam A, diffEntropy μ = log (4 π A)`. -/
theorem iSup_diffEntropy_feasibleUnion1D {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    (⨆ μ ∈ feasibleUnion1D lam A, InformationTheory.diffEntropy μ) =
      (Real.log (4 * Real.pi * A) : EReal) := by
  refine le_antisymm
    (iSup₂_le fun μ hμ ↦ ?_)
    (le_iSup₂_of_le (cauchyMeasure 0 (NNReal.mk A (hlam.trans_le hA).le))
      (cauchyMeasure_mem_feasibleUnion1D hlam hA)
      (diffEntropy_cauchyMeasure 0 (hlam.trans_le hA)).ge)
  obtain ⟨k, ⟨hlam_k, hk_A⟩, hfk⟩ := mem_feasibleUnion1D_iff.mp hμ
  obtain ⟨hk_pos, hprob, h_mom⟩ := mem_feasibleSet1D_iff.mp hfk
  exact (diffEntropy_le_of_integral_log_eq hk_pos μ h_mom).trans
    (EReal.coe_le_coe_iff.mpr (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hk_A (by positivity))))

/-- Converse upper bound for the zero-drift 2D FAP channel: for `0 < λ` and every `μ` with
`additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A`,
`I(μ, κ_λ) ≤ ENNReal.ofReal (fapCapacity2D A lam)`. -/
theorem channelMutualInfo_additiveCauchy1D_le_of_mem_feasibleUnion1D {lam A : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) ≤
      ENNReal.ofReal (fapCapacity2D A lam) := by
  obtain ⟨k, ⟨hlam_k, hk_A⟩, hfk⟩ := mem_feasibleUnion1D_iff.mp hμ
  have hA : lam ≤ A := hlam_k.trans hk_A
  have hA_pos : 0 < A := hlam.trans_le hA
  have hdecomp := channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub hlam
    (hlam.trans_le hlam_k) μ (integrable_of_mem_feasibleSet1D hfk)
  have hsup : InformationTheory.diffEntropy (additiveCauchyKernel1D lam ∘ₘ μ) ≤
      (Real.log (4 * Real.pi * A) : EReal) :=
    (le_iSup₂_of_le (additiveCauchyKernel1D lam ∘ₘ μ) hμ le_rfl).trans_eq
      (iSup_diffEntropy_feasibleUnion1D hlam hA)
  rw [fapCapacity2D_def,
    ← ereal_coe_ennreal_le_coe_iff (Real.log_nonneg ((one_le_div hlam).mpr hA)),
    hdecomp, diffEntropy_cauchyMeasure 0 hlam]
  refine (EReal.sub_le_sub hsup le_rfl).trans_eq ?_
  rw [← EReal.coe_sub, Real.log_div hA_pos.ne' hlam.ne',
    Real.log_mul (by positivity : (4 * Real.pi) ≠ 0) hA_pos.ne',
    Real.log_mul (by positivity : (4 * Real.pi) ≠ 0) hlam.ne']
  congr 1; ring

/-- Optimal attainment for the zero-drift 2D FAP channel: for `0 < λ ≤ A`, `Cauchy(0, A - λ)`
achieves `I(μ, κ_λ) = ENNReal.ofReal (fapCapacity2D A lam)`. -/
theorem channelMutualInfo_additiveCauchy1D_optimal {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    InformationTheory.channelMutualInfo
        (cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA)))
        (additiveCauchyKernel1D lam) = ENNReal.ofReal (fapCapacity2D A lam) := by
  let μ₀ := cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA))
  have hA_pos : 0 < A := hlam.trans_le hA
  have hcomp := additiveCauchyKernel1D_comp_cauchyMeasure_sub hlam hA
  have hmem := additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D hlam hA
  obtain ⟨k, ⟨hlam_k, _⟩, hfk⟩ := mem_feasibleUnion1D_iff.mp hmem
  have hdecomp := channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub hlam
    (hlam.trans_le hlam_k) μ₀ (integrable_of_mem_feasibleSet1D hfk)
  rw [hcomp, diffEntropy_cauchyMeasure 0 hA_pos, diffEntropy_cauchyMeasure 0 hlam,
    ← EReal.coe_sub] at hdecomp
  have hval : Real.log (4 * Real.pi * A) - Real.log (4 * Real.pi * lam) =
      fapCapacity2D A lam := by
    rw [fapCapacity2D_def, Real.log_div hA_pos.ne' hlam.ne',
      Real.log_mul (by positivity : (4 * Real.pi) ≠ 0) hA_pos.ne',
      Real.log_mul (by positivity : (4 * Real.pi) ≠ 0) hlam.ne']
    ring
  rw [hval] at hdecomp
  exact EReal.coe_ennreal_injective (hdecomp.trans
    (ereal_coe_ennreal_ofReal_of_nonneg (Real.log_nonneg ((one_le_div hlam).mpr hA))).symm)

/-- Extended-nonnegative supremum formulation of the zero-drift 2D FAP channel capacity. -/
theorem iSup_channelMutualInfo_2d_fap {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    (⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (_ : additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A),
      InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam)) =
      ENNReal.ofReal (fapCapacity2D A lam) := by
  refine le_antisymm
    (iSup₂_le fun μ _ ↦ iSup_le fun hμ ↦
      channelMutualInfo_additiveCauchy1D_le_of_mem_feasibleUnion1D hlam hμ) ?_
  refine le_iSup₂_of_le (cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA))) inferInstance ?_
  exact le_iSup_of_le (additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D hlam hA)
    (channelMutualInfo_additiveCauchy1D_optimal hlam hA).ge

private lemma fapCapacity2D_mem_achievableRates2DFAP {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    fapCapacity2D A lam ∈ achievableRates2DFAP lam A := by
  refine ⟨cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA)), inferInstance,
    additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D hlam hA, ?_⟩
  rw [channelMutualInfo_additiveCauchy1D_optimal hlam hA, ENNReal.toReal_ofReal]
  exact Real.log_nonneg ((one_le_div hlam).mpr hA)

private lemma le_fapCapacity2D_of_mem_achievableRates2DFAP {lam A r : ℝ} (hlam : 0 < lam)
    (hA : lam ≤ A) (hr : r ∈ achievableRates2DFAP lam A) : r ≤ fapCapacity2D A lam := by
  obtain ⟨μ, _, hμ, rfl⟩ := mem_achievableRates2DFAP_iff.mp hr
  exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlam).mpr hA))
    (channelMutualInfo_additiveCauchy1D_le_of_mem_feasibleUnion1D hlam hμ)

/-- For `0 < λ ≤ A`, `achievableRates2DFAP lam A` is nonempty. -/
theorem nonempty_achievableRates2DFAP {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    (achievableRates2DFAP lam A).Nonempty :=
  ⟨fapCapacity2D A lam, fapCapacity2D_mem_achievableRates2DFAP hlam hA⟩

/-- For `0 < λ ≤ A`, `achievableRates2DFAP lam A` is bounded above by `fapCapacity2D A lam`. -/
theorem bddAbove_achievableRates2DFAP {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    BddAbove (achievableRates2DFAP lam A) :=
  ⟨fapCapacity2D A lam, fun _ hr ↦ le_fapCapacity2D_of_mem_achievableRates2DFAP hlam hA hr⟩

/-- Capacity of the zero-drift 2D FAP channel: for `0 < λ ≤ A`,
`C_{2D,FAP}(A, λ) = log (A / λ)`. -/
theorem capacity_2d_fap {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    sSup (achievableRates2DFAP lam A) = fapCapacity2D A lam :=
  le_antisymm
    (csSup_le (nonempty_achievableRates2DFAP hlam hA)
      fun _ hr ↦ le_fapCapacity2D_of_mem_achievableRates2DFAP hlam hA hr)
    (le_csSup (bddAbove_achievableRates2DFAP hlam hA)
      (fapCapacity2D_mem_achievableRates2DFAP hlam hA))

/-- Uniqueness of the capacity-achieving output distribution for the zero-drift 2D FAP channel:
under `0 < λ ≤ A` and `additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A`, `μ` achieves
`C_{2D,FAP}(A, λ)` if and only if `additiveCauchyKernel1D lam ∘ₘ μ = Cauchy(0, A)`. -/
theorem capacity_2d_fap_achieving_output_iff {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) =
        ENNReal.ofReal (fapCapacity2D A lam) ↔
      additiveCauchyKernel1D lam ∘ₘ μ = cauchyMeasure 0 (NNReal.mk A (hlam.trans_le hA).le) := by
  have _ := isProbabilityMeasure_additiveCauchyKernel1D_comp hlam μ
  have hA_pos : 0 < A := hlam.trans_le hA
  obtain ⟨k, ⟨hlam_k, hk_A⟩, hfk⟩ := mem_feasibleUnion1D_iff.mp hμ
  have hk_pos : 0 < k := hlam.trans_le hlam_k
  obtain ⟨_, _, h_mom_k⟩ := mem_feasibleSet1D_iff.mp hfk
  have hdecomp := channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub hlam hk_pos μ
    (integrable_of_mem_feasibleSet1D hfk)
  rw [diffEntropy_cauchyMeasure 0 hlam] at hdecomp
  have hsum_log : fapCapacity2D A lam + Real.log (4 * Real.pi * lam) =
      Real.log (4 * Real.pi * A) := by
    rw [fapCapacity2D_def, Real.log_div hA_pos.ne' hlam.ne',
      Real.log_mul (by positivity : (4 * Real.pi) ≠ 0) hA_pos.ne',
      Real.log_mul (by positivity : (4 * Real.pi) ≠ 0) hlam.ne']
    ring
  constructor
  · intro hcap
    have hcap_ereal : (InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) : EReal) =
        (fapCapacity2D A lam : EReal) := by
      rw [hcap, fapCapacity2D_def,
        ereal_coe_ennreal_ofReal_of_nonneg (Real.log_nonneg ((one_le_div hlam).mpr hA))]
    rw [hdecomp, ereal_sub_eq_coe_iff_of_ne_bot_top, hsum_log] at hcap_ereal
    have hle_k := diffEntropy_le_of_integral_log_eq hk_pos (additiveCauchyKernel1D lam ∘ₘ μ) h_mom_k
    rw [hcap_ereal, EReal.coe_le_coe_iff] at hle_k
    have h4piA_le : 4 * Real.pi * A ≤ 4 * Real.pi * k :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hle_k
    have hk_eq_A : k = A := le_antisymm hk_A (le_of_mul_le_mul_left h4piA_le (by positivity))
    subst hk_eq_A
    exact (diffEntropy_eq_iff_cauchyMeasure hk_pos (additiveCauchyKernel1D lam ∘ₘ μ) h_mom_k).mp
      hcap_ereal
  · intro hout
    have h_mom_A : ∫ y : ℝ, Real.log (1 + (y / A) ^ 2) ∂(additiveCauchyKernel1D lam ∘ₘ μ) =
        2 * Real.log 2 := by
      rw [hout]; exact integral_log_one_add_sq_cauchyMeasure hA_pos
    have hent_eq : InformationTheory.diffEntropy (additiveCauchyKernel1D lam ∘ₘ μ) =
        (Real.log (4 * Real.pi * A) : EReal) :=
      (diffEntropy_eq_iff_cauchyMeasure hA_pos (additiveCauchyKernel1D lam ∘ₘ μ) h_mom_A).mpr hout
    rw [← hsum_log] at hent_eq
    have hsub := (ereal_sub_eq_coe_iff_of_ne_bot_top (a := InformationTheory.diffEntropy
      (additiveCauchyKernel1D lam ∘ₘ μ)) (b := Real.log (4 * Real.pi * lam))
      (c := fapCapacity2D A lam)).mpr hent_eq
    rw [← hdecomp] at hsub
    exact EReal.coe_ennreal_injective (hsub.trans
      (ereal_coe_ennreal_ofReal_of_nonneg (Real.log_nonneg ((one_le_div hlam).mpr hA))).symm)

/-- Uniqueness of the capacity-achieving input distribution for the zero-drift 2D FAP channel:
under `0 < λ ≤ A` and `additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A`, `μ` achieves
`C_{2D,FAP}(A, λ)` if and only if `μ = Cauchy(0, A - λ)`. -/
theorem capacity_2d_fap_achieving_iff {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) =
        ENNReal.ofReal (fapCapacity2D A lam) ↔
      μ = cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA)) := by
  rw [capacity_2d_fap_achieving_output_iff hlam hA μ hμ]
  constructor
  · intro hout
    rw [additiveCauchyKernel1D_comp_eq_conv hlam μ] at hout
    refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
    have hcf := congrFun (congrArg MeasureTheory.charFun hout) t
    rw [MeasureTheory.charFun_conv, TauCeti.Probability.charFun_cauchyMeasure,
      TauCeti.Probability.charFun_cauchyMeasure] at hcf
    rw [TauCeti.Probability.charFun_cauchyMeasure]
    refine mul_right_cancel₀
      (Complex.exp_ne_zero ((t : ℂ) * (0 : ℝ) * Complex.I -
        ((NNReal.mk lam hlam.le : ℝ) : ℂ) * |t|)) ?_
    rw [hcf, ← Complex.exp_add]
    congr 1; simp only [NNReal.coe_mk]; push_cast; ring
  · intro hμ_eq; rw [hμ_eq]; exact additiveCauchyKernel1D_comp_cauchyMeasure_sub hlam hA

/-! ### Part 2: Zero-Drift 3D FAP Channel Capacity -/

/-- Closed-form capacity `C_{3D,FAP}(A, λ) = 2 log (A / λ)` of the zero-drift 3D FAP channel. -/
def fapCapacity3D (A lam : ℝ) : ℝ := 2 * Real.log (A / lam)

/-- Definitional unfolding of `fapCapacity3D`. -/
theorem fapCapacity3D_def (A lam : ℝ) : fapCapacity3D A lam = 2 * Real.log (A / lam) := by
  unfold fapCapacity3D
  rfl

/-- Set of achievable mutual information rates `I(μ, κ_λ).toReal` over input probability
measures `μ` on `ℝ²` whose channel output lies in `feasibleUnion2D lam A`. -/
def achievableRates3DFAP (lam A : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
    additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A ∧
      r = (InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam)).toReal}

/-- Definitional unfolding of `achievableRates3DFAP`. -/
theorem achievableRates3DFAP_def (lam A : ℝ) :
    achievableRates3DFAP lam A =
      {r : ℝ | ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
        additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A ∧
          r = (InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam)).toReal} := by
  unfold achievableRates3DFAP
  rfl

/-- Membership characterization for `achievableRates3DFAP`. -/
theorem mem_achievableRates3DFAP_iff {lam A r : ℝ} :
    r ∈ achievableRates3DFAP lam A ↔
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
        additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A ∧
          r = (InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam)).toReal := by
  rw [achievableRates3DFAP_def]
  rfl

/-- Maximum differential entropy over the bivariate dispersion shell `feasibleSet2D k` (`k > 0`):
`⨆ μ ∈ feasibleSet2D k, relDiffEntropy volume μ = log (2 π e³ k²)`. -/
theorem iSup_relDiffEntropy_feasibleSet2D {k : ℝ} (hk : 0 < k) :
    (⨆ μ ∈ feasibleSet2D k, InformationTheory.relDiffEntropy volume μ) =
      (Real.log (2 * Real.pi * Real.exp 3 * k ^ 2) : EReal) := by
  refine le_antisymm
    (iSup₂_le fun μ hμ ↦ ?_)
    (le_iSup₂_of_le (TauCeti.Probability.multivariateTMeasure 0
        (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
      (bivariateIsoCauchy_mem_feasibleSet2D hk) (relDiffEntropy_bivariateIsoCauchy hk).ge)
  obtain ⟨_, hprob, h_mom⟩ := mem_feasibleSet2D_iff.mp hμ
  exact relDiffEntropy_le_of_integral_log_norm_sq_eq hk μ h_mom

/-- Maximum differential entropy over the feasible bivariate dispersion union
`feasibleUnion2D lam A` (`0 < λ ≤ A`):
`⨆ μ ∈ feasibleUnion2D lam A, relDiffEntropy volume μ = log (2 π e³ A²)`. -/
theorem iSup_relDiffEntropy_feasibleUnion2D {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    (⨆ μ ∈ feasibleUnion2D lam A, InformationTheory.relDiffEntropy volume μ) =
      (Real.log (2 * Real.pi * Real.exp 3 * A ^ 2) : EReal) := by
  refine le_antisymm
    (iSup₂_le fun μ hμ ↦ ?_)
    (le_iSup₂_of_le (TauCeti.Probability.multivariateTMeasure 0
        (A ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
      (bivariateIsoCauchy_mem_feasibleUnion2D hlam hA)
      (relDiffEntropy_bivariateIsoCauchy (hlam.trans_le hA)).ge)
  obtain ⟨k, ⟨hlam_k, hk_A⟩, hfk⟩ := mem_feasibleUnion2D_iff.mp hμ
  obtain ⟨hk_pos, hprob, h_mom⟩ := mem_feasibleSet2D_iff.mp hfk
  exact (relDiffEntropy_le_of_integral_log_norm_sq_eq hk_pos μ h_mom).trans
    (EReal.coe_le_coe_iff.mpr (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hk_pos.le hk_A 2) (by positivity))))

/-- Converse upper bound for the zero-drift 3D FAP channel: for `0 < λ` and every `μ` with
`additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A`,
`I(μ, κ_λ) ≤ ENNReal.ofReal (fapCapacity3D A lam)`. -/
theorem channelMutualInfo_additiveCauchy2D_le_of_mem_feasibleUnion2D {lam A : ℝ}
    (hlam : 0 < lam) {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) ≤
      ENNReal.ofReal (fapCapacity3D A lam) := by
  obtain ⟨k, ⟨hlam_k, hk_A⟩, hfk⟩ := mem_feasibleUnion2D_iff.mp hμ
  have hA : lam ≤ A := hlam_k.trans hk_A
  have hA_pos : 0 < A := hlam.trans_le hA
  have hdecomp := channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub hlam
    (hlam.trans_le hlam_k) μ (integrable_of_mem_feasibleSet2D hfk)
  have hsup : InformationTheory.relDiffEntropy volume (additiveCauchyKernel2D lam ∘ₘ μ) ≤
      (Real.log (2 * Real.pi * Real.exp 3 * A ^ 2) : EReal) :=
    (le_iSup₂_of_le (additiveCauchyKernel2D lam ∘ₘ μ) hμ le_rfl).trans_eq
      (iSup_relDiffEntropy_feasibleUnion2D hlam hA)
  rw [fapCapacity3D_def, ← ereal_coe_ennreal_le_coe_iff
      (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam).mpr hA))),
    hdecomp, relDiffEntropy_bivariateIsoCauchy hlam]
  refine (EReal.sub_le_sub hsup le_rfl).trans_eq ?_
  rw [← EReal.coe_sub, Real.log_div hA_pos.ne' hlam.ne',
    Real.log_mul (by positivity) (pow_pos hA_pos 2).ne',
    Real.log_mul (by positivity) (pow_pos hlam 2).ne', Real.log_pow, Real.log_pow]
  congr 1; ring

/-- Optimal attainment for the zero-drift 3D FAP channel: for `0 < λ ≤ A`,
`Cauchy₂(0, (A - λ)² I₂)` achieves `I(μ, κ_λ) = ENNReal.ofReal (fapCapacity3D A lam)`. -/
theorem channelMutualInfo_additiveCauchy2D_optimal {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    InformationTheory.channelMutualInfo
        (TauCeti.Probability.multivariateTMeasure 0
          ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
        (additiveCauchyKernel2D lam) = ENNReal.ofReal (fapCapacity3D A lam) := by
  let μ₀ := TauCeti.Probability.multivariateTMeasure 0
    ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg (A - lam)))
  have hA_pos : 0 < A := hlam.trans_le hA
  have hcomp := additiveCauchyKernel2D_comp_bivariateIsoCauchy_sub hlam hA
  have hmem := additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D hlam hA
  obtain ⟨k, ⟨hlam_k, _⟩, hfk⟩ := mem_feasibleUnion2D_iff.mp hmem
  have hdecomp := channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub hlam
    (hlam.trans_le hlam_k) μ₀ (integrable_of_mem_feasibleSet2D hfk)
  rw [hcomp, relDiffEntropy_bivariateIsoCauchy hA_pos, relDiffEntropy_bivariateIsoCauchy hlam,
    ← EReal.coe_sub] at hdecomp
  have hval : Real.log (2 * Real.pi * Real.exp 3 * A ^ 2) -
      Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2) = fapCapacity3D A lam := by
    rw [fapCapacity3D_def, Real.log_div hA_pos.ne' hlam.ne',
      Real.log_mul (by positivity) (pow_pos hA_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos hlam 2).ne', Real.log_pow, Real.log_pow]
    ring
  rw [hval] at hdecomp
  exact EReal.coe_ennreal_injective (hdecomp.trans
    (ereal_coe_ennreal_ofReal_of_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam).mpr hA)))).symm)

/-- Extended-nonnegative supremum formulation of the zero-drift 3D FAP channel capacity. -/
theorem iSup_channelMutualInfo_3d_fap {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    (⨆ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ)
      (_ : additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A),
      InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam)) =
      ENNReal.ofReal (fapCapacity3D A lam) := by
  refine le_antisymm
    (iSup₂_le fun μ _ ↦ iSup_le fun hμ ↦
      channelMutualInfo_additiveCauchy2D_le_of_mem_feasibleUnion2D hlam hμ) ?_
  have hprob₀ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg (A - lam)))
  refine le_iSup₂_of_le (TauCeti.Probability.multivariateTMeasure 0
    ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) hprob₀ ?_
  exact le_iSup_of_le (additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D hlam hA)
    (channelMutualInfo_additiveCauchy2D_optimal hlam hA).ge

private lemma fapCapacity3D_mem_achievableRates3DFAP {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    fapCapacity3D A lam ∈ achievableRates3DFAP lam A := by
  have hprob₀ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg (A - lam)))
  refine ⟨TauCeti.Probability.multivariateTMeasure 0
    ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1, hprob₀,
    additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D hlam hA, ?_⟩
  rw [channelMutualInfo_additiveCauchy2D_optimal hlam hA, ENNReal.toReal_ofReal]
  exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam).mpr hA))

private lemma le_fapCapacity3D_of_mem_achievableRates3DFAP {lam A r : ℝ} (hlam : 0 < lam)
    (hA : lam ≤ A) (hr : r ∈ achievableRates3DFAP lam A) : r ≤ fapCapacity3D A lam := by
  obtain ⟨μ, _, hμ, rfl⟩ := mem_achievableRates3DFAP_iff.mp hr
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam).mpr hA)))
    (channelMutualInfo_additiveCauchy2D_le_of_mem_feasibleUnion2D hlam hμ)

/-- For `0 < λ ≤ A`, `achievableRates3DFAP lam A` is nonempty. -/
theorem nonempty_achievableRates3DFAP {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    (achievableRates3DFAP lam A).Nonempty :=
  ⟨fapCapacity3D A lam, fapCapacity3D_mem_achievableRates3DFAP hlam hA⟩

/-- For `0 < λ ≤ A`, `achievableRates3DFAP lam A` is bounded above by `fapCapacity3D A lam`. -/
theorem bddAbove_achievableRates3DFAP {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    BddAbove (achievableRates3DFAP lam A) :=
  ⟨fapCapacity3D A lam, fun _ hr ↦ le_fapCapacity3D_of_mem_achievableRates3DFAP hlam hA hr⟩

/-- Capacity of the zero-drift 3D FAP channel: for `0 < λ ≤ A`,
`C_{3D,FAP}(A, λ) = 2 log (A / λ)`. -/
theorem capacity_3d_fap {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    sSup (achievableRates3DFAP lam A) = fapCapacity3D A lam :=
  le_antisymm
    (csSup_le (nonempty_achievableRates3DFAP hlam hA)
      fun _ hr ↦ le_fapCapacity3D_of_mem_achievableRates3DFAP hlam hA hr)
    (le_csSup (bddAbove_achievableRates3DFAP hlam hA)
      (fapCapacity3D_mem_achievableRates3DFAP hlam hA))

/-- Uniqueness of the capacity-achieving output distribution for the zero-drift 3D FAP channel:
under `0 < λ ≤ A` and `additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A`, `μ` achieves
`C_{3D,FAP}(A, λ)` if and only if `additiveCauchyKernel2D lam ∘ₘ μ = Cauchy₂(0, A² I₂)`. -/
theorem capacity_3d_fap_achieving_output_iff {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμ : additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) =
        ENNReal.ofReal (fapCapacity3D A lam) ↔
      additiveCauchyKernel2D lam ∘ₘ μ =
        TauCeti.Probability.multivariateTMeasure 0
          (A ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have _ := isProbabilityMeasure_additiveCauchyKernel2D_comp hlam μ
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg A))
  have hA_pos : 0 < A := hlam.trans_le hA
  obtain ⟨k, ⟨hlam_k, hk_A⟩, hfk⟩ := mem_feasibleUnion2D_iff.mp hμ
  have hk_pos : 0 < k := hlam.trans_le hlam_k
  obtain ⟨_, _, h_mom_k⟩ := mem_feasibleSet2D_iff.mp hfk
  have hdecomp := channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub hlam hk_pos μ
    (integrable_of_mem_feasibleSet2D hfk)
  rw [relDiffEntropy_bivariateIsoCauchy hlam] at hdecomp
  have hsum_log : fapCapacity3D A lam + Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2) =
      Real.log (2 * Real.pi * Real.exp 3 * A ^ 2) := by
    rw [fapCapacity3D_def, Real.log_div hA_pos.ne' hlam.ne',
      Real.log_mul (by positivity) (pow_pos hA_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos hlam 2).ne', Real.log_pow, Real.log_pow]
    ring
  constructor
  · intro hcap
    have hcap_ereal : (InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) : EReal) =
        (fapCapacity3D A lam : EReal) := by
      rw [hcap, fapCapacity3D_def, ereal_coe_ennreal_ofReal_of_nonneg
        (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam).mpr hA)))]
    rw [hdecomp, ereal_sub_eq_coe_iff_of_ne_bot_top, hsum_log] at hcap_ereal
    have hle_k := relDiffEntropy_le_of_integral_log_norm_sq_eq hk_pos
      (additiveCauchyKernel2D lam ∘ₘ μ) h_mom_k
    rw [hcap_ereal, EReal.coe_le_coe_iff] at hle_k
    have hconstA_le : 2 * Real.pi * Real.exp 3 * A ^ 2 ≤ 2 * Real.pi * Real.exp 3 * k ^ 2 :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hle_k
    have hA2_le_k2 : A ^ 2 ≤ k ^ 2 := le_of_mul_le_mul_left hconstA_le (by positivity)
    have hk_eq_A : k = A := le_antisymm hk_A (by nlinarith)
    subst hk_eq_A
    exact (relDiffEntropy_eq_iff_bivariateIsoCauchy hk_pos
      (additiveCauchyKernel2D lam ∘ₘ μ) h_mom_k).mp hcap_ereal
  · intro hout
    have h_mom_A : ∫ y : EuclideanSpace ℝ (Fin 2),
        Real.log (1 + ‖A⁻¹ • y‖ ^ 2) ∂(additiveCauchyKernel2D lam ∘ₘ μ) = 2 := by
      rw [hout]; exact integral_log_one_add_norm_sq_bivariateIsoCauchy hA_pos
    have hent_eq : InformationTheory.relDiffEntropy volume (additiveCauchyKernel2D lam ∘ₘ μ) =
        (Real.log (2 * Real.pi * Real.exp 3 * A ^ 2) : EReal) :=
      (relDiffEntropy_eq_iff_bivariateIsoCauchy hA_pos
        (additiveCauchyKernel2D lam ∘ₘ μ) h_mom_A).mpr hout
    rw [← hsum_log] at hent_eq
    have hsub := (ereal_sub_eq_coe_iff_of_ne_bot_top (a := InformationTheory.relDiffEntropy volume
      (additiveCauchyKernel2D lam ∘ₘ μ)) (b := Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2))
      (c := fapCapacity3D A lam)).mpr hent_eq
    rw [← hdecomp] at hsub
    exact EReal.coe_ennreal_injective (hsub.trans (ereal_coe_ennreal_ofReal_of_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam).mpr hA)))).symm)

/-- Uniqueness of the capacity-achieving input distribution for the zero-drift 3D FAP channel:
under `0 < λ ≤ A` and `additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A`, `μ` achieves
`C_{3D,FAP}(A, λ)` if and only if `μ = Cauchy₂(0, (A - λ)² I₂)`. -/
theorem capacity_3d_fap_achieving_iff {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμ : additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) =
        ENNReal.ofReal (fapCapacity3D A lam) ↔
      μ = TauCeti.Probability.multivariateTMeasure 0
        ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg lam))
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg (A - lam)))
  rw [capacity_3d_fap_achieving_output_iff hlam hA μ hμ]
  constructor
  · intro hout
    rw [additiveCauchyKernel2D_comp_eq_conv hlam μ] at hout
    refine Measure.ext_of_charFun (funext fun θ : EuclideanSpace ℝ (Fin 2) ↦ ?_)
    have hcf := congrFun (congrArg MeasureTheory.charFun hout) θ
    rw [MeasureTheory.charFun_conv, charFun_bivariateIsoCauchy 0 hlam.le θ,
      charFun_bivariateIsoCauchy 0 (hlam.trans_le hA).le θ] at hcf
    rw [charFun_bivariateIsoCauchy 0 (sub_nonneg.mpr hA) θ]
    refine mul_right_cancel₀
      (Complex.exp_ne_zero ((⟪θ, (0 : EuclideanSpace ℝ (Fin 2))⟫ : ℂ) * Complex.I -
        (lam : ℂ) * (‖θ‖ : ℂ))) ?_
    rw [hcf, ← Complex.exp_add]
    congr 1; simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    push_cast; ring
  · intro hμ_eq; rw [hμ_eq]; exact additiveCauchyKernel2D_comp_bivariateIsoCauchy_sub hlam hA

/-! ### Part 3: Gaussian Channel Capacity and Capacity Comparisons -/

/-- Closed-form capacity `C_G(σ, P) = (1 / 2) log ((σ² + P) / σ²)` of the scalar AWGN channel
`Y = X + N` with `N ~ 𝒩(0, σ²)` and `𝔼[X²] ≤ P`. -/
def gaussianCapacity (σ P : ℝ) : ℝ := (1 / 2) * Real.log ((σ ^ 2 + P) / σ ^ 2)

/-- Definitional unfolding of `gaussianCapacity`. -/
theorem gaussianCapacity_def (σ P : ℝ) :
    gaussianCapacity σ P = (1 / 2) * Real.log ((σ ^ 2 + P) / σ ^ 2) := by
  unfold gaussianCapacity
  rfl

/-- Markov transition kernel `x ↦ 𝒩(x, σ²)` of the AWGN channel for `σ > 0`, and `0` for `σ ≤ 0`. -/
def additiveGaussianKernel (σ : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  if 0 < σ then
    ProbabilityTheory.Kernel.mk
      (fun x : ℝ ↦ ProbabilityTheory.gaussianReal x (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (ProbabilityTheory.measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
  else 0

/-- Definitional unfolding of `additiveGaussianKernel`. -/
theorem additiveGaussianKernel_def (σ : ℝ) :
    additiveGaussianKernel σ =
      if 0 < σ then
        ProbabilityTheory.Kernel.mk
          (fun x : ℝ ↦ ProbabilityTheory.gaussianReal x (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
          (ProbabilityTheory.measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
      else 0 := by
  unfold additiveGaussianKernel
  rfl

/-- Evaluation of `additiveGaussianKernel σ` at `x : ℝ` when `0 < σ`. -/
theorem additiveGaussianKernel_apply {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    additiveGaussianKernel σ x =
      ProbabilityTheory.gaussianReal x (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rw [additiveGaussianKernel_def]; split_ifs; rfl

/-- For `0 < σ`, `additiveGaussianKernel σ` is a Markov kernel. -/
theorem isMarkovKernel_additiveGaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.IsMarkovKernel (additiveGaussianKernel σ) := by
  refine ⟨fun x ↦ ?_⟩; rw [additiveGaussianKernel_apply hσ x]; infer_instance

/-- Composing `additiveGaussianKernel σ` with `μ` yields `μ ∗ gaussianReal 0 ⟨σ², sq_nonneg σ⟩`. -/
theorem additiveGaussianKernel_comp_eq_conv {σ : ℝ} (hσ : 0 < σ) (μ : Measure ℝ) :
    additiveGaussianKernel σ ∘ₘ μ =
      μ ∗ ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_bind (additiveGaussianKernel σ).aemeasurable hf.aemeasurable,
    Measure.lintegral_conv hf]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveGaussianKernel_apply hσ x, ← zero_add x,
    ← ProbabilityTheory.gaussianReal_map_add_const x, lintegral_map hf (measurable_add_const x)]
  exact lintegral_congr fun y ↦ by simp [add_comm]

/-- Set of achievable mutual information rates `I(μ, κ_G).toReal` over input probability
measures `μ` on `ℝ` satisfying `∫ x, x² ∂μ ≤ P`. -/
def achievableRatesGaussian (σ P : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
    Integrable (fun x : ℝ ↦ x ^ 2) μ ∧ (∫ x : ℝ, x ^ 2 ∂μ ≤ P) ∧
      r = (InformationTheory.channelMutualInfo μ (additiveGaussianKernel σ)).toReal}

/-- Definitional unfolding of `achievableRatesGaussian`. -/
theorem achievableRatesGaussian_def (σ P : ℝ) :
    achievableRatesGaussian σ P =
      {r : ℝ | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        Integrable (fun x : ℝ ↦ x ^ 2) μ ∧ (∫ x : ℝ, x ^ 2 ∂μ ≤ P) ∧
          r = (InformationTheory.channelMutualInfo μ (additiveGaussianKernel σ)).toReal} := by
  unfold achievableRatesGaussian
  rfl

/-- Membership characterization for `achievableRatesGaussian`. -/
theorem mem_achievableRatesGaussian_iff {σ P r : ℝ} :
    r ∈ achievableRatesGaussian σ P ↔
      ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        Integrable (fun x : ℝ ↦ x ^ 2) μ ∧ (∫ x : ℝ, x ^ 2 ∂μ ≤ P) ∧
          r = (InformationTheory.channelMutualInfo μ (additiveGaussianKernel σ)).toReal := by
  rw [achievableRatesGaussian_def]
  rfl

private lemma gaussian_golden_identity {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    InformationTheory.channelMutualInfo μ (additiveGaussianKernel σ) +
      InformationTheory.klDiv (additiveGaussianKernel σ ∘ₘ μ)
        (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2 + P) (by positivity))) =
      ENNReal.ofReal (gaussianCapacity σ P +
        (2 * (σ ^ 2 + P))⁻¹ * ((∫ x : ℝ, x ^ 2 ∂μ) - P)) := by
  let v_σ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let v_tot : ℝ≥0 := NNReal.mk (σ ^ 2 + P) (by positivity)
  have hv_σ : v_σ ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have hv_tot : v_tot ≠ 0 := fun h ↦ (by positivity : 0 < σ ^ 2 + P).ne' (congrArg NNReal.toReal h)
  let κ := additiveGaussianKernel σ
  let ν := ProbabilityTheory.gaussianReal 0 v_tot
  have _ := isMarkovKernel_additiveGaussianKernel hσ
  rw [InformationTheory.channelMutualInfo_add_klDiv_comp μ κ ν]
  let c : ℝ := (2 * (σ ^ 2 + P))⁻¹
  have hpt : ∀ x : ℝ, InformationTheory.klDiv (κ x) ν =
      ENNReal.ofReal (gaussianCapacity σ P + c * (x ^ 2 - P)) := fun x ↦ by
    rw [additiveGaussianKernel_apply hσ x, InformationTheory.klDiv_gaussianReal x 0 hv_σ hv_tot]
    congr 1; simp only [v_σ, v_tot, NNReal.coe_mk, sub_zero, gaussianCapacity_def, c]
    field_simp [(by positivity : 0 < σ ^ 2 + P).ne']; ring
  have hnonneg : ∀ x : ℝ, 0 ≤ gaussianCapacity σ P + c * (x ^ 2 - P) := fun x ↦ by
    have heq : (InformationTheory.klDiv (ProbabilityTheory.gaussianReal x v_σ)
        (ProbabilityTheory.gaussianReal 0 v_tot)).toReal =
        gaussianCapacity σ P + c * (x ^ 2 - P) := by
      rw [InformationTheory.toReal_klDiv_gaussianReal x 0 hv_σ hv_tot]
      simp only [v_σ, v_tot, NNReal.coe_mk, sub_zero, gaussianCapacity_def, c]
      field_simp [(by positivity : 0 < σ ^ 2 + P).ne']; ring
    linarith [ENNReal.toReal_nonneg
      (a := InformationTheory.klDiv (ProbabilityTheory.gaussianReal x v_σ)
        (ProbabilityTheory.gaussianReal 0 v_tot))]
  have hint_fn : Integrable (fun x : ℝ ↦ gaussianCapacity σ P + c * (x ^ 2 - P)) μ :=
    (integrable_const _).add ((hint.sub (integrable_const P)).const_mul c)
  rw [lintegral_congr hpt,
    ← ofReal_integral_eq_lintegral_ofReal hint_fn (Filter.Eventually.of_forall hnonneg)]
  congr 1
  rw [integral_add (f := fun _ ↦ gaussianCapacity σ P) (g := fun x ↦ c * (x ^ 2 - P))
      (integrable_const _) ((hint.sub (integrable_const P)).const_mul c),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun _ ↦ P) hint (integrable_const P),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Converse upper bound for the scalar AWGN channel: for `σ > 0`, `P ≥ 0`, and any `μ` with
`∫ x, x² ∂μ ≤ P`, `I(μ, κ_G) ≤ ENNReal.ofReal (gaussianCapacity σ P)`. -/
theorem channelMutualInfo_additiveGaussian_le {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hpow : ∫ x : ℝ, x ^ 2 ∂μ ≤ P) :
    InformationTheory.channelMutualInfo μ (additiveGaussianKernel σ) ≤
      ENNReal.ofReal (gaussianCapacity σ P) := by
  refine (le_self_add.trans_eq (gaussian_golden_identity hσ hP μ hint)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hc_nonneg : 0 ≤ (2 * (σ ^ 2 + P))⁻¹ := by positivity
  nlinarith

/-- Optimal attainment for the scalar AWGN channel: for `σ > 0` and `P ≥ 0`, `𝒩(0, P)` achieves
`I(𝒩(0, P), κ_G) = ENNReal.ofReal (gaussianCapacity σ P)`. -/
theorem channelMutualInfo_additiveGaussian_optimal {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    InformationTheory.channelMutualInfo
        (ProbabilityTheory.gaussianReal 0 (NNReal.mk P hP))
        (additiveGaussianKernel σ) = ENNReal.ofReal (gaussianCapacity σ P) := by
  let μ₀ := ProbabilityTheory.gaussianReal 0 (NNReal.mk P hP)
  have hgolden := gaussian_golden_identity hσ hP μ₀
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hcomp : additiveGaussianKernel σ ∘ₘ μ₀ =
      ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2 + P) (by positivity)) := by
    rw [additiveGaussianKernel_comp_eq_conv hσ μ₀,
      ProbabilityTheory.gaussianReal_conv_gaussianReal, zero_add]
    congr 1; ext; simp [add_comm]
  have hsq : ∫ x : ℝ, x ^ 2 ∂μ₀ = P := by
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 (NNReal.mk P hP)]; simp
  rwa [hcomp, InformationTheory.klDiv_self, add_zero, hsq, sub_self, mul_zero, add_zero] at hgolden

private lemma gaussianCapacity_nonneg {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    0 ≤ gaussianCapacity σ P := by
  rw [gaussianCapacity_def]
  exact mul_nonneg (by norm_num)
    (Real.log_nonneg ((one_le_div (sq_pos_of_pos hσ)).mpr (by linarith)))

private lemma gaussianCapacity_mem_achievableRatesGaussian {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    gaussianCapacity σ P ∈ achievableRatesGaussian σ P := by
  refine ⟨ProbabilityTheory.gaussianReal 0 (NNReal.mk P hP), inferInstance,
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq, ?_, ?_⟩
  · rw [TauCeti.Probability.integral_sq_gaussianReal 0 (NNReal.mk P hP)]; simp
  · rw [channelMutualInfo_additiveGaussian_optimal hσ hP,
      ENNReal.toReal_ofReal (gaussianCapacity_nonneg hσ hP)]

private lemma le_gaussianCapacity_of_mem_achievableRatesGaussian {σ P r : ℝ} (hσ : 0 < σ)
    (hP : 0 ≤ P) (hr : r ∈ achievableRatesGaussian σ P) : r ≤ gaussianCapacity σ P := by
  obtain ⟨μ, _, hint, hpow, rfl⟩ := mem_achievableRatesGaussian_iff.mp hr
  exact ENNReal.toReal_le_of_le_ofReal (gaussianCapacity_nonneg hσ hP)
    (channelMutualInfo_additiveGaussian_le hσ hP hint hpow)

/-- For `σ > 0` and `P ≥ 0`, `achievableRatesGaussian σ P` is nonempty. -/
theorem nonempty_achievableRatesGaussian {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    (achievableRatesGaussian σ P).Nonempty :=
  ⟨gaussianCapacity σ P, gaussianCapacity_mem_achievableRatesGaussian hσ hP⟩

/-- For `σ > 0` and `P ≥ 0`, `achievableRatesGaussian σ P` is bounded above by
`gaussianCapacity σ P`. -/
theorem bddAbove_achievableRatesGaussian {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    BddAbove (achievableRatesGaussian σ P) :=
  ⟨gaussianCapacity σ P, fun _ hr ↦ le_gaussianCapacity_of_mem_achievableRatesGaussian hσ hP hr⟩

/-- Capacity of the scalar AWGN channel: for `σ > 0` and `P ≥ 0`,
`sSup (achievableRatesGaussian σ P) = (1 / 2) log ((σ² + P) / σ²)`. -/
theorem capacity_gaussian {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    sSup (achievableRatesGaussian σ P) = gaussianCapacity σ P :=
  le_antisymm
    (csSup_le (nonempty_achievableRatesGaussian hσ hP)
      fun _ hr ↦ le_gaussianCapacity_of_mem_achievableRatesGaussian hσ hP hr)
    (le_csSup (bddAbove_achievableRatesGaussian hσ hP)
      (gaussianCapacity_mem_achievableRatesGaussian hσ hP))

/-- Equality between the scalar AWGN capacity and the zero-drift 2D FAP capacity when `σ > 0`,
`P ≥ 0`, `A ≥ 0`, and `A² = σ² + P`. -/
theorem gaussianCapacity_eq_fapCapacity2D {σ P A : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (h : A ^ 2 = σ ^ 2 + P) :
    gaussianCapacity σ P = fapCapacity2D A σ := by
  have hA_pos : 0 < A := by nlinarith [sq_pos_of_pos hσ]
  rw [gaussianCapacity_def, fapCapacity2D_def, ← h, ← div_pow,
    ← Real.rpow_natCast (A / σ) 2, Real.log_rpow (div_pos hA_pos hσ)]
  ring

/-- Square-root parameterization `A = √(σ² + P)` (`σ > 0`, `P ≥ 0`) of
`gaussianCapacity_eq_fapCapacity2D`. -/
theorem gaussianCapacity_eq_fapCapacity2D_sqrt {σ P : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) :
    gaussianCapacity σ P = fapCapacity2D √(σ ^ 2 + P) σ :=
  gaussianCapacity_eq_fapCapacity2D hσ hP (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))

/-- Doubling identity relating the zero-drift 3D and 2D FAP channel capacities for `0 < λ ≤ A`:
`fapCapacity3D A lam = 2 * fapCapacity2D A lam`. -/
theorem fapCapacity3D_eq_two_mul_fapCapacity2D {A lam : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    fapCapacity3D A lam = 2 * fapCapacity2D A lam := by
  have hpos : 0 < A / lam := div_pos (hlam.trans_le hA) hlam
  rw [fapCapacity3D_def, fapCapacity2D_def, ← Real.log_rpow hpos 2]

/-! ### Part 4: Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain non-vacuity witness for the zero-drift 2D FAP channel at `λ = 1`, `A = 2`
with input `μ = Cauchy(0, 1)`. -/
theorem nonvacuity_witness_2d_fap :
    ∃ (lam A : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      0 < lam ∧ lam ≤ A ∧
        additiveCauchyKernel1D lam ∘ₘ μ ∈ feasibleUnion1D lam A ∧
        InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) =
          ENNReal.ofReal (fapCapacity2D A lam) ∧
        0 < fapCapacity2D A lam := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hsub : NNReal.mk ((2 : ℝ) - 1) (sub_nonneg.mpr h12) = (1 : ℝ≥0) := by ext; norm_num
  refine ⟨1, 2, cauchyMeasure 0 1, inferInstance, h1, h12, ?_, ?_, ?_⟩
  · simpa only [hsub] using additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D h1 h12
  · simpa only [hsub] using channelMutualInfo_additiveCauchy1D_optimal h1 h12
  · rw [fapCapacity2D_def, div_one]; exact Real.log_pos (by norm_num)

/-- Intended-domain non-vacuity witness for the zero-drift 3D FAP channel at `λ = 1`, `A = 2`
with input `μ = Cauchy₂(0, I₂)`. -/
theorem nonvacuity_witness_3d_fap :
    ∃ (lam A : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
      0 < lam ∧ lam ≤ A ∧
        additiveCauchyKernel2D lam ∘ₘ μ ∈ feasibleUnion2D lam A ∧
        InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) =
          ENNReal.ofReal (fapCapacity3D A lam) ∧
        0 < fapCapacity3D A lam := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  let μ₀ := TauCeti.Probability.multivariateTMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
  have hprob₀ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one Matrix.PosSemidef.one
  have hmat : ((2 : ℝ) - 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by norm_num
  refine ⟨1, 2, μ₀, hprob₀, h1, h12, ?_, ?_, ?_⟩
  · simpa only [μ₀, hmat] using
      additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D h1 h12
  · simpa only [μ₀, hmat] using channelMutualInfo_additiveCauchy2D_optimal h1 h12
  · rw [fapCapacity3D_def, div_one]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end Papers.arxiv_2201_11383

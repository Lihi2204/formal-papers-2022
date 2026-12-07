module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03004.SumRateTheorem
public import Papers.arxiv_2203_03004.SystemModel

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# IRS-Aided FDMA Benchmark: Achievable Rates, MRT Optimality, and Phase Updates

Formalization of Section V.A (`main.tex:720-804`) of
`arXiv:2203.03004v2`: FDMA achievable user and sum rates with mutual-information lower bounds,
MRT beamforming optimality (`mrtBeamformer_optimal_rate`), coordinate-wise IRS phase updates
(`fdmaPhaseCoordUpdate_isMax`), and the two Section V.A errata counterexamples
(`fdma_phase_surrogate_not_equiv_counterexample`, `fdma_phase_literal_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex PaperLib
open scoped BigOperators Matrix ComplexOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2203_03004

/-! ### 1. FDMA Mode Rates, Feasibility, and Achievable Rate Theorem -/

/-- Half-bandwidth achievable rate (bits per channel use) of a single FDMA user. -/
def fdmaUserRate {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2
    (1 + ‖chanInner h w‖ ^ 2 / ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq))

/-- Definitional unfolding of `fdmaUserRate`. -/
theorem fdmaUserRate_def {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    fdmaUserRate h w σh_sq σn_sq = (1 / 2 : ℝ) * Real.logb 2
      (1 + ‖chanInner h w‖ ^ 2 / ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq)) := (rfl)

/-- Nonnegativity of `fdmaUserRate`. -/
theorem fdmaUserRate_nonneg {N : ℕ} (h w : Fin N → ℂ) {σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) : 0 ≤ fdmaUserRate h w σh_sq σn_sq := by
  rw [fdmaUserRate_def]; have hw := vecNormSq_nonneg w
  exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))))

/-- Two-user achievable FDMA sum rate (bits per channel use). -/
def fdmaSumRate {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  fdmaUserRate h1 w1 σh_sq σn_sq + fdmaUserRate h2 w2 σh_sq σn_sq

/-- Definitional unfolding of `fdmaSumRate`. -/
theorem fdmaSumRate_def {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    fdmaSumRate h1 h2 w1 w2 σh_sq σn_sq =
      fdmaUserRate h1 w1 σh_sq σn_sq + fdmaUserRate h2 w2 σh_sq σn_sq := (rfl)

/-- Nonnegativity of `fdmaSumRate`. -/
theorem fdmaSumRate_nonneg {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) {σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) : 0 ≤ fdmaSumRate h1 h2 w1 w2 σh_sq σn_sq :=
  add_nonneg (fdmaUserRate_nonneg h1 w1 hσh hσn) (fdmaUserRate_nonneg h2 w2 hσh hσn)

/-- Bridge connecting `fdmaUserRate` to `InformationTheory.NomaChannel.omaRate`. -/
theorem fdmaUserRate_eq_omaRate {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    fdmaUserRate h w σh_sq σn_sq = InformationTheory.NomaChannel.omaRate 1 (chanInner h w)
      ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq) := by
  rw [fdmaUserRate_def, InformationTheory.NomaChannel.omaRate_def, Complex.normSq_eq_norm_sq,
    show 1 / ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq) * ‖chanInner h w‖ ^ 2 =
      ‖chanInner h w‖ ^ 2 / ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq) by ring]
  ring

/-- Bridge connecting `fdmaUserRate` to half of `InformationTheory.NomaChannel.nomaCleanRate`. -/
theorem fdmaUserRate_eq_half_nomaCleanRate {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    fdmaUserRate h w σh_sq σn_sq = InformationTheory.NomaChannel.nomaCleanRate 1 1 (chanInner h w)
      ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq) / 2 := by
  rw [fdmaUserRate_eq_omaRate, InformationTheory.NomaChannel.omaRate_eq_half_nomaCleanRate]

/-- Feasibility predicate for FDMA: shared `v ∈ continuousPhaseVec M` and `‖w1‖^2 + ‖w2‖^2 ≤ P`. -/
def IsFdmaFeasible {M N : ℕ} (P : ℝ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ) : Prop :=
  v ∈ continuousPhaseVec M ∧ vecNormSq w1 + vecNormSq w2 ≤ P

/-- Definitional unfolding of `IsFdmaFeasible`. -/
theorem isFdmaFeasible_def {M N : ℕ} (P : ℝ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ) :
    IsFdmaFeasible P v w1 w2 =
      (v ∈ continuousPhaseVec M ∧ vecNormSq w1 + vecNormSq w2 ≤ P) := (rfl)

/-- Membership characterization for `IsFdmaFeasible`. -/
theorem isFdmaFeasible_iff {M N : ℕ} (P : ℝ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ) :
    IsFdmaFeasible P v w1 w2 ↔ v ∈ continuousPhaseVec M ∧ vecNormSq w1 + vecNormSq w2 ≤ P :=
  Iff.rfl

section FdmaAchievableRate

private lemma hasLaw_chanInner_err {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {hTilde : Ω → Fin N → ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hh : HasLaw hTilde (effectiveErrorLaw N σ) P) (w : Fin N → ℂ) :
    HasLaw (fun ω ↦ chanInner (hTilde ω) w)
      (InformationTheory.complexGaussian1D 0 (σ * vecNormSq w)) P := by
  let L : Matrix Unit (Fin N) ℂ := Matrix.replicateRow Unit w
  have hh' : HasLaw hTilde
      (TauCeti.Probability.properComplexGaussianMeasure 0 (channelErrorCovMatrix N σ)) P := by
    rwa [effectiveErrorLaw_def] at hh
  have haff := hh'.affine_properComplexGaussianMeasure (posSemidef_channelErrorCovMatrix N hσ) L 0
  have hcov : L * channelErrorCovMatrix N σ * Lᴴ =
      Matrix.of (fun _ _ : Unit ↦ ((σ * vecNormSq w : ℝ) : ℂ)) := by
    ext ⟨⟩ ⟨⟩; simp only [L, channelErrorCovMatrix_def, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, vecNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hwn : w n * star (w n) = ((‖w n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hwn]; ring
  rw [show L *ᵥ (0 : Fin N → ℂ) + 0 = 0 by simp, hcov] at haff
  have hmap : HasLaw (fun z : Unit → ℂ ↦ z ())
      (InformationTheory.complexGaussian1D 0 (σ * vecNormSq w))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of (fun _ _ : Unit ↦ ((σ * vecNormSq w : ℝ) : ℂ)))) :=
    ⟨(measurable_pi_apply ()).aemeasurable, by
      rw [InformationTheory.complexGaussian1D_def]; congr 2⟩
  refine (hmap.comp haff).congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, add_zero, Matrix.mulVec, L, Matrix.replicateRow_apply,
    dotProduct, chanInner_def]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private lemma norm_sq_complex_add (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * Complex.re (a * star b) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma measurable_chanInner_loc {N : ℕ} (w : Fin N → ℂ) :
    Measurable fun h : Fin N → ℂ ↦ chanInner h w := by simp_rw [chanInner_def, dotProduct]; fun_prop

private lemma integral_cg_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (InformationTheory.complexGaussian1D 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h := hX.integral_comp aestronglyMeasurable_id
  change ∫ ω, X ω ∂P = ∫ z, z ∂InformationTheory.complexGaussian1D 0 v at h
  rw [h, InformationTheory.integral_id_complexGaussian1D]

private lemma integral_cg_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hv : 0 ≤ v) (hX : HasLaw X (InformationTheory.complexGaussian1D 0 v) P) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P = v := by
  have h := hX.integral_comp (continuous_norm.pow 2).aestronglyMeasurable
  change ∫ ω, ‖X ω‖ ^ 2 ∂P = ∫ z, ‖z‖ ^ 2 ∂InformationTheory.complexGaussian1D 0 v at h
  rw [h, InformationTheory.integral_norm_sq_complexGaussian1D hv]

private lemma fdma_noise_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (w : Fin N → ℂ) {σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) {s n : Ω → ℂ} {hTilde : Ω → Fin N → ℂ}
    (hs : HasLaw s (InformationTheory.complexGaussian1D 0 1) P)
    (hh : HasLaw hTilde (effectiveErrorLaw N (σh_sq / 2)) P)
    (hn_mem : MemLp n 2 P) (hn_mean : ∫ ω, n ω ∂P = 0)
    (hn_var : ∫ ω, ‖n ω - ∫ u, n u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq)
    (hInd_s : s ⟂ᵢ[P] (fun ω ↦ (hTilde ω, n ω))) (hInd_hn : hTilde ⟂ᵢ[P] n) :
    let Z : Ω → ℂ := fun ω ↦ chanInner (hTilde ω) w * s ω + n ω
    MemLp Z 2 P ∧ ∫ ω, s ω * star (Z ω) ∂P = 0 ∧
      ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ (1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq := by
  let hw : Ω → ℂ := fun ω ↦ chanInner (hTilde ω) w; let Z1 : Ω → ℂ := fun ω ↦ hw ω * s ω
  let Z : Ω → ℂ := fun ω ↦ Z1 ω + n ω
  have hhw_law := hasLaw_chanInner_err (div_nonneg hσh zero_le_two) hh w
  have hs_mem2 := hs.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hs_mem4 := hs.memLp (InformationTheory.memLp_id_complexGaussian1D 0 1 4 (by simp))
  have hhw_mem2 := hhw_law.memLp
    (InformationTheory.memLp_id_complexGaussian1D 0 (σh_sq / 2 * vecNormSq w) 2 (by simp))
  have hInd_sh : s ⟂ᵢ[P] hw :=
    (hInd_s.comp measurable_id measurable_fst).comp measurable_id (measurable_chanInner_loc w)
  have hInd_sn : s ⟂ᵢ[P] n := hInd_s.comp measurable_id measurable_snd
  have hs2 := (memLp_two_iff_integrable_sq_norm hs_mem2.aestronglyMeasurable).mp hs_mem2
  have hhw2 := (memLp_two_iff_integrable_sq_norm hhw_mem2.aestronglyMeasurable).mp hhw_mem2
  have hn2 := (memLp_two_iff_integrable_sq_norm hn_mem.aestronglyMeasurable).mp hn_mem
  have hZ1_sq : Integrable (fun ω ↦ ‖Z1 ω‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖Z1 ω‖ ^ 2) = fun ω ↦ ‖hw ω‖ ^ 2 * ‖s ω‖ ^ 2 from
      funext fun ω ↦ by rw [norm_mul, mul_pow]]
    exact (hInd_sh.symm.comp (continuous_norm.pow 2).measurable
      (continuous_norm.pow 2).measurable).integrable_mul hhw2 hs2
  have hZ1_mem : MemLp Z1 2 P := (memLp_two_iff_integrable_sq_norm
    (hhw_mem2.aestronglyMeasurable.mul hs_mem2.aestronglyMeasurable)).mpr hZ1_sq
  have hs_mean := integral_cg_zero hs; have hhw_mean := integral_cg_zero hhw_law
  have hs_var := integral_cg_sq zero_le_one hs
  have hhw_var :=
    integral_cg_sq (mul_nonneg (div_nonneg hσh zero_le_two) (vecNormSq_nonneg w)) hhw_law
  have hss : MemLp (fun ω ↦ s ω * star (s ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hs_mem2.aestronglyMeasurable.mul
      hs_mem2.star.aestronglyMeasurable)).mpr ((hs_mem4.integrable_norm_pow (by norm_num)).congr
        (.of_forall fun ω ↦ by
          dsimp only; rw [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star]; ring))
  have hs_Z1 : ∫ ω, s ω * star (Z1 ω) ∂P = 0 := by
    have hm := (hInd_sh.comp (measurable_id.mul continuous_star.measurable)
      continuous_star.measurable).integral_fun_mul_eq_mul_integral
        hss.aestronglyMeasurable hhw_mem2.star.aestronglyMeasurable
    change ∫ ω, (s ω * star (s ω)) * star (hw ω) ∂P =
      (∫ ω, s ω * star (s ω) ∂P) * ∫ ω, star (hw ω) ∂P at hm
    have hc : ∫ ω, star (hw ω) ∂P = 0 := by
      rw [Complex.star_def, integral_conj, hhw_mean, map_zero]
    rw [show (fun ω ↦ s ω * star (Z1 ω)) = fun ω ↦ (s ω * star (s ω)) * star (hw ω) by
      funext ω; dsimp only [Z1]; simp only [star_mul]; ring, hm, hc, mul_zero]
  have hs_n : ∫ ω, s ω * star (n ω) ∂P = 0 := by
    have hm := (hInd_sn.comp measurable_id
      continuous_star.measurable).integral_fun_mul_eq_mul_integral
        hs_mem2.aestronglyMeasurable hn_mem.star.aestronglyMeasurable
    change ∫ ω, s ω * star (n ω) ∂P = (∫ ω, s ω ∂P) * ∫ ω, star (n ω) ∂P at hm
    rw [hm, hs_mean, zero_mul]
  have hs_Z : ∫ ω, s ω * star (Z ω) ∂P = 0 := by
    have hi1 : Integrable (fun ω ↦ s ω * star (Z1 ω)) P := hs_mem2.integrable_mul hZ1_mem.star
    have hi2 : Integrable (fun ω ↦ s ω * star (n ω)) P := hs_mem2.integrable_mul hn_mem.star
    rw [show (fun ω ↦ s ω * star (Z ω)) = fun ω ↦ s ω * star (Z1 ω) + s ω * star (n ω) by
      funext ω; dsimp only [Z]; simp only [star_add]; ring, integral_add hi1 hi2, hs_Z1, hs_n,
      add_zero]
  have hZ1_n : ∫ ω, Z1 ω * star (n ω) ∂P = 0 := by
    have hprod_sq : Integrable (fun ω ↦ ‖hw ω * star (n ω)‖ ^ 2) P := by
      rw [show (fun ω ↦ ‖hw ω * star (n ω)‖ ^ 2) = fun ω ↦ ‖hw ω‖ ^ 2 * ‖n ω‖ ^ 2 by
        funext ω; rw [norm_mul, norm_star, mul_pow]]
      exact ((hInd_hn.comp (measurable_chanInner_loc w) measurable_id).comp
        (continuous_norm.pow 2).measurable
        (continuous_norm.pow 2).measurable).integrable_mul hhw2 hn2
    have hprod_mem : MemLp (fun ω ↦ hw ω * star (n ω)) 2 P := (memLp_two_iff_integrable_sq_norm
      (hhw_mem2.aestronglyMeasurable.mul hn_mem.star.aestronglyMeasurable)).mpr hprod_sq
    have hm := (hInd_s.comp measurable_id (((measurable_chanInner_loc w).comp measurable_fst).mul
      (continuous_star.measurable.comp measurable_snd))).integral_fun_mul_eq_mul_integral
      hs_mem2.aestronglyMeasurable hprod_mem.aestronglyMeasurable
    change ∫ ω, s ω * (hw ω * star (n ω)) ∂P =
      (∫ ω, s ω ∂P) * ∫ ω, hw ω * star (n ω) ∂P at hm
    rw [show (fun ω ↦ Z1 ω * star (n ω)) = fun ω ↦ s ω * (hw ω * star (n ω)) by
      funext ω; dsimp only [Z1]; ring, hm, hs_mean, zero_mul]
  have hZ1_var : ∫ ω, ‖Z1 ω‖ ^ 2 ∂P = (1 / 2) * σh_sq * vecNormSq w := by
    have hm := (hInd_sh.symm.comp (continuous_norm.pow 2).measurable
      (continuous_norm.pow 2).measurable).integral_fun_mul_eq_mul_integral
        hhw2.aestronglyMeasurable hs2.aestronglyMeasurable
    change ∫ ω, ‖hw ω‖ ^ 2 * ‖s ω‖ ^ 2 ∂P =
      (∫ ω, ‖hw ω‖ ^ 2 ∂P) * (∫ ω, ‖s ω‖ ^ 2 ∂P) at hm
    rw [show (fun ω ↦ ‖Z1 ω‖ ^ 2) = fun ω ↦ ‖hw ω‖ ^ 2 * ‖s ω‖ ^ 2 by
      funext ω; rw [norm_mul, mul_pow], hm, hhw_var, hs_var, mul_one]; ring
  have hcross_int : Integrable (fun ω ↦ Z1 ω * star (n ω)) P := hZ1_mem.integrable_mul hn_mem.star
  have hcross0 : ∫ ω, 2 * Complex.re (Z1 ω * star (n ω)) ∂P = 0 := by
    rw [integral_const_mul]; change 2 * ∫ ω, RCLike.re (Z1 ω * star (n ω)) ∂P = 0
    rw [integral_re hcross_int, hZ1_n, map_zero, mul_zero]
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ (1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq := by
    simp_rw [Z, norm_sq_complex_add]
    rw [integral_add (f := fun ω ↦ ‖Z1 ω‖ ^ 2 + ‖n ω‖ ^ 2) (hZ1_sq.add hn2)
        (by simpa only [RCLike.re_eq_complex_re] using hcross_int.re.const_mul 2),
      integral_add (f := fun ω ↦ ‖Z1 ω‖ ^ 2) hZ1_sq hn2, hZ1_var, hcross0, add_zero]
    linarith [show ∫ ω, ‖n ω‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq by
      simpa only [hn_mean, sub_zero] using hn_var]
  exact ⟨hZ1_mem.add hn_mem, hs_Z, hZ_var⟩

end FdmaAchievableRate

/-- **FDMA achievable user rate theorem**: `fdmaUserRate` is bounded above by half of the
mutual information (in bits) between `s` and the half-bandwidth observation `Y`. -/
theorem fdmaUserRate_le_half_mutualInfo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h w : Fin N → ℂ) {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq)
    {s n Y : Ω → ℂ} {hTilde : Ω → Fin N → ℂ}
    (hs : HasLaw s (InformationTheory.complexGaussian1D 0 1) P)
    (hh : HasLaw hTilde (effectiveErrorLaw N (σh_sq / 2)) P)
    (hn_mem : MemLp n 2 P) (hn_mean : ∫ ω, n ω ∂P = 0)
    (hn_var : ∫ ω, ‖n ω - ∫ u, n u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq)
    (hInd_s : s ⟂ᵢ[P] (fun ω ↦ (hTilde ω, n ω))) (hInd_hn : hTilde ⟂ᵢ[P] n)
    (hY : Y = fun ω ↦ chanInner h w * s ω + (chanInner (hTilde ω) w * s ω + n ω)) :
    ENNReal.ofReal (fdmaUserRate h w σh_sq σn_sq) ≤
      (1 / 2 : ℝ≥0∞) * (InformationTheory.mutualInfoRV s Y P / ENNReal.ofReal (Real.log 2)) := by
  let Γ : ℝ := (1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq
  have hΓ : 0 < Γ := by have hw := vecNormSq_nonneg w; positivity
  obtain ⟨hZ_mem, hXZ, hZ_var⟩ :=
    fdma_noise_properties w hσh hs hh hn_mem hn_mean hn_var hInd_s hInd_hn
  have hmed := medard_mutualInfoRV_bits_lower_bound zero_lt_one hΓ hs hY hZ_mem hXZ hZ_var
  rw [one_mul] at hmed
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  rw [fdmaUserRate_def, ENNReal.ofReal_mul (by norm_num), hhalf]
  exact mul_le_mul_of_nonneg_left hmed zero_le

/-- **FDMA achievable sum-rate theorem**: sum of both users' FDMA rates is bounded above by half
the sum of their mutual informations in bits. -/
theorem fdmaSumRate_le_half_mutualInfo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h1 h2 w1 w2 : Fin N → ℂ) {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq)
    {s1 s2 n1 n2 Y1 Y2 : Ω → ℂ} {hTilde1 hTilde2 : Ω → Fin N → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh1 : HasLaw hTilde1 (effectiveErrorLaw N (σh_sq / 2)) P)
    (hh2 : HasLaw hTilde2 (effectiveErrorLaw N (σh_sq / 2)) P)
    (hn1_mem : MemLp n1 2 P) (hn1_mean : ∫ ω, n1 ω ∂P = 0)
    (hn1_var : ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq)
    (hn2_mem : MemLp n2 2 P) (hn2_mean : ∫ ω, n2 ω ∂P = 0)
    (hn2_var : ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq)
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (hTilde1 ω, n1 ω))) (hInd_hn1 : hTilde1 ⟂ᵢ[P] n1)
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (hTilde2 ω, n2 ω))) (hInd_hn2 : hTilde2 ⟂ᵢ[P] n2)
    (hY1 : Y1 = fun ω ↦ chanInner h1 w1 * s1 ω + (chanInner (hTilde1 ω) w1 * s1 ω + n1 ω))
    (hY2 : Y2 = fun ω ↦ chanInner h2 w2 * s2 ω + (chanInner (hTilde2 ω) w2 * s2 ω + n2 ω)) :
    ENNReal.ofReal (fdmaSumRate h1 h2 w1 w2 σh_sq σn_sq) ≤
      (1 / 2 : ℝ≥0∞) * ((InformationTheory.mutualInfoRV s1 Y1 P +
        InformationTheory.mutualInfoRV s2 Y2 P) / ENNReal.ofReal (Real.log 2)) := by
  rw [fdmaSumRate_def, ENNReal.ofReal_add (fdmaUserRate_nonneg h1 w1 hσh hσn.le)
      (fdmaUserRate_nonneg h2 w2 hσh hσn.le), ENNReal.add_div, mul_add]
  exact add_le_add
    (fdmaUserRate_le_half_mutualInfo h1 w1 hσh hσn hs1 hh1 hn1_mem hn1_mean hn1_var
      hInd_s1 hInd_hn1 hY1)
    (fdmaUserRate_le_half_mutualInfo h2 w2 hσh hσn hs2 hh2 hn2_mem hn2_mean hn2_var
      hInd_s2 hInd_hn2 hY2)

/-- Non-vacuity witness showing `IsFdmaFeasible`, positive FDMA sum rate, and all hypotheses of
`fdmaSumRate_le_half_mutualInfo` hold jointly on a genuine product space (`M = 2, N = 2, P = 1`). -/
theorem exists_fdma_nontrivial_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (hAU1 hAU2 w1 w2 : Fin 2 → ℂ) (hIU1 hIU2 v : Fin 2 → ℂ) (GAI : Matrix (Fin 2) (Fin 2) ℂ)
      (σh_sq σn_sq : ℝ) (s1 s2 n1 n2 Y1 Y2 : Ω → ℂ) (hTilde1 hTilde2 : Ω → Fin 2 → ℂ),
      0 ≤ σh_sq ∧ 0 < σn_sq ∧ IsFdmaFeasible 1 v w1 w2 ∧
      HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P ∧
      HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P ∧
      HasLaw hTilde1 (effectiveErrorLaw 2 (σh_sq / 2)) P ∧
      HasLaw hTilde2 (effectiveErrorLaw 2 (σh_sq / 2)) P ∧
      MemLp n1 2 P ∧ ∫ ω, n1 ω ∂P = 0 ∧ ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq ∧
      MemLp n2 2 P ∧ ∫ ω, n2 ω ∂P = 0 ∧ ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq ∧
      (s1 ⟂ᵢ[P] (fun ω ↦ (hTilde1 ω, n1 ω))) ∧ (hTilde1 ⟂ᵢ[P] n1) ∧
      (s2 ⟂ᵢ[P] (fun ω ↦ (hTilde2 ω, n2 ω))) ∧ (hTilde2 ⟂ᵢ[P] n2) ∧
      let h1 := effectiveChannel hAU1 hIU1 GAI v; let h2 := effectiveChannel hAU2 hIU2 GAI v
      Y1 = (fun ω ↦ chanInner h1 w1 * s1 ω + (chanInner (hTilde1 ω) w1 * s1 ω + n1 ω)) ∧
      Y2 = (fun ω ↦ chanInner h2 w2 * s2 ω + (chanInner (hTilde2 ω) w2 * s2 ω + n2 ω)) ∧
      0 < fdmaSumRate h1 h2 w1 w2 σh_sq σn_sq ∧
      ENNReal.ofReal (fdmaSumRate h1 h2 w1 w2 σh_sq σn_sq) ≤ (1 / 2 : ℝ≥0∞) *
        ((InformationTheory.mutualInfoRV s1 Y1 P + InformationTheory.mutualInfoRV s2 Y2 P) /
          ENNReal.ofReal (Real.log 2)) := by
  let μs := InformationTheory.complexGaussian1D 0 1; let μh := effectiveErrorLaw 2 ((1 : ℝ) / 2)
  let μn := InformationTheory.complexGaussian1D 0 ((1 : ℝ) / 2)
  let μhn := μh.prod μn; let μu := μs.prod μhn
  let Ω := (ℂ × ((Fin 2 → ℂ) × ℂ)) × (ℂ × ((Fin 2 → ℂ) × ℂ))
  let P : Measure Ω := μu.prod μu; have hP : IsProbabilityMeasure P := inferInstance
  let s1 : Ω → ℂ := fun ω ↦ ω.1.1; let hTilde1 : Ω → Fin 2 → ℂ := fun ω ↦ ω.1.2.1
  let n1 : Ω → ℂ := fun ω ↦ ω.1.2.2; let s2 : Ω → ℂ := fun ω ↦ ω.2.1
  let hTilde2 : Ω → Fin 2 → ℂ := fun ω ↦ ω.2.2.1; let n2 : Ω → ℂ := fun ω ↦ ω.2.2.2
  let hAU1 : Fin 2 → ℂ := ![2, 0]; let hAU2 : Fin 2 → ℂ := ![1, 0]
  let hIU1 : Fin 2 → ℂ := ![1, 1]; let hIU2 : Fin 2 → ℂ := ![0, 0]
  let GAI : Matrix (Fin 2) (Fin 2) ℂ := 1; let v : Fin 2 → ℂ := ![1, 1]
  let w1 : Fin 2 → ℂ := ![(1 / 2 : ℂ), 0]; let w2 : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  let h1 := effectiveChannel hAU1 hIU1 GAI v; let h2 := effectiveChannel hAU2 hIU2 GAI v
  let Y1 : Ω → ℂ := fun ω ↦ chanInner h1 w1 * s1 ω + (chanInner (hTilde1 ω) w1 * s1 ω + n1 ω)
  let Y2 : Ω → ℂ := fun ω ↦ chanInner h2 w2 * s2 ω + (chanInner (hTilde2 ω) w2 * s2 ω + n2 ω)
  have hu1 : HasLaw (fun ω : Ω ↦ ω.1) μu P := measurePreserving_fst.hasLaw
  have hu2 : HasLaw (fun ω : Ω ↦ ω.2) μu P := measurePreserving_snd.hasLaw
  have hs1 : HasLaw s1 μs P := measurePreserving_fst.hasLaw.comp hu1
  have hhn1 : HasLaw (fun ω : Ω ↦ ω.1.2) μhn P := measurePreserving_snd.hasLaw.comp hu1
  have hh1 : HasLaw hTilde1 μh P := measurePreserving_fst.hasLaw.comp hhn1
  have hn1 : HasLaw n1 μn P := measurePreserving_snd.hasLaw.comp hhn1
  have hs2 : HasLaw s2 μs P := measurePreserving_fst.hasLaw.comp hu2
  have hhn2 : HasLaw (fun ω : Ω ↦ ω.2.2) μhn P := measurePreserving_snd.hasLaw.comp hu2
  have hh2 : HasLaw hTilde2 μh P := measurePreserving_fst.hasLaw.comp hhn2
  have hn2 : HasLaw n2 μn P := measurePreserving_snd.hasLaw.comp hhn2
  have hnoise : ∀ {n : Ω → ℂ}, HasLaw n μn P → MemLp n 2 P ∧ ∫ ω, n ω ∂P = 0 ∧
      ∫ ω, ‖n ω - ∫ u, n u ∂P‖ ^ 2 ∂P ≤ (1 / 2 : ℝ) * 1 := fun {n} hn ↦
    ⟨hn.memLp (InformationTheory.memLp_id_complexGaussian1D 0 (1 / 2) 2 (by simp)),
      integral_cg_zero hn, by simpa [integral_cg_zero hn] using
        (integral_cg_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) hn).le⟩
  obtain ⟨hn1_mem, hn1_mean, hn1_var⟩ := hnoise hn1
  obtain ⟨hn2_mem, hn2_mean, hn2_var⟩ := hnoise hn2
  have hv : v ∈ continuousPhaseVec 2 :=
    (mem_continuousPhaseVec_iff v).mpr fun m ↦ by fin_cases m <;> simp [v]
  have hpow : vecNormSq w1 + vecNormSq w2 ≤ 1 := by
    simp only [w1, w2, vecNormSq_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; norm_num
  have h1_val : chanInner h1 w1 = 3 / 2 := by
    simp only [h1, w1, hAU1, hIU1, GAI, v, chanInner_def, dotProduct, Fin.sum_univ_two,
      effectiveChannel_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, one_mul]; norm_num
  have hpos_sum : 0 < fdmaSumRate h1 h2 w1 w2 1 1 := by
    have hr1 : 0 < fdmaUserRate h1 w1 1 1 := by
      rw [fdmaUserRate_def, h1_val]; have hw1 := vecNormSq_nonneg w1
      have hden : 0 < (1 / 2) * 1 * vecNormSq w1 + (1 / 2) * 1 := by linarith
      have hn : (0 : ℝ) < ‖(3 / 2 : ℂ)‖ := by norm_num
      exact mul_pos (by norm_num) (Real.logb_pos one_lt_two (lt_add_of_pos_right 1 (by positivity)))
    rw [fdmaSumRate_def]; linarith [fdmaUserRate_nonneg h2 w2 zero_le_one zero_le_one]
  exact ⟨Ω, inferInstance, P, hP, hAU1, hAU2, w1, w2, hIU1, hIU2, v, GAI, 1, 1,
    s1, s2, n1, n2, Y1, Y2, hTilde1, hTilde2, zero_le_one, zero_lt_one, ⟨hv, hpow⟩,
    hs1, hs2, hh1, hh2, hn1_mem, hn1_mean, hn1_var, hn2_mem, hn2_mean, hn2_var,
    (indepFun_iff_hasLaw_prodMk_prod hs1 hhn1).mpr hu1,
    (indepFun_iff_hasLaw_prodMk_prod hh1 hn1).mpr hhn1,
    (indepFun_iff_hasLaw_prodMk_prod hs2 hhn2).mpr hu2,
    (indepFun_iff_hasLaw_prodMk_prod hh2 hn2).mpr hhn2, rfl, rfl, hpos_sum,
    fdmaSumRate_le_half_mutualInfo h1 h2 w1 w2 zero_le_one zero_lt_one hs1 hs2 hh1 hh2
      hn1_mem hn1_mean hn1_var hn2_mem hn2_mean hn2_var
      ((indepFun_iff_hasLaw_prodMk_prod hs1 hhn1).mpr hu1)
      ((indepFun_iff_hasLaw_prodMk_prod hh1 hn1).mpr hhn1)
      ((indepFun_iff_hasLaw_prodMk_prod hs2 hhn2).mpr hu2)
      ((indepFun_iff_hasLaw_prodMk_prod hh2 hn2).mpr hhn2) rfl rfl⟩

/-! ### 2. Maximum Ratio Transmission (MRT) Beamforming Optimality -/

/-- MRT beamformer `√P_k * h^H / ‖h‖` with unit-direction fallback when `h = 0`. -/
def mrtBeamformer {N : ℕ} (h : Fin N → ℂ) (P_k : ℝ) : Fin N → ℂ :=
  if h = 0 then fun n ↦ if n.val = 0 then ((Real.sqrt P_k : ℝ) : ℂ) else 0
  else fun n ↦ ((Real.sqrt (P_k / vecNormSq h) : ℝ) : ℂ) * star (h n)

/-- Definitional unfolding of `mrtBeamformer`. -/
theorem mrtBeamformer_def {N : ℕ} (h : Fin N → ℂ) (P_k : ℝ) :
    mrtBeamformer h P_k = if h = 0 then fun n ↦ if n.val = 0 then ((Real.sqrt P_k : ℝ) : ℂ) else 0
      else fun n ↦ ((Real.sqrt (P_k / vecNormSq h) : ℝ) : ℂ) * star (h n) := (rfl)

/-- For `0 < N` and `0 ≤ P_k`, the MRT beamformer achieves exact transmit power `P_k`. -/
theorem vecNormSq_mrtBeamformer {N : ℕ} (hN : 0 < N) (h : Fin N → ℂ) {P_k : ℝ} (hP : 0 ≤ P_k) :
    vecNormSq (mrtBeamformer h P_k) = P_k := by
  rw [mrtBeamformer_def, vecNormSq_def]; split_ifs with hh
  · let n0 : Fin N := ⟨0, hN⟩
    have hsum : ∑ n : Fin N, ‖if n.val = 0 then ((Real.sqrt P_k : ℝ) : ℂ) else 0‖ ^ 2 =
        ‖if n0.val = 0 then ((Real.sqrt P_k : ℝ) : ℂ) else 0‖ ^ 2 :=
      Finset.sum_eq_single n0 (fun n _ hn ↦ by
        simp [show n.val ≠ 0 from fun hv ↦ hn (Fin.ext hv)])
        (fun h0 ↦ absurd (Finset.mem_univ n0) h0)
    rw [hsum]; simp [n0, Complex.norm_real, Real.sq_sqrt hP]
  · have hpos : 0 < vecNormSq h :=
      lt_of_le_of_ne (vecNormSq_nonneg h) (Ne.symm (mt (vecNormSq_eq_zero_iff h).mp hh))
    have hterms : ∀ n : Fin N, ‖((Real.sqrt (P_k / vecNormSq h) : ℝ) : ℂ) * star (h n)‖ ^ 2 =
        (P_k / vecNormSq h) * ‖h n‖ ^ 2 := fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star,
        mul_pow, Real.sq_sqrt (div_nonneg hP hpos.le)]
    simp_rw [hterms, ← Finset.mul_sum, ← vecNormSq_def]; exact div_mul_cancel₀ P_k hpos.ne'

/-- Exact squared channel gain `‖chanInner h (mrtBeamformer h P_k)‖ ^ 2 = P_k * vecNormSq h`. -/
theorem norm_sq_chanInner_mrtBeamformer {N : ℕ} (h : Fin N → ℂ) {P_k : ℝ} (hP : 0 ≤ P_k) :
    ‖chanInner h (mrtBeamformer h P_k)‖ ^ 2 = P_k * vecNormSq h := by
  rw [mrtBeamformer_def]; split_ifs with hh
  · subst hh; simp [chanInner_def, dotProduct]
  · have hpos : 0 < vecNormSq h :=
      lt_of_le_of_ne (vecNormSq_nonneg h) (Ne.symm (mt (vecNormSq_eq_zero_iff h).mp hh))
    have hdot : chanInner h (fun n ↦ ((Real.sqrt (P_k / vecNormSq h) : ℝ) : ℂ) * star (h n)) =
        ((Real.sqrt (P_k / vecNormSq h) * vecNormSq h : ℝ) : ℂ) := by
      simp only [chanInner_def, dotProduct, vecNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hhn : h n * star (h n) = ((‖h n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hhn]; ring
    rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (div_nonneg hP hpos.le)]; field_simp [hpos.ne']

/-- Cauchy–Schwarz bound `‖chanInner h w‖ ^ 2 ≤ vecNormSq w * vecNormSq h`. -/
theorem norm_sq_chanInner_le_vecNormSq {N : ℕ} (h w : Fin N → ℂ) :
    ‖chanInner h w‖ ^ 2 ≤ vecNormSq w * vecNormSq h := by
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (star h)
  let y : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 w
  have hinner : @inner ℂ (EuclideanSpace ℂ (Fin N)) _ x y = chanInner h w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, chanInner_def]
    simp only [x, y, star_star]; exact dotProduct_comm w h
  have hcs : ‖chanInner h w‖ ≤ ‖x‖ * ‖y‖ := hinner ▸ norm_inner_le_norm x y
  have hx : ‖x‖ ^ 2 = vecNormSq h := by rw [← vecNormSq_eq_euclidean_norm_sq]; simp [vecNormSq_def]
  have hy : ‖y‖ ^ 2 = vecNormSq w := (vecNormSq_eq_euclidean_norm_sq w).symm
  have hcs2 : ‖chanInner h w‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg (chanInner h w), norm_nonneg x, norm_nonneg y]
  rwa [hx, hy] at hcs2

/-- Cauchy–Schwarz MRT upper bound `‖chanInner h w‖ ^ 2 ≤ P_k * vecNormSq h` when
`vecNormSq w ≤ P_k`. -/
theorem norm_sq_chanInner_le_mrtBeamformer {N : ℕ} (h w : Fin N → ℂ) {P_k : ℝ}
    (hw : vecNormSq w ≤ P_k) : ‖chanInner h w‖ ^ 2 ≤ P_k * vecNormSq h :=
  (norm_sq_chanInner_le_vecNormSq h w).trans (mul_le_mul_of_nonneg_right hw (vecNormSq_nonneg h))

/-- Single-user FDMA rate as a function of channel gain `g = ‖h‖^2` and power `p` under MRT. -/
def fdmaPowerTerm (g σh_sq σn_sq p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + p * g / ((1 / 2) * p * σh_sq + (1 / 2) * σn_sq))

/-- Definitional unfolding of `fdmaPowerTerm`. -/
theorem fdmaPowerTerm_def (g σh_sq σn_sq p : ℝ) : fdmaPowerTerm g σh_sq σn_sq p =
    (1 / 2 : ℝ) * Real.logb 2 (1 + p * g / ((1 / 2) * p * σh_sq + (1 / 2) * σn_sq)) := (rfl)

/-- Two-user FDMA sum-rate objective after substituting optimal MRT beamformers. -/
def fdmaPowerObj (g1 g2 σh_sq σn_sq p1 p2 : ℝ) : ℝ :=
  fdmaPowerTerm g1 σh_sq σn_sq p1 + fdmaPowerTerm g2 σh_sq σn_sq p2

/-- Definitional unfolding of `fdmaPowerObj`. -/
theorem fdmaPowerObj_def (g1 g2 σh_sq σn_sq p1 p2 : ℝ) : fdmaPowerObj g1 g2 σh_sq σn_sq p1 p2 =
    fdmaPowerTerm g1 σh_sq σn_sq p1 + fdmaPowerTerm g2 σh_sq σn_sq p2 := (rfl)

/-- Exact evaluation of `fdmaUserRate` at `mrtBeamformer h P_k`. -/
theorem fdmaUserRate_mrtBeamformer {N : ℕ} (hN : 0 < N) (h : Fin N → ℂ) (σh_sq σn_sq : ℝ)
    {P_k : ℝ} (hP : 0 ≤ P_k) :
    fdmaUserRate h (mrtBeamformer h P_k) σh_sq σn_sq =
      fdmaPowerTerm (vecNormSq h) σh_sq σn_sq P_k := by
  rw [fdmaUserRate_def, fdmaPowerTerm_def, norm_sq_chanInner_mrtBeamformer h hP,
    vecNormSq_mrtBeamformer hN h hP]; ring_nf

/-- **MRT beamforming optimality**: `mrtBeamformer h P_k` maximizes `fdmaUserRate` over
`vecNormSq w = P_k`. -/
theorem mrtBeamformer_optimal_rate {N : ℕ} (hN : 0 < N) (h w : Fin N → ℂ) {P_k σh_sq σn_sq : ℝ}
    (hP : 0 ≤ P_k) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hw : vecNormSq w = P_k) :
    fdmaUserRate h w σh_sq σn_sq ≤ fdmaUserRate h (mrtBeamformer h P_k) σh_sq σn_sq := by
  rw [fdmaUserRate_def, fdmaUserRate_def, hw, vecNormSq_mrtBeamformer hN h hP,
    norm_sq_chanInner_mrtBeamformer h hP]
  have hden : 0 < (1 / 2) * σh_sq * P_k + (1 / 2) * σn_sq := by positivity
  have hle := norm_sq_chanInner_le_mrtBeamformer h w hw.le
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right hle hden.le))) (by norm_num)

/-- Exact evaluation of `fdmaSumRate` with MRT beamformers. -/
theorem fdmaSumRate_mrtBeamformer {N : ℕ} (hN : 0 < N) (h1 h2 : Fin N → ℂ) (σh_sq σn_sq : ℝ)
    {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    fdmaSumRate h1 h2 (mrtBeamformer h1 p1) (mrtBeamformer h2 p2) σh_sq σn_sq =
      fdmaPowerObj (vecNormSq h1) (vecNormSq h2) σh_sq σn_sq p1 p2 := by
  rw [fdmaSumRate_def, fdmaPowerObj_def, fdmaUserRate_mrtBeamformer hN h1 σh_sq σn_sq hp1,
    fdmaUserRate_mrtBeamformer hN h2 σh_sq σn_sq hp2]

/-! ### 3. FDMA IRS Phase Update: Surrogate Non-Equivalence, Weight Erratum, and Repair -/

/-- Weighted channel-norm surrogate `P1 * ‖h1(v)‖^2 + P2 * ‖h2(v)‖^2` (`main.tex:790`). -/
def fdmaPhaseSurrogate {M N : ℕ} (P1 P2 : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) : ℝ :=
  P1 * vecNormSq (effectiveChannel hAU1 hIU1 GAI v) +
    P2 * vecNormSq (effectiveChannel hAU2 hIU2 GAI v)

/-- Definitional unfolding of `fdmaPhaseSurrogate`. -/
theorem fdmaPhaseSurrogate_def {M N : ℕ} (P1 P2 : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    fdmaPhaseSurrogate P1 P2 hAU1 hAU2 hIU1 hIU2 GAI v =
      P1 * vecNormSq (effectiveChannel hAU1 hIU1 GAI v) +
        P2 * vecNormSq (effectiveChannel hAU2 hIU2 GAI v) := (rfl)

/-- **Erratum 1 (`main.tex:787-794`)**: Maximizing `fdmaPhaseSurrogate` does NOT preserve the
maximizer of `fdmaPowerObj`: for `M = 1, N = 1, P1 = P2 = 1, σh_sq = σn_sq = 1, hAU1 = ![3],
hAU2 = ![-1], hIU1 = hIU2 = ![1], GAI = 1`, `![1]` maximizes `fdmaPhaseSurrogate` over
`continuousPhaseVec 1` while `![-1]` achieves strictly larger `fdmaPowerObj`. -/
theorem fdma_phase_surrogate_not_equiv_counterexample :
    let hAU1 : Fin 1 → ℂ := ![3]; let hAU2 : Fin 1 → ℂ := ![-1]
    let hIU1 : Fin 1 → ℂ := ![1]; let hIU2 : Fin 1 → ℂ := ![1]
    let GAI : Matrix (Fin 1) (Fin 1) ℂ := 1
    let vOpt : Fin 1 → ℂ := ![1]; let vAlt : Fin 1 → ℂ := ![-1]
    vOpt ∈ continuousPhaseVec 1 ∧ vAlt ∈ continuousPhaseVec 1 ∧
      (∀ v ∈ continuousPhaseVec 1, fdmaPhaseSurrogate 1 1 hAU1 hAU2 hIU1 hIU2 GAI v ≤
        fdmaPhaseSurrogate 1 1 hAU1 hAU2 hIU1 hIU2 GAI vOpt) ∧
      fdmaPowerObj (vecNormSq (effectiveChannel hAU1 hIU1 GAI vOpt))
          (vecNormSq (effectiveChannel hAU2 hIU2 GAI vOpt)) 1 1 1 1 <
        fdmaPowerObj (vecNormSq (effectiveChannel hAU1 hIU1 GAI vAlt))
          (vecNormSq (effectiveChannel hAU2 hIU2 GAI vAlt)) 1 1 1 1 := by
  intro hAU1 hAU2 hIU1 hIU2 GAI vOpt vAlt
  have hvOpt : vOpt ∈ continuousPhaseVec 1 :=
    (mem_continuousPhaseVec_iff vOpt).mpr fun m ↦ by fin_cases m; simp [vOpt]
  have hvAlt : vAlt ∈ continuousPhaseVec 1 :=
    (mem_continuousPhaseVec_iff vAlt).mpr fun m ↦ by fin_cases m; simp [vAlt]
  have hmax : ∀ v ∈ continuousPhaseVec 1, fdmaPhaseSurrogate 1 1 hAU1 hAU2 hIU1 hIU2 GAI v ≤
      fdmaPhaseSurrogate 1 1 hAU1 hAU2 hIU1 hIU2 GAI vOpt := fun v hv ↦ by
    have hv0 : ‖v 0‖ = 1 := (mem_continuousPhaseVec_iff v).mp hv 0
    have hns : (v 0).re ^ 2 + (v 0).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv0, one_pow]
    have hre : (v 0).re ≤ 1 := (Complex.re_le_norm (v 0)).trans_eq hv0
    have hev : fdmaPhaseSurrogate 1 1 hAU1 hAU2 hIU1 hIU2 GAI v = 12 + 4 * (v 0).re := by
      simp only [fdmaPhaseSurrogate_def, one_mul, vecNormSq_def, Fin.sum_univ_one,
        effectiveChannel_apply, hAU1, hAU2, hIU1, hIU2, GAI, Matrix.one_apply, ↓reduceIte,
        Matrix.cons_val_zero, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im]
      norm_num; nlinarith [hns]
    have hopt : fdmaPhaseSurrogate 1 1 hAU1 hAU2 hIU1 hIU2 GAI vOpt = 16 := by
      simp [fdmaPhaseSurrogate_def, vecNormSq_def, effectiveChannel_apply, hAU1, hAU2, hIU1,
        hIU2, GAI, vOpt]; norm_num
    rw [hev, hopt]; linarith
  have hg1O : vecNormSq (effectiveChannel hAU1 hIU1 GAI vOpt) = 16 := by
    simp [vecNormSq_def, effectiveChannel_apply, hAU1, hIU1, GAI, vOpt]; norm_num
  have hg2O : vecNormSq (effectiveChannel hAU2 hIU2 GAI vOpt) = 0 := by
    simp [vecNormSq_def, effectiveChannel_apply, hAU2, hIU2, GAI, vOpt]
  have hg1A : vecNormSq (effectiveChannel hAU1 hIU1 GAI vAlt) = 4 := by
    simp [vecNormSq_def, effectiveChannel_apply, hAU1, hIU1, GAI, vAlt]; norm_num
  have hg2A : vecNormSq (effectiveChannel hAU2 hIU2 GAI vAlt) = 4 := by
    simp [vecNormSq_def, effectiveChannel_apply, hAU2, hIU2, GAI, vAlt]; norm_num
  refine ⟨hvOpt, hvAlt, hmax, ?_⟩
  simp only [hg1O, hg2O, hg1A, hg2A, fdmaPowerObj_def, fdmaPowerTerm_def]
  have hlog : Real.logb 2 5 + Real.logb 2 5 = Real.logb 2 25 := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hlt : Real.logb 2 17 < Real.logb 2 25 :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  norm_num; linarith [hlog, hlt]

/-- Coordinate-wise numerator `∑_{j ≠ k} v_j a_{jk} + c_k` for Hermitian maximization. -/
def fdmaCoordB {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) : ℂ :=
  (∑ j ∈ Finset.univ.erase k, v j * A j k) + c k

/-- Definitional unfolding of `fdmaCoordB`. -/
theorem fdmaCoordB_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) :
    fdmaCoordB A c v k = (∑ j ∈ Finset.univ.erase k, v j * A j k) + c k := (rfl)

/-- Unweighted literal matrix `A = Hc1 Hc1^H + Hc2 Hc2^H` (`main.tex:801`). -/
def fdmaMatALit {M N : ℕ} (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Hc1 * Hc1ᴴ + Hc2 * Hc2ᴴ

/-- Definitional unfolding of `fdmaMatALit`. -/
theorem fdmaMatALit_def {M N : ℕ} (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) :
    fdmaMatALit Hc1 Hc2 = Hc1 * Hc1ᴴ + Hc2 * Hc2ᴴ := (rfl)

/-- Unweighted literal vector `c = hAU1 Hc1^H + hAU2 Hc2^H` (`main.tex:801`). -/
def fdmaVecCLit {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) :
    Fin M → ℂ := hAU1 ᵥ* Hc1ᴴ + hAU2 ᵥ* Hc2ᴴ

/-- Definitional unfolding of `fdmaVecCLit`. -/
theorem fdmaVecCLit_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) :
    fdmaVecCLit hAU1 hAU2 Hc1 Hc2 = hAU1 ᵥ* Hc1ᴴ + hAU2 ᵥ* Hc2ᴴ := (rfl)

/-- Literal unweighted coordinate update (`main.tex:801-803`). -/
def fdmaPhaseUpdateLit {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ)
    (v : Fin M → ℂ) (k : Fin M) : Fin M → ℂ :=
  let b := fdmaCoordB (fdmaMatALit Hc1 Hc2) (fdmaVecCLit hAU1 hAU2 Hc1 Hc2) v k
  Function.update v k (if b = 0 then v k else b / (‖b‖ : ℂ))

/-- Definitional unfolding of `fdmaPhaseUpdateLit`. -/
theorem fdmaPhaseUpdateLit_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ)
    (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (k : Fin M) :
    fdmaPhaseUpdateLit hAU1 hAU2 Hc1 Hc2 v k =
      let b := fdmaCoordB (fdmaMatALit Hc1 Hc2) (fdmaVecCLit hAU1 hAU2 Hc1 Hc2) v k
      Function.update v k (if b = 0 then v k else b / (‖b‖ : ℂ)) := (rfl)

/-- Repaired power-weighted Hermitian matrix `A = P1 Hc1 Hc1^H + P2 Hc2 Hc2^H`. -/
def fdmaMatA {M N : ℕ} (P1 P2 : ℝ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin M) ℂ := (P1 : ℂ) • (Hc1 * Hc1ᴴ) + (P2 : ℂ) • (Hc2 * Hc2ᴴ)

/-- Definitional unfolding of `fdmaMatA`. -/
theorem fdmaMatA_def {M N : ℕ} (P1 P2 : ℝ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) :
    fdmaMatA P1 P2 Hc1 Hc2 = (P1 : ℂ) • (Hc1 * Hc1ᴴ) + (P2 : ℂ) • (Hc2 * Hc2ᴴ) := (rfl)

/-- `fdmaMatA` is Hermitian for all real weights `P1, P2`. -/
theorem fdmaMatA_conjTranspose {M N : ℕ} (P1 P2 : ℝ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) :
    (fdmaMatA P1 P2 Hc1 Hc2)ᴴ = fdmaMatA P1 P2 Hc1 Hc2 := by
  rw [fdmaMatA_def]
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]

/-- Repaired power-weighted vector `c = P1 hAU1 Hc1^H + P2 hAU2 Hc2^H`. -/
def fdmaVecC {M N : ℕ} (P1 P2 : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) : Fin M → ℂ :=
  (P1 : ℂ) • (hAU1 ᵥ* Hc1ᴴ) + (P2 : ℂ) • (hAU2 ᵥ* Hc2ᴴ)

/-- Definitional unfolding of `fdmaVecC`. -/
theorem fdmaVecC_def {M N : ℕ} (P1 P2 : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) : fdmaVecC P1 P2 hAU1 hAU2 Hc1 Hc2 =
      (P1 : ℂ) • (hAU1 ᵥ* Hc1ᴴ) + (P2 : ℂ) • (hAU2 ᵥ* Hc2ᴴ) := (rfl)

/-- Coordinate-wise unit-modulus phase maximization step for `Re(v A v^H) + 2 Re(c v^H)`. -/
def fdmaPhaseCoordUpdate {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) :
    Fin M → ℂ :=
  let b := fdmaCoordB A c v k; Function.update v k (if b = 0 then v k else b / (‖b‖ : ℂ))

/-- Definitional unfolding of `fdmaPhaseCoordUpdate`. -/
theorem fdmaPhaseCoordUpdate_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ)
    (k : Fin M) : fdmaPhaseCoordUpdate A c v k =
      let b := fdmaCoordB A c v k; Function.update v k (if b = 0 then v k else b / (‖b‖ : ℂ)) :=
  (rfl)

/-- `fdmaPhaseCoordUpdate` preserves `continuousPhaseVec M`. -/
theorem fdmaPhaseCoordUpdate_mem_continuousPhaseVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (c v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M) (k : Fin M) :
    fdmaPhaseCoordUpdate A c v k ∈ continuousPhaseVec M := by
  rw [mem_continuousPhaseVec_iff] at hv ⊢; intro m; rw [fdmaPhaseCoordUpdate_def]
  by_cases hm : m = k
  · subst hm; simp only [Function.update_self]; split_ifs with hb
    · exact hv m
    · have hp : 0 < ‖fdmaCoordB A c v m‖ := norm_pos_iff.mpr hb
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  · simp only [Function.update_of_ne hm]; exact hv m

/-- Exact single-user quadratic identity `‖hAU + v Hc‖^2 = ‖hAU‖^2 + Re(v (Hc Hc^H) v^H) +
2 Re(hAU Hc^H v^H)`. -/
theorem single_user_phase_quad {M N : ℕ} (hAU : Fin N → ℂ)
    (Hc : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    vecNormSq (hAU + v ᵥ* Hc) = vecNormSq hAU + ((v ᵥ* (Hc * Hcᴴ)) ⬝ᵥ star v).re +
      2 * ((hAU ᵥ* Hcᴴ) ⬝ᵥ star v).re := by
  have h1 : ((v ᵥ* (Hc * Hcᴴ)) ⬝ᵥ star v).re = vecNormSq (v ᵥ* Hc) := by
    have hmul : (v ᵥ* (Hc * Hcᴴ)) ⬝ᵥ star v =
        ∑ n : Fin N, ((v ᵥ* Hc) n) * star ((v ᵥ* Hc) n) := by
      simp only [dotProduct, Matrix.vecMul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      trans ∑ m₂ : Fin M, ∑ n : Fin N, ∑ m₁ : Fin M,
          (v m₁ * Hc m₁ n) * (star (Hc m₂ n) * star (v m₂))
      · refine Finset.sum_congr rfl fun m₂ _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ by ring
      · rw [Finset.sum_comm]
    rw [hmul, Complex.re_sum, vecNormSq_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h2 : ((hAU ᵥ* Hcᴴ) ⬝ᵥ star v).re = ∑ n : Fin N, (hAU n * star ((v ᵥ* Hc) n)).re := by
    have hmul : (hAU ᵥ* Hcᴴ) ⬝ᵥ star v = ∑ n : Fin N, hAU n * star ((v ᵥ* Hc) n) := by
      simp only [dotProduct, Matrix.vecMul, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hmul, Complex.re_sum]
  rw [h1, h2, vecNormSq_def, vecNormSq_def, vecNormSq_def]
  simp only [Pi.add_apply, norm_sq_complex_add, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact quadratic identity connecting `fdmaPhaseSurrogate` to `(fdmaMatA, fdmaVecC)`. -/
theorem fdma_phase_quadratic_equiv {M N : ℕ} (P1 P2 : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    let Hc1 := cascadedChannel hIU1 GAI; let Hc2 := cascadedChannel hIU2 GAI
    fdmaPhaseSurrogate P1 P2 hAU1 hAU2 hIU1 hIU2 GAI v =
      (P1 * vecNormSq hAU1 + P2 * vecNormSq hAU2) +
        ((v ᵥ* fdmaMatA P1 P2 Hc1 Hc2) ⬝ᵥ star v).re +
        2 * (fdmaVecC P1 P2 hAU1 hAU2 Hc1 Hc2 ⬝ᵥ star v).re := by
  rw [fdmaPhaseSurrogate_def, effectiveChannel_def, effectiveChannel_def]
  change P1 * vecNormSq (hAU1 + v ᵥ* cascadedChannel hIU1 GAI) +
      P2 * vecNormSq (hAU2 + v ᵥ* cascadedChannel hIU2 GAI) = _
  rw [single_user_phase_quad, single_user_phase_quad]
  simp only [fdmaMatA_def, fdmaVecC_def, Matrix.vecMul_add, Matrix.vecMul_smul,
    add_dotProduct, smul_dotProduct, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]; ring

/-- Coordinate-wise expansion of `Re(v A v^H) + 2 Re(c v^H)` for Hermitian `A`. -/
theorem fdma_v_coord_quad {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : Aᴴ = A)
    (c v : Fin M → ℂ) (k : Fin M) (θ : ℂ) :
    let v0 := Function.update v k 0; let v' := Function.update v k θ
    ((v' ᵥ* A) ⬝ᵥ star v').re + 2 * (c ⬝ᵥ star v').re =
      ‖θ‖ ^ 2 * (A k k).re + 2 * (fdmaCoordB A c v k * star θ).re +
        (((v0 ᵥ* A) ⬝ᵥ star v0).re + 2 * (c ⬝ᵥ star v0).re) := by
  intro v0 v'
  have hv' : v' = v0 + Pi.single k θ := by ext i; by_cases hi : i = k <;> simp [v', v0, hi]
  have hs : star (Pi.single k θ : Fin M → ℂ) = Pi.single k (star θ) := by
    ext i; by_cases hi : i = k <;> simp [hi]
  have hrow : Pi.single k θ ᵥ* A = fun j ↦ θ * A k j := by
    ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hv0_sum : ∑ i : Fin M, v0 i * A i k = ∑ i ∈ Finset.univ.erase k, v i * A i k := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ v0 i * A i k) (Finset.mem_univ k)
    rw [show v0 k * A k k = 0 by simp [v0], zero_add] at hsplit
    rw [← hsplit]; exact Finset.sum_congr rfl fun i hi ↦ by simp [v0, Finset.ne_of_mem_erase hi]
  have hkk : ((Pi.single k θ ᵥ* A) ⬝ᵥ star (Pi.single k θ)).re = ‖θ‖ ^ 2 * (A k k).re := by
    rw [hrow, hs, dotProduct_single]
    have hns : θ * star θ = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show θ * A k k * star θ = (θ * star θ) * A k k by ring, hns, Complex.re_ofReal_mul]
  have hcross1 : ((v0 ᵥ* A) ⬝ᵥ star (Pi.single k θ)).re =
      ((∑ i ∈ Finset.univ.erase k, v i * A i k) * star θ).re := by
    rw [hs, dotProduct_single, Matrix.vecMul, dotProduct, hv0_sum]
  have hcross2 : ((Pi.single k θ ᵥ* A) ⬝ᵥ star v0).re =
      ((∑ i ∈ Finset.univ.erase k, v i * A i k) * star θ).re := by
    rw [hrow]
    have hconj : (fun j ↦ θ * A k j) ⬝ᵥ star v0 = star ((∑ j : Fin M, v0 j * A j k) * star θ) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAkj : A k j = star (A j k) := by
        simpa [Matrix.conjTranspose_apply] using (congrArg (fun M ↦ M k j) hA).symm
      rw [hAkj]; ring
    rw [hconj, Complex.star_def, Complex.conj_re, hv0_sum]
  rw [hv', Matrix.add_vecMul, star_add, dotProduct_add, dotProduct_add, add_dotProduct,
    add_dotProduct]
  simp only [Complex.add_re]; rw [hkk, hcross1, hcross2, hs, dotProduct_single, fdmaCoordB_def]
  simp only [add_mul, Complex.add_re]; ring

/-- Coordinate-wise maximization optimality of `fdmaPhaseCoordUpdate` for Hermitian `A`. -/
theorem fdmaPhaseCoordUpdate_isMax {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : Aᴴ = A)
    (c v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M) (k : Fin M) (θ : ℂ) (hθ : ‖θ‖ = 1) :
    let vOpt := fdmaPhaseCoordUpdate A c v k; let vAlt := Function.update v k θ
    ((vAlt ᵥ* A) ⬝ᵥ star vAlt).re + 2 * (c ⬝ᵥ star vAlt).re ≤
      ((vOpt ᵥ* A) ⬝ᵥ star vOpt).re + 2 * (c ⬝ᵥ star vOpt).re := by
  intro vOpt vAlt; by_cases hb : fdmaCoordB A c v k = 0
  · have hOpt : vOpt = Function.update v k (v k) := by simp [vOpt, fdmaPhaseCoordUpdate_def, hb]
    have hvk : ‖v k‖ = 1 := (mem_continuousPhaseVec_iff v).mp hv k
    rw [hOpt, fdma_v_coord_quad hA c v k (v k), fdma_v_coord_quad hA c v k θ, hvk, hθ, hb]
    simp only [zero_mul, Complex.zero_re, mul_zero, add_zero, le_refl]
  · set b := fdmaCoordB A c v k; set θOpt := b / (‖b‖ : ℂ)
    have hOpt : vOpt = Function.update v k θOpt := by
      simp [vOpt, fdmaPhaseCoordUpdate_def, b, θOpt, hb]
    have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hnorm : ‖θOpt‖ = 1 := by
      dsimp only [θOpt]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbpos.le,
        div_self hbpos.ne']
    have hreOpt : (b * star θOpt).re = ‖b‖ := by
      dsimp only [θOpt]; rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← mul_div_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, sq,
        mul_div_cancel_right₀ _ hbpos.ne', Complex.ofReal_re]
    have hreAlt : (b * star θ).re ≤ ‖b‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hθ, mul_one])
    rw [hOpt, fdma_v_coord_quad hA c v k θOpt, fdma_v_coord_quad hA c v k θ, hnorm, hθ]
    linarith [hreOpt, hreAlt]

/-- **Erratum 2 (`main.tex:798-803`)**: Dropping `P_k` weights in `fdmaPhaseUpdateLit` gives `![-1]`
(surrogate `9`) while weighted `fdmaPhaseCoordUpdate` gives `![1]` (surrogate `13 > 9`). -/
theorem fdma_phase_literal_counterexample :
    let hAU1 : Fin 1 → ℂ := ![1]; let hAU2 : Fin 1 → ℂ := ![-2]
    let hIU1 : Fin 1 → ℂ := ![1]; let hIU2 : Fin 1 → ℂ := ![1]
    let GAI : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Hc1 := cascadedChannel hIU1 GAI; let Hc2 := cascadedChannel hIU2 GAI
    let v0 : Fin 1 → ℂ := ![1]; let vLit := fdmaPhaseUpdateLit hAU1 hAU2 Hc1 Hc2 v0 0
    let vRep := fdmaPhaseCoordUpdate (fdmaMatA 3 1 Hc1 Hc2) (fdmaVecC 3 1 hAU1 hAU2 Hc1 Hc2) v0 0
    vLit = ![-1] ∧ vRep = ![1] ∧ fdmaPhaseSurrogate 3 1 hAU1 hAU2 hIU1 hIU2 GAI vLit = 9 ∧
      fdmaPhaseSurrogate 3 1 hAU1 hAU2 hIU1 hIU2 GAI vRep = 13 ∧
      fdmaPhaseSurrogate 3 1 hAU1 hAU2 hIU1 hIU2 GAI vLit <
        fdmaPhaseSurrogate 3 1 hAU1 hAU2 hIU1 hIU2 GAI vRep := by
  intro hAU1 hAU2 hIU1 hIU2 GAI Hc1 Hc2 v0 vLit vRep
  have hvLit : vLit = ![-1] := by
    ext i; fin_cases i; simp [vLit, fdmaPhaseUpdateLit_def, fdmaCoordB_def, fdmaVecCLit_def,
      Hc1, Hc2, cascadedChannel_def, hAU1, hAU2, hIU1, hIU2, GAI, Matrix.vecMul, dotProduct]
    norm_num
  have hvRep : vRep = ![1] := by
    ext i; fin_cases i; simp [vRep, fdmaPhaseCoordUpdate_def, fdmaCoordB_def, fdmaVecC_def,
      Hc1, Hc2, cascadedChannel_def, hAU1, hAU2, hIU1, hIU2, GAI, Matrix.vecMul, dotProduct]
    norm_num
  have hsLit : fdmaPhaseSurrogate 3 1 hAU1 hAU2 hIU1 hIU2 GAI vLit = 9 := by
    rw [hvLit]; simp [fdmaPhaseSurrogate_def, vecNormSq_def, effectiveChannel_apply,
      hAU1, hAU2, hIU1, hIU2, GAI]; norm_num
  have hsRep : fdmaPhaseSurrogate 3 1 hAU1 hAU2 hIU1 hIU2 GAI vRep = 13 := by
    rw [hvRep]; simp [fdmaPhaseSurrogate_def, vecNormSq_def, effectiveChannel_apply,
      hAU1, hAU2, hIU1, hIU2, GAI]; norm_num
  exact ⟨hvLit, hvRep, hsLit, hsRep, by linarith⟩

end Papers.arxiv_2203_03004

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11473.AnosovRamifications
public import Papers.arxiv_2207_11473.FeasibleDefinite
public import Papers.arxiv_2207_11473.StudentizedTransform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2207_11473.StudentizedNormalization
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Gamma Characterization Theorem, Corollaries, and Two-Sample Results

This module formalizes in Lean with standard axioms the main characterization theorems and
corollaries of Gwo Dong Lin and Jordan M. Stoyanov, *New Characterizations of the Gamma
Distribution via Independence of Two Statistics by Using Anosov's Theorem* (`arXiv:2207.11473`):

* The classical Lukacs--Hwang--Hu characterization via independence of $\overline{X}_n$ and
  $S_n / \overline{X}_n$ (`classical_lukacs_hwang_hu_characterization`).
* Theorem 1 (`theorem1` and `theorem1_isGammaDensityOnIoi`), characterizing Gamma distributions on
  $(0, \infty)$ for $n \ge 3$ via independence of $\overline{X}_n$ and $Z_n / \overline{X}_n$ for
  any homogeneous feasible definite statistic $Z_n$ of degree $1$, proved via the Section 5
  order-statistic change of variables, marginal density factorization, $v \to 0^+$ limit, and
  multiplicative Anosov ramification (`theorem_B`).
* Corollaries 1--7 (`corollary1_sampleRange_characterization` through
  `corollary7_bilinearPow_characterization`) together with their specialization bridges.
* Section 6 two-sample smoothness-free characterizations (`corollary1_fin_two_without_smoothness`,
  `corollary5_fin_two_without_smoothness`), conditional equivalences under Conjectures 1 and 2
  (`conjecture1_characterization_of_conjecture`, `conjecture2_characterization_of_conjecture`), and
  a concrete joint non-vacuity witness (`theorem1_and_corollaries_joint_witness`).

## Main declarations

* `Papers.arxiv_2207_11473.classical_lukacs_hwang_hu_characterization`,
  `Papers.arxiv_2207_11473.theorem1`, `Papers.arxiv_2207_11473.theorem1_isGammaDensityOnIoi`
* `Papers.arxiv_2207_11473.corollary1_sampleRange_characterization` through
  `Papers.arxiv_2207_11473.corollary7_bilinearPow_characterization`
* `Papers.arxiv_2207_11473.corollary1_fin_two_without_smoothness`,
  `Papers.arxiv_2207_11473.corollary5_fin_two_without_smoothness`,
  `Papers.arxiv_2207_11473.conjecture1_characterization_of_conjecture`,
  `Papers.arxiv_2207_11473.conjecture2_characterization_of_conjecture`,
  `Papers.arxiv_2207_11473.theorem1_and_corollaries_joint_witness`

## Source correspondence

`main.tex`:
* Section 1, Classical result, lines 80--83: `classical_lukacs_hwang_hu_characterization`.
* Section 3, Theorem 1, lines 152--160, and Section 5, Eq. (17)--(26), lines 531--719:
  `theorem1`, `theorem1_isGammaDensityOnIoi`.
* Section 3, Corollaries 1--7 and Eq. (3)--(8), lines 191--315:
  `corollary1_sampleRange_characterization`, `corollary2_linearOrderStat_characterization`,
  `corollary2_specializes_to_corollary1`, `corollary3_weightedPow_characterization`,
  `corollary3_specializes_to_sampleStdDev`, `corollary4_pairwiseDiff_characterization`,
  `corollary5_giniMeanDiff_characterization`, `corollary5_via_corollary4`,
  `corollary5_via_corollary2`, `corollary6_quadForm_characterization`,
  `corollary7_bilinearPow_characterization`.
* Section 6, Two-sample observations and Conjectures 1--2, lines 730--759:
  `corollary1_fin_two_without_smoothness`, `corollary5_fin_two_without_smoothness`,
  `conjecture1_characterization_of_conjecture`, `conjecture2_characterization_of_conjecture`,
  `theorem1_and_corollaries_joint_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2207_11473

/-! ### 1. Section 1 Classical Lukacs--Hwang--Hu Characterization -/

/-- Classical Lukacs--Hwang--Hu characterization: for `2 ≤ n` and a non-degenerate positive
probability law `F` on `(0, ∞)`, the sample mean $\overline{X}_n$ and sample coefficient of
variation $S_n / \overline{X}_n$ are independent if and only if `F` is a Gamma distribution. -/
theorem classical_lukacs_hwang_hu_characterization {n : ℕ} (hn : 2 ≤ n)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hpos : F (Iic 0) = 0)
    (hnd : ∀ c : ℝ, F ≠ Measure.dirac c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F :=
  ProbabilityTheory.indepFun_sampleMean_unbiasedSampleStdDev_div_iff_isGammaLaw
    hn hpos hnd hind hlaw

/-! ### 2. Density-Law Equivalence Helpers and Section 5 Analytic Machinery -/

private lemma measurable_sampleMean_fin (n : ℕ) :
    Measurable (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) := by
  rw [ProbabilityTheory.sampleMean_def]; fun_prop

private lemma not_setLIntegral_ofReal_eq_of_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hS_vol : 0 < μ S) {g₁ g₂ : α → ℝ}
    (hg₁ : IntegrableOn g₁ S μ) (hg₂ : IntegrableOn g₂ S μ)
    (hg₁_nn : ∀ x ∈ S, 0 ≤ g₁ x) (hlt : ∀ x ∈ S, g₁ x < g₂ x) :
    ∫⁻ x in S, ENNReal.ofReal (g₁ x) ∂μ ≠ ∫⁻ x in S, ENNReal.ofReal (g₂ x) ∂μ := by
  intro heq
  have hg₂_nn : ∀ x ∈ S, 0 ≤ g₂ x := fun x hx ↦ (hg₁_nn x hx).trans (hlt x hx).le
  rw [← ofReal_integral_eq_lintegral_ofReal hg₁ ((ae_restrict_mem hS).mono hg₁_nn),
    ← ofReal_integral_eq_lintegral_ofReal hg₂ ((ae_restrict_mem hS).mono hg₂_nn)] at heq
  have hboch := (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hS hg₁_nn) (setIntegral_nonneg hS hg₂_nn)).mp heq
  have hdiff : 0 < ∫ x in S, (g₂ x - g₁ x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hS).mono fun x hx ↦ sub_nonneg.mpr (hlt x hx).le) (hg₂.sub hg₁)]
    exact lt_of_lt_of_le hS_vol (measure_mono fun x hx ↦
      ⟨Function.mem_support.mpr (sub_ne_zero.mpr (hlt x hx).ne'), hx⟩)
  rw [integral_sub hg₂ hg₁] at hdiff; linarith

private lemma pos_setIntegral_of_lt_on_Ioo {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo a b) volume) (hh_pos : ∀ x ∈ Ioo a b, 0 < h x) :
    0 < ∫ x in Ioo a b, h x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hh_pos x hx).le) hh_int]
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr (hh_pos x hx).ne', hx⟩)

private lemma isGammaLaw_of_isGammaDensityOnIoi {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) (hf : IsGammaDensityOnIoi f) :
    ProbabilityTheory.IsGammaLaw F := by
  obtain ⟨a, ha, b, hb, hfx⟩ := (isGammaDensityOnIoi_def f).mp hf
  rw [hF.eq_gammaScaleMeasure_of_eq_gammaDensity hb hfx]
  exact ProbabilityTheory.isGammaLaw_gammaScaleMeasure ha hb

private lemma isGammaDensityOnIoi_of_isGammaLaw {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) (hγ : ProbabilityTheory.IsGammaLaw F) :
    IsGammaDensityOnIoi f := by
  obtain ⟨hf_cont, hf_pos, hF_eq, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  obtain ⟨a, ha, b, hb, hFeq⟩ := (ProbabilityTheory.isGammaLaw_iff F).mp hγ
  refine (isGammaDensityOnIoi_def f).mpr ⟨a, ha, b, hb, fun x₀ hx₀ ↦ ?_⟩
  have hwd_γ : volume.withDensity (fun x ↦ ENNReal.ofReal (gammaDensity a b x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then gammaDensity a b x else 0)) := by
    congr 1; ext x; split_ifs with hx; · rfl
    · rw [gammaDensity_of_nonpos (not_lt.mp hx)]
  have hwd_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then f x else 0)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then gammaDensity a b x else 0)) :=
    hF_eq.symm.trans (hFeq.trans ((withDensity_gammaDensity_eq_gammaScaleMeasure hb.le).symm.trans
      hwd_γ))
  suffices hcontra : ∀ {g₁ g₂ : ℝ → ℝ}, ContinuousOn g₁ (Ioi 0) → ContinuousOn g₂ (Ioi 0) →
      (∀ x > 0, 0 ≤ g₁ x) →
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then g₁ x else 0)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then g₂ x else 0)) →
      g₁ x₀ < g₂ x₀ → False by
    by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hcontra hf_cont (continuousOn_gammaDensity_Ioi a b)
        (fun x hx ↦ (hf_pos x hx).le) hwd_eq h1
    · exact hcontra (continuousOn_gammaDensity_Ioi a b) hf_cont
        (fun x _ ↦ gammaDensity_nonneg ha hb x) hwd_eq.symm h2
  intro g₁ g₂ hg₁ hg₂ hg₁_nn hwd hlt
  have hx₀_mem : x₀ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hx₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem
    (IsOpen.mem_nhds isOpen_Ioi hx₀_mem) (continuousAt_const.eventually_lt
      (((hg₂ x₀ hx₀_mem).sub (hg₁ x₀ hx₀_mem)).continuousAt (IsOpen.mem_nhds isOpen_Ioi hx₀_mem))
      (sub_pos.mpr hlt)))
  let S : Set ℝ := Ioo (x₀ - δ / 2) (x₀ + δ / 2)
  have hIcc_sub : Icc (x₀ - δ / 2) (x₀ + δ / 2) ⊆ Ioi 0 := fun x hx ↦
    (hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).1
  have hS_sub : S ⊆ Ioi 0 := Ioo_subset_Icc_self.trans hIcc_sub
  have hm_eq := congr_arg (fun μ : Measure ℝ ↦ μ S) hwd
  have hl : ∀ {g : ℝ → ℝ}, ∫⁻ x in S, ENNReal.ofReal (if 0 < x then g x else 0) =
      ∫⁻ x in S, ENNReal.ofReal (g x) := fun {_} ↦ setLIntegral_congr_fun measurableSet_Ioo
    fun x hx ↦ by rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_Ioi.mp (hS_sub hx)))]
  rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo, hl, hl] at hm_eq
  exact not_setLIntegral_ofReal_eq_of_lt measurableSet_Ioo
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    ((hg₁.mono hIcc_sub).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((hg₂.mono hIcc_sub).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (fun x hx ↦ hg₁_nn x (hS_sub hx)) (fun x hx ↦ sub_pos.mp
      (hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])).2) hm_eq

private lemma indepFun_pi_of_iIndepFun {n : ℕ} (hn : 1 ≤ n) {F : Measure ℝ}
    [IsProbabilityMeasure F] {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P)
    (hindep : IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ feasibleStatistic U (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P) :
    IndepFun (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ)
      (fun x ↦ feasibleStatistic U x / ProbabilityTheory.sampleMean x)
      (Measure.pi fun _ : Fin n ↦ F) := by
  have : IsProbabilityMeasure P := ⟨by
    have h1 := Measure.map_apply_of_aemeasurable
      (hlaw ⟨0, by omega⟩).aemeasurable MeasurableSet.univ
    rw [(hlaw ⟨0, by omega⟩).map_eq, Set.preimage_univ] at h1
    exact h1.symm.trans IsProbabilityMeasure.measure_univ⟩
  let Φ : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  have hΦ_meas : AEMeasurable Φ P := AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have hmap : P.map Φ = Measure.pi (fun _ : Fin n ↦ F) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable).mp hind
    rwa [show (fun i : Fin n ↦ P.map (X i)) = fun _ ↦ F from funext fun i ↦ (hlaw i).map_eq] at h1
  let statPair : (Fin n → ℝ) → ℝ × ℝ := fun x ↦
    (ProbabilityTheory.sampleMean x, feasibleStatistic U x / ProbabilityTheory.sampleMean x)
  have hstat_meas : Measurable statPair := (measurable_sampleMean_fin n).prodMk
    (hU.measurable_feasibleStatistic.div (measurable_sampleMean_fin n))
  exact indepFun_of_identDistrib_pair hindep ⟨hstat_meas.comp_aemeasurable hΦ_meas,
    hstat_meas.aemeasurable, by
      change Measure.map (statPair ∘ Φ) P = Measure.map statPair (Measure.pi fun _ : Fin n ↦ F)
      rw [← AEMeasurable.map_map_of_aemeasurable hstat_meas.aemeasurable hΦ_meas, hmap]⟩

private lemma measurable_indicator_Ioi_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) : Measurable (fun t : ℝ ↦ if 0 < t then f t else 0) := by
  convert (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
    hf.domRestrict.measurable (measurable_const (a := (0 : ℝ))) using 1
  ext t; by_cases ht : 0 < t
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
      ← Subtype.coe_mk t (mem_Ioi.mpr ht), Subtype.coe_injective.extend_apply]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]
    exact (Function.extend_apply' (fun t : Ioi (0 : ℝ) ↦ f t.1) (fun _ ↦ (0 : ℝ)) t
      fun ⟨⟨_, hy⟩, h⟩ ↦ ht (h ▸ hy)).symm

private lemma pi_withDensity_eq_withDensity_prod {n : ℕ} {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) :
    Measure.pi (fun _ : Fin n ↦ F) = volume.withDensity
      (fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, if 0 < x i then f (x i) else 0)) := by
  obtain ⟨hf_cont, hf_pos, hF_eq, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  let f₀ : ℝ → ℝ := fun t ↦ if 0 < t then f t else 0
  have hf₀_meas : Measurable f₀ := measurable_indicator_Ioi_of_continuousOn hf_cont
  have hf₀_nn : ∀ t, 0 ≤ f₀ t := fun t ↦ by
    dsimp only [f₀]; split_ifs with ht; exacts [(hf_pos t ht).le, le_rfl]
  induction n with
  | zero =>
    refine Measure.ext fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hsu : s = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
      rw [hsu, measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        show (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal (∏ i : Fin 0, if 0 < x i then f (x i) else 0)) =
          fun _ ↦ 1 from funext fun _ ↦ by simp, lintegral_const, ← Set.pi_univ,
        volume_pi_pi]; simp
  | succ m ih =>
    let dens_m : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (∏ i : Fin m, f₀ (x i))
    let dens_s : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (∏ i : Fin (m + 1), f₀ (x i))
    have hdens_m : Measurable dens_m :=
      (Finset.measurable_prod _ fun i _ ↦ hf₀_meas.comp (measurable_pi_apply i)).ennreal_ofReal
    have hdens_s : Measurable dens_s :=
      (Finset.measurable_prod _ fun i _ ↦ hf₀_meas.comp (measurable_pi_apply i)).ennreal_ofReal
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have h1 : ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin (m + 1) ↦ F) =
        ∫⁻ p : ℝ × (Fin m → ℝ), (φ ∘ e.symm) p ∂(F.prod (Measure.pi fun _ : Fin m ↦ F)) := by
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ F) 0).symm.map_eq,
        lintegral_map hφ e.symm.measurable]; rfl
    have h2 : (F.prod (Measure.pi fun _ : Fin m ↦ F)) =
        (volume.prod (volume : Measure (Fin m → ℝ))).withDensity
          (fun p : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (f₀ p.1) * dens_m p.2) := by
      rw [ih, hF_eq, prod_withDensity hf₀_meas.ennreal_ofReal hdens_m]
    have h3 : ∫⁻ x, φ x ∂volume.withDensity dens_s =
        ∫⁻ p : ℝ × (Fin m → ℝ),
          (dens_s * φ) (e.symm p) ∂(volume.prod (volume : Measure (Fin m → ℝ))) := by
      rw [lintegral_withDensity_eq_lintegral_mul (μ := volume) hdens_s hφ,
        ← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.map_eq,
        lintegral_map (hdens_s.mul hφ) e.symm.measurable]; rfl
    rw [h1, h2, lintegral_withDensity_eq_lintegral_mul
      (μ := volume.prod (volume : Measure (Fin m → ℝ)))
      (f := fun p : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (f₀ p.1) * dens_m p.2)
      ((hf₀_meas.comp measurable_fst).ennreal_ofReal.mul (hdens_m.comp measurable_snd))
      (hφ.comp e.symm.measurable), h3]
    refine lintegral_congr fun ⟨x₀, xs⟩ ↦ ?_
    simp only [Pi.mul_apply, Function.comp_apply, dens_s, dens_m]
    rw [← ENNReal.ofReal_mul (hf₀_nn x₀)]; congr 2
    rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove]

private lemma lintegral_orderStatistic_eq_lintegral_orderedPosDomain {n : ℕ} (hn : 1 ≤ n)
    {F : Measure ℝ} {f : ℝ → ℝ} (hF : HasPosContDensityOnIoi F f) {φ : (Fin n → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ x, φ (fun i : Fin n ↦ TauCeti.orderStatistic i x) ∂(Measure.pi fun _ : Fin n ↦ F) =
      ∫⁻ y in orderedPosDomain n,
        ENNReal.ofReal ((Nat.factorial n : ℝ) * ∏ i : Fin n, f (y i)) * φ y := by
  obtain ⟨hf_cont, _, _, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  let _ : NullSingletonClass F := hF.nullSingletonClass
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F
  have hae_pi_pos : ∀ᵐ y ∂μ_pi, ∀ i : Fin n, 0 < y i := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ F) i).quasiMeasurePreserving.ae (ae_iff.mpr
      (measure_mono_null (fun a ha ↦ mem_Iic.mpr (not_lt.mp ha)) hF.measure_Iic_zero))
  have hae_set : ({x : Fin n → ℝ | StrictMono x} : Set (Fin n → ℝ)) =ᵐ[μ_pi] orderedPosDomain n :=
    (MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun y hy ↦ by
        simp only [Set.mem_sdiff, mem_ofPred_eq] at hy
        exact fun hpos ↦ hy.2 ((orderedPosStrictDomain_iff_forall_pos hn y).mpr ⟨hpos, hy.1⟩))
        (ae_iff.mp hae_pi_pos),
      measure_mono_null (fun y hy ↦
        False.elim (hy.2 ((orderedPosStrictDomain_iff_forall_pos hn y).mp hy.1).2))
        measure_empty⟩).trans (MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (Set.sdiff_eq_empty.mpr
        (orderedPosStrictDomain_subset_orderedPosDomain n)).subset measure_empty, by
        dsimp only [μ_pi]; rw [pi_withDensity_eq_withDensity_prod hF,
          withDensity_apply _ ((measurableSet_orderedPosDomain n).diff
            (measurableSet_orderedPosStrictDomain n))]
        exact setLIntegral_measure_zero _ _ (volume_orderedPosDomain_diff_strict_eq_zero n)⟩)
  let dens : (Fin n → ℝ) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (∏ i : Fin n, if 0 < x i then f (x i) else 0)
  have hdens_meas : Measurable dens := (Finset.measurable_prod _ fun i _ ↦
    (measurable_indicator_Ioi_of_continuousOn hf_cont).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [← lintegral_map hφ (Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i),
    TauCeti.Probability.map_orderStatistics_pi, lintegral_smul_measure, nsmul_eq_mul,
    Measure.restrict_congr_set hae_set]
  dsimp only [μ_pi]; rw [pi_withDensity_eq_withDensity_prod hF,
    setLIntegral_withDensity_eq_lintegral_mul₀' hdens_meas.aemeasurable hφ.aemeasurable
      (measurableSet_orderedPosDomain n), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_congr_fun (measurableSet_orderedPosDomain n) fun y hy ↦ ?_
  have hy_pos := ((orderedPosDomain_iff_forall_pos hn y).mp hy).1
  rw [Pi.mul_apply, show dens y = ENNReal.ofReal (∏ i : Fin n, f (y i)) from by
      dsimp only [dens]; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hy_pos i)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]

private lemma lambdaTilde_mem_orderedUnitSphere {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) : lambdaTilde t ∈ orderedUnitSphere n := by
  rw [orderedUnitSphere_def, mem_ofPred_eq]
  exact ⟨monotone_lambdaTilde hn ht, sum_lambdaTilde_eq_zero hn t, sum_sq_lambdaTilde_eq hn ht⟩

private lemma one_add_mul_lambdaTilde_pos {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) {w₃ : ℝ} (hw₃_nonneg : 0 ≤ w₃)
    (hw₃_lt : w₃ < Real.sqrt n / ((n : ℝ) - 1)) (i : Fin n) : 0 < 1 + w₃ * lambdaTilde t i := by
  have : NeZero n := ⟨by omega⟩; have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hlam0 : -((n : ℝ) - 1) / Real.sqrt n ≤ lambdaTilde t ⟨0, by omega⟩ := by
    rw [lambdaTilde_zero_apply hn t]
    have hmul := mul_le_mul_of_nonneg_left
      (mem_Icc_neg_one_zero_of_mem_studentizedDomain ht ⟨0, by omega⟩).1
      (show (0 : ℝ) ≤ ((n : ℝ) - 1) / Real.sqrt n by positivity)
    linarith [show (((n : ℝ) - 1) / Real.sqrt n) * (-1) = -((n : ℝ) - 1) / Real.sqrt n by ring]
  have hw₃_mul : w₃ * (((n : ℝ) - 1) / Real.sqrt n) < 1 :=
    ((mul_lt_mul_of_pos_right hw₃_lt (by positivity)).trans_eq
      (by field_simp [hn1_pos.ne', hsqrtn_pos.ne']))
  have hprod := mul_le_mul_of_nonneg_left
    (hlam0.trans (monotone_lambdaTilde hn ht (Fin.zero_le i))) hw₃_nonneg
  linarith [show w₃ * (-((n : ℝ) - 1) / Real.sqrt n) =
    -(w₃ * (((n : ℝ) - 1) / Real.sqrt n)) by ring]

private lemma div_u_lt_bound {n : ℕ} (hn : 3 ≤ n) {cLower u v : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : cLower ≤ u) (hv_nn : 0 ≤ v) (hv_lt : v < cLower * Real.sqrt n / ((n : ℝ) - 1)) :
    v / u < Real.sqrt n / ((n : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  exact ((div_le_div_of_nonneg_left hv_nn hcLower_pos hcLower_le).trans_lt
    (div_lt_div_of_pos_right hv_lt hcLower_pos)).trans_eq
    (by field_simp [hcLower_pos.ne', hn1_pos.ne'])

private lemma lt_bound_of_mul_lt {n : ℕ} (hn : 3 ≤ n) {cLower u w : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : cLower ≤ u) (huw_lt : u * w < cLower * Real.sqrt n / ((n : ℝ) - 1)) :
    w < Real.sqrt n / ((n : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  exact (((lt_div_iff₀' (lt_of_lt_of_le hcLower_pos hcLower_le)).mpr huw_lt).trans_le
    (div_le_div_of_nonneg_left (by positivity) hcLower_pos hcLower_le)).trans_eq
    (by field_simp [hcLower_pos.ne', hn1_pos.ne'])

private lemma arg_pos_of_mem_studentizedDomain {n : ℕ} (hn : 3 ≤ n) {cLower u x v : ℝ}
    (hcLower_pos : 0 < cLower) (hcLower_le : cLower ≤ u) (hx : 0 < x) (hv_nn : 0 ≤ v)
    (hv_lt : v < cLower * Real.sqrt n / ((n : ℝ) - 1)) {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) (i : Fin n) : 0 < x * (1 + v * (lambdaTilde t i / u)) := by
  rw [show 1 + v * (lambdaTilde t i / u) = 1 + (v / u) * lambdaTilde t i by ring]
  exact mul_pos hx (one_add_mul_lambdaTilde_pos hn ht
    (div_nonneg hv_nn (lt_of_lt_of_le hcLower_pos hcLower_le).le)
    (div_u_lt_bound hn hcLower_pos hcLower_le hv_nn hv_lt) i)

private lemma continuousOn_uFun {n : ℕ} (hn : 3 ≤ n) {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n 1 U) :
    ContinuousOn (fun t : Fin (n - 2) → ℝ ↦ U (lambdaTilde t)) (studentizedDomain n) :=
  hU.continuousOn.comp (continuous_pi fun i ↦ continuous_lambdaTilde hn i).continuousOn
    fun t ht ↦ by
      rw [orderedZeroSumCone_def, mem_ofPred_eq]
      exact ⟨monotone_lambdaTilde hn ht, sum_lambdaTilde_eq_zero hn t⟩

private lemma measurable_extend_studentizedDomain (n : ℕ) {u : (Fin (n - 2) → ℝ) → ℝ}
    (hu : ContinuousOn u (studentizedDomain n)) :
    Measurable (Function.extend Subtype.val
      (fun t : studentizedDomain n ↦ u t.1) (fun _ ↦ (1 : ℝ))) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_studentizedDomain n)).measurable_extend
    hu.domRestrict.measurable measurable_const

private lemma extend_studentizedDomain_eq {n : ℕ} {u : (Fin (n - 2) → ℝ) → ℝ}
    {t : Fin (n - 2) → ℝ} (ht : t ∈ studentizedDomain n) :
    Function.extend Subtype.val (fun s : studentizedDomain n ↦ u s.1) (fun _ ↦ (1 : ℝ)) t =
      u t := by
  rw [← Subtype.coe_mk t ht, Subtype.coe_injective.extend_apply]

private def wBaseFn {n : ℕ} (U : (Fin n → ℝ) → ℝ) (t : Fin (n - 2) → ℝ) : ℝ :=
  (U (lambdaTilde t)) ^ (-(((n : ℝ) - 1))) * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))

private def kernelJFn {n : ℕ} (f : ℝ → ℝ) (U : (Fin n → ℝ) → ℝ) (x v : ℝ) : ℝ :=
  ∫ t in studentizedDomain n,
    wBaseFn U t * ∏ i : Fin n, f (x * (1 + v * (lambdaTilde t i / U (lambdaTilde t))))

private lemma wBaseFn_nonneg {n : ℕ} {U : (Fin n → ℝ) → ℝ} {cLower : ℝ}
    (hcLower_pos : 0 < cLower) (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t))
    {t : Fin (n - 2) → ℝ} (ht : t ∈ studentizedDomain n) : 0 ≤ wBaseFn U t :=
  mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)).le _)
    (Real.rpow_nonneg (sphereResidual_nonneg_of_mem_studentizedDomain ht (k := n - 2) le_rfl) _)

private lemma integrableOn_wBaseFn {n : ℕ} (hn : 3 ≤ n) {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n 1 U) {cLower : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t)) :
    IntegrableOn (wBaseFn U) (studentizedDomain n) volume := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine (lemma2_integral_studentizedDomain hn).1.bdd_mul (c := cLower ^ (-(((n : ℝ) - 1))))
    (((continuousOn_uFun hn hU).rpow_const fun t ht ↦
      Or.inl (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)).ne').aestronglyMeasurable
      (measurableSet_studentizedDomain n)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_studentizedDomain n)] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)).le _)]
  exact Real.rpow_le_rpow_of_nonpos hcLower_pos (hcLower_le t ht) (by linarith)

private lemma pos_integral_wBaseFn {n : ℕ} (hn : 3 ≤ n) {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n 1 U) {cLower : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t)) :
    0 < ∫ t in studentizedDomain n, wBaseFn U t := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨_, cUpper, _, _, hcUpper_le⟩ :=
    exists_pos_bounds_on_orderedUnitSphere (by omega : 2 ≤ n) hU
  obtain ⟨t₀, ht₀⟩ := nonempty_studentizedDomain n
  have hcUpper_pos : 0 < cUpper := lt_of_lt_of_le hcLower_pos ((hcLower_le t₀ ht₀).trans
    (hcUpper_le _ (lambdaTilde_mem_orderedUnitSphere hn ht₀)).2)
  obtain ⟨hres_int, hres_eq⟩ := lemma2_integral_studentizedDomain hn
  refine lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hcUpper_pos (-(((n : ℝ) - 1))))
    (hres_eq ▸ studentizedBaseConst_pos hn)) ?_
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hres_int.const_mul _)
    (integrableOn_wBaseFn hn hU hcLower_pos hcLower_le) (measurableSet_studentizedDomain n)
    fun t ht ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hcLower_pos (hcLower_le t ht))
        (hcUpper_le _ (lambdaTilde_mem_orderedUnitSphere hn ht)).2 (by linarith))
      (Real.rpow_nonneg (sphereResidual_nonneg_of_mem_studentizedDomain ht (k := n - 2) le_rfl) _)

private lemma isGammaDensityOnIoi_of_integroFunctional_kernel {n : ℕ} (hn : 3 ≤ n)
    {F : Measure ℝ} {f : ℝ → ℝ} (hF : HasPosContDensityOnIoi F f)
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U) {cLower v₀ : ℝ}
    (hcLower_pos : 0 < cLower) (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t))
    (hv₀_pos : 0 < v₀) (heq_kernel : ∀ x > 0, ∀ v ∈ Ico 0 v₀,
      kernelJFn f U x v = (1 / (f 1) ^ n) * (f x) ^ n * kernelJFn f U 1 v) :
    IsGammaDensityOnIoi f := by
  classical
  obtain ⟨_, hf_pos, _, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  have hD_meas := measurableSet_studentizedDomain n; have hu_cont := continuousOn_uFun hn hU
  let uFun : (Fin (n - 2) → ℝ) → ℝ := fun t ↦ U (lambdaTilde t)
  let M : ℝ := ∫ t in studentizedDomain n, wBaseFn U t
  have hM_pos : 0 < M := pos_integral_wBaseFn hn hU hcLower_pos hcLower_le
  let gDens : (Fin (n - 2) → ℝ) → ℝ := (studentizedDomain n).indicator fun t ↦ M⁻¹ * wBaseFn U t
  have hgDens_nn : ∀ t, 0 ≤ gDens t := fun t ↦ Set.indicator_nonneg
    (fun s hs ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (wBaseFn_nonneg hcLower_pos hcLower_le hs)) t
  have hgDens_meas : Measurable gDens := by
    rw [show gDens = (studentizedDomain n).indicator (fun t : Fin (n - 2) → ℝ ↦
        M⁻¹ * ((Function.extend Subtype.val
          (fun s : studentizedDomain n ↦ uFun s.1) (fun _ ↦ 1) t) ^ (-(((n : ℝ) - 1))) *
          (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)))) by
      ext t; simp only [gDens, wBaseFn, Set.indicator]; split_ifs with ht
      · rw [extend_studentizedDomain_eq ht]
      · rfl]
    exact (measurable_const.mul (((measurable_extend_studentizedDomain n hu_cont).pow_const _).mul
      ((continuous_sphereResidual (n - 2)).measurable.pow_const _))).indicator hD_meas
  let G : Measure (Fin (n - 2) → ℝ) := volume.withDensity fun t ↦ ENNReal.ofReal (gDens t)
  have h0 : ∫⁻ t in (studentizedDomain n)ᶜ, ENNReal.ofReal (gDens t) =
      ∫⁻ _ in (studentizedDomain n)ᶜ, (0 : ℝ≥0∞) :=
    setLIntegral_congr_fun hD_meas.compl fun t ht ↦ by simp [gDens, Set.indicator_of_notMem ht]
  have hG_supp : G (studentizedDomain n)ᶜ = 0 := by
    rw [withDensity_apply _ hD_meas.compl, h0, lintegral_zero]
  have hG_prob : IsProbabilityMeasure G := ⟨by
    have hD_int : ∫⁻ t in studentizedDomain n, ENNReal.ofReal (gDens t) =
        ∫⁻ t in studentizedDomain n, ENNReal.ofReal (M⁻¹ * wBaseFn U t) :=
      setLIntegral_congr_fun hD_meas fun t ht ↦ by simp [gDens, ht]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_add_compl _ hD_meas, hD_int, h0, lintegral_zero, add_zero,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_wBaseFn hn hU hcLower_pos hcLower_le).const_mul M⁻¹)
        ((ae_restrict_mem hD_meas).mono fun t ht ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le)
          (wBaseFn_nonneg hcLower_pos hcLower_le ht)),
      integral_const_mul, inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]⟩
  let σ : Fin n → (Fin (n - 2) → ℝ) → ℝ := fun j t ↦ lambdaTilde t j / uFun t
  have hσ_sq : ∀ t ∈ studentizedDomain n, 0 < ∑ j : Fin n, (σ j t) ^ 2 := fun t ht ↦ by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [σ]; simp_rw [div_pow]; rw [← Finset.sum_div, sum_sq_lambdaTilde_eq hn ht]
    exact div_pos (by linarith) (sq_pos_of_pos (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)))
  have hσ_cont : ∀ j, ContinuousOn (σ j) (studentizedDomain n) := fun j ↦
    (continuous_lambdaTilde hn j).continuousOn.div hu_cont fun t ht ↦
      (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)).ne'
  have hσ_sum : ∀ t ∈ studentizedDomain n, ∑ j : Fin n, σ j t = 0 := fun t _ ↦ by
    dsimp only [σ]; rw [← Finset.sum_div, sum_lambdaTilde_eq_zero hn t, zero_div]
  refine theorem_B hn hF hG_supp hσ_cont hσ_sum hσ_sq
    (div_pos one_pos (pow_pos (hf_pos 1 zero_lt_one) n)) hv₀_pos fun x hx s hs ↦ ?_
  have hG_int : ∀ y > 0, ∫ t in studentizedDomain n, (∏ j : Fin n, f (y * (s * σ j t + 1))) ∂G =
      M⁻¹ * kernelJFn f U y s := fun y _ ↦ by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (E := ℝ) hgDens_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hD_meas,
      setIntegral_congr_fun hD_meas fun t ht ↦ ?_, integral_const_mul]; · rfl
    · rw [ENNReal.toReal_ofReal (hgDens_nn t)]; dsimp only [gDens, σ]
      rw [Set.indicator_of_mem ht, smul_eq_mul, mul_assoc]
      congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 2; ring
  have hG1 := hG_int 1 zero_lt_one; simp only [one_mul] at hG1
  rw [hG_int x hx, hG1, heq_kernel x hx s hs]; ring

private lemma continuousOn_finset_prod_aux {n : ℕ} {α β : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β] {s : Set α}
    (I : Finset (Fin n)) (g : Fin n → α → β) (hg : ∀ i ∈ I, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ I, g i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a I, g i x) = fun x ↦ g a x * ∏ i ∈ I, g i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a I)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_kernelJFn {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {cLower v₀ : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t))
    (hv₀_le : v₀ ≤ cLower * Real.sqrt n / ((n : ℝ) - 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ kernelJFn f U p.1 p.2) (Ioi 0 ×ˢ Ico 0 v₀) := by
  obtain ⟨hf_cont, _, _, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  have hD_meas := measurableSet_studentizedDomain n
  have hwBase_int := integrableOn_wBaseFn hn hU hcLower_pos hcLower_le
  let uFun : (Fin (n - 2) → ℝ) → ℝ := fun t ↦ U (lambdaTilde t)
  rintro ⟨x₀, v₀'⟩ ⟨hx₀, hv₀'⟩
  let K : Set (ℝ × ℝ) := Icc (x₀ / 2) (2 * x₀) ×ˢ Icc 0 ((v₀' + v₀) / 2)
  have hK_sub : K ⊆ Ioi 0 ×ˢ Ico 0 v₀ := fun ⟨x, v⟩ ⟨hx, hv⟩ ↦
    ⟨mem_Ioi.mpr (by linarith [hx.1, mem_Ioi.mp hx₀]), ⟨hv.1, by linarith [hv.2, hv₀'.2]⟩⟩
  have hjoint_cont : ContinuousOn (fun q : (ℝ × ℝ) × (Fin (n - 2) → ℝ) ↦
      ∏ i : Fin n, f (q.1.1 * (1 + q.1.2 * (lambdaTilde q.2 i / uFun q.2))))
      (K ×ˢ studentizedDomain n) :=
    continuousOn_finset_prod_aux Finset.univ _ fun i _ ↦ hf_cont.comp
      ((continuous_fst.comp continuous_fst).continuousOn.mul
        (continuousOn_const.add ((continuous_snd.comp continuous_fst).continuousOn.mul
          (((continuous_lambdaTilde hn i).continuousOn.div (continuousOn_uFun hn hU) fun t ht ↦
            (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)).ne').comp
            continuousOn_snd fun _ hq ↦ hq.2))))
      fun q hq ↦ mem_Ioi.mpr (arg_pos_of_mem_studentizedDomain hn hcLower_pos (hcLower_le q.2 hq.2)
        (hK_sub hq.1).1 (hK_sub hq.1).2.1 ((hK_sub hq.1).2.2.trans_le hv₀_le) hq.2 i)
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_studentizedDomain n)).image_of_continuousOn hjoint_cont |>.isBounded.exists_norm_le
  have hcont_K : ContinuousOn (fun p : ℝ × ℝ ↦ kernelJFn f U p.1 p.2) K :=
    continuousOn_of_dominated (μ := volume.restrict (studentizedDomain n))
      (bound := fun t ↦ max B 0 * wBaseFn U t)
      (fun p hp ↦ hwBase_int.aestronglyMeasurable.mul
        ((hjoint_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨hp, ht⟩).aestronglyMeasurable hD_meas))
      (fun p hp ↦ (ae_restrict_mem hD_meas).mono fun t ht ↦ by
        have hnn := wBaseFn_nonneg hcLower_pos hcLower_le ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hB _ (mem_image_of_mem _ (mk_mem_prod hp ht))).trans (le_max_left _ _)) hnn)
      (hwBase_int.const_mul (max B 0))
      ((ae_restrict_mem hD_meas).mono fun t ht ↦ continuousOn_const.mul
        (hjoint_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, ht⟩))
  exact (hcont_K (x₀, v₀') ⟨⟨(half_lt_self hx₀).le, by linarith [mem_Ioi.mp hx₀]⟩,
    ⟨hv₀'.1, by linarith [hv₀'.2]⟩⟩).mono_of_mem_nhdsWithin (by
    rw [nhdsWithin_prod_eq]; exact Filter.prod_mem_prod
      (nhdsWithin_le_nhds (Icc_mem_nhds (half_lt_self hx₀) (by linarith [mem_Ioi.mp hx₀])))
      (mem_nhdsWithin.mpr ⟨Iio ((v₀' + v₀) / 2), isOpen_Iio,
        mem_Iio.mpr (by linarith [hv₀'.2]), fun _ ⟨hv1, hv2⟩ ↦ ⟨hv2.1, le_of_lt hv1⟩⟩))

private lemma kernelJFn_zero {n : ℕ} (f : ℝ → ℝ) (U : (Fin n → ℝ) → ℝ) (x : ℝ) :
    kernelJFn f U x 0 = (f x) ^ n * ∫ t in studentizedDomain n, wBaseFn U t := by
  dsimp only [kernelJFn]
  rw [show (fun t : Fin (n - 2) → ℝ ↦
      wBaseFn U t * ∏ i : Fin n, f (x * (1 + 0 * (lambdaTilde t i / U (lambdaTilde t))))) =
      fun t ↦ (f x) ^ n * wBaseFn U t from funext fun t ↦ by
        simp only [zero_mul, add_zero, mul_one, Finset.prod_const, Finset.card_fin]; ring,
    integral_const_mul]

private lemma continuousOn_slice_prod {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {cLower : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t))
    {x v : ℝ} (hx : 0 < x) (hv0 : 0 ≤ v) (hv1 : v < cLower * Real.sqrt n / ((n : ℝ) - 1)) :
    ContinuousOn (fun t : Fin (n - 2) → ℝ ↦
      ∏ i : Fin n, f (x * (1 + v * (lambdaTilde t i / U (lambdaTilde t)))))
      (studentizedDomain n) :=
  continuousOn_finset_prod_aux Finset.univ _ fun i _ ↦
    ((hasPosContDensityOnIoi_def F f).mp hF).1.comp
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        ((continuous_lambdaTilde hn i).continuousOn.div (continuousOn_uFun hn hU)
          fun t ht ↦ (lt_of_lt_of_le hcLower_pos (hcLower_le t ht)).ne'))))
      fun t ht ↦ mem_Ioi.mpr (arg_pos_of_mem_studentizedDomain hn hcLower_pos (hcLower_le t ht)
        hx hv0 hv1 ht i)

private lemma integrableOn_wBaseFn_mul_slice {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {cLower : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t))
    {x v : ℝ} (hx : 0 < x) (hv0 : 0 ≤ v) (hv1 : v < cLower * Real.sqrt n / ((n : ℝ) - 1)) :
    IntegrableOn
      (fun t ↦ wBaseFn U t * ∏ i : Fin n, f (x * (1 + v * (lambdaTilde t i / U (lambdaTilde t)))))
      (studentizedDomain n) volume := by
  have hslice_cont := continuousOn_slice_prod hn hF hU hcLower_pos hcLower_le hx hv0 hv1
  obtain ⟨M₁, hM₁⟩ := (isCompact_studentizedDomain n).image_of_continuousOn
    hslice_cont |>.isBounded.exists_norm_le
  exact ((integrableOn_wBaseFn hn hU hcLower_pos hcLower_le).bdd_mul (c := max M₁ 0)
    (hslice_cont.aestronglyMeasurable (measurableSet_studentizedDomain n))
    ((ae_restrict_mem (measurableSet_studentizedDomain n)).mono fun t ht ↦
      (hM₁ _ (mem_image_of_mem _ ht)).trans (le_max_left _ _))).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma kernelJFn_pos {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {cLower v₀ : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t))
    (hv₀_le : v₀ ≤ cLower * Real.sqrt n / ((n : ℝ) - 1))
    {x : ℝ} (hx : 0 < x) {v : ℝ} (hv : v ∈ Ioo 0 v₀) : 0 < kernelJFn f U x v := by
  obtain ⟨_, hf_pos, _, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
    (isCompact_studentizedDomain n).exists_isMinOn (nonempty_studentizedDomain n)
      (continuousOn_slice_prod hn hF hU hcLower_pos hcLower_le hx hv.1.le (hv.2.trans_le hv₀_le))
  have hm1_pos : 0 < ∏ i : Fin n, f (x * (1 + v * (lambdaTilde t₁ i / U (lambdaTilde t₁)))) :=
    Finset.prod_pos fun i _ ↦ hf_pos _ (arg_pos_of_mem_studentizedDomain hn hcLower_pos
      (hcLower_le t₁ ht₁_mem) hx hv.1.le (hv.2.trans_le hv₀_le) ht₁_mem i)
  refine lt_of_lt_of_le (mul_pos hm1_pos (pos_integral_wBaseFn hn hU hcLower_pos hcLower_le)) ?_
  dsimp only [kernelJFn]; rw [← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_wBaseFn hn hU hcLower_pos hcLower_le).const_mul _)
    (integrableOn_wBaseFn_mul_slice hn hF hU hcLower_pos hcLower_le hx hv.1.le
      (hv.2.trans_le hv₀_le)) (measurableSet_studentizedDomain n) fun t ht ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (ht₁_min ht) (wBaseFn_nonneg hcLower_pos hcLower_le ht)

private lemma integroFunctional_kernel_of_factorization {n : ℕ} {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) {J : ℝ → ℝ → ℝ} {v₀ κ M : ℝ} (hv₀_pos : 0 < v₀) (hκ_pos : 0 < κ)
    (hM_pos : 0 < M) (hJ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ J p.1 p.2) (Ioi 0 ×ˢ Ico 0 v₀))
    (hJ0 : ∀ x > 0, J x 0 = (f x) ^ n * M) {hX hV : ℝ → ℝ} (hhX_pos : ∀ x > 0, 0 < hX x)
    (hprod_eq : ∀ x > 0, ∀ v ∈ Ioo 0 v₀, κ * x ^ (n - 1) * v ^ (n - 2) * J x v = hX x * hV v) :
    ∀ x > 0, ∀ v ∈ Ico 0 v₀, J x v = (1 / (f 1) ^ n) * (f x) ^ n * J 1 v := by
  have hIoo_rel : ∀ x > 0, ∀ v ∈ Ioo 0 v₀, x ^ (n - 1) * J x v * hX 1 = hX x * J 1 v :=
    fun x hx v hv ↦ mul_left_cancel₀ (mul_ne_zero hκ_pos.ne' (pow_pos hv.1 _).ne') (by
      calc (κ * v ^ (n - 2)) * (x ^ (n - 1) * J x v * hX 1)
          = (κ * x ^ (n - 1) * v ^ (n - 2) * J x v) * hX 1 := by ring
        _ = hX x * (hX 1 * hV v) := by rw [hprod_eq x hx v hv]; ring
        _ = hX x * (κ * 1 ^ (n - 1) * v ^ (n - 2) * J 1 v) := by rw [← hprod_eq 1 zero_lt_one v hv]
        _ = (κ * v ^ (n - 2)) * (hX x * J 1 v) := by ring)
  have hf1_ne : (f 1) ^ n ≠ 0 := (pow_pos (hf_pos 1 zero_lt_one) n).ne'
  intro x hx v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · rw [hJ0 x hx, hJ0 1 zero_lt_one]; field_simp [hf1_ne]
  · have hne_bot : (nhdsWithin (0 : ℝ) (Ioo 0 v₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hv₀_pos.ne]; exact left_mem_Icc.mpr hv₀_pos.le)
    have hcont_y : ∀ y > 0, Tendsto (fun w ↦ J y w) (nhdsWithin 0 (Ioo 0 v₀)) (𝓝 (J y 0)) :=
      fun y hy ↦ ((hJ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hw ↦ ⟨mem_Ioi.mpr hy, hw⟩) 0 ⟨le_rfl, hv₀_pos⟩).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Ico_self)
    have h0 := tendsto_nhds_unique
      ((((hcont_y x hx).const_mul (x ^ (n - 1))).mul_const (hX 1)).congr'
        (eventuallyEq_nhdsWithin_of_eqOn fun w hw ↦ hIoo_rel x hx w hw))
      ((hcont_y 1 zero_lt_one).const_mul (hX x))
    rw [hJ0 x hx, hJ0 1 zero_lt_one] at h0
    have h0' : x ^ (n - 1) * (f x) ^ n * hX 1 = hX x * (f 1) ^ n :=
      mul_right_cancel₀ hM_pos.ne' (by linear_combination h0)
    refine mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (pow_pos hx (n - 1)).ne' (hhX_pos 1 zero_lt_one).ne') hf1_ne) ?_
    calc (x ^ (n - 1) * hX 1 * (f 1) ^ n) * J x v
        = (x ^ (n - 1) * J x v * hX 1) * (f 1) ^ n := by ring
      _ = (x ^ (n - 1) * (f x) ^ n * hX 1) * J 1 v := by
          rw [hIoo_rel x hx v ⟨hv_pos, hv.2⟩]; linear_combination -h0' * J 1 v
      _ = (x ^ (n - 1) * hX 1 * (f 1) ^ n) * ((1 / (f 1) ^ n) * (f x) ^ n * J 1 v) := by
          field_simp [hf1_ne]

private lemma lintegral_comp_mul_left_volume {c : ℝ} (hc : 0 < c) {H : ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w : ℝ, H (c * w) ∂volume = ENNReal.ofReal c⁻¹ * ∫⁻ v : ℝ, H v ∂volume := by
  have hm : Measurable (fun w : ℝ ↦ c * w) := measurable_const.mul measurable_id
  have hmap : (volume : Measure ℝ).map (fun w : ℝ ↦ c * w) = ENNReal.ofReal c⁻¹ • volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul,
      Real.volume_preimage_mul_left hc.ne', abs_inv, abs_of_pos hc]
  rw [← lintegral_map hH hm, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma continuousOn_setIntegral_Ioo_of_compact {g : ℝ → ℝ → ℝ} {K : Set ℝ} {a b : ℝ}
    (hK : IsCompact K) (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (K ×ˢ Icc a b)) :
    ContinuousOn (fun x ↦ ∫ v in Ioo a b, g x v) K := by
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).image_of_continuousOn hg |>.isBounded.exists_norm_le
  exact continuousOn_of_dominated (μ := volume.restrict (Ioo a b)) (bound := fun _ ↦ max M 0)
    (fun x hx ↦ ((hg.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hv ↦ ⟨hx, Ioo_subset_Icc_self hv⟩).aestronglyMeasurable measurableSet_Ioo))
    (fun x hx ↦ (ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦
      (hM _ (mem_image_of_mem _ (mk_mem_prod hx (Ioo_subset_Icc_self hv)))).trans
        (le_max_left _ _))
    (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦
      hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, Ioo_subset_Icc_self hv⟩)

private lemma lintegral_prod_set_ofReal {A B : Set ℝ} {g : ℝ × ℝ → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hg : ContinuousOn g (A ×ˢ B)) :
    ∫⁻ p in A ×ˢ B, ENNReal.ofReal (g p) = ∫⁻ x in A, ∫⁻ v in B, ENNReal.ofReal (g (x, v)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; refine lintegral_prod _ ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hg.aemeasurable (hA.prod hB)).ennreal_ofReal

private lemma indicator_const_mul_eq {α : Type*} (S : Set α) (g : α → ℝ≥0∞) :
    (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g x) = S.indicator g := by
  ext x; by_cases hx : x ∈ S <;> simp [hx]

private lemma factorization_of_rect_lintegral {v₀ : ℝ} (hv₀_pos : 0 < v₀) {hTilde : ℝ → ℝ → ℝ}
    (hh_cont : ContinuousOn (fun p : ℝ × ℝ ↦ hTilde p.1 p.2) (Ioi 0 ×ˢ Ioo 0 v₀))
    (hh_pos : ∀ x > 0, ∀ v ∈ Ioo 0 v₀, 0 < hTilde x v)
    (hh_nn : ∀ x > 0, ∀ v ∈ Ioo 0 v₀, 0 ≤ hTilde x v)
    {μ_X μ_V : Measure ℝ} [IsProbabilityMeasure μ_X] [IsProbabilityMeasure μ_V]
    (hrect : ∀ A B : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 → MeasurableSet B → B ⊆ Ioo 0 v₀ →
      μ_X A * μ_V B = ∫⁻ p in A ×ˢ B, ENNReal.ofReal (hTilde p.1 p.2)) :
    ∃ hX hV : ℝ → ℝ, (∀ x > 0, 0 < hX x) ∧ ∀ x > 0, ∀ v ∈ Ioo 0 v₀, hTilde x v = hX x * hV v := by
  let A₀ : Set ℝ := Ioo (1 / 2 : ℝ) (3 / 2 : ℝ); let B₀ : Set ℝ := Ioo (v₀ / 4) (3 * v₀ / 4)
  have hA₀_sub : A₀ ⊆ Ioi 0 := fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
  have hB₀_sub : B₀ ⊆ Ioo 0 v₀ := fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hA₀B₀_pos : 0 < μ_X A₀ * μ_V B₀ := by
    rw [hrect A₀ B₀ measurableSet_Ioo hA₀_sub measurableSet_Ioo hB₀_sub]
    let K₀ : Set (ℝ × ℝ) := Icc (3 / 4 : ℝ) (5 / 4 : ℝ) ×ˢ Icc (3 * v₀ / 8) (5 * v₀ / 8)
    have hK₀_sub : K₀ ⊆ A₀ ×ˢ B₀ := fun ⟨x, v⟩ ⟨hx, hv⟩ ↦
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(1, v₀ / 2), ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      (hh_cont.mono fun p hp ↦ ⟨hA₀_sub (hK₀_sub hp).1, hB₀_sub (hK₀_sub hp).2⟩)
    calc 0 < ENNReal.ofReal (hTilde p₀.1 p₀.2) * volume K₀ :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
            (hh_pos p₀.1 (hA₀_sub (hK₀_sub hp₀_mem).1) p₀.2 (hB₀_sub (hK₀_sub hp₀_mem).2))).ne'
            (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
                exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
                  (ENNReal.ofReal_pos.mpr (by linarith)).ne').ne')
      _ = ∫⁻ _ in K₀, ENNReal.ofReal (hTilde p₀.1 p₀.2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ p in K₀, ENNReal.ofReal (hTilde p.1 p.2) := setLIntegral_mono'
          (isCompact_Icc.isClosed.measurableSet.prod isCompact_Icc.isClosed.measurableSet)
          fun p hp ↦ ENNReal.ofReal_le_ofReal (hp₀_min hp)
      _ ≤ ∫⁻ p in A₀ ×ˢ B₀, ENNReal.ofReal (hTilde p.1 p.2) := lintegral_mono_set hK₀_sub
  let cV : ℝ := (μ_V B₀).toReal; let cX : ℝ := (μ_X A₀).toReal
  have hμX_A₀_pos : 0 < μ_X A₀ := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hA₀B₀_pos
  have hμV_B₀_pos : 0 < μ_V B₀ := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hA₀B₀_pos
  have hcV_pos : 0 < cV := ENNReal.toReal_pos hμV_B₀_pos.ne' (measure_ne_top μ_V B₀)
  have hcX_pos : 0 < cX := ENNReal.toReal_pos hμX_A₀_pos.ne' (measure_ne_top μ_X A₀)
  let hX : ℝ → ℝ := fun x ↦ (∫ v in B₀, hTilde x v) / cV
  let hV : ℝ → ℝ := fun v ↦ (∫ x in A₀, hTilde x v) / cX
  have hhX_slice_int : ∀ x > 0, IntegrableOn (fun v ↦ hTilde x v) B₀ volume := fun x hx ↦
    ((hh_cont.comp (Continuous.continuousOn (by fun_prop : Continuous fun v : ℝ ↦ (x, v)))
      fun v (hv : v ∈ Icc (v₀ / 4) (3 * v₀ / 4)) ↦ ⟨mem_Ioi.mpr hx, ⟨by linarith [hv.1],
        by linarith [hv.2]⟩⟩).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hhV_slice_int : ∀ v ∈ Ioo 0 v₀, IntegrableOn (fun x ↦ hTilde x v) A₀ volume := fun v hv ↦
    ((hh_cont.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ (x, v)))
      fun x (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) ↦
        ⟨mem_Ioi.mpr (by linarith [hx.1]), hv⟩).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hhX_pos : ∀ x > 0, 0 < hX x := fun x hx ↦ div_pos (pos_setIntegral_of_lt_on_Ioo
    (by linarith) (hhX_slice_int x hx) fun v hv ↦ hh_pos x hx v (hB₀_sub hv)) hcV_pos
  have hhV_pos : ∀ v ∈ Ioo 0 v₀, 0 < hV v := fun v hv ↦ div_pos (pos_setIntegral_of_lt_on_Ioo
    (by norm_num) (hhV_slice_int v hv) fun x hx ↦ hh_pos x (hA₀_sub hx) v hv) hcX_pos
  have hhX_cont : ContinuousOn hX (Ioi 0) := fun x₀ hx₀ ↦
    ((continuousOn_setIntegral_Ioo_of_compact (K := Icc (x₀ / 2) (2 * x₀)) (g := hTilde)
      isCompact_Icc (hh_cont.mono fun p hp ↦ ⟨mem_Ioi.mpr (by linarith [hp.1.1, mem_Ioi.mp hx₀]),
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)) x₀
      ⟨(half_lt_self hx₀).le, by linarith [mem_Ioi.mp hx₀]⟩ |>.mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds
        (Icc_mem_nhds (half_lt_self hx₀) (by linarith [mem_Ioi.mp hx₀])))).div_const cV
  have hhV_cont : ContinuousOn hV (Ioo 0 v₀) := fun v₀' hv₀' ↦
    ((continuousOn_setIntegral_Ioo_of_compact (K := Icc (v₀' / 2) ((v₀' + v₀) / 2))
      (g := fun v x ↦ hTilde x v) isCompact_Icc (hh_cont.comp (continuousOn_snd.prodMk
        continuousOn_fst) fun p hp ↦ ⟨mem_Ioi.mpr (by linarith [hp.2.1]),
        ⟨by linarith [hp.1.1, hv₀'.1], by linarith [hp.1.2, hv₀'.2]⟩⟩)) v₀'
      ⟨(half_lt_self hv₀'.1).le, by linarith [hv₀'.2]⟩ |>.mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Icc_mem_nhds (half_lt_self hv₀'.1) (by linarith [hv₀'.2])))).div_const
      cX
  have hμX_dens : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Ioi 0 →
      μ_X A = ∫⁻ x in A, ENNReal.ofReal (hX x) := fun {A} hA hA_sub ↦ by
    have h1 := hrect A B₀ hA hA_sub measurableSet_Ioo hB₀_sub
    rw [lintegral_prod_set_ofReal (g := fun p : ℝ × ℝ ↦ hTilde p.1 p.2)
        hA measurableSet_Ioo (hh_cont.mono (Set.prod_mono hA_sub hB₀_sub)),
      setLIntegral_congr_fun hA fun x hx ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hhX_slice_int x (hA_sub hx))
          ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ hh_nn x (hA_sub hx) v (hB₀_sub hv)),
          show ∫ v in B₀, hTilde x v = hX x * cV by dsimp only [hX]; rw [div_mul_cancel₀ _
            hcV_pos.ne'], ENNReal.ofReal_mul (hhX_pos x (hA_sub hx)).le,
          ENNReal.ofReal_toReal (measure_ne_top μ_V B₀)],
      lintegral_mul_const'' _ ((hhX_cont.mono hA_sub).aemeasurable hA).ennreal_ofReal] at h1
    exact (ENNReal.mul_left_inj hμV_B₀_pos.ne' (measure_ne_top μ_V B₀)).mp h1
  have hμV_dens : ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ Ioo 0 v₀ →
      μ_V B = ∫⁻ v in B, ENNReal.ofReal (hV v) := fun {B} hB hB_sub ↦ by
    have h1 := hrect A₀ B measurableSet_Ioo hA₀_sub hB hB_sub
    rw [lintegral_prod_set_ofReal (g := fun p : ℝ × ℝ ↦ hTilde p.1 p.2)
        measurableSet_Ioo hB (hh_cont.mono (Set.prod_mono hA₀_sub hB_sub)),
      lintegral_lintegral_swap (by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ((hh_cont.mono (Set.prod_mono hA₀_sub hB_sub)).aemeasurable
          (measurableSet_Ioo.prod hB)).ennreal_ofReal),
      setLIntegral_congr_fun hB fun v hv ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hhV_slice_int v (hB_sub hv))
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hh_nn x (hA₀_sub hx) v (hB_sub hv)),
          show ∫ x in A₀, hTilde x v = hV v * cX by dsimp only [hV]; rw [div_mul_cancel₀ _
            hcX_pos.ne'], ENNReal.ofReal_mul (hhV_pos v (hB_sub hv)).le,
          ENNReal.ofReal_toReal (measure_ne_top μ_X A₀), mul_comm],
      lintegral_const_mul'' _ ((hhV_cont.mono hB_sub).aemeasurable hB).ennreal_ofReal] at h1
    exact (ENNReal.mul_right_inj hμX_A₀_pos.ne' (measure_ne_top μ_X A₀)).mp h1
  refine ⟨hX, hV, hhX_pos, fun x₀ hx₀ v₀' hv₀' ↦ ?_⟩
  have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ hX p.1 * hV p.2) (Ioi 0 ×ˢ Ioo 0 v₀) :=
    (hhX_cont.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioo 0 v₀) ↦ hp.1).mul
      (hhV_cont.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioo 0 v₀) ↦ hp.2)
  have hrect_eq : ∀ {A B : Set ℝ}, MeasurableSet A → A ⊆ Ioi 0 →
      MeasurableSet B → B ⊆ Ioo 0 v₀ →
      ∫⁻ p in A ×ˢ B, ENNReal.ofReal (hTilde p.1 p.2) =
        ∫⁻ p in A ×ˢ B, ENNReal.ofReal (hX p.1 * hV p.2) := fun {A B} hA hA_sub hB hB_sub ↦ by
    rw [← hrect A B hA hA_sub hB hB_sub, hμX_dens hA hA_sub, hμV_dens hB hB_sub,
      lintegral_prod_set_ofReal (g := fun p : ℝ × ℝ ↦ hX p.1 * hV p.2)
        hA hB (hprod_cont.mono (Set.prod_mono hA_sub hB_sub))]
    have hinner : ∫⁻ x in A, ∫⁻ v in B, ENNReal.ofReal (hX (x, v).1 * hV (x, v).2) =
        ∫⁻ x in A, ENNReal.ofReal (hX x) * ∫⁻ v in B, ENNReal.ofReal (hV v) :=
      setLIntegral_congr_fun hA fun x hx ↦ by
        dsimp only
        rw [show (fun v ↦ ENNReal.ofReal (hX x * hV v)) =
              fun v ↦ ENNReal.ofReal (hX x) * ENNReal.ofReal (hV v) from
            funext fun v ↦ ENNReal.ofReal_mul (hhX_pos x (hA_sub hx)).le,
          lintegral_const_mul'' _ ((hhV_cont.mono hB_sub).aemeasurable hB).ennreal_ofReal]
    rw [hinner, lintegral_mul_const'' _ ((hhX_cont.mono hA_sub).aemeasurable hA).ennreal_ofReal]
  suffices hcontra : ∀ {g₁ g₂ : ℝ × ℝ → ℝ}, ContinuousOn g₁ (Ioi 0 ×ˢ Ioo 0 v₀) →
      ContinuousOn g₂ (Ioi 0 ×ˢ Ioo 0 v₀) → (∀ p ∈ Ioi 0 ×ˢ Ioo 0 v₀, 0 ≤ g₁ p) →
      (∀ {A B : Set ℝ}, MeasurableSet A → A ⊆ Ioi 0 → MeasurableSet B → B ⊆ Ioo 0 v₀ →
        ∫⁻ p in A ×ˢ B, ENNReal.ofReal (g₁ p) = ∫⁻ p in A ×ˢ B, ENNReal.ofReal (g₂ p)) →
      g₁ (x₀, v₀') < g₂ (x₀, v₀') → False by
    by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hcontra hh_cont hprod_cont (fun p hp ↦ hh_nn p.1 hp.1 p.2 hp.2)
        (fun hA hA_sub hB hB_sub ↦ hrect_eq hA hA_sub hB hB_sub) h1
    · exact hcontra hprod_cont hh_cont (fun p hp ↦ mul_nonneg (hhX_pos p.1 hp.1).le
        (hhV_pos p.2 hp.2).le) (fun hA hA_sub hB hB_sub ↦ (hrect_eq hA hA_sub hB hB_sub).symm) h2
  intro g₁ g₂ hg₁ hg₂ hg₁_nn heq_ab hlt
  let U₀ : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 v₀
  have hp₀_mem : (x₀, v₀') ∈ U₀ := ⟨mem_Ioi.mpr hx₀, hv₀'⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds hp₀_mem)
      (continuousAt_const.eventually_lt
        (((hg₂ (x₀, v₀') hp₀_mem).sub (hg₁ (x₀, v₀') hp₀_mem)).continuousAt
          ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds hp₀_mem)) (sub_pos.mpr hlt)))
  let A : Set ℝ := Ioo (x₀ - δ / 4) (x₀ + δ / 4); let B : Set ℝ := Ioo (v₀' - δ / 4) (v₀' + δ / 4)
  have hball : ∀ {x v}, x ∈ Icc (x₀ - δ / 4) (x₀ + δ / 4) → v ∈ Icc (v₀' - δ / 4) (v₀' + δ / 4) →
      dist (x, v) (x₀, v₀') < δ := fun hx hv ↦ by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have hK_sub : Icc (x₀ - δ / 4) (x₀ + δ / 4) ×ˢ Icc (v₀' - δ / 4) (v₀' + δ / 4) ⊆ U₀ :=
    fun ⟨x, v⟩ ⟨hx, hv⟩ ↦ (hδ (hball hx hv)).1
  have hAB_sub : A ×ˢ B ⊆ U₀ := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hK_sub
  exact not_setLIntegral_ofReal_eq_of_lt (measurableSet_Ioo.prod measurableSet_Ioo)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne')
    ((hg₁.mono hK_sub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    ((hg₂.mono hK_sub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (fun p hp ↦ hg₁_nn p (hAB_sub hp))
    (by rintro ⟨x, v⟩ ⟨hx, hv⟩
        exact sub_pos.mp (hδ (hball (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hv))).2)
    (heq_ab measurableSet_Ioo
      (fun x hx ↦ (hAB_sub (mk_mem_prod hx (⟨by linarith, by linarith⟩ : v₀' ∈ B))).1)
      measurableSet_Ioo
      (fun v hv ↦ (hAB_sub (mk_mem_prod (⟨by linarith, by linarith⟩ : x₀ ∈ A) hv)).2))

private lemma rect_lintegral_of_studentized_cov {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {cLower : ℝ} (hcLower_pos : 0 < cLower)
    (hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t)) {A B : Set ℝ}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Ioo 0 (cLower * Real.sqrt n / ((n : ℝ) - 1))) :
    (Measure.pi fun _ : Fin n ↦ F) (ProbabilityTheory.sampleMean ⁻¹' A ∩
      (fun x : Fin n → ℝ ↦ feasibleStatistic U x / ProbabilityTheory.sampleMean x) ⁻¹' B) =
      ∫⁻ p in A ×ˢ B, ENNReal.ofReal
        (((Nat.factorial n : ℝ) * Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)) *
          p.1 ^ (n - 1) * p.2 ^ (n - 2) * kernelJFn f U p.1 p.2) := by
  classical
  obtain ⟨hf_cont, hf_pos, _, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let statPair : (Fin n → ℝ) → ℝ × ℝ := fun x ↦
    (ProbabilityTheory.sampleMean x, feasibleStatistic U x / ProbabilityTheory.sampleMean x)
  have hstat_meas : Measurable statPair := (measurable_sampleMean_fin n).prodMk
    (hU.measurable_feasibleStatistic.div (measurable_sampleMean_fin n))
  let φ : (Fin n → ℝ) → ℝ≥0∞ := (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ statPair
  have hφ_meas : Measurable φ := (measurable_const.indicator (hA_meas.prod hB_meas)).comp hstat_meas
  have hLHS_eq : (Measure.pi fun _ : Fin n ↦ F) (ProbabilityTheory.sampleMean ⁻¹' A ∩
      (fun x : Fin n → ℝ ↦ feasibleStatistic U x / ProbabilityTheory.sampleMean x) ⁻¹' B) =
      ∫⁻ x, φ (fun i : Fin n ↦ TauCeti.orderStatistic i x) ∂(Measure.pi fun _ : Fin n ↦ F) := by
    rw [show ProbabilityTheory.sampleMean ⁻¹' A ∩
          (fun x : Fin n → ℝ ↦ feasibleStatistic U x / ProbabilityTheory.sampleMean x) ⁻¹' B =
          statPair ⁻¹' (A ×ˢ B) by ext x; simp [statPair],
      ← one_mul ((Measure.pi fun _ : Fin n ↦ F) _),
      ← lintegral_indicator_const (hstat_meas (hA_meas.prod hB_meas)) (1 : ℝ≥0∞)]
    refine lintegral_congr fun x ↦ ?_
    have hφ_ord : φ (fun i : Fin n ↦ TauCeti.orderStatistic i x) = φ x := by
      dsimp only [φ, Function.comp_apply, statPair]
      rw [show (fun i : Fin n ↦ TauCeti.orderStatistic i x) = x ∘ Tuple.sort x from
            funext fun i ↦ TauCeti.orderStatistic_def i x,
        ProbabilityTheory.sampleMean_comp_equiv, feasibleStatistic_comp_perm]
    rw [hφ_ord]; dsimp only [φ, Function.comp_apply, Set.indicator]; split_ifs <;> simp_all
  rw [hLHS_eq, lintegral_orderStatistic_eq_lintegral_orderedPosDomain (by omega : 1 ≤ n) hF hφ_meas,
    lintegral_orderedPosDomain_eq_lintegral_studentizedRange hn]
  have hR_set : (studentizedStrictRange n : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ)) =ᵐ[volume]
      studentizedRange n := MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr (studentizedStrictRange_subset_studentizedRange n),
      measure_empty], volume_studentizedRange_diff_strict_eq_zero hn⟩
  let uFun : (Fin (n - 2) → ℝ) → ℝ := fun t ↦ U (lambdaTilde t)
  have hu_pos : ∀ t ∈ studentizedDomain n, 0 < uFun t := fun t ht ↦
    lt_of_lt_of_le hcLower_pos (hcLower_le t ht)
  let κ : ℝ := (Nat.factorial n : ℝ) * Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)
  have hκ_pos : 0 < κ := mul_pos (mul_pos hfact_pos hsqrtn_pos) (Real.rpow_pos_of_pos hn1_pos _)
  let wJac : (Fin (n - 2) → ℝ) × ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * p.2.1 ^ (n - 1) * p.2.2 ^ (n - 2) *
      (sphereResidual (n - 2) p.1) ^ (-(1 / 2 : ℝ)) *
      (Nat.factorial n : ℝ) * ∏ i : Fin n, f (p.2.1 * (1 + p.2.2 * lambdaTilde p.1 i))
  have hstrict_eval : ∀ p ∈ studentizedStrictRange n, ENNReal.ofReal (studentizedJacobian2 n p) *
      (ENNReal.ofReal ((Nat.factorial n : ℝ) * ∏ i : Fin n, f (studentizedTransform2Inv p i)) *
        φ (studentizedTransform2Inv p)) = ENNReal.ofReal (wJac p) *
        (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1, uFun p.1 * p.2.2) := by
    rintro ⟨t, w₁, w₃⟩ hp
    have hres_pos := sphereResidual_pos_of_mem_studentizedStrictDomain
      (fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp) (n - 2) le_rfl
    have hw13 : 0 < w₁ ∧ 0 < w₃ :=
      ⟨(studentizedRange_def n ▸ studentizedStrictRange_subset_studentizedRange n hp).1,
        (studentizedRange_def n ▸ studentizedStrictRange_subset_studentizedRange n hp).2.1⟩
    obtain ⟨_, hy_smono⟩ := (orderedPosStrictDomain_iff_forall_pos (by omega : 1 ≤ n) _).mp
      (studentizedTransform2Inv_mem_orderedPosStrictDomain hn hp)
    have hT2_inv := studentizedTransform2_studentizedTransform2Inv hn hw13.1 hw13.2 hres_pos.le
    have hmean_eq : ProbabilityTheory.sampleMean (studentizedTransform2Inv (t, w₁, w₃)) = w₁ := by
      have h2 := congr_arg (fun q : (Fin (n - 2) → ℝ) × ℝ × ℝ ↦ q.2.1) hT2_inv
      rw [studentizedTransform2_def, studentizedTransform1_def] at h2; exact h2
    have hstd_eq : ProbabilityTheory.unbiasedSampleStdDev (studentizedTransform2Inv (t, w₁, w₃)) =
        w₁ * w₃ := by
      have h2 := congr_arg (fun q : (Fin (n - 2) → ℝ) × ℝ × ℝ ↦ q.2.2) hT2_inv
      rw [studentizedTransform2_def, studentizedTransform1_def, hmean_eq] at h2
      exact ((div_eq_iff hw13.1.ne').mp h2).trans (mul_comm _ _)
    have hvec_eq : studentizedOrderVec (studentizedTransform2Inv (t, w₁, w₃)) = lambdaTilde t := by
      ext i
      have hord_i : TauCeti.orderStatistic i (studentizedTransform2Inv (t, w₁, w₃)) =
          studentizedTransform2Inv (t, w₁, w₃) i := by
        rw [TauCeti.orderStatistic_def]
        exact congrFun (Tuple.unique_monotone (f := studentizedTransform2Inv (t, w₁, w₃))
          (τ := Equiv.refl (Fin n)) (Tuple.monotone_sort _) (by simpa using hy_smono.monotone)) i
      rw [studentizedOrderVec_apply, hord_i, hmean_eq, hstd_eq, studentizedTransform2Inv_def]
      field_simp [hw13.1.ne', hw13.2.ne']; ring
    have hφ_eval : φ (studentizedTransform2Inv (t, w₁, w₃)) =
        (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w₁, uFun t * w₃) := by
      dsimp only [φ, Function.comp_apply, statPair]
      rw [hU.feasibleStatistic_eq_mul_studentizedOrderVec (by omega : 2 ≤ n),
        hstd_eq, hmean_eq, hvec_eq]; dsimp only [uFun]; field_simp [hw13.1.ne']
    have hjac_nn : 0 ≤ Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
        w₁ ^ (n - 1) * w₃ ^ (n - 2) * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hsqrtn_pos.le
        (Real.rpow_nonneg hn1_pos.le _)) (pow_nonneg hw13.1.le _)) (pow_nonneg hw13.2.le _))
        (Real.rpow_nonneg hres_pos.le _)
    rw [hφ_eval, studentizedJacobian2_eq_of_pos hw13.1 hw13.2, ← mul_assoc,
      ← ENNReal.ofReal_mul hjac_nn]
    congr 2; dsimp only [wJac]; simp only [studentizedTransform2Inv_def]; ring
  rw [← Measure.restrict_congr_set hR_set,
    setLIntegral_congr_fun (measurableSet_studentizedStrictRange hn) hstrict_eval,
    Measure.restrict_congr_set hR_set]
  have hf₀_meas := measurable_indicator_Ioi_of_continuousOn hf_cont
  have huExt_meas := measurable_extend_studentizedDomain n (continuousOn_uFun hn hU)
  let uExt : (Fin (n - 2) → ℝ) → ℝ :=
    Function.extend Subtype.val (fun s : studentizedDomain n ↦ uFun s.1) (fun _ ↦ 1)
  let fProd : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ := fun x w t ↦
    ∏ i : Fin n, if 0 < x * (1 + w * lambdaTilde t i) then f (x * (1 + w * lambdaTilde t i)) else 0
  have hfProd_eq : ∀ {t x w}, t ∈ studentizedDomain n → 0 < x → 0 ≤ w →
      w < Real.sqrt n / ((n : ℝ) - 1) →
      fProd x w t = ∏ i : Fin n, f (x * (1 + w * lambdaTilde t i)) := fun ht hx hw0 hw1 ↦
    Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦
      False.elim (h (mul_pos hx (one_add_mul_lambdaTilde_pos hn ht hw0 hw1 i)))
  let gAll : (Fin (n - 2) → ℝ) × ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * p.2.1 ^ (n - 1) * p.2.2 ^ (n - 2) *
      (sphereResidual (n - 2) p.1) ^ (-(1 / 2 : ℝ)) * (Nat.factorial n : ℝ) *
      fProd p.2.1 p.2.2 p.1
  let F_all : (Fin (n - 2) → ℝ) × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    (studentizedDomain n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
      (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2.1 *
        (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (uExt p.1 * p.2.2) * ENNReal.ofReal (gAll p)))
  have hF_meas : Measurable F_all :=
    ((measurable_const.indicator (measurableSet_studentizedDomain n)).comp measurable_fst).mul
      (((measurable_const.indicator hA_meas).comp (measurable_fst.comp measurable_snd)).mul
        (((measurable_const.indicator hB_meas).comp
          ((huExt_meas.comp measurable_fst).mul (measurable_snd.comp measurable_snd))).mul
          ((((by fun_prop : Measurable fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ ↦
              Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
                p.2.1 ^ (n - 1) * p.2.2 ^ (n - 2)).mul
            ((continuous_sphereResidual (n - 2)).measurable.pow_const _ |>.comp measurable_fst)).mul
            measurable_const |>.mul (Finset.measurable_prod _ fun i _ ↦ hf₀_meas.comp
              ((measurable_fst.comp measurable_snd).mul
                (measurable_const.add ((measurable_snd.comp measurable_snd).mul
                  ((continuous_lambdaTilde hn i).measurable.comp
                    measurable_fst)))))).ennreal_ofReal)))
  have hrange_eq_all : ∫⁻ p in studentizedRange n, ENNReal.ofReal (wJac p) *
      (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1, uFun p.1 * p.2.2) = ∫⁻ p, F_all p := by
    rw [← lintegral_indicator (measurableSet_studentizedRange hn)]
    refine lintegral_congr fun ⟨t, w₁, w₃⟩ ↦ ?_
    by_cases hAB : w₁ ∈ A ∧ uFun t * w₃ ∈ B
    · by_cases ht : t ∈ studentizedDomain n
      · have hp_mem : (t, w₁, w₃) ∈ studentizedRange n :=
          (mem_studentizedRange_iff_mem_studentizedDomain hn (hA_sub hAB.1)
            (pos_of_mul_pos_right (hB_sub hAB.2).1 (hu_pos t ht).le)
            (lt_bound_of_mul_lt hn hcLower_pos (hcLower_le t ht) (hB_sub hAB.2).2).le).mpr ht
        have hg_eq : gAll (t, w₁, w₃) = wJac (t, w₁, w₃) := by
          dsimp only [gAll, wJac]; rw [hfProd_eq ht (hA_sub hAB.1)
            (nonneg_of_mul_nonneg_right (hB_sub hAB.2).1.le (hu_pos t ht))
            (lt_bound_of_mul_lt hn hcLower_pos (hcLower_le t ht) (hB_sub hAB.2).2)]
        have huExt_t : uExt t = uFun t := extend_studentizedDomain_eq ht
        dsimp only [F_all]; rw [huExt_t]
        simp [hp_mem, mk_mem_prod hAB.1 hAB.2, ht, hAB.1, hAB.2, hg_eq]
      · rw [Set.indicator_of_notMem fun hp ↦
          ht (fst_mem_studentizedDomain_of_mem_studentizedRange hp)]
        dsimp only [F_all]; rw [Set.indicator_of_notMem ht, zero_mul]
    · have h0 : (studentizedRange n).indicator (fun p ↦ ENNReal.ofReal (wJac p) *
          (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1, uFun p.1 * p.2.2)) (t, w₁, w₃) = 0 := by
        dsimp only [Set.indicator]; split_ifs <;> simp_all
      rw [h0]; dsimp only [F_all]; rcases not_and_or.mp hAB with hA' | hB'
      · simp [hA']
      · by_cases ht : t ∈ studentizedDomain n
        · have huExt_t : uExt t = uFun t := extend_studentizedDomain_eq ht
          rw [huExt_t]; simp [hB']
        · simp [ht]
  let gKern : (Fin (n - 2) → ℝ) → ℝ → ℝ → ℝ := fun t x v ↦ κ * x ^ (n - 1) * v ^ (n - 2) *
    (wBaseFn U t * ∏ i : Fin n, f (x * (1 + v * (lambdaTilde t i / uFun t))))
  rw [hrange_eq_all, Measure.volume_eq_prod, lintegral_prod F_all hF_meas.aemeasurable]
  have hinner_t : ∀ t : Fin (n - 2) → ℝ, ∫⁻ q : ℝ × ℝ, F_all (t, q) ∂volume =
      (studentizedDomain n).indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
        ∫⁻ q in A ×ˢ B, ENNReal.ofReal (gKern t q.1 q.2) := fun t ↦ by
    by_cases ht : t ∈ studentizedDomain n
    · simp only [Set.indicator_of_mem ht, one_mul]
      rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ ↦ F_all (t, q))
        (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      have huExt_t : uExt t = uFun t := extend_studentizedDomain_eq ht
      have hw₁_step : ∀ w₁ : ℝ, ∫⁻ w₃ : ℝ, F_all (t, w₁, w₃) ∂volume =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w₁ * ∫⁻ v in B, ENNReal.ofReal (gKern t w₁ v) := by
        intro w₁; by_cases hw₁ : w₁ ∈ A
        · simp only [Set.indicator_of_mem hw₁, one_mul]
          let H : ℝ → ℝ≥0∞ := fun v ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
            ENNReal.ofReal (κ * w₁ ^ (n - 1) * v ^ (n - 2) *
              (wBaseFn U t * fProd w₁ (v / uFun t) t))
          have hH_meas : Measurable H := (measurable_const.indicator hB_meas).mul
            (((by fun_prop : Measurable fun v : ℝ ↦ κ * w₁ ^ (n - 1) * v ^ (n - 2)).mul
              (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hf₀_meas.comp
                (by fun_prop : Measurable fun v : ℝ ↦
                  w₁ * (1 + v / uFun t * lambdaTilde t i))))).ennreal_ofReal)
          have hF_eq_H : (fun w₃ : ℝ ↦ F_all (t, w₁, w₃)) =
              fun w₃ : ℝ ↦ ENNReal.ofReal (uFun t) * H (uFun t * w₃) := by
            ext w₃; by_cases hw₃_mem : uFun t * w₃ ∈ B
            · have hp1 : fProd w₁ w₃ t = ∏ i : Fin n, f (w₁ * (1 + w₃ * lambdaTilde t i)) :=
                hfProd_eq ht (hA_sub hw₁)
                  (nonneg_of_mul_nonneg_right (hB_sub hw₃_mem).1.le (hu_pos t ht))
                  (lt_bound_of_mul_lt hn hcLower_pos (hcLower_le t ht) (hB_sub hw₃_mem).2)
              have hp2 : fProd w₁ (uFun t * w₃ / uFun t) t =
                  ∏ i : Fin n, f (w₁ * (1 + w₃ * lambdaTilde t i)) := by
                rw [mul_div_cancel_left₀ _ (hu_pos t ht).ne']; exact hp1
              simp only [F_all, H, gAll, huExt_t, Set.indicator_of_mem ht,
                Set.indicator_of_mem hw₁, Set.indicator_of_mem hw₃_mem, one_mul, hp1, hp2]
              rw [← ENNReal.ofReal_mul (hu_pos t ht).le]; congr 1; dsimp only [κ, wBaseFn]
              have hrpow_eq : uFun t * (uFun t ^ (n - 2) * uFun t ^ (-(((n : ℝ) - 1)))) = 1 := by
                rw [← Real.rpow_natCast, show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by
                    rw [Nat.cast_sub (by omega), Nat.cast_ofNat],
                  ← Real.rpow_add (hu_pos t ht), show ((n : ℝ) - 2) + -(((n : ℝ) - 1)) = -1 by ring,
                  Real.rpow_neg_one, mul_inv_cancel₀ (hu_pos t ht).ne']
              symm
              calc uFun t * ((Nat.factorial n : ℝ) * Real.sqrt n *
                    ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * w₁ ^ (n - 1) * (uFun t * w₃) ^ (n - 2) *
                    (uFun t ^ (-(((n : ℝ) - 1))) * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) *
                      ∏ i : Fin n, f (w₁ * (1 + w₃ * lambdaTilde t i))))
                  = (uFun t * (uFun t ^ (n - 2) * uFun t ^ (-(((n : ℝ) - 1))))) *
                      (Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
                        w₁ ^ (n - 1) * w₃ ^ (n - 2) *
                        (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) * (Nat.factorial n : ℝ) *
                        ∏ i : Fin n, f (w₁ * (1 + w₃ * lambdaTilde t i))) := by
                      rw [mul_pow]; ring
                _ = _ := by rw [hrpow_eq, one_mul]
            · simp [F_all, H, huExt_t, hw₃_mem]
          have hH_eq_ind : H = B.indicator (fun v ↦ ENNReal.ofReal (gKern t w₁ v)) := by
            ext v; by_cases hv : v ∈ B
            · simp only [H, gKern, Set.indicator_of_mem hv, one_mul,
                hfProd_eq ht (hA_sub hw₁) (div_nonneg (hB_sub hv).1.le (hu_pos t ht).le)
                  (div_u_lt_bound hn hcLower_pos (hcLower_le t ht) (hB_sub hv).1.le (hB_sub hv).2),
                div_mul_eq_mul_div, mul_div_assoc]
            · simp [H, hv]
          rw [hF_eq_H, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_comp_mul_left_volume (hu_pos t ht) hH_meas, ← mul_assoc,
            ← ENNReal.ofReal_mul (hu_pos t ht).le, mul_inv_cancel₀ (hu_pos t ht).ne',
            ENNReal.ofReal_one, one_mul, hH_eq_ind, lintegral_indicator hB_meas]
        · simp [F_all, hw₁, zero_mul]
      simp_rw [hw₁_step]
      rw [indicator_const_mul_eq, lintegral_indicator hA_meas,
        ← lintegral_prod_set_ofReal (g := fun q : ℝ × ℝ ↦ gKern t q.1 q.2) hA_meas hB_meas
          (((continuousOn_const.mul (continuousOn_fst.pow _)).mul (continuousOn_snd.pow _)).mul
            (continuousOn_const.mul (continuousOn_finset_prod_aux Finset.univ _ fun i _ ↦
              hf_cont.comp (continuousOn_fst.mul
                (continuousOn_const.add (continuousOn_snd.mul continuousOn_const)))
              fun q hq ↦ mem_Ioi.mpr (arg_pos_of_mem_studentizedDomain hn hcLower_pos
                (hcLower_le t ht) (hA_sub hq.1) (hB_sub hq.2).1.le (hB_sub hq.2).2 ht i)))),
        Measure.volume_eq_prod]
    · simp [F_all, ht, zero_mul]
  simp_rw [hinner_t]
  rw [indicator_const_mul_eq, lintegral_indicator (measurableSet_studentizedDomain n)]
  have hswap_aem : AEMeasurable
      (fun r : (Fin (n - 2) → ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (gKern r.1 r.2.1 r.2.2))
      ((volume.restrict (studentizedDomain n)).prod (volume.restrict (A ×ˢ B))) := by
    have hm1 : Measurable fun r : (Fin (n - 2) → ℝ) × (ℝ × ℝ) ↦
        κ * r.2.1 ^ (n - 1) * r.2.2 ^ (n - 2) *
          ((uExt r.1) ^ (-(((n : ℝ) - 1))) * (sphereResidual (n - 2) r.1) ^ (-(1 / 2 : ℝ))) :=
      ((by fun_prop : Measurable fun r : (Fin (n - 2) → ℝ) × (ℝ × ℝ) ↦
          κ * r.2.1 ^ (n - 1) * r.2.2 ^ (n - 2)).mul
        (((huExt_meas.comp measurable_fst).pow_const _).mul
          ((continuous_sphereResidual (n - 2)).measurable.pow_const _ |>.comp measurable_fst)))
    have hm2 : Measurable fun r : (Fin (n - 2) → ℝ) × (ℝ × ℝ) ↦
        fProd r.2.1 (r.2.2 / uExt r.1) r.1 :=
      Finset.measurable_prod _ fun i _ ↦ hf₀_meas.comp ((measurable_fst.comp measurable_snd).mul
        (measurable_const.add (((measurable_snd.comp measurable_snd).div
          (huExt_meas.comp measurable_fst)).mul
          ((continuous_lambdaTilde hn i).measurable.comp measurable_fst))))
    refine (hm1.mul hm2).ennreal_ofReal.aemeasurable.congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_studentizedDomain n).prod
      (hA_meas.prod hB_meas))] with ⟨t, w₁, v⟩ ⟨ht, hw₁, hv⟩
    have huExt_eq : uExt t = uFun t := extend_studentizedDomain_eq ht
    have hprod_eq := hfProd_eq ht (hA_sub hw₁) (div_nonneg (hB_sub hv).1.le (hu_pos t ht).le)
      (div_u_lt_bound hn hcLower_pos (hcLower_le t ht) (hB_sub hv).1.le (hB_sub hv).2)
    simp only [gKern, wBaseFn, Pi.mul_apply, huExt_eq, hprod_eq, mul_assoc, uFun,
      div_mul_eq_mul_div, mul_div_assoc]
  rw [lintegral_lintegral_swap hswap_aem]
  refine setLIntegral_congr_fun (hA_meas.prod hB_meas) fun ⟨w₁, v⟩ ⟨hw₁, hv⟩ ↦ ?_
  have hconst_nn : 0 ≤ κ * w₁ ^ (n - 1) * v ^ (n - 2) :=
    mul_nonneg (mul_nonneg hκ_pos.le (pow_nonneg (hA_sub hw₁).le _)) (pow_nonneg (hB_sub hv).1.le _)
  rw [show ∫⁻ t in studentizedDomain n, ENNReal.ofReal (gKern t w₁ v) =
        ENNReal.ofReal (κ * w₁ ^ (n - 1) * v ^ (n - 2)) *
          ∫⁻ t in studentizedDomain n, ENNReal.ofReal
            (wBaseFn U t * ∏ i : Fin n, f (w₁ * (1 + v * (lambdaTilde t i / uFun t)))) by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun (measurableSet_studentizedDomain n) fun _ _ ↦
          ENNReal.ofReal_mul hconst_nn,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_wBaseFn_mul_slice hn hF hU hcLower_pos hcLower_le
        (hA_sub hw₁) (hB_sub hv).1.le (hB_sub hv).2)
      ((ae_restrict_mem (measurableSet_studentizedDomain n)).mono fun t ht ↦
        mul_nonneg (wBaseFn_nonneg hcLower_pos hcLower_le ht) (Finset.prod_nonneg fun i _ ↦
          (hf_pos _ (arg_pos_of_mem_studentizedDomain hn hcLower_pos (hcLower_le t ht)
            (hA_sub hw₁) (hB_sub hv).1.le (hB_sub hv).2 ht i)).le)),
    ← ENNReal.ofReal_mul hconst_nn]
  rfl

/-! ### 3. Section 3 Theorem 1 & Corollaries 1--7 -/

/-- **Theorem 1** (`arXiv:2207.11473`, Section 3): for `n ≥ 3`, a distribution `F` with positive
continuous density `f` on `(0, ∞)`, and a feasible definite function `U` of degree `1`, the sample
mean $\overline{X}_n$ and the quotient $Z_n / \overline{X}_n$ are independent if and only if
`F` is a Gamma distribution. -/
theorem theorem1 {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ} (hF : HasPosContDensityOnIoi F f)
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ feasibleStatistic U (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  refine ⟨fun hindep ↦ ?_, fun hγ ↦
    hU.indepFun_sampleMean_feasibleStatistic_div_of_isGammaLaw (by omega : 1 ≤ n) hγ hind hlaw⟩
  obtain ⟨_, hf_pos, _, _⟩ := (hasPosContDensityOnIoi_def F f).mp hF
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨cLower, _, hcLower_pos, _, hc_bounds⟩ :=
    exists_pos_bounds_on_orderedUnitSphere (by omega : 2 ≤ n) hU
  have hcLower_le : ∀ t ∈ studentizedDomain n, cLower ≤ U (lambdaTilde t) := fun t ht ↦
    (hc_bounds _ (lambdaTilde_mem_orderedUnitSphere hn ht)).1
  let v₀ : ℝ := cLower * Real.sqrt n / ((n : ℝ) - 1)
  have hv₀_pos : 0 < v₀ := div_pos (mul_pos hcLower_pos hsqrtn_pos) hn1_pos
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F
  have hindep_pi := indepFun_pi_of_iIndepFun (by omega : 1 ≤ n) hU hind hlaw hindep
  have hf_meas := measurable_sampleMean_fin n
  have hg_meas : Measurable (fun x : Fin n → ℝ ↦
      feasibleStatistic U x / ProbabilityTheory.sampleMean x) :=
    hU.measurable_feasibleStatistic.div hf_meas
  have : IsProbabilityMeasure (μ_pi.map (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (μ_pi.map (fun x : Fin n → ℝ ↦ feasibleStatistic U x / ProbabilityTheory.sampleMean x)) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  let κ : ℝ := (Nat.factorial n : ℝ) * Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)
  have hκ_pos : 0 < κ := mul_pos (mul_pos hfact_pos hsqrtn_pos) (Real.rpow_pos_of_pos hn1_pos _)
  have hJ_cont := continuousOn_kernelJFn hn hF hU hcLower_pos hcLower_le le_rfl
  have hh_pos : ∀ x > 0, ∀ v ∈ Ioo 0 v₀, 0 < κ * x ^ (n - 1) * v ^ (n - 2) * kernelJFn f U x v :=
    fun x hx v hv ↦ mul_pos (mul_pos (mul_pos hκ_pos (pow_pos hx _)) (pow_pos hv.1 _))
      (kernelJFn_pos hn hF hU hcLower_pos hcLower_le le_rfl hx hv)
  obtain ⟨hX, _, hhX_pos, hfac⟩ := factorization_of_rect_lintegral hv₀_pos
    (((continuousOn_const.mul (continuousOn_fst.pow _)).mul
      (continuousOn_snd.pow _)).mul (hJ_cont.mono (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)))
    hh_pos (fun x hx v hv ↦ (hh_pos x hx v hv).le) fun A B hA hA_sub hB hB_sub ↦ by
      rw [Measure.map_apply hf_meas hA, Measure.map_apply hg_meas hB,
        ← hindep_pi.measure_inter_preimage_eq_mul (s := A) (t := B) hA hB]
      exact rect_lintegral_of_studentized_cov hn hF hU hcLower_pos hcLower_le hA hA_sub hB hB_sub
  exact isGammaLaw_of_isGammaDensityOnIoi hF
    (isGammaDensityOnIoi_of_integroFunctional_kernel hn hF hU hcLower_pos hcLower_le hv₀_pos
      (integroFunctional_kernel_of_factorization (n := n) hf_pos hv₀_pos hκ_pos
        (pos_integral_wBaseFn hn hU hcLower_pos hcLower_le) hJ_cont
        (fun x _ ↦ kernelJFn_zero f U x) hhX_pos hfac))

/-- Density-level formulation of **Theorem 1** (`arXiv:2207.11473`, Section 3): under the
hypotheses of `theorem1`, $\overline{X}_n \perp\!\!\!\perp Z_n / \overline{X}_n$ holds if and
only if `f` is a Gamma density on `(0, ∞)`. -/
theorem theorem1_isGammaDensityOnIoi {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ feasibleStatistic U (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ IsGammaDensityOnIoi f :=
  (theorem1 hn hF hU hind hlaw).trans
    ⟨isGammaDensityOnIoi_of_isGammaLaw hF, isGammaLaw_of_isGammaDensityOnIoi hF⟩

/-- **Corollary 1** (`arXiv:2207.11473`, Section 3): for `n ≥ 3` and a distribution `F` with
positive continuous density on `(0, ∞)`, $\overline{X}_n$ and $R_n / \overline{X}_n$ are
independent if and only if `F` is a Gamma distribution. -/
theorem corollary1_sampleRange_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleRange (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_rangeBaseFun_eq_sampleRange] using
    theorem1 hn hF (isFeasibleDefinite_rangeBaseFun (by omega : 2 ≤ n)) hind hlaw

/-- **Corollary 2** (`arXiv:2207.11473`, Section 3, Eq. (3)): for `n ≥ 3`, monotone weights
$a_1 \le \cdots \le a_n$ not all equal, and a distribution `F` with positive continuous density on
`(0, ∞)`, $\overline{X}_n$ and $(\sum_{i=1}^n a_i (X_{(i)} - \overline{X}_n)) / \overline{X}_n$
are independent if and only if `F` is a Gamma distribution. -/
theorem corollary2_linearOrderStat_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ}
    {f : ℝ → ℝ} (hF : HasPosContDensityOnIoi F f) {a : Fin n → ℝ} (ha_mono : Monotone a)
    (ha_ne : ∃ i j, a i ≠ a j) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ (∑ i : Fin n, a i * (TauCeti.orderStatistic i (fun k ↦ X k ω) -
        ProbabilityTheory.sampleMean (fun k ↦ X k ω))) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_linearBaseFun_eq] using
    theorem1 hn hF (isFeasibleDefinite_linearBaseFun ha_mono ha_ne) hind hlaw

/-- Specialization of **Corollary 2** to the weights $(-1, 0, \dots, 0, 1)$, recovering
**Corollary 1** (`arXiv:2207.11473`, Section 3). -/
theorem corollary2_specializes_to_corollary1 {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleRange (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  obtain ⟨h0, h1⟩ := rangeLinearWeights_endpoints (by omega : 2 ≤ n)
  simpa only [← feasibleStatistic_linearBaseFun_eq, linearBaseFun_range_specialization,
    feasibleStatistic_rangeBaseFun_eq_sampleRange] using
    corollary2_linearOrderStat_characterization hn hF (monotone_rangeLinearWeights n)
      ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, by linarith⟩ hind hlaw

/-- **Corollary 3** (`arXiv:2207.11473`, Section 3, Eq. (4)): for `n ≥ 3`, `p > 0`, and
nonnegative weights $a_i \ge 0$ with $a_1 > 0$ and $a_n > 0$, $\overline{X}_n$ and
$(\sum_{i=1}^n a_i |X_{(i)} - \overline{X}_n|^p)^{1/p} / \overline{X}_n$ are independent if and
only if `F` is a Gamma distribution. -/
theorem corollary3_weightedPow_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {p : ℝ} (hp : 0 < p) {a : Fin n → ℝ}
    (ha0 : 0 < a ⟨0, by omega⟩) (han : 0 < a ⟨n - 1, by omega⟩) (ha_nonneg : ∀ i, 0 ≤ a i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ (∑ i : Fin n, a i * |TauCeti.orderStatistic i (fun k ↦ X k ω) -
        ProbabilityTheory.sampleMean (fun k ↦ X k ω)| ^ p) ^ (1 / p) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_rpow_inv, feasibleStatistic_weightedPowBaseFun_eq] using
    theorem1 hn hF
      (isFeasibleDefinite_weightedPowBaseFun (by omega : 2 ≤ n) hp ha0 han ha_nonneg).rpow_inv
      hind hlaw

/-- Specialization of **Corollary 3** to $p = 2$ and $a_i = 1/(n - 1)$, recovering the smooth case
of the classical characterization via $S_n / \overline{X}_n$ (`arXiv:2207.11473`, Section 3). -/
theorem corollary3_specializes_to_sampleStdDev {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 1 / ((n : ℝ) - 1) := div_pos one_pos (by linarith)
  simpa only [← feasibleStatistic_weightedPowBaseFun_eq,
    feasibleStatistic_weightedPowBaseFun_two_rpow_inv_eq_unbiasedSampleStdDev] using
    corollary3_weightedPow_characterization hn hF zero_lt_two
      (a := fun _ : Fin n ↦ 1 / ((n : ℝ) - 1)) hpos hpos (fun _ ↦ hpos.le) hind hlaw

/-- **Corollary 4** (`arXiv:2207.11473`, Section 3, Eq. (5)): for `n ≥ 3`, `p > 0`, and
nonnegative weights $a_{i,j} \ge 0$ with $a_{1,n} + a_{n,1} > 0$, $\overline{X}_n$ and
$(\sum_{i,j} a_{i,j} |X_{(i)} - X_{(j)}|^p)^{1/p} / \overline{X}_n$ are independent if and only
if `F` is a Gamma distribution. -/
theorem corollary4_pairwiseDiff_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {p : ℝ} (hp : 0 < p) {a : Fin n → Fin n → ℝ}
    (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (ha_pos : 0 < a ⟨0, by omega⟩ ⟨n - 1, by omega⟩ + a ⟨n - 1, by omega⟩ ⟨0, by omega⟩)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ (∑ i : Fin n, ∑ j : Fin n, a i j *
        |TauCeti.orderStatistic i (fun k ↦ X k ω) -
          TauCeti.orderStatistic j (fun k ↦ X k ω)| ^ p) ^ (1 / p) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_rpow_inv, feasibleStatistic_pairwiseDiffBaseFun_eq] using
    theorem1 hn hF
      (isFeasibleDefinite_pairwiseDiffBaseFun (by omega : 2 ≤ n) hp ha_nonneg ha_pos).rpow_inv
      hind hlaw

/-- **Corollary 5** (`arXiv:2207.11473`, Section 3, Eq. (6)): for `n ≥ 3` and a distribution `F`
with positive continuous density on `(0, ∞)`, $\overline{X}_n$ and $G_n / \overline{X}_n$ (where
$G_n$ is Gini's mean difference) are independent if and only if `F` is a Gamma distribution. -/
theorem corollary5_giniMeanDiff_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleGiniMeanDiff (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_giniBaseFun_eq_sampleGiniMeanDiff] using
    theorem1 hn hF (isFeasibleDefinite_giniBaseFun (by omega : 2 ≤ n)) hind hlaw

/-- Derivation of **Corollary 5** as a special case of **Corollary 4** with $p = 1$ and
$a_{i,j} = \frac{1}{n(n-1)}$ (`arXiv:2207.11473`, Section 3). -/
theorem corollary5_via_corollary4 {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleGiniMeanDiff (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := div_pos one_pos (by nlinarith)
  have hcor4 := corollary4_pairwiseDiff_characterization hn hF zero_lt_one
    (a := fun _ _ : Fin n ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1)))
    (fun _ _ ↦ hc_pos.le) (by linarith) hind hlaw
  simp_rw [← feasibleStatistic_pairwiseDiffBaseFun_eq, ← giniBaseFun_eq_pairwiseDiffBaseFun,
    div_one, Real.rpow_one, feasibleStatistic_giniBaseFun_eq_sampleGiniMeanDiff] at hcor4
  exact hcor4

/-- Derivation of **Corollary 5** as a special case of **Corollary 2** with L-statistic weights
$a_i = \frac{4}{n(n-1)}(i - \frac{n+1}{2})$ (`arXiv:2207.11473`, Section 3). -/
theorem corollary5_via_corollary2 {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleGiniMeanDiff (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F := by
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by rw [Fin.lt_def]; dsimp; omega
  simpa only [← feasibleStatistic_linearBaseFun_eq,
    feasibleStatistic_linearBaseFun_giniLinearWeights_eq_sampleGiniMeanDiff] using
    corollary2_linearOrderStat_characterization hn hF
      (strictMono_giniLinearWeights (by omega : 2 ≤ n)).monotone
      ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, (strictMono_giniLinearWeights (by omega : 2 ≤ n) hlt).ne⟩
      hind hlaw

/-- **Corollary 6** (`arXiv:2207.11473`, Section 3, Eq. (7)): for `n ≥ 3` and a real positive
definite matrix `A`, $\overline{X}_n$ and
$(\sum_{i,j} A_{i,j}(X_{(i)} - \overline{X}_n)(X_{(j)} - \overline{X}_n))^{1/2} / \overline{X}_n$
are independent if and only if `F` is a Gamma distribution. -/
theorem corollary6_quadForm_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ (∑ i : Fin n, ∑ j : Fin n, A i j *
        (TauCeti.orderStatistic i (fun k ↦ X k ω) - ProbabilityTheory.sampleMean (fun k ↦ X k ω)) *
        (TauCeti.orderStatistic j (fun k ↦ X k ω) - ProbabilityTheory.sampleMean (fun k ↦ X k ω))) ^
        (1 / (2 : ℝ)) / ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔
    ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_rpow_inv, feasibleStatistic_quadFormBaseFun_eq] using
    theorem1 hn hF (isFeasibleDefinite_quadFormBaseFun hA).rpow_inv hind hlaw

/-- **Corollary 7** (`arXiv:2207.11473`, Section 3, Eq. (8)): for `n ≥ 3`, `p > 0`, `q > 0`, and
nonnegative weights $a_{i,j} \ge 0$ with $a_{1,1} > 0$ and $a_{n,n} > 0$, $\overline{X}_n$ and
$(\sum_{i,j} a_{i,j}|X_{(i)} - \overline{X}_n|^p |X_{(j)} - \overline{X}_n|^q)^{1/(p+q)} /
\overline{X}_n$ are independent if and only if `F` is a Gamma distribution. -/
theorem corollary7_bilinearPow_characterization {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {a : Fin n → Fin n → ℝ} (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (ha00 : 0 < a ⟨0, by omega⟩ ⟨0, by omega⟩) (hann : 0 < a ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ (∑ i : Fin n, ∑ j : Fin n, a i j *
        |TauCeti.orderStatistic i (fun k ↦ X k ω) - ProbabilityTheory.sampleMean (fun k ↦ X k ω)| ^
          p *
        |TauCeti.orderStatistic j (fun k ↦ X k ω) - ProbabilityTheory.sampleMean (fun k ↦ X k ω)| ^
          q) ^ (1 / (p + q)) / ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔
    ProbabilityTheory.IsGammaLaw F := by
  simpa only [feasibleStatistic_rpow_inv, feasibleStatistic_bilinearPowBaseFun_eq] using
    theorem1 hn hF
      (isFeasibleDefinite_bilinearPowBaseFun (by omega : 2 ≤ n) hp hq ha_nonneg ha00 hann).rpow_inv
      hind hlaw

/-! ### 4. Section 6 Two-Sample Results, Conjectures 1--2 & Joint Witness -/

/-- Section 6 two-sample smoothness-free characterization for the sample range ($n = 2$):
without any continuity or density assumptions on `F`, $\overline{X}_2 \perp\!\!\!\perp R_2 /
\overline{X}_2$ holds if and only if `F` is a Gamma distribution. -/
theorem corollary1_fin_two_without_smoothness {F : Measure ℝ} [IsProbabilityMeasure F]
    (hpos : F (Iic 0) = 0) (hnd : ∀ c : ℝ, F ≠ Measure.dirac c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 2 → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleRange (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F :=
  ProbabilityTheory.indepFun_sampleMean_sampleRange_div_fin_two_iff_isGammaLaw hpos hnd hind hlaw

/-- Section 6 two-sample smoothness-free characterization for Gini's mean difference ($n = 2$):
without any continuity or density assumptions on `F`, $\overline{X}_2 \perp\!\!\!\perp G_2 /
\overline{X}_2$ holds if and only if `F` is a Gamma distribution. -/
theorem corollary5_fin_two_without_smoothness {F : Measure ℝ} [IsProbabilityMeasure F]
    (hpos : F (Iic 0) = 0) (hnd : ∀ c : ℝ, F ≠ Measure.dirac c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 2 → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleGiniMeanDiff (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F :=
  ProbabilityTheory.indepFun_sampleMean_sampleGiniMeanDiff_div_fin_two_iff_isGammaLaw
    hpos hnd hind hlaw

/-- Section 6 **Conjecture 1** conditional characterization (`arXiv:2207.11473`, Section 6):
assuming `ProbabilityTheory.LinStoyanovRangeGammaConjecture`, for any `n ≥ 3` and any
non-degenerate distribution `F` supported on `(0, ∞)` (without smoothness),
$\overline{X}_n \perp\!\!\!\perp R_n / \overline{X}_n \iff \text{IsGammaLaw } F$. -/
theorem conjecture1_characterization_of_conjecture
    (hconj : ProbabilityTheory.LinStoyanovRangeGammaConjecture) {n : ℕ} (hn : 3 ≤ n)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hpos : F (Iic 0) = 0)
    (hnd : ∀ c : ℝ, F ≠ Measure.dirac c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleRange (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F :=
  ⟨fun h ↦ hconj.isGammaLaw_of_iIndepFun hn hpos hnd hind hlaw h, fun hγ ↦
    ProbabilityTheory.indepFun_sampleMean_sampleRange_div_of_isGammaLaw (by omega : 1 ≤ n)
      hγ hind hlaw⟩

/-- Section 6 **Conjecture 2** conditional characterization (`arXiv:2207.11473`, Section 6):
assuming `ProbabilityTheory.LinStoyanovGiniGammaConjecture`, for any `n ≥ 3` and any
non-degenerate distribution `F` supported on `(0, ∞)` (without smoothness),
$\overline{X}_n \perp\!\!\!\perp G_n / \overline{X}_n \iff \text{IsGammaLaw } F$. -/
theorem conjecture2_characterization_of_conjecture
    (hconj : ProbabilityTheory.LinStoyanovGiniGammaConjecture) {n : ℕ} (hn : 3 ≤ n)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hpos : F (Iic 0) = 0)
    (hnd : ∀ c : ℝ, F ≠ Measure.dirac c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ ProbabilityTheory.sampleGiniMeanDiff (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P ↔ ProbabilityTheory.IsGammaLaw F :=
  ⟨fun h ↦ hconj.isGammaLaw_of_iIndepFun hn hpos hnd hind hlaw h, fun hγ ↦
    ProbabilityTheory.indepFun_sampleMean_sampleGiniMeanDiff_div_of_isGammaLaw (by omega : 1 ≤ n)
      hγ hind hlaw⟩

/-- Concrete intended-domain non-vacuity witness for `n = 3` and
`F = ProbabilityTheory.gammaScaleMeasure 2 3` jointly satisfying `HasPosContDensityOnIoi`,
`IsGammaLaw`, and the independence conclusions of Theorem 1 and Corollaries 1, 3, and 5. -/
theorem theorem1_and_corollaries_joint_witness :
    let F := ProbabilityTheory.gammaScaleMeasure 2 3
    let P := Measure.pi fun _ : Fin 3 ↦ F
    HasPosContDensityOnIoi F (gammaDensity 2 3) ∧ ProbabilityTheory.IsGammaLaw F ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ feasibleStatistic (rangeBaseFun 3) x / ProbabilityTheory.sampleMean x) P ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ ProbabilityTheory.sampleRange x / ProbabilityTheory.sampleMean x) P ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ ProbabilityTheory.sampleGiniMeanDiff x / ProbabilityTheory.sampleMean x) P ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ ProbabilityTheory.unbiasedSampleStdDev x / ProbabilityTheory.sampleMean x) P := by
  intro F P
  have hF : HasPosContDensityOnIoi F (gammaDensity 2 3) :=
    hasPosContDensityOnIoi_gammaScaleMeasure zero_lt_two (by norm_num)
  have hγ : ProbabilityTheory.IsGammaLaw F :=
    ProbabilityTheory.isGammaLaw_gammaScaleMeasure zero_lt_two (by norm_num)
  let _ : IsProbabilityMeasure F := hγ.isProbabilityMeasure
  have hind : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) P :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ F) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3, HasLaw (fun x : Fin 3 → ℝ ↦ x i) F P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ F) i).hasLaw
  exact ⟨hF, hγ, (isFeasibleDefinite_rangeBaseFun
      (by decide : 2 ≤ 3)).indepFun_sampleMean_feasibleStatistic_div_of_isGammaLaw
      (by decide : 1 ≤ 3) hγ hind hlaw,
    ProbabilityTheory.indepFun_sampleMean_sampleRange_div_of_isGammaLaw
      (by decide : 1 ≤ 3) hγ hind hlaw,
    ProbabilityTheory.indepFun_sampleMean_sampleGiniMeanDiff_div_of_isGammaLaw
      (by decide : 1 ≤ 3) hγ hind hlaw,
    (classical_lukacs_hwang_hu_characterization (by decide : 2 ≤ 3)
      hγ.measure_Iic_zero hγ.ne_dirac hind hlaw).mpr hγ⟩

end Papers.arxiv_2207_11473

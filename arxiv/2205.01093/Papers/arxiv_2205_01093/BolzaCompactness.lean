module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.BolzaLsc

import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Direct-Method Compactness and Existence Engine for Bolza Problems

This module develops the direct-method compactness and minimization engine used in Section 2
(`Theorem 1.1` and `Theorem 1.2`, lines 194--230) of A. V. Fominyh, *The Subdifferential Descent
Method in a Nonsmooth Variational Problem* (`arXiv:2205.01093`):

1. **Tonelli--Nagumo uniform integrability (`uniformIntegrable_norm_deriv_of_bound`)**: under
   `HasCoerciveLowerBound` and uniform $L^\infty$-trajectory and $L^1$-derivative bounds on
   sublevel sets, derivatives of minimizing sequences are uniformly integrable on $[0, T]$.
2. **Weak-$L^1$ and uniform convergence (`exists_subseq_tendstoWeaklyL1On_eucl`,
   `tendstoUniformlyOn_primitive_of_tendstoWeaklyL1On`)**: extracting a weakly-$L^1$ convergent
   derivative subsequence coordinatewise and a uniformly convergent trajectory subsequence whose
   limit is absolutely continuous on $[0, T]$.
3. **General existence theorem (`exists_min_bolza_of_apriori`)**: attaining the Bolza minimum
   over absolutely continuous trajectories with boundary conditions `\label{2}` via
   `BolzaLsc.bolzaFunctionalEReal_le_liminf_of_tendstoWeaklyL1On`.

## Main declarations

* `Papers.arxiv_2205_01093.erealIntervalIntegral_coe_le_of_ae_le`.
* `Papers.arxiv_2205_01093.exists_min_bolza_of_apriori`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 2, `Theorem 1.1` & `Theorem 1.2` (lines 192--230): direct-method compactness and
    attainment mechanism `exists_min_bolza_of_apriori`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2205_01093

/-! ### Auxiliary `EReal`, measurability, and weak-$L^1$ compactness lemmas -/

private lemma erealIntervalIntegral_congr_ae {T : ℝ} {g₁ g₂ : ℝ → EReal}
    (h : g₁ =ᵐ[intervalMeasure T] g₂) :
    erealIntervalIntegral T g₁ = erealIntervalIntegral T g₂ := by
  have hpos : ∫⁻ t, (g₁ t).toENNReal ∂(intervalMeasure T) =
      ∫⁻ t, (g₂ t).toENNReal ∂(intervalMeasure T) :=
    lintegral_congr_ae (h.mono fun _ ht ↦ congrArg EReal.toENNReal ht)
  have hneg : ∫⁻ t, (-g₁ t).toENNReal ∂(intervalMeasure T) =
      ∫⁻ t, (-g₂ t).toENNReal ∂(intervalMeasure T) :=
    lintegral_congr_ae (h.mono fun _ ht ↦ congrArg (fun x ↦ (-x).toENNReal) ht)
  rw [erealIntervalIntegral_def, erealIntervalIntegral_def, hpos, hneg]

/-- Lower bound on `erealIntervalIntegral` from an a.e. real-valued minorant. -/
lemma erealIntervalIntegral_coe_le_of_ae_le {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → ℝ} {g : ℝ → EReal} (hh : IntervalIntegrable h volume 0 T)
    (hle : ∀ᵐ t ∂(intervalMeasure T), (h t : EReal) ≤ g t) :
    ((∫ t in (0 : ℝ)..T, h t : ℝ) : EReal) ≤ erealIntervalIntegral T g := by
  have hion : IntegrableOn h (Set.Icc 0 T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hh).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hneg_lt : ∫⁻ t, (-(h t : EReal)).toENNReal ∂(intervalMeasure T) ≠ ⊤ := by
    have heq : ∫⁻ t, (-(h t : EReal)).toENNReal ∂(intervalMeasure T) =
        ∫⁻ t, ENNReal.ofReal (-h t) ∂(intervalMeasure T) :=
      lintegral_congr fun t ↦ by rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [heq]
    have hle_norm : ∀ t : ℝ, ENNReal.ofReal (-h t) ≤ ‖-h t‖ₑ := fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (-h t))
    exact ((lintegral_mono hle_norm).trans_lt hion.neg.hasFiniteIntegral).ne
  calc
    ((∫ t in (0 : ℝ)..T, h t : ℝ) : EReal)
        = erealIntervalIntegral T (fun t ↦ (h t : EReal)) :=
          (erealIntervalIntegral_coe_eq hT hh).symm
    _ ≤ erealIntervalIntegral T g := erealIntervalIntegral_mono_ae hle hneg_lt

private lemma integrable_norm_deriv_of_ac {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Eucl n} (hx_ac : AbsolutelyContinuousOnInterval x 0 T) :
    Integrable (fun t ↦ ‖deriv x t‖) (intervalMeasure T) := by
  have hint : IntervalIntegrable (deriv x) volume 0 T :=
    hx_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hion : IntegrableOn (deriv x) (Set.Icc 0 T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  exact hion.norm

private lemma norm_coord_le_norm_eucl {n : ℕ} (v : Eucl n) (i : Fin n) :
    |WithLp.ofLp v i| ≤ ‖v‖ := by
  have hsq : |WithLp.ofLp v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ |WithLp.ofLp v j| ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hsq

private lemma uniformIntegrable_norm_deriv_of_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : StateDeriv n → ℝ → EReal} (hcoerc : HasCoerciveLowerBound T f)
    {x : ℕ → ℝ → Eucl n} (hx_ac : ∀ k, AbsolutelyContinuousOnInterval (x k) 0 T)
    {M_x K B : ℝ} (hMx_nn : 0 ≤ M_x)
    (hx_bdd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖x k t‖ ≤ M_x)
    (hz_bdd : ∀ k, ∫ t in (0 : ℝ)..T, ‖deriv (x k) t‖ ≤ K)
    (hJ_bdd : ∀ k, bolzaFunctionalEReal T f (x k) (deriv (x k)) ≤ (B : EReal)) :
    UniformIntegrable (fun k t ↦ ‖deriv (x k) t‖) 1 (intervalMeasure T) := by
  let μ := intervalMeasure T
  have _ : IsFiniteMeasure μ := isFiniteMeasure_intervalMeasure T
  let u : ℕ → ℝ → ℝ := fun k t ↦ ‖deriv (x k) t‖
  have hu_int : ∀ k, Integrable (u k) μ := fun k ↦ integrable_norm_deriv_of_ac hT (hx_ac k)
  have hu_aem : ∀ k, AEStronglyMeasurable (u k) μ := fun k ↦ (hu_int k).aestronglyMeasurable
  obtain ⟨C₁, hC₁_int, hC₁_ae⟩ :=
    (hasCoerciveLowerBound_def T f).mp hcoerc M_x 1 hMx_nn zero_lt_one
  have hC₁_ion : Integrable C₁ μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hC₁_int).congr_set_ae
      Ioc_ae_eq_Icc.symm
  let A : ℝ := B + ∫ t, |C₁ t| ∂μ
  refine MeasureTheory.uniformIntegrable_of le_rfl ENNReal.one_ne_top hu_aem fun ε hε ↦ ?_
  let ε₀ : ℝ := if ε = ⊤ then 1 else ε.toReal / 2
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with htop
    · exact zero_lt_one
    · exact half_pos (ENNReal.toReal_pos hε.ne' htop)
  have hε₀_le : ENNReal.ofReal ε₀ ≤ ε := by
    dsimp only [ε₀]
    split_ifs with htop
    · rw [htop]
      exact le_top
    · have hhalf : ε.toReal / 2 ≤ ε.toReal := by
        linarith [ENNReal.toReal_nonneg (a := ε)]
      exact (ENNReal.ofReal_le_ofReal hhalf).trans_eq (ENNReal.ofReal_toReal htop)
  let R : ℝ := max 2 (2 * (|A| + 1) / ε₀)
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C_R, hCR_int, hCR_ae⟩ :=
    (hasCoerciveLowerBound_def T f).mp hcoerc M_x R hMx_nn hR_pos
  have hCR_ion : Integrable C_R μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hCR_int).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have htend_CR := hCR_ion.abs.tendsto_setIntegral_nhds_zero
    (l := Filter.comap μ (𝓝 (0 : ℝ≥0∞))) (s := id) tendsto_comap
  have hmem_nhds :
      {S : Set ℝ | ∫ t in S, |C_R t| ∂μ < 1} ∈ Filter.comap μ (𝓝 (0 : ℝ≥0∞)) := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [htend_CR hball] with S hS
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hS)
  rw [Filter.mem_comap] at hmem_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := hmem_nhds
  obtain ⟨δ_enn, hδ_pos, hδ_sub⟩ := ENNReal.nhds_zero_basis_Iic.mem_iff.mp hU_nhds
  let δ : ℝ := if δ_enn = ⊤ then 1 else δ_enn.toReal
  have hδ_real_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hδ_pos.ne' htop
  have hδ_le_enn : ENNReal.ofReal δ ≤ δ_enn := by
    dsimp only [δ]
    split_ifs with htop
    · rw [htop]
      exact le_top
    · exact (ENNReal.ofReal_toReal htop).le
  let C_real : ℝ := max K 0 / δ + 1
  have hC_pos : 0 < C_real := by positivity
  let C : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  refine ⟨C, fun k ↦ ?_⟩
  let E : Set ℝ := {t : ℝ | (C : ℝ) ≤ u k t}
  let v_k := (hu_aem k).mk (u k)
  have hv_eq : u k =ᵐ[μ] v_k := (hu_aem k).ae_eq_mk
  let E' : Set ℝ := {t : ℝ | (C : ℝ) ≤ v_k t}
  have hE'_meas : MeasurableSet E' := (hu_aem k).stronglyMeasurable_mk.measurable measurableSet_Ici
  have h_ind_eq : E.indicator (u k) =ᵐ[μ] E'.indicator (u k) := by
    filter_upwards [hv_eq] with t ht
    have hmem : (t ∈ E) ↔ (t ∈ E') := by simp [E, E', ht]
    by_cases htE : t ∈ E
    · rw [Set.indicator_of_mem htE, Set.indicator_of_mem (hmem.mp htE)]
    · rw [Set.indicator_of_notMem htE, Set.indicator_of_notMem (mt hmem.mpr htE)]
  have h_ind_int : Integrable (E'.indicator (u k)) μ := (hu_int k).indicator hE'_meas
  have hset_nnnorm : {t : ℝ | C ≤ ‖u k t‖₊} = E := by
    ext t
    have hu_nn : 0 ≤ u k t := norm_nonneg _
    simp only [Set.mem_ofPred_eq, E, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg hu_nn]
  have hmarkov_ae : ∀ᵐ t ∂μ, E'.indicator (fun _ ↦ (C : ℝ)) t ≤ u k t := by
    filter_upwards [hv_eq] with t ht
    by_cases htm : t ∈ E'
    · rw [Set.indicator_of_mem htm]
      exact htm.trans_eq (by rw [ht])
    · rw [Set.indicator_of_notMem htm]
      exact norm_nonneg _
  have hu_int_eq : ∫ t, u k t ∂μ = ∫ t in (0 : ℝ)..T, ‖deriv (x k) t‖ := by
    dsimp only [μ, u]
    rw [intervalMeasure_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT]
  have hC_real_le : (C : ℝ) * μ.real E' ≤ K := by
    have hint_ind : Integrable (E'.indicator (fun _ ↦ (C : ℝ))) μ :=
      (integrable_const (C : ℝ)).indicator hE'_meas
    have h1 := integral_mono_ae hint_ind (hu_int k) hmarkov_ae
    rw [integral_indicator hE'_meas, setIntegral_const, smul_eq_mul, mul_comm, hu_int_eq] at h1
    exact h1.trans (hz_bdd k)
  have hμE'_le : μ E' ≤ δ_enn := by
    have hC_coe_pos : 0 < (C : ℝ) := hC_pos
    have hreal_le : μ.real E' ≤ δ := by
      have hK_le : μ.real E' ≤ max K 0 / (C : ℝ) := by
        rw [le_div_iff₀ hC_coe_pos, mul_comm]
        exact hC_real_le.trans (le_max_left K 0)
      have hdiv : max K 0 / (C : ℝ) ≤ δ := by
        have hC_eq : (C : ℝ) = max K 0 / δ + 1 := rfl
        rw [div_le_iff₀ hC_coe_pos, hC_eq]
        have hmul : max K 0 = (max K 0 / δ) * δ := by field_simp [hδ_real_pos.ne']
        nlinarith [le_max_right K 0]
      exact hK_le.trans hdiv
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E')]
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans hδ_le_enn
  have hCR_small : ∫ t in E', |C_R t| ∂μ ≤ 1 := (hU_sub (hδ_sub hμE'_le)).le
  have hmem_Icc : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T := by
    dsimp only [μ]
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun _ ht ↦ ht
  let h_k : ℝ → ℝ := fun t ↦ if t ∈ E' then R * u k t - C_R t else -C₁ t
  have hh_int : Integrable h_k μ :=
    Integrable.piecewise hE'_meas.nullMeasurableSet
      ((hu_int k).const_mul R |>.sub hCR_ion).integrableOn hC₁_ion.neg.integrableOn
  have hh_iiv : IntervalIntegrable h_k volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hh_int
  have hh_ae : ∀ᵐ t ∂μ, (h_k t : EReal) ≤ f (pairStateDeriv (x k t) (deriv (x k) t)) t := by
    filter_upwards [hC₁_ae, hCR_ae, hmem_Icc] with t ht1 htR htm
    dsimp only [h_k]
    split_ifs
    · exact htR (x k t) (deriv (x k) t) (hx_bdd k t htm)
    · have h1 : -C₁ t ≤ 1 * ‖deriv (x k) t‖ - C₁ t := by linarith [norm_nonneg (deriv (x k) t)]
      exact (EReal.coe_le_coe_iff.mpr h1).trans (ht1 (x k t) (deriv (x k) t) (hx_bdd k t htm))
  have hJ_lb := erealIntervalIntegral_coe_le_of_ae_le hT hh_iiv hh_ae
  rw [← bolzaFunctionalEReal_def] at hJ_lb
  have hreal_lb : ∫ t in (0 : ℝ)..T, h_k t ≤ B :=
    EReal.coe_le_coe_iff.mp (hJ_lb.trans (hJ_bdd k))
  have hh_eq_int : ∫ t in (0 : ℝ)..T, h_k t =
      (R * ∫ t in E', u k t ∂μ) - (∫ t in E', C_R t ∂μ) - (∫ t in E'ᶜ, C₁ t ∂μ) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, ← intervalMeasure_def]
    have hsplit : ∫ t, h_k t ∂μ = (∫ t in E', h_k t ∂μ) + ∫ t in E'ᶜ, h_k t ∂μ :=
      (MeasureTheory.integral_add_compl hE'_meas hh_int).symm
    have hp1 : ∫ t in E', h_k t ∂μ = (R * ∫ t in E', u k t ∂μ) - ∫ t in E', C_R t ∂μ := by
      have hcongr : Set.EqOn h_k (fun t ↦ R * u k t - C_R t) E' := fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht h
      rw [setIntegral_congr_fun hE'_meas hcongr,
        integral_sub ((hu_int k).integrableOn.const_mul R) hCR_ion.integrableOn,
        integral_const_mul]
    have hp2 : ∫ t in E'ᶜ, h_k t ∂μ = -(∫ t in E'ᶜ, C₁ t ∂μ) := by
      have hcongr : Set.EqOn h_k (fun t ↦ -C₁ t) E'ᶜ := fun t ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h ht
      rw [setIntegral_congr_fun hE'_meas.compl hcongr, integral_neg]
    rw [hsplit, hp1, hp2]
    ring
  have hCR_le1 : ∫ t in E', C_R t ∂μ ≤ 1 := by
    calc
      ∫ t in E', C_R t ∂μ ≤ ∫ t in E', |C_R t| ∂μ :=
        setIntegral_mono_on hCR_ion.integrableOn hCR_ion.abs.integrableOn hE'_meas
          fun t _ ↦ le_abs_self (C_R t)
      _ ≤ 1 := hCR_small
  have hC1_le : ∫ t in E'ᶜ, C₁ t ∂μ ≤ ∫ t, |C₁ t| ∂μ := by
    calc
      ∫ t in E'ᶜ, C₁ t ∂μ ≤ ∫ t in E'ᶜ, |C₁ t| ∂μ :=
        setIntegral_mono_on hC₁_ion.integrableOn hC₁_ion.abs.integrableOn hE'_meas.compl
          fun t _ ↦ le_abs_self (C₁ t)
      _ ≤ ∫ t, |C₁ t| ∂μ :=
        setIntegral_le_integral hC₁_ion.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hR_int_le : R * ∫ t in E', u k t ∂μ ≤ |A| + 1 := by
    have hA_eq : A = B + ∫ t, |C₁ t| ∂μ := rfl
    linarith [le_abs_self A]
  have hint_E'_le : ∫ t in E', u k t ∂μ ≤ ε₀ := by
    have hdiv : ∫ t in E', u k t ∂μ ≤ (|A| + 1) / R := (le_div_iff₀ hR_pos).mpr (by linarith)
    have hR_ge : 2 * (|A| + 1) / ε₀ ≤ R := le_max_right _ _
    have hε_bound : (|A| + 1) / R ≤ ε₀ / 2 := by
      rw [div_le_iff₀ hR_pos]
      have hmul : |A| + 1 = (2 * (|A| + 1) / ε₀) * (ε₀ / 2) := by field_simp [hε₀_pos.ne']
      calc
        |A| + 1 = (2 * (|A| + 1) / ε₀) * (ε₀ / 2) := hmul
        _ ≤ R * (ε₀ / 2) := mul_le_mul_of_nonneg_right hR_ge (by positivity)
        _ = ε₀ / 2 * R := mul_comm _ _
    exact (hdiv.trans hε_bound).trans (by linarith)
  have heLp_eq : eLpNorm ({t | C ≤ ‖u k t‖₊}.indicator (u k)) 1 μ =
      ENNReal.ofReal (∫ t in E', u k t ∂μ) := by
    rw [hset_nnnorm, eLpNorm_congr_ae h_ind_eq,
      eLpNorm_one_eq_lintegral_eNorm h_ind_int.aestronglyMeasurable]
    have hnn : 0 ≤ᵐ[μ] E'.indicator (u k) := Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ E'
      · simp [ht, u]
      · simp [ht]
    have henorm : (fun t ↦ ‖E'.indicator (u k) t‖ₑ) =
        fun t ↦ ENNReal.ofReal (E'.indicator (u k) t) := by
      ext t
      have ht_nn : 0 ≤ E'.indicator (u k) t := by
        by_cases ht : t ∈ E'
        · simp [ht, u]
        · simp [ht]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht_nn]
    rw [henorm, ← ofReal_integral_eq_lintegral_ofReal h_ind_int hnn, integral_indicator hE'_meas]
  rw [heLp_eq]
  exact (ENNReal.ofReal_le_ofReal hint_E'_le).trans hε₀_le

private lemma uniformIntegrable_comp_subseq {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → α → β}
    (hu : UniformIntegrable u 1 μ) (φ : ℕ → ℕ) :
    UniformIntegrable (fun k ↦ u (φ k)) 1 μ := by
  rw [MeasureTheory.uniformIntegrable_iff le_rfl ENNReal.one_ne_top] at hu ⊢
  refine ⟨fun k ↦ hu.1 (φ k), fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hu.2 ε hε
  exact ⟨C, fun k ↦ hC (φ k)⟩

private lemma aestronglyMeasurable_nnnorm_indicator {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} {f : α → β} (hf : AEStronglyMeasurable f μ)
    (C : ℝ≥0) :
    AEStronglyMeasurable ({t | C ≤ ‖f t‖₊}.indicator f) μ := by
  let f₀ := hf.mk f
  have hnn_meas : Measurable (fun t ↦ ‖f₀ t‖₊) :=
    (continuous_nnNorm.comp_stronglyMeasurable hf.stronglyMeasurable_mk).measurable
  have hS₀ : MeasurableSet {t | C ≤ ‖f₀ t‖₊} := hnn_meas measurableSet_Ici
  have hae : {t | C ≤ ‖f t‖₊}.indicator f =ᵐ[μ] {t | C ≤ ‖f₀ t‖₊}.indicator f₀ := by
    filter_upwards [hf.ae_eq_mk] with t ht
    simp only [f₀, Set.indicator, Set.mem_ofPred_eq, ht]
  exact (hf.stronglyMeasurable_mk.aestronglyMeasurable.indicator hS₀).congr hae.symm

private lemma uniformIntegrable_coord_of_norm {n : ℕ} {T : ℝ} {z : ℕ → ℝ → Eucl n}
    (hz_aem : ∀ k, AEStronglyMeasurable (z k) (intervalMeasure T))
    (hnorm : UniformIntegrable (fun k t ↦ ‖z k t‖) 1 (intervalMeasure T))
    (i : Fin n) :
    UniformIntegrable (fun k t ↦ WithLp.ofLp (z k t) i) 1 (intervalMeasure T) := by
  let μ := intervalMeasure T
  have _ : IsFiniteMeasure μ := isFiniteMeasure_intervalMeasure T
  rw [MeasureTheory.uniformIntegrable_iff le_rfl ENNReal.one_ne_top] at hnorm ⊢
  have hcoord_aem : ∀ k, AEStronglyMeasurable (fun t ↦ WithLp.ofLp (z k t) i) μ := fun k ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_aestronglyMeasurable (hz_aem k)
  refine ⟨hcoord_aem, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hnorm.2 ε hε
  refine ⟨C, fun k ↦ ?_⟩
  have hk := hC k
  rw [eLpNorm_one_eq_lintegral_eNorm
    (aestronglyMeasurable_nnnorm_indicator (hnorm.1 k) C)] at hk
  rw [eLpNorm_one_eq_lintegral_eNorm
    (aestronglyMeasurable_nnnorm_indicator (hcoord_aem k) C)]
  refine (lintegral_mono fun t ↦ ?_).trans hk
  have hle : |WithLp.ofLp (z k t) i| ≤ ‖z k t‖ := norm_coord_le_norm_eucl (z k t) i
  by_cases h1 : C ≤ ‖WithLp.ofLp (z k t) i‖₊
  · have h2 : C ≤ ‖‖z k t‖‖₊ := by
      simpa [Real.nnNorm_of_nonneg (norm_nonneg _), ← NNReal.coe_le_coe] using
        (NNReal.coe_le_coe.mpr h1).trans hle
    have hind1 : {x | C ≤ ‖WithLp.ofLp (z k x) i‖₊}.indicator
        (fun t ↦ WithLp.ofLp (z k t) i) t = WithLp.ofLp (z k t) i :=
      Set.indicator_of_mem (show t ∈ {x | C ≤ ‖WithLp.ofLp (z k x) i‖₊} from h1) _
    have hind2 : {x | C ≤ ‖‖z k x‖‖₊}.indicator (fun t ↦ ‖z k t‖) t = ‖z k t‖ :=
      Set.indicator_of_mem (show t ∈ {x | C ≤ ‖‖z k x‖‖₊} from h2) _
    rw [hind1, hind2, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  · have hind1 : {x | C ≤ ‖WithLp.ofLp (z k x) i‖₊}.indicator
        (fun t ↦ WithLp.ofLp (z k t) i) t = 0 :=
      Set.indicator_of_notMem (show t ∉ {x | C ≤ ‖WithLp.ofLp (z k x) i‖₊} from h1) _
    rw [hind1, eNorm_zero]
    exact zero_le

private lemma exists_subseq_tendstoWeaklyL1On_eucl {n : ℕ} {T : ℝ}
    {z : ℕ → ℝ → Eucl n} (hz_aem : ∀ k, AEStronglyMeasurable (z k) (intervalMeasure T))
    (hnorm : UniformIntegrable (fun k t ↦ ‖z k t‖) 1 (intervalMeasure T)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z_bar : ℝ → Eucl n, ∀ i : Fin n,
      TendstoWeaklyL1On (fun k t ↦ WithLp.ofLp (z (ψ k) t) i)
        (fun t ↦ WithLp.ofLp (z_bar t) i) 0 T := by
  let μ := intervalMeasure T
  have _ : IsFiniteMeasure μ := isFiniteMeasure_intervalMeasure T
  have haux : ∀ m : ℕ, m ≤ n →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : Fin n → ℝ → ℝ, ∀ i : Fin n, i.1 < m →
        TendstoWeaklyL1On (fun k t ↦ WithLp.ofLp (z (ψ k) t) i) (g i) 0 T := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨id, strictMono_id, fun _ _ ↦ 0, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨ψ₁, hψ₁, g₁, hg₁⟩ := ih (Nat.le_of_succ_le hm)
      let i_m : Fin n := ⟨m, hm⟩
      have hui_m : UniformIntegrable (fun k t ↦ WithLp.ofLp (z (ψ₁ k) t) i_m) 1 μ := by
        have hcoord := uniformIntegrable_coord_of_norm hz_aem hnorm i_m
        exact uniformIntegrable_comp_subseq hcoord ψ₁
      obtain ⟨ψ₂, hψ₂, g_m, hg_m⟩ :=
        MeasureTheory.exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable hui_m
      refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun i ↦ if i = i_m then g_m else g₁ i, fun i hi ↦ ?_⟩
      by_cases heq : i = i_m
      · subst heq
        simpa [Function.comp_apply] using hg_m
      · simp only [heq, ↓reduceIte]
        have hi_lt : i.1 < m := by
          have hne : i.1 ≠ m := fun h ↦ heq (Fin.ext h)
          omega
        exact (hg₁ i hi_lt).comp hψ₂.tendsto_atTop
  obtain ⟨ψ, hψ, g, hg⟩ := haux n le_rfl
  refine ⟨ψ, hψ, fun t ↦ WithLp.toLp 2 (fun i ↦ g i t), fun i ↦ ?_⟩
  simpa using hg i i.2

private lemma tendstoUniformlyOn_primitive_of_tendstoWeaklyL1On {n : ℕ} {T : ℝ} (hT : 0 < T)
    {x₀ : Eucl n} {x_seq : ℕ → ℝ → Eucl n} {z_bar : ℝ → Eucl n}
    (hx_ac : ∀ k, AbsolutelyContinuousOnInterval (x_seq k) 0 T)
    (hx_0 : ∀ k, x_seq k 0 = x₀)
    (hz_weak : ∀ i : Fin n,
      TendstoWeaklyL1On (fun k t ↦ WithLp.ofLp (deriv (x_seq k) t) i)
        (fun t ↦ WithLp.ofLp (z_bar t) i) 0 T)
    (hui_norm : UniformIntegrable (fun k t ↦ ‖deriv (x_seq k) t‖) 1 (intervalMeasure T)) :
    let x_bar : ℝ → Eucl n := fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z_bar τ
    AbsolutelyContinuousOnInterval x_bar 0 T ∧
    ContinuousOn x_bar (Set.Icc 0 T) ∧
    (∀ s ∈ Set.Icc 0 T, Tendsto (fun k ↦ x_seq k s) atTop (𝓝 (x_bar s))) ∧
    TendstoUniformlyOn x_seq x_bar atTop (Set.Icc 0 T) := by
  intro x_bar
  have hz_bar_int : Integrable z_bar (intervalMeasure T) :=
    (integrable_piLp_iff (f := z_bar)).mpr fun i ↦ by
      rw [intervalMeasure_def]
      exact (hz_weak i).integrableOn_limit
  have hz_bar_iiv : IntervalIntegrable z_bar volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hz_bar_int
  have hx_bar_ac : AbsolutelyContinuousOnInterval x_bar 0 T := by
    have h0_mem : (0 : ℝ) ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩
    have hint_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ τ in (0 : ℝ)..t, z_bar τ) 0 T :=
      hz_bar_iiv.absolutelyContinuousOnInterval_intervalIntegral' h0_mem
    have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x₀) 0 T :=
      (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by simp).absolutelyContinuousOnInterval
    exact hconst_ac.add hint_ac
  have hx_bar_cont : ContinuousOn x_bar (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using hx_bar_ac.continuousOn
  have hpt : ∀ s ∈ Set.Icc 0 T, Tendsto (fun k ↦ x_seq k s) atTop (𝓝 (x_bar s)) := by
    intro s hs
    have hx_eq : ∀ k, x_seq k s = x₀ + ∫ τ in (0 : ℝ)..s, deriv (x_seq k) τ := by
      intro k
      have hac_s : AbsolutelyContinuousOnInterval (x_seq k) 0 s :=
        (hx_ac k).mono (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact hs))
      have hftc := hac_s.integral_deriv_eq_sub_of_finiteDimensional
      rw [hx_0 k] at hftc
      rw [hftc]
      abel
    have heq_bar : x_bar s =
        x₀ + WithLp.toLp 2 (fun i : Fin n ↦ ∫ τ in (0 : ℝ)..s, WithLp.ofLp (z_bar τ) i) := by
      dsimp only [x_bar]
      congr 1
      ext i
      let coord_i : Eucl n →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ) : Eucl n →L[ℝ] (Fin n → ℝ))
      have hint_s : IntervalIntegrable z_bar volume 0 s :=
        hz_bar_iiv.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact hs))
      have hcomm := coord_i.intervalIntegral_comp_comm hint_s
      simpa [coord_i] using hcomm.symm
    have heq_seq : ∀ k, x_seq k s =
        x₀ + WithLp.toLp 2
          (fun i : Fin n ↦ ∫ τ in (0 : ℝ)..s, WithLp.ofLp (deriv (x_seq k) τ) i) := by
      intro k
      rw [hx_eq k]
      congr 1
      ext i
      let coord_i : Eucl n →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ) : Eucl n →L[ℝ] (Fin n → ℝ))
      have hint_s : IntervalIntegrable (deriv (x_seq k)) volume 0 s :=
        ((hx_ac k).intervalIntegrable_deriv_of_finiteDimensional).mono_set
          (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact hs))
      have hcomm := coord_i.intervalIntegral_comp_comm hint_s
      simpa [coord_i] using hcomm.symm
    simp_rw [heq_seq, heq_bar]
    refine Filter.Tendsto.const_add x₀ ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    exact ((hz_weak i).mono (Set.Icc_subset_Icc_right hs.2)).tendsto_intervalIntegral hs.1
  refine ⟨hx_bar_ac, hx_bar_cont, hpt, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let u : ℕ → ℝ → ℝ := fun k t ↦ ‖deriv (x_seq k) t‖
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
    MeasureTheory.exists_pos_forall_unifIntegrableModulus_le hui_norm (ε := Real.sqrt (ε / 4))
      (Real.sqrt_pos.mpr (by positivity))
  have huc_bar := isCompact_Icc.uniformContinuousOn_of_continuous hx_bar_cont
  obtain ⟨δ₂, hδ₂_pos, hδ₂_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_bar (ε / 3) (by positivity)
  let δ : ℝ := min δ₁ (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hδ₂_pos)
  let N : ℕ := ⌈T / δ⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let P : IntervalSubdivision 0 T := IntervalSubdivision.uniform hT.le N hN_pos
  have hmesh : P.mesh ≤ δ := by
    rw [IntervalSubdivision.mesh_uniform hT.le N hN_pos, sub_zero, div_le_iff₀
      (Nat.cast_pos.mpr hN_pos)]
    have hceil : T / δ ≤ (⌈T / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : T ≤ (⌈T / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hceil
    have hcast : (N : ℝ) = (⌈T / δ⌉₊ : ℝ) + 1 := by push_cast [N]; ring
    rw [hcast]
    nlinarith
  have hfin_pt : ∀ i : Fin P.n, ∀ᶠ k in atTop,
      dist (x_bar (P.pts i.castSucc)) (x_seq k (P.pts i.castSucc)) < ε / 3 := by
    intro i
    have hi_lim := (hpt (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc)).eventually
      (Metric.ball_mem_nhds (x_bar (P.pts i.castSucc)) (by positivity : (0 : ℝ) < ε / 3))
    filter_upwards [hi_lim] with k hk
    rwa [dist_comm]
  have hall_pt : ∀ᶠ k in atTop, ∀ i : Fin P.n,
      dist (x_bar (P.pts i.castSucc)) (x_seq k (P.pts i.castSucc)) < ε / 3 :=
    Filter.eventually_all.mpr hfin_pt
  filter_upwards [hall_pt] with k hk t ht
  obtain ⟨i, hi_cell⟩ := P.exists_mem_Icc ht
  set s : ℝ := P.pts i.castSucc
  have hs_Icc : s ∈ Set.Icc 0 T := P.pts_mem_Icc i.castSucc
  have hst : s ≤ t := hi_cell.1
  have hts_le_mesh : t - s ≤ P.mesh := by
    calc
      t - s ≤ P.pts i.succ - P.pts i.castSucc := sub_le_sub_right hi_cell.2 s
      _ ≤ P.mesh := P.sub_le_mesh i
  have hts_le_δ₁ : |t - s| ≤ δ₁ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hts_le_mesh.trans (hmesh.trans (min_le_left δ₁ (δ₂ / 2)))
  have hts_lt_δ₂ : dist s t < δ₂ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (hts_le_mesh.trans (hmesh.trans (min_le_right δ₁ (δ₂ / 2)))).trans_lt
      (half_lt_self hδ₂_pos)
  have hbar_diff : dist (x_bar t) (x_bar s) < ε / 3 := by
    rw [dist_comm]
    exact hδ₂_spec s hs_Icc t ht hts_lt_δ₂
  have hseq_diff : dist (x_seq k s) (x_seq k t) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    have hac_st : AbsolutelyContinuousOnInterval (x_seq k) s t :=
      (hx_ac k).mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT.le]; exact hs_Icc)
        (by rw [Set.uIcc_of_le hT.le]; exact ht))
    have hftc := hac_st.integral_deriv_eq_sub_of_finiteDimensional
    have hint_st : IntervalIntegrable (deriv (x_seq k)) volume s t :=
      ((hx_ac k).intervalIntegrable_deriv_of_finiteDimensional).mono_set
        (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT.le]; exact hs_Icc)
          (by rw [Set.uIcc_of_le hT.le]; exact ht))
    have hnorm_le : ‖x_seq k t - x_seq k s‖ ≤ ∫ τ in s..t, ‖deriv (x_seq k) τ‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hst
    have hint_abs_eq : ∫ τ in s..t, ‖deriv (x_seq k) τ‖ = ∫ τ in Set.uIoc s t, |u k τ| := by
      rw [intervalIntegral.integral_of_le hst, Set.uIoc_of_le hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      simp [u, abs_of_nonneg (norm_nonneg _)]
    have hbdd := MeasureTheory.bddAbove_integral_uIoc_abs_of_uniformIntegrable hui_norm hs_Icc ht
    have hmod_le : ∫ x in Set.uIoc s t, |u k x| ≤ (unifIntegrableModulus u s t) ^ 2 :=
      MeasureTheory.integral_uIoc_abs_le_unifIntegrableModulus_sq hbdd k
    have hmod_bound : unifIntegrableModulus u s t ≤ Real.sqrt (ε / 4) :=
      hδ₁_spec s hs_Icc t ht hts_le_δ₁
    have hsq_le : (unifIntegrableModulus u s t) ^ 2 ≤ ε / 4 := by
      calc
        (unifIntegrableModulus u s t) ^ 2 ≤ (Real.sqrt (ε / 4)) ^ 2 :=
          pow_le_pow_left₀ (unifIntegrableModulus_nonneg u s t) hmod_bound 2
        _ = ε / 4 := Real.sq_sqrt (by positivity)
    exact ((hnorm_le.trans_eq hint_abs_eq).trans (hmod_le.trans hsq_le)).trans_lt (by linarith)
  exact ((dist_triangle4 (x_bar t) (x_bar s) (x_seq k s) (x_seq k t)).trans_lt
    (by linarith [hk i]))

/-- **General Bolza existence engine**: given a coercive lower bound, a uniform lower bound on all
feasible trajectories, a priori $L^\infty$ and $L^1$ sublevel bounds, and one finite-cost feasible
trajectory, there exists an absolutely continuous minimizer satisfying boundary conditions
`\label{2}`. -/
theorem exists_min_bolza_of_apriori {n : ℕ} {T : ℝ} (hT : 0 < T)
    {x₀ xT : Eucl n} {f : StateDeriv n → ℝ → EReal}
    (hbot : ∀ t ∈ Set.Icc 0 T, ∀ w : StateDeriv n, f w t ≠ ⊥)
    (hmeas : IsBolzaMeasurable T f)
    (hlsc : ∀ t ∈ Set.Icc 0 T, LowerSemicontinuous (fun w : StateDeriv n ↦ f w t))
    (hconv : ∀ t ∈ Set.Icc 0 T, ∀ x : Eucl n,
      Convex ℝ {p : Eucl n × ℝ | f (pairStateDeriv x p.1) t ≤ (p.2 : EReal)})
    (hcoerc : HasCoerciveLowerBound T f)
    (hglobal_lb : ∃ L_min : ℝ, ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      (L_min : EReal) ≤ bolzaFunctionalEReal T f x (deriv x))
    (hapriori : ∀ B : ℝ, ∃ M_x K : ℝ, 0 ≤ M_x ∧ 0 ≤ K ∧ ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      bolzaFunctionalEReal T f x (deriv x) ≤ (B : EReal) →
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ M_x) ∧ ∫ t in (0 : ℝ)..T, ‖deriv x t‖ ≤ K)
    {x_feas : ℝ → Eucl n}
    (hx_feas_ac : AbsolutelyContinuousOnInterval x_feas 0 T)
    (hx_feas_bc : HasBoundaryConditions T x₀ xT x_feas)
    (hx_feas_fin : bolzaFunctionalEReal T f x_feas (deriv x_feas) < ⊤) :
    ∃ x_star : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      HasBoundaryConditions T x₀ xT x_star ∧
      bolzaFunctionalEReal T f x_star (deriv x_star) ≠ ⊥ ∧
      bolzaFunctionalEReal T f x_star (deriv x_star) < ⊤ ∧
      ∀ x : ℝ → Eucl n,
        AbsolutelyContinuousOnInterval x 0 T →
        HasBoundaryConditions T x₀ xT x →
        bolzaFunctionalEReal T f x_star (deriv x_star) ≤
          bolzaFunctionalEReal T f x (deriv x) := by
  obtain ⟨L_min, hL_min⟩ := hglobal_lb
  have hfeas_lb : (L_min : EReal) ≤ bolzaFunctionalEReal T f x_feas (deriv x_feas) :=
    hL_min x_feas hx_feas_ac hx_feas_bc
  have hfeas_bot : bolzaFunctionalEReal T f x_feas (deriv x_feas) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe L_min) hfeas_lb)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, bolzaFunctionalEReal T f x_feas (deriv x_feas) = (v₀ : EReal) :=
    ⟨(bolzaFunctionalEReal T f x_feas (deriv x_feas)).toReal,
      (EReal.coe_toReal hx_feas_fin.ne hfeas_bot).symm⟩
  let S_real : Set ℝ :=
    {v : ℝ | ∃ x : ℝ → Eucl n, AbsolutelyContinuousOnInterval x 0 T ∧
      HasBoundaryConditions T x₀ xT x ∧ bolzaFunctionalEReal T f x (deriv x) = (v : EReal)}
  have hS_ne : S_real.Nonempty := ⟨v₀, x_feas, hx_feas_ac, hx_feas_bc, hv₀⟩
  have hS_bdd : BddBelow S_real := by
    refine ⟨L_min, ?_⟩
    rintro v ⟨x, hx_ac, hx_bc, hx_eq⟩
    exact EReal.coe_le_coe_iff.mp ((hL_min x hx_ac hx_bc).trans_eq hx_eq)
  set v_inf : ℝ := sInf S_real
  have hv_inf_le : ∀ x : ℝ → Eucl n, AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      (v_inf : EReal) ≤ bolzaFunctionalEReal T f x (deriv x) := by
    intro x hx_ac hx_bc
    rcases eq_or_lt_of_le (le_top : bolzaFunctionalEReal T f x (deriv x) ≤ ⊤) with htop | hlt
    · rw [htop]
      exact le_top
    · have hbot_x : bolzaFunctionalEReal T f x (deriv x) ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe L_min) (hL_min x hx_ac hx_bc))
      set vx : ℝ := (bolzaFunctionalEReal T f x (deriv x)).toReal
      have hvx : bolzaFunctionalEReal T f x (deriv x) = (vx : EReal) :=
        (EReal.coe_toReal hlt.ne hbot_x).symm
      rw [hvx, EReal.coe_le_coe_iff]
      exact csInf_le hS_bdd ⟨x, hx_ac, hx_bc, hvx⟩
  have hex_seq : ∀ k : ℕ, ∃ p : (ℝ → Eucl n) × ℝ,
      AbsolutelyContinuousOnInterval p.1 0 T ∧ HasBoundaryConditions T x₀ xT p.1 ∧
      bolzaFunctionalEReal T f p.1 (deriv p.1) = (p.2 : EReal) ∧
      p.2 < v_inf + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : v_inf < v_inf + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨v, ⟨x, hx_ac, hx_bc, hv_eq⟩, hv_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨(x, v), hx_ac, hx_bc, hv_eq, hv_lt⟩
  choose p_seq hp_ac hp_bc hp_val hp_lt using hex_seq
  let x_seq : ℕ → ℝ → Eucl n := fun k ↦ (p_seq k).1
  let v_seq : ℕ → ℝ := fun k ↦ (p_seq k).2
  obtain ⟨M_x, K, hMx_nn, hK_nn, hbounds⟩ := hapriori (v_inf + 1)
  have hx_seq_bdd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖x_seq k t‖ ≤ M_x := fun k t ht ↦ by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hv_le1 : v_seq k ≤ v_inf + 1 := (hp_lt k).le.trans (by linarith)
    exact (hbounds (x_seq k) (hp_ac k) (hp_bc k)
      ((hp_val k).trans_le (EReal.coe_le_coe_iff.mpr hv_le1))).1 t ht
  have hz_seq_bdd : ∀ k, ∫ t in (0 : ℝ)..T, ‖deriv (x_seq k) t‖ ≤ K := fun k ↦ by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hv_le1 : v_seq k ≤ v_inf + 1 := (hp_lt k).le.trans (by linarith)
    exact (hbounds (x_seq k) (hp_ac k) (hp_bc k)
      ((hp_val k).trans_le (EReal.coe_le_coe_iff.mpr hv_le1))).2
  have hJ_seq_bdd : ∀ k, bolzaFunctionalEReal T f (x_seq k) (deriv (x_seq k)) ≤
      ((v_inf + 1 : ℝ) : EReal) := fun k ↦ by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hv_le1 : v_seq k ≤ v_inf + 1 := (hp_lt k).le.trans (by linarith)
    exact (hp_val k).trans_le (EReal.coe_le_coe_iff.mpr hv_le1)
  have hui_norm := uniformIntegrable_norm_deriv_of_bound hT.le hcoerc hp_ac hMx_nn
    hx_seq_bdd hz_seq_bdd hJ_seq_bdd
  have hz_aem : ∀ k, AEStronglyMeasurable (deriv (x_seq k)) (intervalMeasure T) := fun k ↦ by
    have hint := (hp_ac k).intervalIntegrable_deriv_of_finiteDimensional
    have hion := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
    exact hion.aestronglyMeasurable
  obtain ⟨ψ, hψ_mono, z_bar, hz_weak⟩ := exists_subseq_tendstoWeaklyL1On_eucl hz_aem hui_norm
  have _ : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  have hui_sub : UniformIntegrable (fun k t ↦ ‖deriv (x_seq (ψ k)) t‖) 1 (intervalMeasure T) :=
    uniformIntegrable_comp_subseq hui_norm ψ
  have hx_sub_ac : ∀ k, AbsolutelyContinuousOnInterval (x_seq (ψ k)) 0 T := fun k ↦ hp_ac (ψ k)
  have hx_sub_0 : ∀ k, x_seq (ψ k) 0 = x₀ := fun k ↦ (hp_bc (ψ k)).1
  obtain ⟨hx_bar_ac, hx_bar_cont, hx_bar_pt, hx_unif⟩ :=
    tendstoUniformlyOn_primitive_of_tendstoWeaklyL1On hT hx_sub_ac hx_sub_0 hz_weak hui_sub
  let x_bar : ℝ → Eucl n := fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z_bar τ
  have hx_bar_bc : HasBoundaryConditions T x₀ xT x_bar := by
    refine ⟨by simp [x_bar], ?_⟩
    have hlimT := hx_bar_pt T ⟨hT.le, le_rfl⟩
    have hconstT : (fun k ↦ x_seq (ψ k) T) = fun _ ↦ xT := funext fun k ↦ (hp_bc (ψ k)).2
    rw [hconstT, tendsto_const_nhds_iff] at hlimT
    exact hlimT.symm
  have hz_bar_int : Integrable z_bar (intervalMeasure T) :=
    (integrable_piLp_iff (f := z_bar)).mpr fun i ↦ by
      rw [intervalMeasure_def]
      exact (hz_weak i).integrableOn_limit
  have hz_bar_iiv : IntervalIntegrable z_bar volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hz_bar_int
  have hderiv_ae : deriv x_bar =ᵐ[intervalMeasure T] z_bar := by
    have hae_ldt := hz_bar_iiv.ae_hasDerivAt_integral
    rw [intervalMeasure_def, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_ldt] with t ht htm
    have ht_uIcc : t ∈ Set.uIcc 0 T := by rwa [Set.uIcc_of_le hT.le]
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩
    have hderiv_t : HasDerivAt x_bar (z_bar t) t := (ht ht_uIcc 0 h0_uIcc).const_add x₀
    exact hderiv_t.deriv
  have hJ_bar_eq : bolzaFunctionalEReal T f x_bar (deriv x_bar) =
      bolzaFunctionalEReal T f x_bar z_bar := by
    rw [bolzaFunctionalEReal_def, bolzaFunctionalEReal_def]
    refine erealIntervalIntegral_congr_ae ?_
    filter_upwards [hderiv_ae] with t ht
    rw [ht]
  have hx_sub_aem : ∀ k, AEStronglyMeasurable (x_seq (ψ k)) (intervalMeasure T) := fun k ↦ by
    have hcont : ContinuousOn (x_seq (ψ k)) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT.le] using (hp_ac (ψ k)).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hlsc_ineq := bolzaFunctionalEReal_le_liminf_of_tendstoWeaklyL1On hT hbot hmeas hlsc hconv
    hcoerc hx_sub_aem hx_unif hx_bar_cont hz_weak
  have hliminf_le : Filter.liminf (fun k ↦
      bolzaFunctionalEReal T f (x_seq (ψ k)) (deriv (x_seq (ψ k)))) atTop ≤ (v_inf : EReal) := by
    have heq_fn : (fun k ↦ bolzaFunctionalEReal T f (x_seq (ψ k)) (deriv (x_seq (ψ k)))) =
        fun k ↦ (v_seq (ψ k) : EReal) := funext fun k ↦ hp_val (ψ k)
    rw [heq_fn]
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha1, ha2⟩ := EReal.exists_between_coe_real hlt
    have hev_a : ∀ᶠ k in atTop, (a : EReal) < (v_seq (ψ k) : EReal) :=
      Filter.eventually_lt_of_lt_liminf ha2
    have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / (((ψ k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have ha_gt : 0 < a - v_inf := sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha1)
    have hev_inv : ∀ᶠ k in atTop, 1 / (((ψ k : ℝ) + 1)) < a - v_inf :=
      hinv_lim.eventually (gt_mem_nhds ha_gt)
    obtain ⟨k, hk1, hk2⟩ := (hev_a.and hev_inv).exists
    have h1 : a < v_seq (ψ k) := EReal.coe_lt_coe_iff.mp hk1
    have h2 : v_seq (ψ k) < v_inf + 1 / (((ψ k : ℝ) + 1)) := hp_lt (ψ k)
    linarith
  have hbar_le_inf : bolzaFunctionalEReal T f x_bar (deriv x_bar) ≤ (v_inf : EReal) :=
    (hJ_bar_eq ▸ hlsc_ineq).trans hliminf_le
  have hbar_ne_bot : bolzaFunctionalEReal T f x_bar (deriv x_bar) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe L_min) (hL_min x_bar hx_bar_ac hx_bar_bc))
  have hbar_lt_top : bolzaFunctionalEReal T f x_bar (deriv x_bar) < ⊤ :=
    lt_of_le_of_lt hbar_le_inf (EReal.coe_lt_top v_inf)
  refine ⟨x_bar, hx_bar_ac, hx_bar_bc, hbar_ne_bot, hbar_lt_top, fun x hx_ac hx_bc ↦ ?_⟩
  exact hbar_le_inf.trans (hv_inf_le x hx_ac hx_bc)

end Papers.arxiv_2205_01093

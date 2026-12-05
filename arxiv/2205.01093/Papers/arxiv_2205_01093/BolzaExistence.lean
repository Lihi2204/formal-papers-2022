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

public import Papers.arxiv_2205_01093.BolzaCompactness

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence Theorems for Nonsmooth Bolza Problems (`Theorem 1.1` & `Theorem 1.2`)

Formalization of the Tonelli--Ioffe (`Theorem 1.1`, lines 194--219) and Rockafellar
(`Theorem 1.2`, lines 221--230) existence theorems from A. V. Fominyh, *The Subdifferential
Descent Method in a Nonsmooth Variational Problem* (`arXiv:2205.01093`, Section 2):

1. **Direct-method compactness and existence engine** (`BolzaCompactness`): imported via
   `exists_min_bolza_of_apriori`.
2. **`Theorem 1.1` (`theorem_one_one_ioffe_existence`)**: full existence of an absolutely
   continuous minimizer satisfying boundary conditions `\label{2}` under
   `IsIoffeBolzaIntegrand`.
3. **`Theorem 1.2` Case-1 erratum and repair**:
   - `theorem_one_two_unconstrained_counterexample`: explicit 1D Rockafellar integrand
     $f(x, y, t) = \|y\|^2 + (1 + \|x\|^2)^{-1}$ showing that without boundary constraints
     `\label{2}` the unconstrained minimization problem `\label{1}` has infimum $0$ unattained by
     any absolutely continuous trajectory, refuting the literal omission of `\label{2}` at
     line 230.
   - `theorem_one_two_rockafellar_existence`: sharp Case-1 repair proving existence for problem
     `\label{1}`, `\label{2}` under `IsRockafellarBolzaIntegrand` via Rockafellar's backward
     subinterval coercivity estimate.
4. **Joint non-vacuity witness**: `nonvacuity_theorem_one_one_and_one_two`.

## Main declarations

* `Papers.arxiv_2205_01093.theorem_one_one_ioffe_existence`.
* `Papers.arxiv_2205_01093.theorem_one_two_unconstrained_counterexample`.
* `Papers.arxiv_2205_01093.theorem_one_two_rockafellar_existence`.
* `Papers.arxiv_2205_01093.nonvacuity_theorem_one_one_and_one_two`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 2, `Theorem 1.1` (lines 194--219): `theorem_one_one_ioffe_existence`.
  - Section 2, `Theorem 1.2` (lines 221--230):
    `theorem_one_two_unconstrained_counterexample`, `theorem_one_two_rockafellar_existence`.

## Formalization Notes

* `Theorem 1.2` (`nonsmooth_variational_problem.tex`, line 230): the stated theorem omits the
  boundary condition `\label{2}` on both the feasibility hypothesis and the minimization domain
  ("integral (1) is finite, then problem (1) has a solution"). With `n = 1`, `T = 1`, and
  $f(x, y, t) = \|y\|^2 + (1 + \|x\|^2)^{-1}$, all conditions of `IsRockafellarBolzaIntegrand`
  hold and $x_{\mathrm{feas}} \equiv 0$ has finite cost $1$, yet problem `\label{1}` has no
  unconstrained minimizer (`theorem_one_two_unconstrained_counterexample`). Enforcing boundary
  conditions `\label{2}` (as in `Theorem 1.1` and `\cite{Rock1}`) restores existence
  (`theorem_one_two_rockafellar_existence`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2205_01093

/-! ### `Theorem 1.1`: Tonelli--Ioffe Bolza existence theorem (lines 194--219) -/

private lemma continuousOn_Ici_of_convexOn_nonneg_zero {p : ℝ → ℝ}
    (hp_nn : ∀ ω ≥ 0, 0 ≤ p ω) (hp0 : p 0 = 0) (hp_conv : ConvexOn ℝ (Set.Ici 0) p) :
    ContinuousOn p (Set.Ici 0) := by
  have hp_open : ContinuousOn p (Set.Ioi 0) :=
    (hp_conv.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [ContinuousWithinAt, hp0]
    have hlin : Tendsto (fun s : ℝ ↦ s * p 1) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun s : ℝ ↦ s * p 1) (Set.Ici 0) 0 :=
        (continuous_id.mul continuous_const).continuousWithinAt
      simpa using hc.tendsto
    have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici (0 : ℝ)] 0 :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨hs1, hs0⟩ ↦ ⟨hs0, hs1.le⟩⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
      (eventually_nhdsWithin_of_forall fun s hs ↦ hp_nn s hs) ?_
    filter_upwards [hIcc] with s hs
    have hx0 : (0 : ℝ) ∈ Set.Ici 0 := by simp
    have hy1 : (1 : ℝ) ∈ Set.Ici 0 := by simp
    have hconv := hp_conv.2 hx0 hy1 (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hpt : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp [smul_eq_mul]
    rw [hpt, smul_eq_mul, smul_eq_mul, hp0, mul_zero, zero_add] at hconv
    exact hconv
  · exact (hp_open t ht_pos).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht_pos))

private lemma aemeasurable_comp_of_isBolzaMeasurable' {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → EReal} (hmeas : IsBolzaMeasurable T f)
    {φ : ℝ → StateDeriv n} (hφ : AEStronglyMeasurable φ (intervalMeasure T)) :
    AEMeasurable (fun t ↦ f (φ t) t) (intervalMeasure T) := by
  let _ : MeasurableSpace (StateDeriv n) := borel (StateDeriv n)
  have _ : BorelSpace (StateDeriv n) := ⟨rfl⟩
  let μ := intervalMeasure T
  let φ₀ := hφ.mk φ
  have hφ_eq : φ =ᵐ[μ] φ₀ := hφ.ae_eq_mk
  have hφ₀_meas : Measurable φ₀ := hφ.stronglyMeasurable_mk.measurable
  let ψ : NullMeasurableSpace ℝ μ → StateDeriv n × NullMeasurableSpace ℝ μ :=
    fun t ↦ (φ₀ (t : ℝ), t)
  have hψ_meas : Measurable ψ := by
    have hcoe : @Measurable (NullMeasurableSpace ℝ μ) ℝ _ Real.measurableSpace id :=
      (measurable_id : @Measurable ℝ ℝ Real.measurableSpace Real.measurableSpace id).nullMeasurable
    exact (hφ₀_meas.comp hcoe).prodMk measurable_id
  have hind_meas : NullMeasurable
      (fun t : ℝ ↦ Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
        (fun p : StateDeriv n × NullMeasurableSpace ℝ μ ↦ f p.1 (p.2 : ℝ)) (φ₀ t, t)) μ :=
    ((isBolzaMeasurable_def T f).mp hmeas).comp hψ_meas
  have hae : (fun t ↦ f (φ t) t) =ᵐ[μ]
      (fun t ↦ Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
        (fun p : StateDeriv n × NullMeasurableSpace ℝ μ ↦ f p.1 (p.2 : ℝ)) (φ₀ t, t)) := by
    have hmem : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T := by
      dsimp only [μ]
      rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun _ ht ↦ ht
    filter_upwards [hφ_eq, hmem] with t hqt ht
    have hpair : ((φ₀ t, (t : NullMeasurableSpace ℝ μ)) :
        StateDeriv n × NullMeasurableSpace ℝ μ) ∈
        (Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T := ⟨trivial, ht⟩
    have hind_mem : Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
        (fun p : StateDeriv n × NullMeasurableSpace ℝ μ ↦ f p.1 (p.2 : ℝ))
        (φ₀ t, (t : NullMeasurableSpace ℝ μ)) = f (φ₀ t) t :=
      Set.indicator_of_mem hpair _
    rw [hqt, hind_mem]
  exact hind_meas.aemeasurable.congr hae.symm

private lemma ioffe_traj_norm_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {x₀ xT : Eucl n}
    {x : ℝ → Eucl n} (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hx_bc : HasBoundaryConditions T x₀ xT x) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x t‖ ≤ max ‖x₀‖ ‖xT‖ + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..T, ‖deriv x τ‖ := by
  intro t ht
  have hac_0t : AbsolutelyContinuousOnInterval x 0 t :=
    hx_ac.mono (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht))
  have hac_tT : AbsolutelyContinuousOnInterval x t T :=
    hx_ac.mono (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hT]; exact ht))
  have hint_0t : IntervalIntegrable (deriv x) volume 0 t :=
    hac_0t.intervalIntegrable_deriv_of_finiteDimensional
  have hint_tT : IntervalIntegrable (deriv x) volume t T :=
    hac_tT.intervalIntegrable_deriv_of_finiteDimensional
  have hsub_0t : x t - x₀ = ∫ τ in (0 : ℝ)..t, deriv x τ := by
    rw [← hx_bc.1]
    exact hac_0t.integral_deriv_eq_sub_of_finiteDimensional.symm
  have hsub_tT : xT - x t = ∫ τ in t..T, deriv x τ := by
    rw [← hx_bc.2]
    exact hac_tT.integral_deriv_eq_sub_of_finiteDimensional.symm
  have h1 : ‖x t‖ ≤ ‖x₀‖ + ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ := by
    calc
      ‖x t‖ = ‖x₀ + (x t - x₀)‖ := by abel_nf
      _ ≤ ‖x₀‖ + ‖x t - x₀‖ := norm_add_le _ _
      _ = ‖x₀‖ + ‖∫ τ in (0 : ℝ)..t, deriv x τ‖ := by rw [hsub_0t]
      _ ≤ ‖x₀‖ + ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
  have h2 : ‖x t‖ ≤ ‖xT‖ + ∫ τ in t..T, ‖deriv x τ‖ := by
    calc
      ‖x t‖ = ‖xT - (xT - x t)‖ := by abel_nf
      _ ≤ ‖xT‖ + ‖xT - x t‖ := norm_sub_le _ _
      _ = ‖xT‖ + ‖∫ τ in t..T, deriv x τ‖ := by rw [hsub_tT]
      _ ≤ ‖xT‖ + ∫ τ in t..T, ‖deriv x τ‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.2)
  have hsum : (∫ τ in (0 : ℝ)..t, ‖deriv x τ‖) + (∫ τ in t..T, ‖deriv x τ‖) =
      ∫ τ in (0 : ℝ)..T, ‖deriv x τ‖ :=
    intervalIntegral.integral_add_adjacent_intervals hint_0t.norm hint_tT.norm
  have hmax : ‖x₀‖ + ‖xT‖ ≤ 2 * max ‖x₀‖ ‖xT‖ := by
    linarith [le_max_left ‖x₀‖ ‖xT‖, le_max_right ‖x₀‖ ‖xT‖]
  linarith

private lemma ioffe_coercivity_and_apriori {n : ℕ} {T : ℝ} (hT : 0 < T)
    {x₀ xT : Eucl n} {f : StateDeriv n → ℝ → EReal}
    (hf : IsIoffeBolzaIntegrand T x₀ xT f) :
    (∃ L_min : ℝ, ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      (L_min : EReal) ≤ bolzaFunctionalEReal T f x (deriv x)) ∧
    (∀ B : ℝ, ∃ M_x K : ℝ, 0 ≤ M_x ∧ 0 ≤ K ∧ ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      bolzaFunctionalEReal T f x (deriv x) ≤ (B : EReal) →
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ M_x) ∧ ∫ t in (0 : ℝ)..T, ‖deriv x t‖ ≤ K) := by
  obtain ⟨hbot, hmeas, hlsc, hconv, p, q, r, hp_nn, hp0, hp_conv, hq_nn, hq_cont, hq_mono,
    hp_super, hpq_super, hr_int, hf_lb⟩ := hf
  have hp_cont := continuousOn_Ici_of_convexOn_nonneg_zero hp_nn hp0 hp_conv
  let ω₀ : ℝ := max ‖x₀‖ ‖xT‖
  let g : ℝ → ℝ := fun ω ↦ p (2 * ω / T) - q (ω₀ + ω)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hp_comp : ContinuousOn (fun ω : ℝ ↦ p (2 * ω / T)) (Set.Ici 0) :=
      hp_cont.comp (Continuous.continuousOn (by fun_prop)) fun ω (hω : 0 ≤ ω) ↦
        div_nonneg (mul_nonneg (by norm_num) hω) hT.le
    have hq_comp : ContinuousOn (fun ω : ℝ ↦ q (ω₀ + ω)) (Set.Ici 0) :=
      hq_cont.comp (Continuous.continuousOn (by fun_prop)) fun ω (hω : 0 ≤ ω) ↦
        add_nonneg (le_max_of_le_left (norm_nonneg x₀)) hω
    exact hp_comp.sub hq_comp
  have hg_tendsto : Tendsto g atTop atTop := hpq_super
  have hmain_lb : ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      bolzaFunctionalEReal T f x (deriv x) < ⊤ →
      ((T * g ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv x t‖) +
        ∫ t in (0 : ℝ)..T, r t : ℝ) : EReal) ≤ bolzaFunctionalEReal T f x (deriv x) := by
    intro x hx_ac hx_bc hfin
    let μ := intervalMeasure T
    have _ : IsFiniteMeasure μ := isFiniteMeasure_intervalMeasure T
    have hμ_neZero : NeZero μ := ⟨by
      intro h0
      have hv : μ (Set.univ : Set ℝ) = 0 := by simp [h0]
      dsimp only [μ] at hv
      rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at hv
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal T := ENNReal.ofReal_pos.mpr hT
      rw [hv] at hpos
      exact lt_irrefl 0 hpos⟩
    let ω : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv x t‖
    have hω_nn : 0 ≤ ω := mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
    let M : ℝ := ω₀ + ω
    have hM_nn : 0 ≤ M := add_nonneg (le_max_of_le_left (norm_nonneg x₀)) hω_nn
    have hx_bound : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ M := ioffe_traj_norm_le hT.le hx_ac hx_bc
    let ℓ : ℝ → ℝ := fun t ↦ -q M + r t
    have hℓ_iiv : IntervalIntegrable ℓ volume 0 T := intervalIntegrable_const.add hr_int
    have hmem_Icc : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T := by
      dsimp only [μ]
      rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun _ ht ↦ ht
    have hle_ae : ∀ᵐ t ∂μ, ((p ‖deriv x t‖ + ℓ t : ℝ) : EReal) ≤
        f (pairStateDeriv (x t) (deriv x t)) t := by
      filter_upwards [hf_lb, hmem_Icc] with t ht htm
      have hq_le : q ‖x t‖ ≤ q M := hq_mono (norm_nonneg _) hM_nn (hx_bound t htm)
      have hreal : p ‖deriv x t‖ + ℓ t ≤ p ‖deriv x t‖ - q ‖x t‖ + r t := by
        dsimp only [ℓ]
        linarith
      exact (EReal.coe_le_coe_iff.mpr hreal).trans (ht (x t) (deriv x t))
    have hℓ_le : ∀ᵐ t ∂μ, (ℓ t : EReal) ≤ f (pairStateDeriv (x t) (deriv x t)) t := by
      filter_upwards [hle_ae] with t ht
      have h1 : ℓ t ≤ p ‖deriv x t‖ + ℓ t := by linarith [hp_nn ‖deriv x t‖ (norm_nonneg _)]
      exact (EReal.coe_le_coe_iff.mpr h1).trans ht
    have hx_cont : ContinuousOn x (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT.le] using hx_ac.continuousOn
    have hx_aem : AEStronglyMeasurable x μ := hx_cont.aestronglyMeasurable measurableSet_Icc
    have hz_int : Integrable (deriv x) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        hx_ac.intervalIntegrable_deriv_of_finiteDimensional).congr_set_ae Ioc_ae_eq_Icc.symm
    have hpair_aem : AEStronglyMeasurable (fun t ↦ pairStateDeriv (x t) (deriv x t)) μ :=
      continuous_pairStateDeriv.comp_aestronglyMeasurable
        (hx_aem.prodMk hz_int.aestronglyMeasurable)
    have hJ_split := erealIntervalIntegral_add_real_ae hT.le
      (aemeasurable_comp_of_isBolzaMeasurable' hmeas hpair_aem) hℓ_iiv hℓ_le
    rw [← bolzaFunctionalEReal_def] at hJ_split
    have hp_lt_top : ∫⁻ t, ENNReal.ofReal (p ‖deriv x t‖) ∂μ < ⊤ := by
      have hshift_le : ∀ᵐ t ∂μ,
          ENNReal.ofReal (p ‖deriv x t‖) ≤
            (f (pairStateDeriv (x t) (deriv x t)) t - (ℓ t : EReal)).toENNReal := by
        filter_upwards [hle_ae] with t ht
        rw [← EReal.real_coe_toENNReal]
        refine EReal.toENNReal_le_toENNReal ?_
        rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x t) (deriv x t)) t ≤ ⊤) with
          htop | hlt_top
        · rw [htop, EReal.top_sub_coe]
          exact le_top
        · have h1 := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) ht)
          lift f (pairStateDeriv (x t) (deriv x t)) t to ℝ using ⟨hlt_top.ne, h1⟩ with v
          rw [EReal.coe_le_coe_iff] at ht
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      have hshift_fin :
          ∫⁻ t, (f (pairStateDeriv (x t) (deriv x t)) t - (ℓ t : EReal)).toENNReal ∂μ < ⊤ := by
        have hneg :
            ∫⁻ t, (-(f (pairStateDeriv (x t) (deriv x t)) t - (ℓ t : EReal))).toENNReal ∂μ =
              0 := by
          refine (lintegral_eq_zero_iff' ?_).mpr ?_
          · exact measurable_id.ereal_toENNReal.comp_aemeasurable
              ((aemeasurable_comp_of_isBolzaMeasurable' hmeas hpair_aem).sub
                (measurable_coe_real_ereal.comp_aemeasurable
                  (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hℓ_iiv).congr_set_ae
                    Ioc_ae_eq_Icc.symm).aestronglyMeasurable.aemeasurable)).fun_neg
          · filter_upwards [hℓ_le] with t ht
            exact EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr
              ((EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _))
                (Or.inr (EReal.coe_ne_bot _))).mpr ht))
        rw [erealIntervalIntegral_def, hneg,
          ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.zero_ne_top),
          ENNReal.toEReal_zero, sub_zero] at hJ_split
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hJ_split
        rw [hJ_split] at hfin
        exact lt_irrefl ⊤ hfin
      exact (lintegral_mono_ae hshift_le).trans_lt hshift_fin
    have hp_aem : AEStronglyMeasurable (fun t ↦ p ‖deriv x t‖) μ := by
      let ext_p : ℝ → ℝ := fun y ↦ p (max y 0)
      have hcont_ext : Continuous ext_p := by
        have hres : Continuous ((Set.Ici (0 : ℝ)).domRestrict p) :=
          continuousOn_iff_continuous_domRestrict.mp hp_cont
        have hmap : Continuous (fun y : ℝ ↦ (⟨max y 0, le_max_right y 0⟩ : Set.Ici (0 : ℝ))) :=
          Continuous.subtype_mk (continuous_id.max continuous_const) _
        exact hres.comp hmap
      have heq_ext : (fun t ↦ p ‖deriv x t‖) = fun t ↦ ext_p ‖deriv x t‖ := by
        ext t
        simp [ext_p]
      rw [heq_ext]
      exact hcont_ext.comp_aestronglyMeasurable hz_int.norm.aestronglyMeasurable
    have hp_int : Integrable (fun t ↦ p ‖deriv x t‖) μ := by
      refine ⟨hp_aem, ?_⟩
      change ∫⁻ t, ‖p ‖deriv x t‖‖ₑ ∂μ < ⊤
      have heq_enorm : (fun t ↦ ‖p ‖deriv x t‖‖ₑ) = fun t ↦ ENNReal.ofReal (p ‖deriv x t‖) := by
        ext t
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hp_nn _ (norm_nonneg _))]
      rwa [heq_enorm]
    have hjensen := PaperLib.ConvexOn.map_average_le_real hp_conv
      (Filter.Eventually.of_forall fun t ↦ Set.mem_Ici.mpr (norm_nonneg (deriv x t)))
      hz_int.norm hp_int
    have havg_norm : ⨍ t, ‖deriv x t‖ ∂μ = 2 * ω / T := by
      dsimp only [μ]
      rw [average_eq, smul_eq_mul, intervalMeasure_def, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT.le]
      have h2w : ∫ t in (0 : ℝ)..T, ‖deriv x t‖ = 2 * ω := by dsimp [ω]; ring
      rw [h2w]
      ring
    have havg_p : ⨍ t, p ‖deriv x t‖ ∂μ = T⁻¹ * ∫ t in (0 : ℝ)..T, p ‖deriv x t‖ := by
      dsimp only [μ]
      rw [average_eq, smul_eq_mul, intervalMeasure_def, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT.le]
    rw [havg_norm, havg_p] at hjensen
    have hp_int_le : T * p (2 * ω / T) ≤ ∫ t in (0 : ℝ)..T, p ‖deriv x t‖ := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hT.le
      have hrhs_eq : T * (T⁻¹ * ∫ t in (0 : ℝ)..T, p ‖deriv x t‖) =
          ∫ t in (0 : ℝ)..T, p ‖deriv x t‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
      exact h1.trans_eq hrhs_eq
    have hp_iiv : IntervalIntegrable (fun t ↦ p ‖deriv x t‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hp_int
    have hint_f_lb : ((∫ t in (0 : ℝ)..T, (p ‖deriv x t‖ + ℓ t) : ℝ) : EReal) ≤
        bolzaFunctionalEReal T f x (deriv x) := by
      rw [bolzaFunctionalEReal_def]
      exact erealIntervalIntegral_coe_le_of_ae_le hT.le (hp_iiv.add hℓ_iiv) hle_ae
    have hint_sum : ∫ t in (0 : ℝ)..T, (p ‖deriv x t‖ + ℓ t) =
        (∫ t in (0 : ℝ)..T, p ‖deriv x t‖) + (-T * q M + ∫ t in (0 : ℝ)..T, r t) := by
      rw [intervalIntegral.integral_add hp_iiv hℓ_iiv,
        intervalIntegral.integral_add intervalIntegrable_const hr_int,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hreal_final : T * g ω + ∫ t in (0 : ℝ)..T, r t ≤
        ∫ t in (0 : ℝ)..T, (p ‖deriv x t‖ + ℓ t) := by
      rw [hint_sum]
      dsimp only [g, M]
      linarith
    exact (EReal.coe_le_coe_iff.mpr hreal_final).trans hint_f_lb
  obtain ⟨Ω₀, hΩ₀⟩ := Filter.tendsto_atTop_atTop.mp hg_tendsto 0
  set Ω₁ : ℝ := max Ω₀ 0
  have hΩ₁_nn : 0 ≤ Ω₁ := le_max_right Ω₀ 0
  obtain ⟨ω_min, _, hω_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Ω₁)).exists_isMinOn
    (Set.nonempty_Icc.mpr hΩ₁_nn) (hg_cont.mono Set.Icc_subset_Ici_self)
  let m₀ : ℝ := min (g ω_min) 0
  have hg_lb_all : ∀ ω ≥ 0, m₀ ≤ g ω := fun ω hω ↦ by
    rcases le_total ω Ω₁ with hle | hge
    · exact (min_le_left _ _).trans (hω_min ⟨hω, hle⟩)
    · exact (min_le_right _ _).trans (hΩ₀ ω ((le_max_left Ω₀ 0).trans hge))
  refine ⟨⟨T * m₀ + ∫ t in (0 : ℝ)..T, r t, fun x hx_ac hx_bc ↦ ?_⟩, fun B ↦ ?_⟩
  · rcases eq_or_lt_of_le (le_top : bolzaFunctionalEReal T f x (deriv x) ≤ ⊤) with htop | hfin
    · rw [htop]
      exact le_top
    · have hlb := hmain_lb x hx_ac hx_bc hfin
      have hω_nn : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv x t‖ := mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
      have hreal : T * m₀ + ∫ t in (0 : ℝ)..T, r t ≤
          T * g ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv x t‖) + ∫ t in (0 : ℝ)..T, r t := by
        linarith [mul_le_mul_of_nonneg_left (hg_lb_all _ hω_nn) hT.le]
      exact (EReal.coe_le_coe_iff.mpr hreal).trans hlb
  · obtain ⟨Ω_B', hΩ_B'⟩ := Filter.tendsto_atTop_atTop.mp hg_tendsto
      ((B - ∫ t in (0 : ℝ)..T, r t) / T + 1)
    set Ω_B : ℝ := max Ω_B' 0
    have hΩ_B_nn : 0 ≤ Ω_B := le_max_right _ _
    refine ⟨ω₀ + Ω_B, 2 * Ω_B, add_nonneg (le_max_of_le_left (norm_nonneg x₀)) hΩ_B_nn,
      mul_nonneg (by norm_num) hΩ_B_nn, fun x hx_ac hx_bc hB ↦ ?_⟩
    have hfin : bolzaFunctionalEReal T f x (deriv x) < ⊤ := lt_of_le_of_lt hB (EReal.coe_lt_top B)
    have hlb := hmain_lb x hx_ac hx_bc hfin
    let ω : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv x t‖
    have hreal_B : T * g ω + ∫ t in (0 : ℝ)..T, r t ≤ B :=
      EReal.coe_le_coe_iff.mp (hlb.trans hB)
    have hω_lt : ω < Ω_B := by
      by_contra hge
      push Not at hge
      have hg_gt := hΩ_B' ω ((le_max_left Ω_B' 0).trans hge)
      have hmul : (B - ∫ t in (0 : ℝ)..T, r t) + T ≤ T * g ω := by
        have h1 := mul_le_mul_of_nonneg_left hg_gt hT.le
        have h2 : T * ((B - ∫ t in (0 : ℝ)..T, r t) / T + 1) =
            (B - ∫ t in (0 : ℝ)..T, r t) + T := by field_simp [hT.ne']
        linarith
      linarith
    dsimp only [ω, ω₀] at hω_lt
    refine ⟨fun t ht ↦ (ioffe_traj_norm_le hT.le hx_ac hx_bc t ht).trans (by linarith), by linarith⟩

/-- **`Theorem 1.1` (Tonelli--Ioffe existence theorem, lines 194--219)**: if $T > 0$,
$f : \mathbb{R}^{2n} \times [0, T] \to (-\infty, \infty]$ satisfies
`IsIoffeBolzaIntegrand T x₀ xT f`, and there exists at least one absolutely continuous trajectory
$x_{\mathrm{feas}}$ satisfying boundary conditions `\label{2}` with finite Bolza functional
$\overline{J}(x_{\mathrm{feas}}) < \infty$, then problem `\label{1}`, `\label{2}` attains its
minimum in the class of absolutely continuous functions satisfying `\label{2}`. -/
theorem theorem_one_one_ioffe_existence {n : ℕ} {T : ℝ} (hT : 0 < T)
    {x₀ xT : Eucl n} {f : StateDeriv n → ℝ → EReal}
    (hf : IsIoffeBolzaIntegrand T x₀ xT f)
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
  have hcoerc := HasCoerciveLowerBound.of_ioffe hf
  obtain ⟨hglobal_lb, hapriori⟩ := ioffe_coercivity_and_apriori hT hf
  obtain ⟨hbot, hmeas, hlsc, hconv, _⟩ := hf
  exact exists_min_bolza_of_apriori hT hbot hmeas hlsc hconv hcoerc hglobal_lb hapriori
    hx_feas_ac hx_feas_bc hx_feas_fin

/-! ### `Theorem 1.2`: Case-1 erratum counterexample and repaired Rockafellar existence -/

/-- **`Theorem 1.2` Case-1 erratum counterexample (`nonsmooth_variational_problem.tex`, line 230)**:
the stated `Theorem 1.2` omits boundary conditions `\label{2}` from both the feasibility assumption
and the minimization domain ("integral (1) is finite, then problem (1) has a solution").
For $n = 1$, $T = 1$, and $f(x, y, t) = \|y\|^2 + (1 + \|x\|^2)^{-1}$, all conditions of
`IsRockafellarBolzaIntegrand` hold (with $\mu(w, t) = \|w\|^2 / 4$, $\sigma = \rho = 0$), and
$x_{\mathrm{feas}} \equiv 0$ has finite cost $1$, yet problem `\label{1}` over all absolutely
continuous functions has infimum $0$ attained by no function. -/
theorem theorem_one_two_unconstrained_counterexample :
    let f : StateDeriv 1 → ℝ → EReal :=
      fun w _ ↦ ((‖derivPart w‖ ^ 2 + (1 + ‖statePart w‖ ^ 2)⁻¹ : ℝ) : EReal)
    let x_feas : ℝ → Eucl 1 := fun _ ↦ 0
    IsRockafellarBolzaIntegrand 1 f ∧
    AbsolutelyContinuousOnInterval x_feas 0 1 ∧
    bolzaFunctionalEReal 1 f x_feas (deriv x_feas) = (1 : EReal) ∧
    ¬ ∃ x_star : ℝ → Eucl 1,
      AbsolutelyContinuousOnInterval x_star 0 1 ∧
      ∀ x : ℝ → Eucl 1,
        AbsolutelyContinuousOnInterval x 0 1 →
        bolzaFunctionalEReal 1 f x_star (deriv x_star) ≤
          bolzaFunctionalEReal 1 f x (deriv x) := by
  dsimp only
  let f : StateDeriv 1 → ℝ → EReal :=
    fun w _ ↦ ((‖derivPart w‖ ^ 2 + (1 + ‖statePart w‖ ^ 2)⁻¹ : ℝ) : EReal)
  have hstate_cont : Continuous (statePart (n := 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply (Fin.castAdd 1 i)).comp
        (PiLp.continuous_ofLp 2 _))
  have hderiv_cont : Continuous (derivPart (n := 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply (Fin.natAdd 1 i)).comp
        (PiLp.continuous_ofLp 2 _))
  have hf_cont : Continuous (fun w : StateDeriv 1 ↦
      ((‖derivPart w‖ ^ 2 + (1 + ‖statePart w‖ ^ 2)⁻¹ : ℝ) : EReal)) := by
    refine continuous_coe_real_ereal.comp ((hderiv_cont.norm.pow 2).add ?_)
    exact (continuous_const.add (hstate_cont.norm.pow 2)).inv₀
      fun _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  have hf_meas : IsBolzaMeasurable 1 f := by
    rw [isBolzaMeasurable_def]
    let _ : MeasurableSpace (StateDeriv 1) := borel (StateDeriv 1)
    have : BorelSpace (StateDeriv 1) := ⟨rfl⟩
    have hmeas_fst :
        Measurable (fun p : StateDeriv 1 × NullMeasurableSpace ℝ (intervalMeasure 1) ↦ f p.1 p.2) :=
      hf_cont.measurable.comp measurable_fst
    let sIcc : Set (NullMeasurableSpace ℝ (intervalMeasure 1)) :=
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Set (NullMeasurableSpace ℝ (intervalMeasure 1)))
    have hsIcc : MeasurableSet sIcc := measurableSet_Icc.nullMeasurableSet
    exact hmeas_fst.indicator (MeasurableSet.univ.prod hsIcc)
  have hf_lsc : ∀ t ∈ Set.Icc (0 : ℝ) 1, LowerSemicontinuous (fun w : StateDeriv 1 ↦ f w t) :=
    fun _ _ ↦ hf_cont.lowerSemicontinuous
  have hf_conv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Eucl 1,
      Convex ℝ {p : Eucl 1 × ℝ | f (pairStateDeriv x p.1) t ≤ (p.2 : EReal)} := by
    intro _ _ x
    simp only [f, derivPart_pairStateDeriv, statePart_pairStateDeriv, EReal.coe_le_coe_iff]
    have hconv_norm : ConvexOn ℝ Set.univ (fun y : Eucl 1 ↦ ‖y‖ ^ 2) :=
      (convexOn_univ_norm (E := Eucl 1)).pow (fun _ _ ↦ norm_nonneg _) 2
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have h1 : ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
      simpa [smul_eq_mul] using hconv_norm.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    have hinv : (a + b) * (1 + ‖x‖ ^ 2)⁻¹ = (1 + ‖x‖ ^ 2)⁻¹ := by rw [hab, one_mul]
    nlinarith
  have hrock : IsRockafellarBolzaIntegrand 1 f := by
    refine ⟨fun _ _ _ ↦ EReal.coe_ne_bot _, hf_meas, hf_lsc, hf_conv,
      fun w _ ↦ ‖w‖ ^ 2 / 4, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
      intervalIntegrable_const, intervalIntegrable_const, fun _ ↦ intervalIntegrable_const,
      fun _ _ x w ↦ ?_⟩
    rw [rockafellarConjugate_le_iff]
    intro y
    simp only [f, derivPart_pairStateDeriv, statePart_pairStateDeriv, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hcs : ⟪w, y⟫_ℝ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
    have hsq : 0 ≤ (‖y‖ - ‖w‖ / 2) ^ 2 := sq_nonneg _
    have hinv_pos : 0 < (1 + ‖x‖ ^ 2)⁻¹ := by positivity
    nlinarith
  have hac_const : ∀ c : Eucl 1, AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 1 := fun c ↦
    (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by simp).absolutelyContinuousOnInterval
  have hfeas_val : bolzaFunctionalEReal 1 f (fun _ ↦ 0) (deriv (fun _ : ℝ ↦ (0 : Eucl 1))) =
      (1 : EReal) := by
    rw [bolzaFunctionalEReal_def]
    have heq_f : (fun t ↦ f (pairStateDeriv (0 : Eucl 1) (deriv (fun _ : ℝ ↦ (0 : Eucl 1)) t)) t) =
        fun _ ↦ ((1 : ℝ) : EReal) := by
      ext t
      simp [f, deriv_const']
    rw [heq_f, erealIntervalIntegral_coe_eq zero_le_one intervalIntegrable_const]
    simp
  refine ⟨hrock, hac_const 0, hfeas_val, ?_⟩
  rintro ⟨x_star, hx_ac, hmin⟩
  have hx_cont : ContinuousOn x_star (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using hx_ac.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hmem_Icc : ∀ᵐ t ∂(intervalMeasure 1), t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun _ ht ↦ ht
  have hstar_lb : (((1 + M ^ 2)⁻¹ : ℝ) : EReal) ≤
      bolzaFunctionalEReal 1 f x_star (deriv x_star) := by
    rw [bolzaFunctionalEReal_def]
    have hle : ∀ᵐ t ∂(intervalMeasure 1),
        (((1 + M ^ 2)⁻¹ : ℝ) : EReal) ≤
          f (pairStateDeriv (x_star t) (deriv x_star t)) t := by
      filter_upwards [hmem_Icc] with t ht
      simp only [f, derivPart_pairStateDeriv, statePart_pairStateDeriv, EReal.coe_le_coe_iff]
      have hx_sq : ‖x_star t‖ ^ 2 ≤ M ^ 2 := by
        have h1 := (hM₀ t ht).trans (le_max_left M₀ 0)
        nlinarith [norm_nonneg (x_star t)]
      have hinv : (1 + M ^ 2)⁻¹ ≤ (1 + ‖x_star t‖ ^ 2)⁻¹ := by
        gcongr
      linarith [sq_nonneg ‖deriv x_star t‖]
    have hres := erealIntervalIntegral_coe_le_of_ae_le zero_le_one
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := (1 + M ^ 2)⁻¹)) hle
    simpa using hres
  let k : ℕ := ⌈M⌉₊ + 1
  have hk_gt : M < (k : ℝ) := by
    have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    push_cast [k]
    linarith
  let c_k : Eucl 1 := WithLp.toLp 2 ![ (k : ℝ) ]
  have hck_norm : ‖c_k‖ = (k : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [c_k, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (Nat.cast_nonneg k)]
  have hck_val : bolzaFunctionalEReal 1 f (fun _ ↦ c_k) (deriv (fun _ : ℝ ↦ c_k)) =
      (((1 + (k : ℝ) ^ 2)⁻¹ : ℝ) : EReal) := by
    rw [bolzaFunctionalEReal_def]
    have heq_f : (fun t ↦ f (pairStateDeriv c_k (deriv (fun _ : ℝ ↦ c_k) t)) t) =
        fun _ ↦ (((1 + (k : ℝ) ^ 2)⁻¹ : ℝ) : EReal) := by
      ext t
      simp [f, deriv_const', hck_norm]
    rw [heq_f, erealIntervalIntegral_coe_eq zero_le_one intervalIntegrable_const]
    simp
  have hlt_inv : (1 + (k : ℝ) ^ 2)⁻¹ < (1 + M ^ 2)⁻¹ := by
    have hsq : M ^ 2 < (k : ℝ) ^ 2 := by nlinarith
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hcontra := (hstar_lb.trans (hmin (fun _ ↦ c_k) (hac_const c_k))).trans_eq hck_val
  rw [EReal.coe_le_coe_iff] at hcontra
  linarith

private noncomputable def rockTail (N : ℕ) (a b : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let Rk := 2 * (1 + a (N - 1 - k) + rockTail N a b n k)
    rockTail N a b n k + (a (N - 1 - k) + Rk * Real.sqrt n * b (N - 1 - k))

private lemma rockTail_nonneg {N : ℕ} {a b : ℕ → ℝ} {n : ℕ}
    (ha : ∀ j < N, 0 ≤ a j) (hb : ∀ j < N, 0 ≤ b j) :
    ∀ k ≤ N, 0 ≤ rockTail N a b n k := by
  intro k hk
  induction k with
  | zero => simp [rockTail]
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    have hidx : N - 1 - k < N := by omega
    have ihk := ih hk_le
    dsimp only [rockTail]
    have hR : 0 ≤ 2 * (1 + a (N - 1 - k) + rockTail N a b n k) := by
      linarith [ha _ hidx]
    have hc : 0 ≤ a (N - 1 - k) +
        (2 * (1 + a (N - 1 - k) + rockTail N a b n k)) * Real.sqrt n * b (N - 1 - k) := by
      exact add_nonneg (ha _ hidx)
        (mul_nonneg (mul_nonneg hR (Real.sqrt_nonneg n)) (hb _ hidx))
    linarith

private lemma rockTail_eq_sum_Ico_aux {N : ℕ} (a b : ℕ → ℝ) (n : ℕ) :
    ∀ k < N, rockTail N a b n k =
      ∑ m ∈ Finset.Ico ((N - 1 - k) + 1) N,
        (a m + 2 * (1 + a m + rockTail N a b n (N - 1 - m)) * Real.sqrt n * b m) := by
  intro k hk
  induction k with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (by omega)]
    simp [rockTail]
  | succ k ih =>
    have hk_lt' : k < N := Nat.lt_of_succ_lt hk
    have hlt_Ico : N - 1 - (k + 1) + 1 < N := by omega
    have hhead : N - 1 - (k + 1) + 1 = N - 1 - k := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt_Ico, hhead, ← ih hk_lt']
    dsimp only [rockTail]
    have hsub : N - 1 - (N - 1 - k) = k := by omega
    rw [hsub]
    ring

private lemma rockTail_eq_sum_Ico {N : ℕ} (a b : ℕ → ℝ) (n : ℕ) (j : ℕ) (hj : j < N) :
    rockTail N a b n (N - 1 - j) =
      ∑ m ∈ Finset.Ico (j + 1) N,
        (a m + 2 * (1 + a m + rockTail N a b n (N - 1 - m)) * Real.sqrt n * b m) := by
  have hk : N - 1 - j < N := by omega
  have hsub : N - 1 - (N - 1 - j) = j := by omega
  simpa [hsub] using rockTail_eq_sum_Ico_aux a b n (N - 1 - j) hk

private lemma rockafellar_backward_coercivity_bound {n : ℕ} {T : ℝ} (hT : 0 < T)
    {x₀ : Eucl n} {f : StateDeriv n → ℝ → EReal}
    (hf : IsRockafellarBolzaIntegrand T f) :
    ∃ C_all : ℝ, ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      x 0 = x₀ →
      ((∫ t in (0 : ℝ)..T, ‖deriv x t‖) - C_all : EReal) ≤
        bolzaFunctionalEReal T f x (deriv x) := by
  obtain ⟨hbot, _, _, _, μ, σ, ρ, hσρ_nn, hσ_int, hρ_int, hμ_int, hconj⟩ := hf
  let F_ρ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, ρ τ
  have hF_cont : ContinuousOn F_ρ (Set.Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval' hρ_int
      (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)).mono (by rw [Set.uIcc_of_le hT.le])
  have hF_uc := isCompact_Icc.uniformContinuousOn_of_continuous hF_cont
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hF_uc
    (1 / (2 * (Real.sqrt n + 1))) (by positivity)
  let N : ℕ := ⌈T / δ⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let tPts : ℕ → ℝ := fun j ↦ (j : ℝ) * T / (N : ℝ)
  have ht0 : tPts 0 = 0 := by simp [tPts]
  have htN : tPts N = T := by
    dsimp only [tPts]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    field_simp [hN_ne]
  have ht_mono : Monotone tPts := fun j₁ j₂ h ↦ by
    dsimp only [tPts]
    gcongr
  have ht_mem : ∀ j ≤ N, tPts j ∈ Set.Icc 0 T := fun j hj ↦ by
    rw [← ht0, ← htN]
    exact ⟨ht_mono (Nat.zero_le j), ht_mono hj⟩
  have ht_step : ∀ j < N, tPts (j + 1) - tPts j < δ := fun j _ ↦ by
    have hdiff : tPts (j + 1) - tPts j = T / (N : ℝ) := by
      dsimp only [tPts]
      push_cast
      ring
    rw [hdiff]
    have hceil : T / δ ≤ (⌈T / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : T / δ < (N : ℝ) := by
      push_cast [N]
      linarith
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    rw [div_lt_iff₀ hδ_pos] at hlt
    linarith
  let a_fn : ℕ → ℝ := fun j ↦ ∫ τ in tPts j..tPts (j + 1), σ τ
  let b_fn : ℕ → ℝ := fun j ↦ ∫ τ in tPts j..tPts (j + 1), ρ τ
  have ha_nn : ∀ j < N, 0 ≤ a_fn j := fun j hj ↦
    intervalIntegral.integral_nonneg (ht_mono (Nat.le_succ j)) fun τ hτ ↦
      (hσρ_nn τ ⟨(ht_mem j hj.le).1.trans hτ.1, hτ.2.trans (ht_mem (j + 1) hj).2⟩).1
  have hb_nn : ∀ j < N, 0 ≤ b_fn j := fun j hj ↦
    intervalIntegral.integral_nonneg (ht_mono (Nat.le_succ j)) fun τ hτ ↦
      (hσρ_nn τ ⟨(ht_mem j hj.le).1.trans hτ.1, hτ.2.trans (ht_mem (j + 1) hj).2⟩).2
  have hb_small : ∀ j < N, Real.sqrt n * b_fn j ≤ 1 / 2 := fun j hj ↦ by
    have hint_j0 : IntervalIntegrable ρ volume 0 (tPts j) :=
      hρ_int.mono_set
        (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact ht_mem j hj.le))
    have hint_j1 : IntervalIntegrable ρ volume 0 (tPts (j + 1)) :=
      hρ_int.mono_set
        (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact ht_mem (j + 1) hj))
    have hsub : b_fn j = F_ρ (tPts (j + 1)) - F_ρ (tPts j) :=
      (intervalIntegral.integral_interval_sub_left hint_j1 hint_j0).symm
    have hdist_t : dist (tPts j) (tPts (j + 1)) < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht_mono (Nat.le_succ j)))]
      exact ht_step j hj
    have hdist_F : dist (F_ρ (tPts j)) (F_ρ (tPts (j + 1))) < 1 / (2 * (Real.sqrt n + 1)) :=
      hδ_spec (tPts j) (ht_mem j hj.le) (tPts (j + 1)) (ht_mem (j + 1) hj) hdist_t
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by rw [← hsub]; exact hb_nn j hj), ← hsub]
      at hdist_F
    calc
      Real.sqrt n * b_fn j ≤ (Real.sqrt n + 1) * b_fn j :=
        mul_le_mul_of_nonneg_right (by linarith) (hb_nn j hj)
      _ ≤ (Real.sqrt n + 1) * (1 / (2 * (Real.sqrt n + 1))) :=
        mul_le_mul_of_nonneg_left hdist_F.le (by positivity)
      _ = 1 / 2 := by
        have hne : Real.sqrt n + 1 ≠ 0 := by positivity
        field_simp [hne]
  let R_fn : ℕ → ℝ := fun j ↦ 2 * (1 + a_fn j + rockTail N a_fn b_fn n (N - 1 - j))
  let c_fn : ℕ → ℝ := fun j ↦ a_fn j + R_fn j * Real.sqrt n * b_fn j
  have hR_pos : ∀ j < N, 0 < R_fn j := fun j hj ↦ by
    dsimp only [R_fn]
    linarith [ha_nn j hj, rockTail_nonneg (n := n) ha_nn hb_nn (N - 1 - j) (by omega)]
  have hc_nn : ∀ j < N, 0 ≤ c_fn j := fun j hj ↦
    add_nonneg (ha_nn j hj)
      (mul_nonneg (mul_nonneg (hR_pos j hj).le (Real.sqrt_nonneg n)) (hb_nn j hj))
  have hcoeff_ge1 : ∀ j < N, 1 ≤ R_fn j - c_fn j - ∑ m ∈ Finset.Ico (j + 1) N, c_fn m := by
    intro j hj
    have htail_eq := rockTail_eq_sum_Ico a_fn b_fn n j hj
    dsimp only [c_fn] at ⊢
    rw [← htail_eq]
    have hstep1 : R_fn j * (1 - Real.sqrt n * b_fn j) ≥ R_fn j * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hb_small j hj]) (hR_pos j hj).le
    have hR_half : R_fn j * (1 / 2) = 1 + a_fn j + rockTail N a_fn b_fn n (N - 1 - j) := by
      dsimp only [R_fn]
      ring
    linarith
  classical
  let S_fin (R : ℝ) : Finset (Eucl n) :=
    {0} ∪ (Finset.univ.image (fun i : Fin n ↦ (R * Real.sqrt n) • EuclideanSpace.single i 1)) ∪
      (Finset.univ.image (fun i : Fin n ↦ -(R * Real.sqrt n) • EuclideanSpace.single i 1))
  let A_fn : Fin N → ℝ := fun j ↦
    ∫ τ in tPts j.1..tPts (j.1 + 1), ∑ w ∈ S_fin (R_fn j.1), |μ w τ|
  let C_all : ℝ := ∑ j : Fin N, (A_fn j + ‖x₀‖ * c_fn j.1)
  refine ⟨C_all, fun x hx_ac hx0 ↦ ?_⟩
  have hderiv_iiv : IntervalIntegrable (deriv x) volume 0 T :=
    hx_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hnorm_iiv : IntervalIntegrable (fun t ↦ ‖deriv x t‖) volume 0 T := hderiv_iiv.norm
  let D_fn : ℕ → ℝ := fun j ↦ ∫ τ in tPts j..tPts (j + 1), ‖deriv x τ‖
  have hD_nn : ∀ j < N, 0 ≤ D_fn j := fun j _ ↦
    intervalIntegral.integral_nonneg (ht_mono (Nat.le_succ j)) fun _ _ ↦ norm_nonneg _
  let M_fn : ℕ → ℝ := fun j ↦ ‖x₀‖ + ∑ m ∈ Finset.range (j + 1), D_fn m
  have hD_sum : ∑ j ∈ Finset.range N, D_fn j = ∫ t in (0 : ℝ)..T, ‖deriv x t‖ := by
    rw [← ht0, ← htN]
    refine intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_
    exact hnorm_iiv.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hT.le]; exact ht_mem j hj.le)
      (by rw [Set.uIcc_of_le hT.le]; exact ht_mem (j + 1) hj))
  have hx_M : ∀ j < N, ∀ t ∈ Set.Icc (tPts j) (tPts (j + 1)), ‖x t‖ ≤ M_fn j := by
    intro j hj t ht
    have ht_Icc : t ∈ Set.Icc 0 T :=
      ⟨(ht_mem j hj.le).1.trans ht.1, ht.2.trans (ht_mem (j + 1) hj).2⟩
    have hac_0t : AbsolutelyContinuousOnInterval x 0 t :=
      hx_ac.mono (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact ht_Icc))
    have hftc : x t - x₀ = ∫ τ in (0 : ℝ)..t, deriv x τ := by
      rw [← hx0]
      exact hac_0t.integral_deriv_eq_sub_of_finiteDimensional.symm
    have hmono_int : ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ ≤
        ∫ τ in (0 : ℝ)..tPts (j + 1), ‖deriv x τ‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht_Icc.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hnorm_iiv.mono_set (Set.uIcc_subset_uIcc_left
          (by rw [Set.uIcc_of_le hT.le]; exact ht_mem (j + 1) hj)))
    have hsum_j :
        ∫ τ in (0 : ℝ)..tPts (j + 1), ‖deriv x τ‖ = ∑ m ∈ Finset.range (j + 1), D_fn m := by
      rw [← ht0]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun m hm ↦ ?_).symm
      exact hnorm_iiv.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hT.le]; exact ht_mem m (by omega))
        (by rw [Set.uIcc_of_le hT.le]; exact ht_mem (m + 1) (by omega)))
    calc
      ‖x t‖ = ‖x₀ + (x t - x₀)‖ := by abel_nf
      _ ≤ ‖x₀‖ + ‖x t - x₀‖ := norm_add_le _ _
      _ = ‖x₀‖ + ‖∫ τ in (0 : ℝ)..t, deriv x τ‖ := by rw [hftc]
      _ ≤ ‖x₀‖ + ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht_Icc.1)
      _ ≤ ‖x₀‖ + ∑ m ∈ Finset.range (j + 1), D_fn m := by linarith
  have hpointwise_lower : ∀ (j : Fin N), ∀ t ∈ Set.Icc (tPts j.1) (tPts (j.1 + 1)),
      ((R_fn j.1 * ‖deriv x t‖ - (∑ w ∈ S_fin (R_fn j.1), |μ w t|) -
        M_fn j.1 * (σ t + ρ t * (R_fn j.1 * Real.sqrt n)) : ℝ) : EReal) ≤
      f (pairStateDeriv (x t) (deriv x t)) t := by
    intro j t ht_j
    have ht_Icc : t ∈ Set.Icc 0 T :=
      ⟨(ht_mem j.1 j.2.le).1.trans ht_j.1, ht_j.2.trans (ht_mem (j.1 + 1) j.2).2⟩
    have hxM : ‖x t‖ ≤ M_fn j.1 := hx_M j.1 j.2 t ht_j
    have hw_ex : ∃ w ∈ S_fin (R_fn j.1),
        ‖w‖ ≤ R_fn j.1 * Real.sqrt n ∧ R_fn j.1 * ‖deriv x t‖ ≤ ⟪w, deriv x t⟫_ℝ := by
      set y := deriv x t
      rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨0, by simp [S_fin], by simp, ?_⟩
        have hy0 : y = 0 := Subsingleton.elim y 0
        simp [hy0]
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))
        obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |WithLp.ofLp y i|) hne
        have hnorm_sq : ‖y‖ ^ 2 ≤ (n : ℝ) * |WithLp.ofLp y i₀| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc
            ∑ i : Fin n, ‖WithLp.ofLp y i‖ ^ 2
                = ∑ i : Fin n, |WithLp.ofLp y i| ^ 2 :=
                  Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
            _ ≤ ∑ _i : Fin n, |WithLp.ofLp y i₀| ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦
                    sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hi₀ i (Finset.mem_univ i))
            _ = (n : ℝ) * |WithLp.ofLp y i₀| ^ 2 := by simp
        have hnorm_le : ‖y‖ ≤ Real.sqrt n * |WithLp.ofLp y i₀| := by
          rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (abs_nonneg (WithLp.ofLp y i₀)),
            ← Real.sqrt_mul (Nat.cast_nonneg n)]
          exact Real.sqrt_le_sqrt hnorm_sq
        have hRj := hR_pos j.1 j.2
        by_cases hyi : 0 ≤ WithLp.ofLp y i₀
        · refine ⟨(R_fn j.1 * Real.sqrt n) • EuclideanSpace.single i₀ 1, by simp [S_fin], ?_, ?_⟩
          · rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
              abs_of_nonneg (mul_nonneg hRj.le (Real.sqrt_nonneg n))]
          · rw [inner_smul_left, EuclideanSpace.inner_single_left]
            simp only [conj_trivial, one_mul]
            rw [abs_of_nonneg hyi] at hnorm_le
            calc
              R_fn j.1 * ‖y‖ ≤ R_fn j.1 * (Real.sqrt n * WithLp.ofLp y i₀) :=
                mul_le_mul_of_nonneg_left hnorm_le hRj.le
              _ = R_fn j.1 * Real.sqrt n * WithLp.ofLp y i₀ := by ring
        · push Not at hyi
          refine ⟨-(R_fn j.1 * Real.sqrt n) • EuclideanSpace.single i₀ 1, by simp [S_fin], ?_, ?_⟩
          · rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
              abs_neg, abs_of_nonneg (mul_nonneg hRj.le (Real.sqrt_nonneg n))]
          · rw [inner_smul_left, EuclideanSpace.inner_single_left]
            simp only [conj_trivial, one_mul]
            rw [abs_of_neg hyi] at hnorm_le
            calc
              R_fn j.1 * ‖y‖ ≤ R_fn j.1 * (Real.sqrt n * -WithLp.ofLp y i₀) :=
                mul_le_mul_of_nonneg_left hnorm_le hRj.le
              _ = -(R_fn j.1 * Real.sqrt n) * WithLp.ofLp y i₀ := by ring
    obtain ⟨w, hwS, hw_norm, hw_inner⟩ := hw_ex
    have hconj_w := (rockafellarConjugate_le_iff).mp (hconj t ht_Icc (x t) w) (deriv x t)
    have hbot_t := hbot t ht_Icc (pairStateDeriv (x t) (deriv x t))
    have h1 : ((⟪w, deriv x t⟫_ℝ - (μ w t + ‖x t‖ * (σ t + ρ t * ‖w‖)) : ℝ) : EReal) ≤
        f (pairStateDeriv (x t) (deriv x t)) t := by
      rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x t) (deriv x t)) t ≤ ⊤) with
        htop | hlt_top
      · rw [htop]
        exact le_top
      · lift f (pairStateDeriv (x t) (deriv x t)) t to ℝ using ⟨hlt_top.ne, hbot_t⟩ with v
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hconj_w
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hμ_le : μ w t ≤ ∑ w' ∈ S_fin (R_fn j.1), |μ w' t| :=
      (le_abs_self (μ w t)).trans
        (Finset.single_le_sum (fun w' _ ↦ abs_nonneg (μ w' t)) hwS)
    have hσ_nn : 0 ≤ σ t := (hσρ_nn t ht_Icc).1
    have hρ_nn : 0 ≤ ρ t := (hσρ_nn t ht_Icc).2
    have hsr_nn : 0 ≤ σ t + ρ t * ‖w‖ := add_nonneg hσ_nn (mul_nonneg hρ_nn (norm_nonneg w))
    have hsr_le : σ t + ρ t * ‖w‖ ≤ σ t + ρ t * (R_fn j.1 * Real.sqrt n) := by
      linarith [mul_le_mul_of_nonneg_left hw_norm hρ_nn]
    have hM_term : ‖x t‖ * (σ t + ρ t * ‖w‖) ≤
        M_fn j.1 * (σ t + ρ t * (R_fn j.1 * Real.sqrt n)) :=
      (mul_le_mul_of_nonneg_right hxM hsr_nn).trans
        (mul_le_mul_of_nonneg_left hsr_le (add_nonneg (norm_nonneg _)
          (Finset.sum_nonneg fun m hm ↦ hD_nn m (by simp at hm; omega))))
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans h1
  let lower_fn : Fin N → ℝ → ℝ := fun j t ↦
    R_fn j.1 * ‖deriv x t‖ - (∑ w ∈ S_fin (R_fn j.1), |μ w t|) -
      M_fn j.1 * (σ t + ρ t * (R_fn j.1 * Real.sqrt n))
  have hlower_iiv : ∀ j : Fin N, IntervalIntegrable (lower_fn j) volume 0 T := fun j ↦ by
    have hsum_iiv : IntervalIntegrable (fun t ↦ ∑ w ∈ S_fin (R_fn j.1), |μ w t|) volume 0 T := by
      have heq : (fun t ↦ ∑ w ∈ S_fin (R_fn j.1), |μ w t|) =
          ∑ w ∈ S_fin (R_fn j.1), fun t ↦ |μ w t| :=
        funext fun t ↦ (Finset.sum_apply t _ (fun w t ↦ |μ w t|)).symm
      rw [heq]
      exact IntervalIntegrable.sum _ fun w _ ↦ (hμ_int w).abs
    exact ((hnorm_iiv.const_mul (R_fn j.1)).sub hsum_iiv).sub
      ((hσ_int.add (hρ_int.mul_const (R_fn j.1 * Real.sqrt n))).const_mul (M_fn j.1))
  let L_x : ℝ → ℝ := fun t ↦
    ∑ j : Fin N, (Set.Ico (tPts j.1) (tPts (j.1 + 1))).indicator (lower_fn j) t
  have hL_ion : Integrable L_x (intervalMeasure T) := by
    have hsum_eq : L_x = ∑ j : Fin N,
        (Set.Ico (tPts j.1) (tPts (j.1 + 1))).indicator (lower_fn j) := by
      ext t
      simp [L_x]
    rw [hsum_eq]
    have hsum_int : ∀ s : Finset (Fin N),
        Integrable (∑ j ∈ s, (Set.Ico (tPts j.1) (tPts (j.1 + 1))).indicator (lower_fn j))
          (intervalMeasure T) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [integrable_zero]
      | @insert j s hjs ih =>
        rw [Finset.sum_insert hjs]
        have hj_ion : Integrable (lower_fn j) (intervalMeasure T) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hlower_iiv j)).congr_set_ae
            Ioc_ae_eq_Icc.symm
        exact (hj_ion.indicator measurableSet_Ico).add ih
    exact hsum_int Finset.univ
  have hL_iiv : IntervalIntegrable L_x volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hL_ion
  have hL_ae_le : ∀ᵐ t ∂(intervalMeasure T),
      (L_x t : EReal) ≤ f (pairStateDeriv (x t) (deriv x t)) t := by
    have hae_Ico : ∀ᵐ t ∂(intervalMeasure T), t ∈ Set.Ico 0 T := by
      rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      have hneT : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [hneT] with t ht htm
      exact ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩
    filter_upwards [hae_Ico] with t ht_Ico
    have ht0 : 0 ≤ t := ht_Ico.1
    let m : ℕ := Nat.floor ((N : ℝ) * t / T)
    have hm_lt : m < N := by
      rw [Nat.floor_lt (by positivity)]
      calc
        (N : ℝ) * t / T < (N : ℝ) * T / T := by gcongr; exact ht_Ico.2
        _ = (N : ℝ) := by field_simp [hT.ne']
    let k : Fin N := ⟨m, hm_lt⟩
    have ht_in_k : t ∈ Set.Ico (tPts k.1) (tPts (k.1 + 1)) := by
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hm_le : (m : ℝ) ≤ (N : ℝ) * t / T := Nat.floor_le (by positivity)
      have hm_gt : (N : ℝ) * t / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · dsimp only [tPts, k]
        rw [div_le_iff₀ hN_pos_r]
        linarith [(le_div_iff₀ hT).mp hm_le]
      · dsimp only [tPts, k]
        push_cast
        rw [lt_div_iff₀ hN_pos_r]
        linarith [(div_lt_iff₀ hT).mp hm_gt]
    have hL_eq : L_x t = lower_fn k t := by
      dsimp only [L_x]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem ht_in_k _
      · intro j _ hj_ne
        refine Set.indicator_of_notMem ?_ _
        intro ht_in_j
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
        · have hle : tPts (j.1 + 1) ≤ tPts k.1 := ht_mono hlt
          linarith [ht_in_j.2, ht_in_k.1]
        · have hle : tPts (k.1 + 1) ≤ tPts j.1 := ht_mono hgt
          linarith [ht_in_k.2, ht_in_j.1]
      · intro hk_abs
        exact absurd (Finset.mem_univ k) hk_abs
    rw [hL_eq]
    exact hpointwise_lower k t ⟨ht_in_k.1, ht_in_k.2.le⟩
  have hJ_lb := erealIntervalIntegral_coe_le_of_ae_le hT.le hL_iiv hL_ae_le
  rw [← bolzaFunctionalEReal_def] at hJ_lb
  have hL_cell : ∀ k : Fin N,
      ∫ t in tPts k.1..tPts (k.1 + 1), L_x t = ∫ t in tPts k.1..tPts (k.1 + 1), lower_fn k t := by
    intro k
    have hle_k : tPts k.1 ≤ tPts (k.1 + 1) := ht_mono (Nat.le_succ k.1)
    rw [intervalIntegral.integral_of_le hle_k, intervalIntegral.integral_of_le hle_k,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun t ht_in_k ↦ ?_
    dsimp only [L_x]
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem ht_in_k _
    · intro j _ hj_ne
      refine Set.indicator_of_notMem ?_ _
      intro ht_in_j
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
      · have hle : tPts (j.1 + 1) ≤ tPts k.1 := ht_mono hlt
        linarith [ht_in_j.2, ht_in_k.1]
      · have hle : tPts (k.1 + 1) ≤ tPts j.1 := ht_mono hgt
        linarith [ht_in_k.2, ht_in_j.1]
    · intro hk_abs
      exact absurd (Finset.mem_univ k) hk_abs
  have hL_total : ∫ t in (0 : ℝ)..T, L_x t =
      ∑ k : Fin N, ∫ t in tPts k.1..tPts (k.1 + 1), lower_fn k t := by
    have h0N :
        ∫ t in (0 : ℝ)..T, L_x t = ∑ j ∈ Finset.range N, ∫ t in tPts j..tPts (j + 1), L_x t := by
      rw [← ht0, ← htN]
      refine (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_).symm
      exact hL_iiv.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hT.le]; exact ht_mem j hj.le)
        (by rw [Set.uIcc_of_le hT.le]; exact ht_mem (j + 1) hj))
    rw [h0N, ← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ t in tPts j..tPts (j + 1), L_x t)]
    exact Finset.sum_congr rfl fun k _ ↦ hL_cell k
  have hlower_cell_eq : ∀ k : Fin N,
      ∫ t in tPts k.1..tPts (k.1 + 1), lower_fn k t =
        R_fn k.1 * D_fn k.1 - A_fn k - M_fn k.1 * c_fn k.1 := by
    intro k
    have hsub : Set.uIcc (tPts k.1) (tPts (k.1 + 1)) ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT.le]; exact ht_mem k.1 k.2.le)
        (by rw [Set.uIcc_of_le hT.le]; exact ht_mem (k.1 + 1) k.2)
    have h1 := hnorm_iiv.mono_set hsub
    have h2 : IntervalIntegrable (fun t ↦ ∑ w ∈ S_fin (R_fn k.1), |μ w t|) volume
        (tPts k.1) (tPts (k.1 + 1)) := by
      have heq : (fun t ↦ ∑ w ∈ S_fin (R_fn k.1), |μ w t|) =
          ∑ w ∈ S_fin (R_fn k.1), fun t ↦ |μ w t| :=
        funext fun t ↦ (Finset.sum_apply t _ (fun w t ↦ |μ w t|)).symm
      rw [heq]
      exact IntervalIntegrable.sum _ fun w _ ↦ (hμ_int w).abs.mono_set hsub
    have h3 := (hσ_int.mono_set hsub).add
      ((hρ_int.mono_set hsub).mul_const (R_fn k.1 * Real.sqrt n))
    dsimp only [lower_fn]
    rw [intervalIntegral.integral_sub ((h1.const_mul (R_fn k.1)).sub h2) (h3.const_mul (M_fn k.1)),
      intervalIntegral.integral_sub (h1.const_mul (R_fn k.1)) h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hσ_int.mono_set hsub)
        ((hρ_int.mono_set hsub).mul_const (R_fn k.1 * Real.sqrt n)),
      intervalIntegral.integral_mul_const]
    dsimp only [D_fn, A_fn, c_fn, a_fn, b_fn]
    ring
  have hdouble_sum :
      (∑ k : Fin N, (∑ m ∈ Finset.range (k.1 + 1), D_fn m) * c_fn k.1) =
        ∑ m : Fin N, D_fn m.1 * ∑ k ∈ Finset.Ico (m.1 + 1) N, c_fn k +
          ∑ m : Fin N, D_fn m.1 * c_fn m.1 := by
    have hrange : (∑ k : Fin N, (∑ m ∈ Finset.range (k.1 + 1), D_fn m) * c_fn k.1) =
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), D_fn m * c_fn k := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (∑ m ∈ Finset.range (k + 1), D_fn m) * c_fn k)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    rw [hrange]
    have hmul_sum : ∀ m ∈ Finset.range N,
        (∑ k ∈ Finset.Ico m N, D_fn m * c_fn k) = D_fn m * ∑ k ∈ Finset.Ico m N, c_fn k :=
      fun m _ ↦ (Finset.mul_sum _ _ _).symm
    have hswap : (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), D_fn m * c_fn k) =
        ∑ m ∈ Finset.range N, D_fn m * ∑ k ∈ Finset.Ico m N, c_fn k := by
      calc
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), D_fn m * c_fn k
            = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Ico m N, D_fn m * c_fn k := by
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine (Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_).symm
              · rintro ⟨m, k⟩ hmk
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hmk ⊢
                exact ⟨hmk.2.2, by omega⟩
              · rintro ⟨m₁, k₁⟩ _ ⟨m₂, k₂⟩ _ h
                cases h
                rfl
              · rintro ⟨k, m⟩ hkm
                simp only [Finset.mem_sigma, Finset.mem_range] at hkm
                exact ⟨⟨m, k⟩,
                  by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega, rfl⟩
              · intro ⟨m, k⟩ _
                rfl
        _ = ∑ m ∈ Finset.range N, D_fn m * ∑ k ∈ Finset.Ico m N, c_fn k :=
              Finset.sum_congr rfl hmul_sum
    have hsplit_ico : (∑ m ∈ Finset.range N, D_fn m * ∑ k ∈ Finset.Ico m N, c_fn k) =
        (∑ m ∈ Finset.range N, D_fn m * ∑ k ∈ Finset.Ico (m + 1) N, c_fn k) +
          (∑ m ∈ Finset.range N, D_fn m * c_fn m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [Finset.sum_eq_sum_Ico_succ_bot hm]
      ring
    rw [hswap, hsplit_ico,
      Fin.sum_univ_eq_sum_range (fun m ↦ D_fn m * ∑ k ∈ Finset.Ico (m + 1) N, c_fn k),
      Fin.sum_univ_eq_sum_range (fun m ↦ D_fn m * c_fn m)]
  have hreal_bound : (∫ t in (0 : ℝ)..T, ‖deriv x t‖) - C_all ≤ ∫ t in (0 : ℝ)..T, L_x t := by
    rw [hL_total]
    simp_rw [hlower_cell_eq]
    have hsplit1 : (∑ k : Fin N, (R_fn k.1 * D_fn k.1 - A_fn k - M_fn k.1 * c_fn k.1)) =
        (∑ k : Fin N, R_fn k.1 * D_fn k.1) - (∑ k : Fin N, (A_fn k + ‖x₀‖ * c_fn k.1)) -
          ∑ k : Fin N, (∑ m ∈ Finset.range (k.1 + 1), D_fn m) * c_fn k.1 := by
      simp_rw [M_fn, add_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit1, hdouble_sum]
    have hD_fin : ∫ t in (0 : ℝ)..T, ‖deriv x t‖ = ∑ k : Fin N, D_fn k.1 := by
      rw [← hD_sum, Fin.sum_univ_eq_sum_range]
    rw [hD_fin]
    have hdiff_eq : (∑ k : Fin N, R_fn k.1 * D_fn k.1) - C_all -
        ((∑ m : Fin N, D_fn m.1 * ∑ k ∈ Finset.Ico (m.1 + 1) N, c_fn k) +
          ∑ m : Fin N, D_fn m.1 * c_fn m.1) =
        (∑ k : Fin N, (R_fn k.1 - c_fn k.1 - ∑ m ∈ Finset.Ico (k.1 + 1) N, c_fn m) * D_fn k.1) -
          C_all := by
      dsimp only [C_all]
      have hfactor : ∀ k : Fin N,
          (R_fn k.1 - c_fn k.1 - ∑ m ∈ Finset.Ico (k.1 + 1) N, c_fn m) * D_fn k.1 =
            R_fn k.1 * D_fn k.1 - D_fn k.1 * c_fn k.1 -
              D_fn k.1 * ∑ m ∈ Finset.Ico (k.1 + 1) N, c_fn m := fun k ↦ by ring
      simp_rw [hfactor, Finset.sum_sub_distrib]
      ring
    dsimp only [C_all] at hdiff_eq ⊢
    rw [hdiff_eq]
    refine sub_le_sub_right ?_ _
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact le_mul_of_one_le_left (hD_nn k.1 k.2) (hcoeff_ge1 k.1 k.2)
  exact (EReal.coe_le_coe_iff.mpr hreal_bound).trans hJ_lb

/-- **`Theorem 1.2` (repaired Rockafellar Bolza existence theorem, lines 221--230)**:
enforcing boundary conditions `\label{2}` (on both feasibility and the minimization domain,
repairing the Case-1 omission at line 230), if $T > 0$ and `IsRockafellarBolzaIntegrand T f`
holds with at least one feasible absolutely continuous trajectory $x_{\mathrm{feas}}$ satisfying
`\label{2}` and $\overline{J}(x_{\mathrm{feas}}) < \infty$, then problem `\label{1}`, `\label{2}`
attains its minimum in the class of absolutely continuous functions satisfying `\label{2}`. -/
theorem theorem_one_two_rockafellar_existence {n : ℕ} {T : ℝ} (hT : 0 < T)
    {x₀ xT : Eucl n} {f : StateDeriv n → ℝ → EReal}
    (hf : IsRockafellarBolzaIntegrand T f)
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
  have hcoerc := HasCoerciveLowerBound.of_rockafellar hf
  obtain ⟨C_all, hC_all⟩ := rockafellar_backward_coercivity_bound hT hf
  have hglobal_lb : ∃ L_min : ℝ, ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      (L_min : EReal) ≤ bolzaFunctionalEReal T f x (deriv x) := by
    refine ⟨-C_all, fun x hx_ac hx_bc ↦ ?_⟩
    have hD_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖deriv x t‖ :=
      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
    have h1 : ((-C_all : ℝ) : EReal) ≤
        ((∫ t in (0 : ℝ)..T, ‖deriv x t‖) - C_all : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact h1.trans (hC_all x hx_ac hx_bc.1)
  have hapriori : ∀ B : ℝ, ∃ M_x K : ℝ, 0 ≤ M_x ∧ 0 ≤ K ∧ ∀ x : ℝ → Eucl n,
      AbsolutelyContinuousOnInterval x 0 T →
      HasBoundaryConditions T x₀ xT x →
      bolzaFunctionalEReal T f x (deriv x) ≤ (B : EReal) →
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ M_x) ∧ ∫ t in (0 : ℝ)..T, ‖deriv x t‖ ≤ K := by
    intro B
    let K : ℝ := max (B + C_all) 0
    have hK_nn : 0 ≤ K := le_max_right _ _
    refine ⟨‖x₀‖ + K, K, add_nonneg (norm_nonneg x₀) hK_nn, hK_nn, fun x hx_ac hx_bc hB ↦ ?_⟩
    have hD_le : ∫ t in (0 : ℝ)..T, ‖deriv x t‖ ≤ K := by
      have hle := EReal.coe_le_coe_iff.mp ((hC_all x hx_ac hx_bc.1).trans hB)
      exact (by linarith : ∫ t in (0 : ℝ)..T, ‖deriv x t‖ ≤ B + C_all).trans (le_max_left _ _)
    refine ⟨fun t ht ↦ ?_, hD_le⟩
    have hac_0t : AbsolutelyContinuousOnInterval x 0 t :=
      hx_ac.mono (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT.le]; exact ht))
    have hsub : x t - x₀ = ∫ τ in (0 : ℝ)..t, deriv x τ := by
      rw [← hx_bc.1]
      exact hac_0t.integral_deriv_eq_sub_of_finiteDimensional.symm
    have hmono : ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖deriv x τ‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hx_ac.intervalIntegrable_deriv_of_finiteDimensional.norm
    calc
      ‖x t‖ = ‖x₀ + (x t - x₀)‖ := by abel_nf
      _ ≤ ‖x₀‖ + ‖x t - x₀‖ := norm_add_le _ _
      _ = ‖x₀‖ + ‖∫ τ in (0 : ℝ)..t, deriv x τ‖ := by rw [hsub]
      _ ≤ ‖x₀‖ + ∫ τ in (0 : ℝ)..t, ‖deriv x τ‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ ‖x₀‖ + K := by linarith
  obtain ⟨hbot, hmeas, hlsc, hconv, _⟩ := hf
  exact exists_min_bolza_of_apriori hT hbot hmeas hlsc hconv hcoerc hglobal_lb hapriori
    hx_feas_ac hx_feas_bc hx_feas_fin

/-! ### Joint non-vacuity witness for `Theorem 1.1` and repaired `Theorem 1.2` -/

/-- **Joint non-vacuity witness**: the 1D Dirichlet integrand $f(x, y, t) = \|y\|^2$ on $[0, 1]$
with $x_0 = 0, x_T = 1$ and $x_{\mathrm{feas}}(t) = (t)$ simultaneously satisfies all hypotheses
of `theorem_one_one_ioffe_existence` and `theorem_one_two_rockafellar_existence` (`< ⊤`
included). -/
theorem nonvacuity_theorem_one_one_and_one_two :
    let f : StateDeriv 1 → ℝ → EReal := fun w _ ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)
    let x₀ : Eucl 1 := 0
    let xT : Eucl 1 := WithLp.toLp 2 ![1]
    let xFeas : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![t]
    IsIoffeBolzaIntegrand 1 x₀ xT f ∧
    IsRockafellarBolzaIntegrand 1 f ∧
    AbsolutelyContinuousOnInterval xFeas 0 1 ∧
    HasBoundaryConditions 1 x₀ xT xFeas ∧
    bolzaFunctionalEReal 1 f xFeas (deriv xFeas) < ⊤ := by
  dsimp only
  let xT : Eucl 1 := WithLp.toLp 2 ![1]
  let xFeas : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![t]
  have hderiv_cont : Continuous (derivPart (n := 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply (Fin.natAdd 1 i)).comp
        (PiLp.continuous_ofLp 2 _))
  have hf_meas : IsBolzaMeasurable 1
      (fun w : StateDeriv 1 ↦ fun _ : ℝ ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)) := by
    rw [isBolzaMeasurable_def]
    let _ : MeasurableSpace (StateDeriv 1) := borel (StateDeriv 1)
    have : BorelSpace (StateDeriv 1) := ⟨rfl⟩
    have hcont : Continuous (fun w : StateDeriv 1 ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (hderiv_cont.norm.pow 2)
    have hmeas_fst :
        Measurable (fun p : StateDeriv 1 × NullMeasurableSpace ℝ (intervalMeasure 1) ↦
          ((‖derivPart p.1‖ ^ 2 : ℝ) : EReal)) :=
      hcont.measurable.comp measurable_fst
    let sIcc : Set (NullMeasurableSpace ℝ (intervalMeasure 1)) :=
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Set (NullMeasurableSpace ℝ (intervalMeasure 1)))
    have hsIcc : MeasurableSet sIcc := measurableSet_Icc.nullMeasurableSet
    exact hmeas_fst.indicator (MeasurableSet.univ.prod hsIcc)
  have hf_lsc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      LowerSemicontinuous (fun w : StateDeriv 1 ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)) :=
    fun _ _ ↦ (continuous_coe_real_ereal.comp (hderiv_cont.norm.pow 2)).lowerSemicontinuous
  have hf_conv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Eucl 1,
      Convex ℝ {p : Eucl 1 × ℝ |
        ((‖derivPart (pairStateDeriv x p.1)‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    intro _ _ x
    simp only [derivPart_pairStateDeriv, EReal.coe_le_coe_iff]
    have hconv_norm : ConvexOn ℝ Set.univ (fun y : Eucl 1 ↦ ‖y‖ ^ 2) :=
      (convexOn_univ_norm (E := Eucl 1)).pow (fun _ _ ↦ norm_nonneg _) 2
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    calc
      ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
        simpa [smul_eq_mul] using hconv_norm.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
      _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hconv_sq : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun ω : ℝ ↦ ω ^ 2) := by
    refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    calc
      (a * x + b * y) ^ 2 ≤ (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      _ = (a + b) * (a * x ^ 2 + b * y ^ 2) := by ring
      _ = a * x ^ 2 + b * y ^ 2 := by rw [hab, one_mul]
  have hac_feas : AbsolutelyContinuousOnInterval xFeas 0 1 := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s _ t _ ↦ ?_).absolutelyContinuousOnInterval
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_one]
    simp [xFeas, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hderiv_feas : ∀ t : ℝ, deriv xFeas t = xT := fun t ↦ by
    have hsmul : (fun s : ℝ ↦ s • xT) = xFeas := by
      ext s i
      fin_cases i
      simp [xFeas, xT]
    have hd : HasDerivAt xFeas ((1 : ℝ) • xT) t := by
      rw [← hsmul]
      exact (hasDerivAt_id t).smul_const xT
    simpa using hd.deriv
  refine ⟨⟨fun _ _ _ ↦ EReal.coe_ne_bot _, hf_meas, hf_lsc, hf_conv, ?_⟩,
    ⟨fun _ _ _ ↦ EReal.coe_ne_bot _, hf_meas, hf_lsc, hf_conv, ?_⟩, hac_feas, ?_, ?_⟩
  · refine ⟨fun ω ↦ ω ^ 2, fun _ ↦ 0, fun _ ↦ 0,
      fun _ _ ↦ sq_nonneg _, by norm_num, hconv_sq,
      fun _ _ ↦ le_rfl, continuousOn_const, monotoneOn_const, ?_, ?_, intervalIntegrable_const,
      Filter.Eventually.of_forall fun _ x y ↦ by simp [derivPart_pairStateDeriv]⟩
    · have heq : (fun ω : ℝ ↦ ω ^ 2 / ω) =ᶠ[atTop] fun ω ↦ ω := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        field_simp [hω.ne']
      exact tendsto_id.congr' heq.symm
    · have heq : (fun ω : ℝ ↦ (2 * ω / 1) ^ 2 - 0) = fun ω : ℝ ↦ 4 * ω ^ 2 := by
        ext ω
        ring
      rw [heq]
      exact (tendsto_pow_atTop (by norm_num)).const_mul_atTop (by norm_num)
  · refine ⟨fun w _ ↦ ‖w‖ ^ 2 / 4, fun _ ↦ 0, fun _ ↦ 0,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, intervalIntegrable_const, intervalIntegrable_const,
      fun _ ↦ intervalIntegrable_const, fun _ _ x w ↦ ?_⟩
    rw [rockafellarConjugate_le_iff]
    intro y
    simp only [derivPart_pairStateDeriv, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪w, y⟫_ℝ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
    have hsq : 0 ≤ (‖y‖ - ‖w‖ / 2) ^ 2 := sq_nonneg _
    nlinarith
  · constructor
    · ext i; fin_cases i; rfl
    · ext i; fin_cases i; rfl
  · simp only [bolzaFunctionalEReal_def, derivPart_pairStateDeriv]
    have hderiv_raw :
        (fun t : ℝ ↦ ((‖deriv (fun s : ℝ ↦ WithLp.toLp 2 ![s]) t‖ ^ 2 : ℝ) : EReal)) =
          fun _ ↦ ((1 : ℝ) : EReal) := by
      ext t
      have ht : deriv (fun s : ℝ ↦ WithLp.toLp 2 ![s]) t = xT := hderiv_feas t
      rw [ht]
      have hnorm : ‖xT‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [xT]
      simp [hnorm]
    rw [hderiv_raw, erealIntervalIntegral_coe_eq zero_le_one intervalIntegrable_const]
    simpa using EReal.coe_lt_top (1 : ℝ)

end Papers.arxiv_2205_01093
